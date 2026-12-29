package alang

import (
	"bytes"
	"cmp"
	"encoding/json"
	"fmt"
	"maps"
	"math/big"
	"reflect"
	"regexp"
	"slices"
	"strings"
	"unicode/utf8"
)

// DiffStatus 是一個單元從舊版到新版的變化。
type DiffStatus string

const (
	DiffLooser    DiffStatus = "looser"     // 至少有一筆輸入，新版收下而舊版拒絕
	DiffRemoved   DiffStatus = "removed"    // 新版沒有這個單元
	DiffUnknown   DiffStatus = "unknown"    // 看不出有沒有變鬆
	DiffTighter   DiffStatus = "tighter"    // 沒有變鬆，而且多擋了一些輸入
	DiffNotLooser DiffStatus = "not_looser" // 沒有變鬆，但看不出有沒有多擋
	DiffAdded     DiffStatus = "added"
	DiffSame      DiffStatus = "same" // 收下的輸入完全相同
)

// DiffReport 是兩份規格的比較結果，格式寫在 docs/INTEGRATION.md。
type DiffReport struct {
	Ok    bool       `json:"ok"` // 沒有單元變鬆、被刪除或看不出來
	Old   string     `json:"old"`
	New   string     `json:"new"`
	Units []UnitDiff `json:"units"`
}

// UnitDiff 是一個單元的比較結果。
type UnitDiff struct {
	Kind    string     `json:"kind"`
	Name    string     `json:"name"`
	Status  DiffStatus `json:"status"`
	Looser  []DiffItem `json:"looser,omitempty"`  // 新版收下、舊版拒絕
	Tighter []DiffItem `json:"tighter,omitempty"` // 舊版收下、新版拒絕
	Unknown []DiffItem `json:"unknown,omitempty"` // 沒有比出結果
}

// DiffItem 是一個不同的地方：拒絕的那一版不成立的條件（Code），或它讀不懂的欄位（Field，例如 lines[].qty）和原因。
// Example 是兩版結果不同的一筆輸入。沒有比出結果時沒有例子，Message 說明為什麼。
type DiffItem struct {
	Code    string         `json:"code,omitempty"`
	Note    string         `json:"note,omitempty"`
	Field   string         `json:"field,omitempty"`
	Reason  string         `json:"reason,omitempty"`
	Example map[string]any `json:"example,omitzero"`
	Message string         `json:"message,omitempty"`
}

type diffUnit struct {
	kind, name string
	key        string // 兩版的 key 相同就是同一個單元
	content    any    // rule 和 memory 是 meUnitSpec，其他是宣告
}

// diffUnits 列出規格的每個單元。內容先編譯過再比：參數的順序，和引用的名稱（b.cap、b__cap）的寫法才會一致。
func diffUnits(ast ProgramAst) ([]diffUnit, error) {
	prog, err := CompileToALIR(ast)
	if err != nil {
		return nil, err
	}
	res := Compile(ProjectToAlang(prog), CompileOptions{})
	if !res.Ok {
		return nil, fmt.Errorf("the compiled spec does not pass the check: %+v", res.Diagnostics)
	}
	var units []diffUnit
	add := func(kind, name, compiled string, content any) {
		group := kind
		if spec, ok := meFindUnit(res.Ast, compiled); ok && (kind == "rule" || kind == "memory") {
			group, content = "rule", spec // 兩種檢查輸入的方式相同
		}
		units = append(units, diffUnit{kind, name, group + " " + compiled, content})
	}
	for i, r := range res.Ast.Rules {
		add("rule", ast.Rules[i].Name, r.Name, nil)
	}
	for i, m := range res.Ast.Memories {
		add("memory", ast.Memories[i].Name, m.Name, nil)
	}
	for i, tr := range res.Ast.Transforms {
		add("transform", ast.Transforms[i].Name, tr.Name, tr)
	}
	for i, f := range res.Ast.Flows {
		add("flow", ast.Flows[i].Name, f.Name, f)
	}
	for i, p := range res.Ast.Protocols {
		add("protocol", ast.Protocols[i].Name, p.Name, p)
	}
	for i, w := range res.Ast.Worlds {
		add("world", ast.Worlds[i].Name, w.Name, w)
	}
	return units, nil
}

// diffSameContent 比較兩個單元的內容，不看位置、說明、作者和型別的名稱（型別的內容另外有一份）。
func diffSameContent(a, b any) bool {
	var clean func(v any)
	clean = func(v any) {
		switch x := v.(type) {
		case map[string]any:
			for _, key := range []string{"Span", "StateSpans", "SourceFile", "Note", "Author", "Inputs", "Outputs", "PayloadType"} {
				delete(x, key)
			}
			if _, isType := x["Elem"]; isType {
				delete(x, "Name")
			}
			for _, child := range x {
				clean(child)
			}
		case []any:
			for _, child := range x {
				clean(child)
			}
		}
	}
	var contents [2]any
	for i, unit := range []any{a, b} {
		raw, err := json.Marshal(unit)
		if err != nil || mcpDecodeNumberJSON(raw, &contents[i]) != nil {
			return false
		}
		clean(contents[i])
	}
	return reflect.DeepEqual(contents[0], contents[1])
}

// DiffSpecs 比較兩份規格的每個單元。rule 和 memory 逐項找出變鬆的地方，例子都用直譯器跑過兩版；
// 其他種類只看內容有沒有改。需要 Z3 而找不到時傳回 ErrZ3Unavailable。
func DiffSpecs(oldAst, newAst ProgramAst) (DiffReport, error) {
	report := DiffReport{Ok: true, Units: []UnitDiff{}}
	oldUnits, err := diffUnits(oldAst)
	if err != nil {
		return report, err
	}
	newUnits, err := diffUnits(newAst)
	if err != nil {
		return report, err
	}
	add := func(d UnitDiff) {
		report.Units = append(report.Units, d)
		if d.Status == DiffLooser || d.Status == DiffRemoved || d.Status == DiffUnknown {
			report.Ok = false
		}
	}
	find := func(units []diffUnit, key string) int {
		return slices.IndexFunc(units, func(u diffUnit) bool { return u.key == key })
	}
	for _, u := range newUnits {
		d := UnitDiff{Kind: u.kind, Name: u.name, Status: DiffSame}
		if i := find(oldUnits, u.key); i < 0 {
			d.Status = DiffAdded
		} else if rule, ok := u.content.(meUnitSpec); ok {
			if err := d.compareRules(oldUnits[i].content.(meUnitSpec), rule); err != nil {
				return report, err
			}
		} else if !diffSameContent(oldUnits[i].content, u.content) {
			d.Status = DiffUnknown
			d.Unknown = []DiffItem{{Message: "內容改了，alang diff 只比較 rule 和 memory"}}
		}
		add(d)
	}
	for _, u := range oldUnits {
		if find(newUnits, u.key) >= 0 {
			continue
		}
		d := UnitDiff{Kind: u.kind, Name: u.name, Status: DiffRemoved}
		if rule, ok := u.content.(meUnitSpec); ok {
			if d.Looser, d.Unknown, err = diffWidened(meUnitSpec{}, rule); err != nil {
				return report, err
			}
		}
		add(d)
	}
	return report, nil
}

func (d *UnitDiff) compareRules(old, new meUnitSpec) error {
	looser, unknown, err := diffWidened(new, old)
	if err != nil {
		return err
	}
	tighter, unsure, err := diffWidened(old, new)
	if err != nil {
		return err
	}
	switch {
	case len(looser) > 0:
		d.Status = DiffLooser
	case len(unknown) > 0:
		d.Status = DiffUnknown
	case len(tighter) > 0:
		d.Status = DiffTighter
	case len(unsure) > 0:
		d.Status = DiffNotLooser
	}
	d.Looser, d.Tighter = looser, tighter
	for _, item := range unknown {
		item.Message = "看不出有沒有變鬆。" + item.Message
		d.Unknown = append(d.Unknown, item)
	}
	for _, item := range unsure {
		if !slices.ContainsFunc(unknown, func(o DiffItem) bool { return o.Code == item.Code && o.Field == item.Field }) {
			item.Message = "看不出有沒有變嚴。" + item.Message
			d.Unknown = append(d.Unknown, item)
		}
	}
	return nil
}

// diffWidened 傳回 accept 收下而 refuse 拒絕的輸入：refuse 的每條條件和每個比較挑剔的地方，最多各一筆。
// accept 沒有名稱代表這條規則被刪掉了，只看條件。
func diffWidened(accept, refuse meUnitSpec) (found, unknown []DiffItem, err error) {
	found, unknown, err = newRuleDiffer(accept, refuse).run()
	if err != nil || len(unknown) == 0 {
		return found, unknown, err
	}
	// 沒有比出來的，換成比較簡單的規則猜一次。例子一樣要由直譯器用原本的規則確認；猜不到不代表沒有。
	guess := newRuleDiffer(diffSimpler(accept), diffSimpler(refuse))
	guess.realAccept, guess.realRefuse = accept, refuse
	guesses, _, err := guess.run()
	unknown = slices.DeleteFunc(unknown, func(item DiffItem) bool {
		i := slices.IndexFunc(guesses, func(g DiffItem) bool { return g.Code == item.Code && g.Field == item.Field })
		if i >= 0 {
			found = append(found, guesses[i])
		}
		return i >= 0
	})
	return found, unknown, err
}

// diffGuessItems 是猜例子時，很長的清單最多看幾項。
const diffGuessItems = 8

// diffSimpler 把規則換成 Z3 比較容易處理的樣子：拿掉 trim、upper 和 lower，很長的清單只看前幾項。
func diffSimpler(u meUnitSpec) meUnitSpec {
	var simplerType func(ty RType) RType
	simplerType = func(ty RType) RType {
		if ty.Kind == TyVec && ty.Max > maxVecUnroll {
			ty.Max = max(ty.Min, diffGuessItems)
		}
		if ty.Elem != nil {
			elem := simplerType(*ty.Elem)
			ty.Elem = &elem
		}
		ty.Fields = slices.Clone(ty.Fields)
		for i := range ty.Fields {
			ty.Fields[i].Ty = simplerType(ty.Fields[i].Ty)
		}
		return ty
	}
	var simplerExpr func(e *Expr) *Expr
	simplerExpr = func(e *Expr) *Expr {
		if e == nil {
			return nil
		}
		if e.Op == "trim" || e.Op == "upper" || e.Op == "lower" {
			return simplerExpr(e.Args[0])
		}
		simpler := *e
		if e.Ty != nil {
			ty := simplerType(*e.Ty)
			simpler.Ty = &ty
		}
		simpler.Args = slices.Clone(e.Args)
		for i := range simpler.Args {
			simpler.Args[i] = simplerExpr(simpler.Args[i])
		}
		return &simpler
	}
	u.resolved, u.clauses = slices.Clone(u.resolved), slices.Clone(u.clauses)
	for i := range u.resolved {
		u.resolved[i].Ty = simplerType(u.resolved[i].Ty)
	}
	for i := range u.clauses {
		u.clauses[i].Expr = simplerExpr(u.clauses[i].Expr)
	}
	return u
}

// ruleDiffer 把兩版規則寫成同一份 Z3 問題，找 accept 收下而 refuse 拒絕的輸入。
type ruleDiffer struct {
	accept, refuse         meUnitSpec // 寫給 Z3 看的規則
	realAccept, realRefuse meUnitSpec // 確認例子用的規則

	input    RType           // 例子要填的欄位：accept 的，加上只有 refuse 才有的
	missing  map[string]bool // 只有 refuse 才有的欄位，例如 lines[].gift
	scales   map[string]int  // 兩版的小數位數不同時，都換成比較多的那個
	links    map[string]bool // 同一個值在兩版的名稱不同時，讓兩個相等
	preamble string          // accept 收下的輸入，和 refuse 怎麼看它
	short    []string        // 清單盡量短
}

func newRuleDiffer(accept, refuse meUnitSpec) *ruleDiffer {
	return &ruleDiffer{
		accept: accept, refuse: refuse, realAccept: accept, realRefuse: refuse,
		missing: map[string]bool{}, scales: map[string]int{}, links: map[string]bool{},
	}
}

// diffGap 是 refuse 比 accept 挑剔的一個地方。
type diffGap struct {
	path    string // 例如 lines[].qty
	bad     string // Z3 的條件：accept 讀得懂，refuse 讀不懂
	missing bool   // accept 沒有這個欄位，不填也收下
	retyped bool   // 兩版是不同種類的值，例如數字和文字
}

type diffQuestion struct {
	item   DiffItem
	assume []string // 找到的輸入一定符合
	prefer []string // 能符合更好，例子就只差這一項
	omit   string   // 例子不填這個欄位
}

func (d *ruleDiffer) run() (found, unknown []DiffItem, err error) {
	questions, unknown, err := d.questions()
	if err != nil {
		return nil, []DiffItem{{Message: "Z3 不支援這條規則的寫法：" + err.Error()}}, nil
	}
	if len(questions) == 0 {
		return nil, unknown, nil
	}
	if !ruleZ3Available() {
		return nil, nil, ErrZ3Unavailable
	}
	answers := d.ask(questions)
	for i, q := range questions {
		switch {
		case answers[i] == "unsat":
			continue
		case answers[i] != "sat":
			q.item.Message = "Z3 在步數上限內沒有答案"
		case d.example(&q):
			found = append(found, q.item)
			continue
		default:
			q.item.Message = "找不到直譯器確認過的例子"
		}
		unknown = append(unknown, q.item)
	}
	return found, unknown, nil
}

// diffMaxGaps 是一條規則最多逐一比較幾個不同的欄位。
const diffMaxGaps = 100

// questions 列出要問 Z3 的問題。相同的欄位和條件不問；沒辦法問的放進 unknown。
func (d *ruleDiffer) questions() (questions []diffQuestion, unknown []DiffItem, err error) {
	defer catchSmtGiveUp(&err, "")
	refuseInput := RType{Kind: TyRecord, Fields: d.refuse.resolved}
	d.input = d.merge(RType{Kind: TyRecord, Fields: d.accept.resolved}, refuseInput, "")
	var gaps []diffGap
	for i, f := range d.input.Fields {
		if ty := meFieldType(&refuseInput, f.Name); ty != nil {
			key := structuredUserKey(f.Name)
			gaps = append(gaps, d.compare(meInputRef{key: key, ty: &d.input.Fields[i].Ty}, meInputRef{key: key, ty: ty}, f.Name)...)
		}
	}
	clauses := slices.DeleteFunc(slices.Clone(d.refuse.clauses), func(c RequireClause) bool { return d.unchanged(c.Expr) })
	if slices.ContainsFunc(gaps, func(g diffGap) bool { return g.retyped }) {
		// 換了型別的欄位，accept 收下的值 refuse 都讀不懂，看不到其他的差別；兩種值也寫不進同一份問題
		gaps = slices.DeleteFunc(gaps, func(g diffGap) bool { return !g.retyped })
		clauses, d.links = nil, nil
		unknown = append(unknown, DiffItem{Message: "有欄位換了一種型別，其他的欄位和條件沒有比較"})
	}
	if len(gaps)+len(clauses) == 0 {
		return nil, nil, nil
	}

	holds, unsupported := d.encode(gaps, clauses)
	var reads []string // refuse 讀得懂每個欄位
	for _, g := range gaps {
		if !g.missing {
			reads = append(reads, "(not "+g.bad+")")
		}
	}
	for i, g := range gaps {
		if i == diffMaxGaps {
			unknown = append(unknown, DiffItem{Message: fmt.Sprintf("另外還有 %d 個不同的欄位沒有比較", len(gaps)-i)})
			break
		}
		q := diffQuestion{item: DiffItem{Field: g.path}, assume: []string{g.bad}}
		if g.missing {
			q.omit, q.item.Reason = g.path, "missing"
		}
		q.prefer = slices.DeleteFunc(slices.Clone(reads), func(cond string) bool { return cond == "(not "+g.bad+")" })
		questions = append(questions, q)
	}
	for i, c := range clauses {
		item := DiffItem{Code: c.Code, Note: c.Note}
		if unsupported[i] != nil {
			item.Message = "Z3 不支援這條條件的寫法：" + unsupported[i].Error()
			unknown = append(unknown, item)
			continue
		}
		questions = append(questions, diffQuestion{
			item:   item,
			assume: append(slices.Clone(reads), "(not "+holds[i]+")"),
			prefer: slices.DeleteFunc(slices.Clone(holds), func(sym string) bool { return sym == "" || sym == holds[i] }),
		})
	}
	return questions, unknown, nil
}

// unchanged 判斷 accept 有沒有一條和 e 完全相同的條件；有的話，accept 收下的輸入一定符合 e。
func (d *ruleDiffer) unchanged(e *Expr) bool {
	sameInputs := slices.EqualFunc(d.accept.resolved, d.refuse.resolved, func(a, b ResolvedField) bool {
		return a.Name == b.Name && diffReadsSame(&a.Ty, &b.Ty)
	})
	if !sameInputs && diffUses(e, "consensus") {
		return false // consensus 會看意見是輸入裡的第幾個，其他欄位改了就可能不同
	}
	return slices.ContainsFunc(d.accept.clauses, func(c RequireClause) bool { return diffSameExpr(c.Expr, e) })
}

func diffUses(e *Expr, op string) bool {
	return e != nil && (e.Op == op || slices.ContainsFunc(e.Args, func(a *Expr) bool { return diffUses(a, op) }))
}

func diffSameExpr(a, b *Expr) bool {
	if a == nil || b == nil {
		return a == b
	}
	return a.Kind == b.Kind && a.Name == b.Name && a.Int == b.Int && a.Str == b.Str && a.Bool == b.Bool &&
		a.Op == b.Op && a.RoundMode == b.RoundMode && slices.Equal(a.FieldNames, b.FieldNames) &&
		diffReadsSame(a.Ty, b.Ty) && slices.EqualFunc(a.Args, b.Args, diffSameExpr)
}

// diffReadsSame 判斷兩個型別會不會把同一個值讀成同樣的內容。範圍不同沒有關係。
func diffReadsSame(a, b *RType) bool {
	if a == nil || b == nil {
		return a == b
	}
	return a.Kind == b.Kind && a.Scale == b.Scale && diffReadsSame(a.Elem, b.Elem) &&
		slices.EqualFunc(a.Fields, b.Fields, func(x, y ResolvedField) bool {
			return x.Name == y.Name && diffReadsSame(&x.Ty, &y.Ty)
		})
}

// merge 傳回例子要填的型別：accept 的，加上只有 refuse 才有的欄位。
func (d *ruleDiffer) merge(accept, refuse RType, path string) RType {
	switch {
	case accept.Kind != refuse.Kind:
	case accept.Kind == TyVec:
		elem := d.merge(*accept.Elem, *refuse.Elem, path+"[]")
		accept.Elem = &elem
	case accept.Kind == TyRecord:
		accept.Fields = slices.Clone(accept.Fields)
		for _, f := range refuse.Fields {
			at := strings.TrimPrefix(path+"."+f.Name, ".")
			i := slices.IndexFunc(accept.Fields, func(a ResolvedField) bool { return a.Name == f.Name })
			if i >= 0 {
				accept.Fields[i].Ty = d.merge(accept.Fields[i].Ty, f.Ty, at)
				continue
			}
			accept.Fields = append(accept.Fields, f)
			if d.accept.name != "" {
				d.missing[at] = true
			}
		}
	}
	return accept
}

// compare 走過 refuse 要讀的一個值，傳回 refuse 比 accept 挑剔的每個地方，並讓這個值在兩版的名稱相等。
// a 是它在例子裡的位置，r 是它在 refuse 裡的位置；refuse 沒有宣告這個位置時，r 只有型別。
func (d *ruleDiffer) compare(a, r meInputRef, path string) (gaps []diffGap) {
	if d.missing[path] {
		gaps = append(gaps, diffGap{path: path, bad: "true", missing: true})
	}
	unless := func(fits string) { gaps = append(gaps, diffGap{path: path, bad: "(not " + fits + ")"}) }
	link := func(aKey, rKey string) {
		if x, y := a.leaf(aKey), r.leaf(rKey); r.key != "" && x != y {
			d.links["(= "+x+" "+y+")"] = true
		}
	}
	isText := func(ty *RType) bool { return ty.Kind == TyStr || ty.Kind == TyEnum }
	x := a.leaf(a.key)

	switch {
	case meIsNumericKind(a.ty.Kind) && meIsNumericKind(r.ty.Kind):
		aScale, rScale := meTypeScale(*a.ty), meTypeScale(*r.ty)
		scale := max(aScale, rScale)
		d.scales[a.key], d.scales[r.key] = scale, scale
		link(a.key, r.key)
		lo, hi := meMulPow10(r.ty.Min, scale-rScale), meMulPow10(r.ty.Max, scale-rScale)
		if rScale < scale || meMulPow10(a.ty.Min, scale-aScale).Cmp(lo) < 0 || meMulPow10(a.ty.Max, scale-aScale).Cmp(hi) > 0 {
			unless(fmt.Sprintf("(and (<= %s %s %s) (= (mod %s %s) 0))", meSmtBigInt(lo), x, meSmtBigInt(hi), x, mePow10Big(scale-rScale)))
		}

	case isText(a.ty) && isText(r.ty):
		link(a.key, r.key)
		unread := func(option string) bool {
			var errs []string
			validateVMValue(option, path, *r.ty, &errs)
			return len(errs) > 0
		}
		switch {
		case a.ty.Kind == TyEnum && !slices.ContainsFunc(a.ty.Values, unread):
		case r.ty.Kind == TyEnum:
			options := "(or false"
			for _, v := range r.ty.Values {
				options += " (= " + x + " " + smtStr(v) + ")"
			}
			unless(options + ")")
		case a.ty.Kind == TyEnum || a.ty.Min < r.ty.Min || a.ty.Max > r.ty.Max:
			unless(fmt.Sprintf("(<= %d (str.len %s) %d)", r.ty.Min, x, r.ty.Max))
		}

	case a.ty.Kind != r.ty.Kind:
		return []diffGap{{path: path, bad: "true", retyped: true}}

	case a.ty.Kind == TyRecord:
		for _, f := range r.ty.Fields {
			field := meInputRef{ty: meFieldType(r.ty, f.Name)}
			if r.key != "" {
				field = r.field(f.Name)
			}
			gaps = append(gaps, d.compare(a.field(f.Name), field, path+"."+f.Name)...)
		}

	case a.ty.Kind == TyVec:
		n := a.leaf(structuredLenKey(a.key))
		link(structuredLenKey(a.key), structuredLenKey(r.key))
		if a.ty.Min < r.ty.Min || a.ty.Max > r.ty.Max {
			unless(fmt.Sprintf("(<= %d %s %d)", r.ty.Min, n, r.ty.Max))
		}
		if a.isArray() {
			elem := meInputRef{ty: r.ty.Elem}
			if r.key != "" && r.isArray() {
				elem = r.arrayElem("__i")
			}
			for _, g := range d.compare(a.arrayElem("__i"), elem, path+"[]") {
				g.bad = fmt.Sprintf("(exists ((__i Int)) (and (<= 0 __i) (< __i %s) %s))", n, g.bad)
				gaps = append(gaps, g)
			}
			for i := range meUnrolledElems(r.ty) {
				d.compare(diffElem(a, i), diffElem(r, i), "") // refuse 逐項宣告，只要讓每一項相等
			}
			break
		}
		first := len(gaps)
		for i := range meUnrolledElems(a.ty) {
			for j, g := range d.compare(diffElem(a, i), diffElem(r, i), path+"[]") {
				g.bad = fmt.Sprintf("(and (< %d %s) %s)", i, n, g.bad)
				if i == 0 {
					gaps = append(gaps, g)
				} else {
					gaps[first+j].bad = "(or " + gaps[first+j].bad + " " + g.bad + ")"
				}
			}
		}

	case a.ty.Kind == TyOpinion:
		for _, c := range []string{"b", "d", "u", "a"} {
			link(structuredOpinionCompKey(a.key, c), structuredOpinionCompKey(r.key, c))
		}

	default:
		link(a.key, r.key)
	}
	return gaps
}

// diffElem 傳回清單第 i 項的位置；沒有宣告這一項時，只有型別。
func diffElem(list meInputRef, i int64) meInputRef {
	switch {
	case list.key != "" && list.isArray():
		return list.arrayElem(smtInt(i))
	case list.key != "" && i < meUnrolledElems(list.ty):
		return meInputRef{key: structuredElemKey(list.key, i), idx: list.idx, ty: list.ty.Elem}
	}
	return meInputRef{ty: list.ty.Elem}
}

// encode 寫出 Z3 問題的前半段，把 gaps 的條件換成名稱，並傳回 refuse 每條條件的名稱。
// Z3 不支援的條件沒有名稱，unsupported 說明原因。
func (d *ruleDiffer) encode(gaps []diffGap, clauses []RequireClause) (holds []string, unsupported []error) {
	decls := map[string]string{}
	var conds []string
	var leaves []meLeafVar
	accept := newMeSmtEnv(d.scales)
	for i, f := range d.input.Fields {
		key := structuredUserKey(f.Name)
		accept.input[f.Name] = meInputRef{key: key, ty: &d.input.Fields[i].Ty}
		_ = meCollectDeclsAndDomain(key, f.Ty, d.scales, true, decls, &conds, &leaves)
	}
	for _, lf := range leaves {
		if strings.HasPrefix(lf.key, structuredLenKey("")) && !lf.isArray {
			d.short = append(d.short, fmt.Sprintf("(<= %s %d)", lf.smtSym, max(lf.ty.Min, 1)))
		}
	}
	for _, f := range d.refuse.resolved {
		_ = meCollectDeclsAndDomain(structuredUserKey(f.Name), f.Ty, d.scales, true, decls, new([]string), nil) // 只要宣告
	}
	for _, c := range d.accept.clauses {
		if smt, err := meSmtClause(c.Expr, accept); err == nil {
			conds = append(conds, smt) // 不支援的先略過，例子最後會由直譯器確認
		}
	}
	conds = append(conds, slices.Sorted(maps.Keys(d.links))...)

	lines := []string{"(set-logic ALL)"}
	for _, sym := range slices.Sorted(maps.Keys(decls)) {
		lines = append(lines, meSmtDeclLine(sym, decls[sym]))
	}
	for _, cond := range conds {
		lines = append(lines, "(assert "+cond+")")
	}
	define := func(name string, i int, cond string) string {
		sym := fmt.Sprintf("__%s%d", name, i)
		lines = append(lines, "(declare-const "+sym+" Bool)", "(assert (= "+sym+" "+cond+"))")
		return sym
	}
	for i := range gaps {
		gaps[i].bad = define("gap", i, gaps[i].bad)
	}
	for i, c := range clauses {
		smt, err := meSmtClause(c.Expr, newMeSmtEnv(d.scales))
		sym := ""
		if err == nil {
			sym = define("holds", i, smt)
		}
		holds, unsupported = append(holds, sym), append(unsupported, err)
	}
	d.preamble = strings.Join(lines, "\n")
	return holds, unsupported
}

// ask 傳回每個問題的答案：sat 是找得到這樣的輸入，unsat 是沒有。
func (d *ruleDiffer) ask(questions []diffQuestion) []string {
	asks := make([]z3Ask, len(questions))
	script := []string{d.preamble}
	for i, q := range questions {
		asks[i] = z3Ask{id: fmt.Sprintf("diff%d", i), assume: q.assume}
		script = append(script, asks[i].batchLines("")...)
	}
	sec := map[string]string{}
	if stdout, _, err := ruleZ3Query(strings.Join(script, "\n")); err == nil {
		sec = splitSections(stdout)
	}
	askUnansweredAlone(sec, d.preamble, asks, "")
	answers := make([]string, len(questions))
	for i, a := range asks {
		if !meZ3SectionHasError(sec[""]) {
			answers[i] = firstWord(sec["__Q_"+a.id+"__"])
		}
	}
	return answers
}

// example 找一筆例子放進 q.item，由直譯器確認過才算。
func (d *ruleDiffer) example(q *diffQuestion) bool {
	for _, extra := range [][]string{slices.Concat(q.prefer, d.short), q.prefer, d.short, nil} {
		input := d.solve(slices.Concat(q.assume, extra), q.omit)
		// 照印出來的樣子讀回來檢查
		var printed map[string]any
		raw, err := json.Marshal(input)
		if err == nil && mcpDecodeNumberJSON(raw, &printed) == nil && printed != nil && d.confirm(q, printed) {
			q.item.Example = input
			return true
		}
	}
	return false
}

// confirm 用直譯器執行兩版：accept 要收下，refuse 要因為 q 問的條件或欄位拒絕。
func (d *ruleDiffer) confirm(q *diffQuestion, input map[string]any) bool {
	env, errs := validateInputsVM(d.realAccept.resolved, input)
	if len(errs) > 0 || len(failedClausesVM(d.realAccept.clauses, env)) > 0 {
		return false
	}
	env, errs = validateInputsVM(d.realRefuse.resolved, input)
	if q.item.Field == "" {
		return len(errs) == 0 && slices.ContainsFunc(failedClausesVM(d.realRefuse.clauses, env), func(f failedClause) bool { return f.Code == q.item.Code })
	}
	for _, text := range errs { // 例如 lines[2].qty:out_of_range
		where, reason, _ := strings.Cut(text, ":")
		if reDiffIndex.ReplaceAllString(where, "[]") == q.item.Field {
			q.item.Reason = cmp.Or(q.item.Reason, reason)
			return true
		}
	}
	return false
}

var reDiffIndex = regexp.MustCompile(`\[\d+\]`)

// diffMaxValues 是一筆例子最多有幾個值。
const diffMaxValues = 20_000

// solve 向 Z3 要一筆輸入，沒有就傳回 nil。先問清單的長度，固定以後再問內容；清單裡還有清單就再問一次。
func (d *ruleDiffer) solve(assume []string, omit string) map[string]any {
	r := diffReader{scales: newMeSmtEnv(d.scales), omit: omit, lengths: map[string]int64{}}
	for {
		r.terms = nil
		r.input(d.input)
		terms := r.terms
		if len(terms) > diffMaxValues {
			return nil
		}
		sec := map[string]string{}
		ask := z3Ask{id: "diff", assume: assume, model: len(terms) > 0}
		if ans, _ := ask.askAlone(sec, d.preamble, strings.Join(terms, " ")); ans != "sat" {
			return nil
		}
		answer, _ := parseSmtSx(sec["__V_diff__"])
		if len(answer.items) != len(terms) {
			return nil
		}
		r.values = map[string]smtSx{}
		for i, pair := range answer.items {
			if len(pair.items) == 2 {
				r.values[terms[i]] = pair.items[1]
			}
		}
		done := true
		for _, term := range terms {
			if n, isLength := r.lengths[term]; isLength && n < 0 {
				r.lengths[term] = diffInt(r.values[term]).Int64()
				assume = append(assume, fmt.Sprintf("(= %s %d)", term, r.lengths[term]))
				done = false
			}
		}
		if done {
			return r.input(d.input)
		}
	}
}

// diffReader 把 Z3 的答案組成一筆輸入。
type diffReader struct {
	scales  *meSmtEnv
	omit    string   // 不填這個欄位
	terms   []string // 讀過的每個值在 Z3 裡的寫法
	values  map[string]smtSx
	lengths map[string]int64 // 清單長度，-1 是還沒有問到
}

func (r *diffReader) input(ty RType) map[string]any {
	out := map[string]any{}
	for i, f := range ty.Fields {
		if f.Name != r.omit {
			out[f.Name] = r.value(meInputRef{key: structuredUserKey(f.Name), ty: &ty.Fields[i].Ty}, f.Name)
		}
	}
	return out
}

func (r *diffReader) value(ref meInputRef, path string) any {
	read := func(key string) smtSx {
		r.terms = append(r.terms, ref.leaf(key))
		return r.values[ref.leaf(key)]
	}
	switch ref.ty.Kind {
	case TyRecord:
		out := map[string]any{}
		for _, f := range ref.ty.Fields {
			if at := path + "." + f.Name; at != r.omit {
				out[f.Name] = r.value(ref.field(f.Name), at)
			}
		}
		return out
	case TyVec:
		read(structuredLenKey(ref.key))
		length := ref.leaf(structuredLenKey(ref.key))
		n, asked := r.lengths[length]
		if !asked {
			r.lengths[length] = -1
		}
		items := []any{}
		for i := int64(0); i < n && len(r.terms) <= diffMaxValues; i++ {
			elem := i
			if !ref.isArray() {
				elem = min(i, meUnrolledElems(ref.ty)-1) // 只宣告第一項的清單，每一項都和第一項相同
			}
			items = append(items, r.value(diffElem(ref, elem), path+"[]"))
		}
		return items
	case TyOpinion:
		out := map[string]any{}
		for _, c := range []string{"b", "d", "u", "a"} {
			out[c] = diffNumber(diffInt(read(structuredOpinionCompKey(ref.key, c))), 0)
		}
		return out
	case TyInt, TyDecimal:
		return diffNumber(diffInt(read(ref.key)), r.scales.declScaleOf(ref.key, ref.ty))
	case TyBool:
		return read(ref.key).atom == "true"
	case TyDate:
		return DayToIso(diffInt(read(ref.key)).Int64())
	}
	return read(ref.key).atom
}

// diffInt 讀出 Z3 的整數，負數的寫法是 (- 5)。
func diffInt(sx smtSx) *big.Int {
	sign := ""
	if len(sx.items) == 2 {
		sign, sx = sx.items[0].atom, sx.items[1]
	}
	if n, ok := new(big.Int).SetString(sign+sx.atom, 10); ok {
		return n
	}
	return new(big.Int)
}

// diffNumber 把放大 10^scale 倍的整數寫回原本的數字，一位都不差，也不留多餘的 0。
func diffNumber(n *big.Int, scale int) json.Number {
	text := new(big.Rat).SetFrac(n, mePow10Big(scale)).FloatString(scale)
	if scale > 0 {
		text = strings.TrimRight(strings.TrimRight(text, "0"), ".")
	}
	return json.Number(text)
}

// Text 把結果寫成給人看的文字，要看的排在前面。
func (r DiffReport) Text() string {
	var sb strings.Builder
	var totals []string
	for _, group := range []struct {
		status DiffStatus
		label  string
		brief  bool // 只列名稱，寫在同一行
	}{
		{DiffLooser, "變鬆", false}, {DiffRemoved, "刪除", false}, {DiffUnknown, "看不出來", false},
		{DiffTighter, "變嚴", false}, {DiffNotLooser, "沒有變鬆", false}, {DiffAdded, "新增", true}, {DiffSame, "相同", true},
	} {
		var names []string
		for _, u := range r.Units {
			if u.Status != group.status {
				continue
			}
			names = append(names, u.Kind+" "+u.Name)
			if group.brief {
				continue
			}
			fmt.Fprintf(&sb, "%s %s %s\n", group.label, u.Kind, u.Name)
			looser := "新版收下，舊版拒絕"
			if u.Status == DiffRemoved {
				looser = "舊版會拒絕"
			}
			diffTextItems(&sb, u.Looser, looser)
			diffTextItems(&sb, u.Tighter, "舊版收下，新版拒絕")
			diffTextItems(&sb, u.Unknown, "")
		}
		if len(names) == 0 {
			continue
		}
		if group.brief {
			fmt.Fprintf(&sb, "%s %s\n", group.label, strings.Join(names, "、"))
		}
		totals = append(totals, fmt.Sprintf("%s %d", group.label, len(names)))
	}
	if len(r.Units) == 0 {
		return "兩份規格都沒有單元。\n"
	}
	fmt.Fprintf(&sb, "\n共 %d 個單元：%s\n", len(r.Units), strings.Join(totals, "、"))
	return sb.String()
}

// diffTextWidth 是文字輸出裡一筆例子最多幾個字。
const diffTextWidth = 400

// diffReasonText 是原因的白話寫法，沒有列的都是型別不對。
var diffReasonText = map[string]string{
	"missing": "沒有填", "out_of_range": "超出範圍", "bad_precision": "小數位數太多",
	"bad_length": "長度不對", "not_in_enum": "不在選項裡", "not_integer": "不是整數",
}

func diffTextItems(sb *strings.Builder, items []DiffItem, result string) {
	for _, item := range items {
		name, about := item.Code, strings.Join(strings.Fields(item.Note), " ")
		if item.Field != "" {
			name = "欄位 " + item.Field
		}
		if item.Reason != "" {
			about = cmp.Or(diffReasonText[item.Reason], "型別不對")
		}
		if about != "" {
			name += "（" + about + "）"
		}
		if item.Message != "" {
			fmt.Fprintf(sb, "  %s\n", strings.TrimPrefix(name+"："+item.Message, "："))
			continue
		}
		var example bytes.Buffer
		enc := json.NewEncoder(&example)
		enc.SetEscapeHTML(false)
		_ = enc.Encode(item.Example)
		text := strings.TrimSpace(example.String())
		if utf8.RuneCountInString(text) > diffTextWidth {
			text = string([]rune(text)[:diffTextWidth]) + "…（完整的例子請加 --json）"
		}
		fmt.Fprintf(sb, "  %s\n    %s：%s\n", name, result, text)
	}
}
