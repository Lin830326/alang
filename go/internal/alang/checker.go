package alang

import (
	"fmt"
	"math"
	"math/big"
	"regexp"
	"slices"
	"strings"
	"unicode/utf8"
)

var (
	reIdent        = regexp.MustCompile(`^[a-z][a-z0-9_]*$`)
	reTypeName     = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)
	reQualIdent    = regexp.MustCompile(`^[a-z][a-z0-9_]*(\.[a-z][a-z0-9_]*)*$`)
	reQualTypeName = regexp.MustCompile(`^([a-z][a-z0-9_]*\.)*[A-Za-z][A-Za-z0-9_]*$`)
)

func isAllowedDeclIdent(name, sourceFile string) bool {
	if sourceFile != "" {
		return reQualIdent.MatchString(name)
	}
	return reIdent.MatchString(name)
}

func isAllowedTypeDeclName(name, sourceFile string) bool {
	if sourceFile != "" {
		return reQualTypeName.MatchString(name)
	}
	return reTypeName.MatchString(name)
}

var reservedTypes = map[string]bool{
	"int": true, "decimal": true, "str": true, "bool": true, "date": true, "enum": true,
	"opinion": true, "record": true, "vec": true,
}
var reservedWords = map[string]bool{
	"true": true, "false": true, "and": true, "or": true, "not": true, "implies": true,
	"len": true, "date": true, "date_diff": true, "in": true, "min": true, "max": true, "abs": true,
	"trim": true, "upper": true, "lower": true, "if": true,
	"int": true, "str": true, "bool": true, "enum": true, "let": true, "ite": true,
	"distinct": true, "assert": true,
	"scale_mul": true, "mul_bounded": true, "consensus": true, "decay": true, "promote_quorum": true, "promote_verified": true,
	"record_lit": true, "vec_lit": true, "at": true, "vec_sum": true, "vec_map_sum": true,
	"forall_vec": true, "exists_vec": true,
}

const (
	// MaxTypeSmtLeaves 為單一型別或單元輸入展平為 SMT 葉節點之上限，阻斷 Billion Laughs（T0..T25）與 32^5 巢狀 vec DoS，同時輕鬆容納百欄 ERP（R2-CORE-6 / CORE-10）。
	MaxTypeSmtLeaves int64 = 8192
)

type typeCtx struct {
	decls         map[string]TypeDecl
	cache         map[string]*RType
	visiting      map[string]bool
	importAliases map[string]bool
	diags         *[]Diagnostic
}

// letFrame 是目前位置看得到的區域名稱：let 有值；量詞的迴圈變數沒有單一的值，val 是 nil。
type letFrame struct {
	name string
	val  *Expr
}

type checkEnv struct {
	types             map[string]RType
	bad               map[string]bool
	varSources        map[string][]string
	letFrames         []letFrame
	letDecLits        map[string]*Expr
	letLitOpinions    map[string]bool
	ctx               *typeCtx
	promotions        *[]PromotionObligation
	indexBounds       *[]IndexBoundObligation
	scaleMulOverflows *[]ScaleMulOverflowObligation
	scope             string // "require" | "emit" | "ensures"
	requireIdx        int
	pathGuards        []PathGuard
}

// withFrame 記下一個新的區域名稱。
func (e *checkEnv) withFrame(fr letFrame) []letFrame {
	return append(slices.Clone(e.letFrames), fr)
}

// quantifierElemName 不是合法的識別字，不會和任何輸入欄位同名。
func quantifierElemName(name string) string { return name + "[*]" }

// wrapLetFrames 讓 target 離開原本的位置後仍然是同一個意思：let 的名稱包回它的值；
// 量詞的迴圈變數改成獨特的名稱，不可以被當成同名的輸入欄位拿去證明。
func (e *checkEnv) wrapLetFrames(target *Expr) *Expr {
	if target == nil || e == nil || len(e.letFrames) == 0 {
		return target
	}
	cur := target
	for i := len(e.letFrames) - 1; i >= 0; i-- {
		fr := e.letFrames[i]
		if fr.val == nil {
			cur = renameFreeVar(cur, fr.name, quantifierElemName(fr.name))
			continue
		}
		cur = &Expr{
			Kind:      ExprCall,
			Op:        "let",
			Name:      fr.name,
			Args:      []*Expr{fr.val, cur},
			Span:      target.Span,
			Ty:        target.Ty,
			Epistemic: target.Epistemic,
		}
	}
	return cur
}

// renameFreeVar 回傳把自由變數 name 改名後的運算式；沒有用到時回傳原本的節點。
func renameFreeVar(e *Expr, name, newName string) *Expr {
	if e == nil {
		return nil
	}
	if e.Kind == ExprVar && e.Name == name {
		cp := *e
		cp.Name = newName
		return &cp
	}
	if e.Kind != ExprCall {
		return e
	}
	rebinds := (e.Op == "let" || e.Op == "forall_vec" || e.Op == "exists_vec") && e.Name == name
	var args []*Expr
	for i, arg := range e.Args {
		if rebinds && i == 1 {
			continue // 裡面的 name 是另一個變數
		}
		if renamed := renameFreeVar(arg, name, newName); renamed != arg {
			if args == nil {
				args = slices.Clone(e.Args)
			}
			args[i] = renamed
		}
	}
	if args == nil {
		return e
	}
	cp := *e
	cp.Args = args
	return &cp
}

func (e *checkEnv) wrapPathGuards() []PathGuard {
	if e == nil || len(e.pathGuards) == 0 {
		return nil
	}
	out := make([]PathGuard, len(e.pathGuards))
	for i, g := range e.pathGuards {
		out[i] = PathGuard{
			Expr:    e.wrapLetFrames(g.Expr),
			Negated: g.Negated,
		}
	}
	return out
}

func (e *checkEnv) withGuards(guards []PathGuard) *checkEnv {
	cp := *e
	cp.pathGuards = guards
	return &cp
}

func (e *checkEnv) withGuard(g PathGuard) *checkEnv {
	guards := make([]PathGuard, len(e.pathGuards)+1)
	copy(guards, e.pathGuards)
	guards[len(e.pathGuards)] = g
	return e.withGuards(guards)
}

func (e *checkEnv) withScope(scope string, requireIdx int) *checkEnv {
	cp := *e
	cp.scope = scope
	cp.requireIdx = requireIdx
	cp.pathGuards = nil
	cp.letFrames = nil
	cp.letDecLits = nil
	cp.letLitOpinions = nil
	return &cp
}

func typeLabel(t RType) string {
	switch t.Kind {
	case TyDecimal:
		return fmt.Sprintf("decimal(scale=%d)", t.Scale)
	case TyEnum:
		if t.Name != "" {
			return "enum " + t.Name
		}
		return "enum"
	case TyRecord:
		if t.Name != "" {
			return "record " + t.Name
		}
		return "record"
	case TyVec:
		if t.Elem != nil {
			return fmt.Sprintf("vec<%s>(%d..%d)", typeLabel(*t.Elem), t.Min, t.Max)
		}
		return "vec"
	case TyOpinion:
		return "opinion"
	case TyStrLit:
		return `字串字面量 "` + t.Lit + `"`
	case TyDecLit:
		return "小數字面量 " + t.Lit
	default:
		return string(t.Kind)
	}
}

var maxDecimalScaled = big.NewInt(10_000_000_000)
var minDecimalScaled = big.NewInt(-10_000_000_000)

func fracLength(raw string) int {
	dot := strings.IndexByte(raw, '.')
	if dot < 0 {
		return 0
	}
	return len(raw) - dot - 1
}

func scaleDecimalRaw(raw string, scale int) (int64, string) {
	neg := strings.HasPrefix(raw, "-")
	body := raw
	if neg {
		body = raw[1:]
	}
	intPart, fracPart, _ := strings.Cut(body, ".")
	if intPart == "" {
		intPart = "0"
	}
	if len(fracPart) > scale {
		return 0, "precision"
	}
	digits := intPart + fracPart + strings.Repeat("0", scale-len(fracPart))
	if neg {
		digits = "-" + digits
	}
	v, ok := new(big.Int).SetString(digits, 10)
	if !ok || v.Cmp(minDecimalScaled) < 0 || v.Cmp(maxDecimalScaled) > 0 {
		return 0, "range"
	}
	return v.Int64(), ""
}

func resolveSpec(spec TypeSpec, name string, span Span, unit string, ctx *typeCtx) *RType {
	diags := ctx.diags
	switch spec.Kind {
	case TyInt:
		if spec.Min > spec.Max {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(int %d %d) 最小值大於最大值", spec.Min, spec.Max), "", "error", nil))
			return nil
		}
		return &RType{Kind: TyInt, Min: spec.Min, Max: spec.Max, Epistemic: EpGrounded, smtLeaves: 1}
	case TyDecimal:
		if spec.Scale < 1 || spec.Scale > 6 {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, "(decimal ...) 小數位數 scale 必須是 1 到 6 的整數", "整數請改用 (int 最小值 最大值)；decimal 的小數位數 scale 必須為 1..6", "error", nil))
			return nil
		}
		minVal, minErr := scaleDecimalRaw(spec.MinRaw, spec.Scale)
		maxVal, maxErr := scaleDecimalRaw(spec.MaxRaw, spec.Scale)
		if minErr != "" || maxErr != "" {
			badPrec := minErr == "precision" || maxErr == "precision"
			code := "E_TYPE_RANGE"
			msg := "(decimal ...) 上下界換算後超出安全範圍（±10^10）"
			if badPrec {
				code = "E_DECIMAL_PRECISION"
				msg = fmt.Sprintf("(decimal ...) 上下界的小數位數超過 scale %d", spec.Scale)
			}
			*diags = append(*diags, makeDiag(code, unit, span, msg, "", "error", nil))
			return nil
		}
		if minVal > maxVal {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(decimal %s %s %d) 最小值大於最大值", spec.MinRaw, spec.MaxRaw, spec.Scale), "", "error", nil))
			return nil
		}
		return &RType{Kind: TyDecimal, Min: minVal, Max: maxVal, Scale: spec.Scale, Epistemic: EpGrounded, smtLeaves: 1}
	case TyStr:
		if spec.Min < 0 || spec.Min > spec.Max {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(str %d %d) 長度範圍不合法（需 0 <= 最小 <= 最大）", spec.Min, spec.Max), "", "error", nil))
			return nil
		}
		return &RType{Kind: TyStr, Min: spec.Min, Max: spec.Max, Epistemic: EpGrounded, smtLeaves: 1}
	case TyBool:
		return &RType{Kind: TyBool, Epistemic: EpGrounded, smtLeaves: 1}
	case TyDate:
		return &RType{Kind: TyDate, Epistemic: EpGrounded, smtLeaves: 1}
	case TyOpinion:
		return &RType{Kind: TyOpinion, Epistemic: EpGrounded, smtLeaves: 4}
	case TyEnum:
		if len(spec.Values) == 0 {
			*diags = append(*diags, makeDiag("E_TYPE_ENUM", unit, span, "enum 不能是空的", "", "error", nil))
			return nil
		}
		seen := map[string]bool{}
		for _, v := range spec.Values {
			if seen[v] {
				*diags = append(*diags, makeDiag("E_TYPE_ENUM", unit, span, "enum 成員不可重複", "", "error", nil))
				return nil
			}
			seen[v] = true
		}
		return &RType{Kind: TyEnum, Values: spec.Values, Name: name, Epistemic: EpGrounded, smtLeaves: 1}
	case TyRecord:
		if len(spec.Fields) == 0 {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, span, "record 不可沒有欄位", "", "error", nil))
			return nil
		}
		seen := map[string]bool{}
		var resolved []ResolvedField
		var totalLeaves int64
		for _, f := range spec.Fields {
			if !reIdent.MatchString(f.Name) {
				*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, f.Span, "record 欄位名 "+f.Name+" 不合法（小寫英數底線）", "", "error", nil))
				continue
			}
			if seen[f.Name] {
				*diags = append(*diags, makeDiag("E_DUPLICATE", unit, f.Span, "record 欄位名重複："+f.Name, "", "error", nil))
				continue
			}
			seen[f.Name] = true
			ft := resolveRef(f.Type, "", unit, ctx)
			if ft == nil {
				return nil
			}
			fl := typeLeafCount(*ft)
			if fl > MaxTypeSmtLeaves || totalLeaves+fl > MaxTypeSmtLeaves {
				*diags = append(*diags, makeDiag("E_TYPE_EXPANSION_LIMIT", unit, span,
					fmt.Sprintf("record 型別展平後 SMT 葉節點數超過上限 %d（防止型別 DAG 指數爆炸）", MaxTypeSmtLeaves),
					"減少深層巢狀 record/vec 重複展開或拆分為較小單元", "error",
					map[string]any{"max_leaves": MaxTypeSmtLeaves}))
				return nil
			}
			totalLeaves += fl
			resolved = append(resolved, ResolvedField{Name: f.Name, Ty: *ft})
		}
		return &RType{Kind: TyRecord, Name: name, Fields: resolved, Epistemic: EpGrounded, smtLeaves: totalLeaves}
	case TyVec:
		if spec.Min < 0 || spec.Min > spec.Max || spec.Max > 1024 {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(vec ...) 長度範圍不合法（需 0 <= 最小 <= 最大 <= 1024），實際 %d..%d", spec.Min, spec.Max), "", "error", nil))
			return nil
		}
		if spec.Elem == nil {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, span, "vec 缺少元素型別", "", "error", nil))
			return nil
		}
		elemTy := resolveRef(*spec.Elem, "", unit, ctx)
		if elemTy == nil {
			return nil
		}
		elemLeaves := typeLeafCount(*elemTy)
		if elemLeaves > MaxTypeSmtLeaves {
			*diags = append(*diags, makeDiag("E_TYPE_EXPANSION_LIMIT", unit, span,
				fmt.Sprintf("vec 元素型別展平後 SMT 葉節點數超過上限 %d", MaxTypeSmtLeaves),
				"簡化巢狀元素型別結構", "error",
				map[string]any{"max_leaves": MaxTypeSmtLeaves}))
			return nil
		}
		vecLeaves := int64(1) // vec.len 本身佔 1 個 SMT 葉節點
		if spec.Max <= maxVecUnroll {
			if spec.Max > 0 && (elemLeaves > MaxTypeSmtLeaves || 1+spec.Max*elemLeaves > MaxTypeSmtLeaves) {
				*diags = append(*diags, makeDiag("E_TYPE_EXPANSION_LIMIT", unit, span,
					fmt.Sprintf("巢狀 vec 展平後 SMT 葉節點數（1 + %d * %d）超過上限 %d（防止指數展開攻擊）", spec.Max, elemLeaves, MaxTypeSmtLeaves),
					"降低巢狀 vec 層數或縮小每層最大長度", "error",
					map[string]any{"max_leaves": MaxTypeSmtLeaves, "vec_max": spec.Max, "elem_leaves": elemLeaves}))
				return nil
			}
			vecLeaves = 1 + spec.Max*elemLeaves
		}
		return &RType{Kind: TyVec, Min: spec.Min, Max: spec.Max, Elem: elemTy, Epistemic: EpGrounded, smtLeaves: vecLeaves}
	}
	return nil
}

func resolveNamed(name string, span Span, unit string, ctx *typeCtx) *RType {
	if cached, ok := ctx.cache[name]; ok {
		if cached == nil {
			return nil
		}
		cp := *cached
		return &cp
	}
	decl, ok := ctx.decls[name]
	if !ok {
		if dot := strings.IndexByte(name, '.'); dot > 0 && ctx.importAliases[name[:dot]] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_IMPORT_SYMBOL_NOT_FOUND", unit, span,
				fmt.Sprintf("命名空間 %q 中找不到型別 %q", name[:dot], name[dot+1:]),
				"確認目標模組有宣告該型別且拼寫正確", "error", nil))
			return nil
		}
		*ctx.diags = append(*ctx.diags, makeDiag("E_UNKNOWN_TYPE", unit, span, "未宣告的型別 "+name, "先用 (type "+name+" ...) 宣告，或直接寫內嵌型別", "error", nil))
		return nil
	}
	if ctx.visiting[name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_TYPE_CYCLE", unit, decl.Span, "型別 "+name+" 循環引用（禁止無界遞迴型別以維持可判定性）", "", "error", nil))
		return nil
	}
	ctx.visiting[name] = true
	res := resolveRef(decl.Ref, name, decl.Name, ctx)
	delete(ctx.visiting, name)
	ctx.cache[name] = res
	if res == nil {
		return nil
	}
	cp := *res
	return &cp
}

func typeLeafCount(t RType) int64 {
	if t.smtLeaves > 0 {
		return t.smtLeaves
	}
	switch t.Kind {
	case TyOpinion:
		return 4
	case TyRecord:
		var sum int64
		for _, f := range t.Fields {
			fl := typeLeafCount(f.Ty)
			if fl > MaxTypeSmtLeaves || sum+fl > MaxTypeSmtLeaves {
				return MaxTypeSmtLeaves + 1
			}
			sum += fl
		}
		if sum == 0 {
			return 1
		}
		return sum
	case TyVec:
		if t.Elem == nil {
			return 1
		}
		el := typeLeafCount(*t.Elem)
		if el > MaxTypeSmtLeaves {
			return MaxTypeSmtLeaves + 1
		}
		if t.Max <= maxVecUnroll {
			if t.Max > 0 && (el > MaxTypeSmtLeaves || 1+t.Max*el > MaxTypeSmtLeaves) {
				return MaxTypeSmtLeaves + 1
			}
			return 1 + t.Max*el
		}
		return 1
	default:
		return 1
	}
}

// deepEpistemic 遞迴計算複合型別（record / vec）及其所有內部欄位／元素的最高（最不可信）認知污點等級。
func deepEpistemic(t RType) EpistemicLevel {
	ep := t.Epistemic
	switch t.Kind {
	case TyRecord:
		for _, f := range t.Fields {
			ep = EpistemicJoin(ep, deepEpistemic(f.Ty))
		}
	case TyVec:
		if t.Elem != nil {
			ep = EpistemicJoin(ep, deepEpistemic(*t.Elem))
		}
	}
	return ep
}

// cloneRTypeDeep 深拷貝 RType（避免改寫快取的 Fields / Elem 指標）。
func cloneRTypeDeep(t RType) RType {
	cp := t
	if len(t.Fields) > 0 {
		cp.Fields = make([]ResolvedField, len(t.Fields))
		for i, f := range t.Fields {
			cp.Fields[i] = ResolvedField{Name: f.Name, Ty: cloneRTypeDeep(f.Ty)}
		}
	}
	if t.Elem != nil {
		ec := cloneRTypeDeep(*t.Elem)
		cp.Elem = &ec
	}
	return cp
}

// taintRTypeDownward 將外層較不可信的認知污點向下單調傳播至複合型別內部（不降低既有更不可信之欄位）。
func taintRTypeDownward(t RType, outer EpistemicLevel) RType {
	cp := cloneRTypeDeep(t)
	cp.Epistemic = EpistemicJoin(cp.Epistemic, outer)
	switch cp.Kind {
	case TyRecord:
		for i := range cp.Fields {
			cp.Fields[i].Ty = taintRTypeDownward(cp.Fields[i].Ty, cp.Epistemic)
		}
	case TyVec:
		if cp.Elem != nil {
			ec := taintRTypeDownward(*cp.Elem, cp.Epistemic)
			cp.Elem = &ec
		}
	}
	return cp
}

// promoteRTypeEpistemic 在通過 promote_quorum / promote_verified 閘門後，將型別（含內部欄位／元素）晉升至不低於 targetLevel。
func promoteRTypeEpistemic(t RType, targetLevel EpistemicLevel) RType {
	cp := cloneRTypeDeep(t)
	if cp.Epistemic > targetLevel {
		cp.Epistemic = targetLevel
	}
	switch cp.Kind {
	case TyRecord:
		for i := range cp.Fields {
			cp.Fields[i].Ty = promoteRTypeEpistemic(cp.Fields[i].Ty, targetLevel)
		}
	case TyVec:
		if cp.Elem != nil {
			ec := promoteRTypeEpistemic(*cp.Elem, targetLevel)
			cp.Elem = &ec
		}
	}
	return cp
}

// joinRTypeEpistemic 遞迴合併 if 兩個分支的型別與所有內部 record 欄位 / vec 元素認知等級（確保兩分支污點皆不遺失）。
func joinRTypeEpistemic(a, b RType, condEp EpistemicLevel) RType {
	outEp := EpistemicJoin(condEp, EpistemicJoin(a.Epistemic, b.Epistemic))
	switch a.Kind {
	case TyRecord:
		fields := make([]ResolvedField, len(a.Fields))
		for i := range a.Fields {
			fa := taintRTypeDownward(a.Fields[i].Ty, a.Epistemic)
			fb := taintRTypeDownward(b.Fields[i].Ty, b.Epistemic)
			fields[i] = ResolvedField{
				Name: a.Fields[i].Name,
				Ty:   joinRTypeEpistemic(fa, fb, condEp),
			}
		}
		cp := a
		cp.Fields = fields
		cp.Epistemic = outEp
		return cp
	case TyVec:
		cp := a
		cp.Min = min(a.Min, b.Min)
		cp.Max = max(a.Max, b.Max)
		cp.Epistemic = outEp
		if a.Elem != nil && b.Elem != nil {
			ea := taintRTypeDownward(*a.Elem, a.Epistemic)
			eb := taintRTypeDownward(*b.Elem, b.Epistemic)
			je := joinRTypeEpistemic(ea, eb, condEp)
			cp.Elem = &je
		}
		return cp
	case TyInt, TyDecimal, TyStr:
		cp := a
		cp.Min = min(a.Min, b.Min)
		cp.Max = max(a.Max, b.Max)
		cp.Epistemic = outEp
		return cp
	default:
		cp := a
		cp.Epistemic = outEp
		return cp
	}
}

func resolveRef(ref TypeRef, typeName, unit string, ctx *typeCtx) *RType {
	var res *RType
	if ref.IsNamed {
		res = resolveNamed(ref.Name, ref.Span, unit, ctx)
	} else {
		res = resolveSpec(ref.Spec, typeName, ref.Span, unit, ctx)
	}
	if res != nil && ref.ExplicitEpistemic {
		cp := cloneRTypeDeep(*res)
		cp.Epistemic = ref.Epistemic
		cp.ExplicitEpistemic = true
		return &cp
	}
	return res
}

func sameEnum(a, b RType) bool {
	if a.Kind != TyEnum || b.Kind != TyEnum || len(a.Values) != len(b.Values) {
		return false
	}
	sa := slices.Clone(a.Values)
	sb := slices.Clone(b.Values)
	slices.Sort(sa)
	slices.Sort(sb)
	return slices.Equal(sa, sb)
}

func sameRecord(a, b RType) bool {
	if a.Kind != TyRecord || b.Kind != TyRecord || len(a.Fields) != len(b.Fields) {
		return false
	}
	for i := range a.Fields {
		if a.Fields[i].Name != b.Fields[i].Name {
			return false
		}
		if !sameStrictType(a.Fields[i].Ty, b.Fields[i].Ty) {
			return false
		}
	}
	return true
}

func sameStrictType(a, b RType) bool {
	if a.Kind != b.Kind {
		return false
	}
	switch a.Kind {
	case TyDecimal:
		return a.Scale == b.Scale
	case TyEnum:
		return sameEnum(a, b)
	case TyRecord:
		return sameRecord(a, b)
	case TyVec:
		return a.Elem != nil && b.Elem != nil && sameStrictType(*a.Elem, *b.Elem)
	default:
		return true
	}
}

func comparable(a, b RType) string {
	if a.Kind == TyStrLit && b.Kind == TyStrLit {
		return "ok"
	}
	if a.Kind == TyStrLit || b.Kind == TyStrLit {
		lit := a
		other := b
		if b.Kind == TyStrLit {
			lit = b
			other = a
		}
		if other.Kind == TyStr {
			return "ok"
		}
		if other.Kind == TyEnum {
			if slices.Contains(other.Values, lit.Lit) {
				return "ok"
			}
			return "not_member"
		}
		return "bad"
	}
	if a.Kind != b.Kind {
		return "bad"
	}
	if a.Kind == TyEnum && !sameEnum(a, b) {
		return "bad"
	}
	if a.Kind == TyRecord && !sameRecord(a, b) {
		return "bad"
	}
	if a.Kind == TyVec && (a.Elem == nil || b.Elem == nil || !sameStrictType(*a.Elem, *b.Elem)) {
		return "bad"
	}
	return "ok"
}

var wideInt = RType{Kind: TyInt, Min: math.MinInt64 / 2, Max: math.MaxInt64 / 2, Epistemic: EpGrounded}

func stampDecLit(expr *Expr, scale int, unit string, diags *[]Diagnostic) *RType {
	if expr == nil {
		return nil
	}
	if expr.Kind == ExprCall && expr.Op == "let" && len(expr.Args) == 2 {
		ty := stampDecLit(expr.Args[1], scale, unit, diags)
		if ty != nil {
			cp := *ty
			cp.Epistemic = expr.Epistemic
			expr.Ty = &cp
			return &cp
		}
		return nil
	}
	if expr.Kind == ExprVar && expr.decLitOrigin != nil {
		ty := stampDecLit(expr.decLitOrigin, scale, unit, diags)
		if ty != nil {
			cp := *ty
			cp.Epistemic = expr.Epistemic
			expr.Ty = &cp
			if expr.decLitScope != nil {
				expr.decLitScope[expr.Name] = cp
			}
			return &cp
		}
		return nil
	}
	if expr.Kind != ExprDec {
		if expr.Ty != nil && expr.Ty.Kind == TyDecimal {
			return expr.Ty
		}
		return nil
	}
	val, reason := scaleDecimalRaw(expr.Str, scale)
	if reason != "" {
		code := "E_TYPE_RANGE"
		msg := "小數字面量 " + expr.Str + " 超出安全範圍"
		hint := ""
		if reason == "precision" {
			code = "E_DECIMAL_PRECISION"
			msg = fmt.Sprintf("小數字面量 %s 超過目標 decimal 的小數位數 %d", expr.Str, scale)
			hint = "減少小數位數或調大 decimal 的 scale"
		}
		*diags = append(*diags, makeDiag(code, unit, expr.Span, msg, hint, "error", nil))
		return nil
	}
	ty := &RType{Kind: TyDecimal, Min: val, Max: val, Scale: scale, Epistemic: EpAxiom}
	expr.Ty = ty
	return ty
}

func isDecKind(t RType) bool {
	return t.Kind == TyDecimal || t.Kind == TyDecLit
}

func unifyDecimalPair(e0 *Expr, t0 RType, e1 *Expr, t1 RType, unit string, span Span, diags *[]Diagnostic) (*RType, *RType, bool) {
	if !isDecKind(t0) || !isDecKind(t1) {
		hint := "兩邊必須同為 int 或同為相同 scale 的 decimal"
		if e0 != nil && e0.Kind == ExprInt && isDecKind(t1) {
			hint = fmt.Sprintf("不可將整數字面量與 decimal 混用，請補上小數點（例如將 %d 改寫為 %d.00）", e0.Int, e0.Int)
		} else if e1 != nil && e1.Kind == ExprInt && isDecKind(t0) {
			hint = fmt.Sprintf("不可將整數字面量與 decimal 混用，請補上小數點（例如將 %d 改寫為 %d.00）", e1.Int, e1.Int)
		}
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span,
			"無法混用 "+typeLabel(t0)+" 與 "+typeLabel(t1)+"（禁止隱式轉換）",
			hint, "error", nil))
		return nil, nil, false
	}
	if t0.Kind == TyDecimal && t1.Kind == TyDecimal {
		if t0.Scale != t1.Scale {
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span,
				fmt.Sprintf("兩個 decimal 的小數位數不同（scale %d vs %d，禁止隱式轉換）", t0.Scale, t1.Scale),
				"讓兩邊使用相同的 decimal scale", "error", nil))
			return nil, nil, false
		}
		return &t0, &t1, true
	}
	scale := 1
	if t0.Kind == TyDecimal {
		scale = t0.Scale
	} else if t1.Kind == TyDecimal {
		scale = t1.Scale
	} else {
		scale = max(fracLength(t0.Lit), fracLength(t1.Lit), 1)
	}
	r0 := &t0
	if t0.Kind != TyDecimal {
		r0 = stampDecLit(e0, scale, unit, diags)
	}
	r1 := &t1
	if t1.Kind != TyDecimal {
		r1 = stampDecLit(e1, scale, unit, diags)
	}
	if r0 == nil || r1 == nil {
		return nil, nil, false
	}
	return r0, r1, true
}

func clampBigInt64(v *big.Int) int64 {
	if v.IsInt64() {
		return v.Int64()
	}
	if v.Sign() < 0 {
		return math.MinInt64
	}
	return math.MaxInt64
}

func intAddSubBounds(op string, aMin, aMax, bMin, bMax int64) (int64, int64) {
	baMin, baMax := big.NewInt(aMin), big.NewInt(aMax)
	bbMin, bbMax := big.NewInt(bMin), big.NewInt(bMax)
	var lo, hi *big.Int
	if op == "+" {
		lo = new(big.Int).Add(baMin, bbMin)
		hi = new(big.Int).Add(baMax, bbMax)
	} else {
		lo = new(big.Int).Sub(baMin, bbMax)
		hi = new(big.Int).Sub(baMax, bbMin)
	}
	return clampBigInt64(lo), clampBigInt64(hi)
}

func exprHasVar(e *Expr) bool {
	return exprHasVarEnv(e, nil)
}

func exprHasVarEnv(e *Expr, letConst map[string]bool) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case ExprVar:
		if letConst != nil && letConst[e.Name] {
			return false
		}
		return true
	case ExprCall:
		if e.Op == "let" && len(e.Args) == 2 {
			valHas := exprHasVarEnv(e.Args[0], letConst)
			next := make(map[string]bool, len(letConst)+1)
			for k, v := range letConst {
				next[k] = v
			}
			next[e.Name] = !valHas
			return exprHasVarEnv(e.Args[1], next)
		}
		for _, a := range e.Args {
			if exprHasVarEnv(a, letConst) {
				return true
			}
		}
	}
	return false
}

func exprHasNonUntrustedBoolVar(e *Expr) bool {
	return exprHasNonUntrustedBoolVarEnv(e, nil)
}

func exprHasNonUntrustedBoolVarEnv(e *Expr, letSafe map[string]bool) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case ExprVar:
		if letSafe != nil {
			if safe, exists := letSafe[e.Name]; exists {
				return safe
			}
		}
		if e.Ty == nil {
			return false
		}
		if e.Ty.Kind == TyBool && e.Epistemic > EpGrounded {
			return false
		}
		return true
	case ExprCall:
		if e.Op == "let" && len(e.Args) == 2 {
			valSafe := exprHasNonUntrustedBoolVarEnv(e.Args[0], letSafe)
			next := make(map[string]bool, len(letSafe)+1)
			for k, v := range letSafe {
				next[k] = v
			}
			next[e.Name] = valSafe
			return exprHasNonUntrustedBoolVarEnv(e.Args[1], next)
		}
		if e.Op == "get" || e.Op == "at" {
			if e.Ty != nil && e.Ty.Kind == TyBool && e.Epistemic > EpGrounded {
				return false
			}
			if e.Ty != nil && e.Ty.Kind != TyBool {
				return true
			}
		}
		for _, a := range e.Args {
			if exprHasNonUntrustedBoolVarEnv(a, letSafe) {
				return true
			}
		}
	}
	return false
}

func containsLiteralOpinion(e *Expr) bool {
	return containsLiteralOpinionEnv(e, nil)
}

func containsLiteralOpinionEnv(e *Expr, litVars map[string]bool) bool {
	if e == nil {
		return false
	}
	if e.Kind == ExprVar {
		return litVars != nil && litVars[e.Name]
	}
	if e.Kind != ExprCall {
		return false
	}
	if e.Op == "opinion" {
		return true
	}
	switch e.Op {
	case "let":
		if len(e.Args) == 2 {
			valLit := containsLiteralOpinionEnv(e.Args[0], litVars)
			next := make(map[string]bool, len(litVars)+1)
			for k, v := range litVars {
				next[k] = v
			}
			next[e.Name] = valLit
			return containsLiteralOpinionEnv(e.Args[1], next)
		}
	case "decay", "consensus", "if", "promote_quorum", "promote_verified":
		start := 0
		if e.Op == "if" {
			start = 1
		}
		for i := start; i < len(e.Args); i++ {
			if containsLiteralOpinionEnv(e.Args[i], litVars) {
				return true
			}
		}
	case "get":
		if e.Args[0].Kind == ExprCall && e.Args[0].Op == "record_lit" {
			for i, fn := range e.Args[0].FieldNames {
				if fn == e.Name && i < len(e.Args[0].Args) {
					return containsLiteralOpinionEnv(e.Args[0].Args[i], litVars)
				}
			}
		}
		return containsLiteralOpinionEnv(e.Args[0], litVars)
	case "at":
		if e.Args[0].Kind == ExprCall && e.Args[0].Op == "vec_lit" {
			if e.Args[1].Kind == ExprInt && e.Args[1].Int >= 0 && int(e.Args[1].Int) < len(e.Args[0].Args) {
				return containsLiteralOpinionEnv(e.Args[0].Args[e.Args[1].Int], litVars)
			}
			for _, a := range e.Args[0].Args {
				if containsLiteralOpinionEnv(a, litVars) {
					return true
				}
			}
			return false
		}
		return containsLiteralOpinionEnv(e.Args[0], litVars)
	}
	return false
}

// checkVerifiedGuardReason 檢查 promote_verified 的布林守衛是否為偽造／無效守衛，
// 回傳空字串代表合法；非空字串為拒絕原因代碼。
func checkVerifiedGuardReason(g *Expr) string {
	if g == nil {
		return "empty_guard"
	}
	switch g.Kind {
	case ExprBool:
		return "literal_bool_guard"
	case ExprVar:
		if g.Epistemic > EpGrounded {
			return "untrusted_bool_guard"
		}
		return ""
	case ExprCall:
		if !exprHasVar(g) {
			return "constant_guard"
		}
		switch g.Op {
		case "get", "at":
			if g.Epistemic > EpGrounded {
				return "untrusted_bool_guard"
			}
			return ""
		case "not":
			return checkVerifiedGuardReason(g.Args[0])
		case "and", "or":
			for _, arg := range g.Args {
				if r := checkVerifiedGuardReason(arg); r != "" {
					return r
				}
			}
			return ""
		case "implies":
			if g.Args[0].Kind == ExprBool && !g.Args[0].Bool {
				return "literal_bool_guard"
			}
			return checkVerifiedGuardReason(g.Args[1])
		case "if":
			if g.Args[0].Kind == ExprBool {
				return "literal_bool_guard"
			}
			if r := checkVerifiedGuardReason(g.Args[1]); r != "" {
				return r
			}
			return checkVerifiedGuardReason(g.Args[2])
		case "promote_verified", "promote_quorum":
			return checkVerifiedGuardReason(g.Args[0])
		case "forall_vec", "exists_vec", "let":
			return checkVerifiedGuardReason(g.Args[1])
		case "=", "!=", "in":
			// 禁止對 untrusted/claim 布林值做 (= u_bool true) / (!= u_bool false) 變形偽造守衛
			if g.Args[0].Ty != nil && g.Args[0].Ty.Kind == TyBool {
				for _, arg := range g.Args {
					if arg.Epistemic > EpGrounded {
						return "untrusted_bool_guard"
					}
				}
			}
			if !exprHasNonUntrustedBoolVar(g) {
				return "untrusted_bool_guard"
			}
			if g.Op == "=" && len(g.Args) == 2 && FormatExprSExpr(g.Args[0]) == FormatExprSExpr(g.Args[1]) {
				return "tautological_guard"
			}
			return ""
		case "<", "<=", ">", ">=":
			if !exprHasNonUntrustedBoolVar(g) {
				return "untrusted_bool_guard"
			}
			if (g.Op == "<=" || g.Op == ">=") && len(g.Args) == 2 && FormatExprSExpr(g.Args[0]) == FormatExprSExpr(g.Args[1]) {
				return "tautological_guard"
			}
			return ""
		default:
			if !exprHasNonUntrustedBoolVar(g) {
				return "untrusted_bool_guard"
			}
			return ""
		}
	}
	return "constant_guard"
}

// canonicalSourcePaths 追蹤任意巢狀 var / get / at / record_lit / vec_lit / if / decay / consensus / forall_vec 之主觀邏輯證據來源路徑。
func canonicalSourcePaths(e *Expr, env *checkEnv) []string {
	if e == nil {
		return nil
	}
	switch e.Kind {
	case ExprVar:
		if env != nil && env.varSources != nil {
			if src, ok := env.varSources[e.Name]; ok && len(src) > 0 {
				return slices.Clone(src)
			}
		}
		return []string{"var:" + e.Name}
	case ExprCall:
		switch e.Op {
		case "opinion":
			return nil
		case "let":
			if len(e.Args) == 2 {
				s0 := e.Args[0].OpinionSources
				if len(s0) == 0 {
					s0 = canonicalSourcePaths(e.Args[0], env)
				}
				var nextEnv *checkEnv
				if env != nil {
					cp := *env
					ns := make(map[string][]string, len(env.varSources)+1)
					for k, v := range env.varSources {
						ns[k] = v
					}
					ns[e.Name] = s0
					cp.varSources = ns
					nextEnv = &cp
				} else {
					nextEnv = &checkEnv{varSources: map[string][]string{e.Name: s0}}
				}
				if len(e.Args[1].OpinionSources) > 0 {
					return slices.Clone(e.Args[1].OpinionSources)
				}
				return canonicalSourcePaths(e.Args[1], nextEnv)
			}
			return nil
		case "decay", "promote_quorum", "promote_verified":
			if len(e.Args[0].OpinionSources) > 0 {
				return slices.Clone(e.Args[0].OpinionSources)
			}
			return canonicalSourcePaths(e.Args[0], env)
		case "consensus":
			return unionSources(e.Args[0].OpinionSources, e.Args[1].OpinionSources)
		case "if":
			s1 := e.Args[1].OpinionSources
			if len(s1) == 0 {
				s1 = canonicalSourcePaths(e.Args[1], env)
			}
			s2 := e.Args[2].OpinionSources
			if len(s2) == 0 {
				s2 = canonicalSourcePaths(e.Args[2], env)
			}
			return unionSources(s1, s2)
		case "get":
			rec := e.Args[0]
			if rec.Kind == ExprCall && rec.Op == "record_lit" {
				for i, fn := range rec.FieldNames {
					if fn == e.Name && i < len(rec.Args) {
						if len(rec.Args[i].OpinionSources) > 0 {
							return slices.Clone(rec.Args[i].OpinionSources)
						}
						return canonicalSourcePaths(rec.Args[i], env)
					}
				}
				return nil
			}
			if rec.Kind == ExprCall && rec.Op == "if" {
				f1 := &Expr{Kind: ExprCall, Op: "get", Name: e.Name, Args: []*Expr{rec.Args[1]}}
				f2 := &Expr{Kind: ExprCall, Op: "get", Name: e.Name, Args: []*Expr{rec.Args[2]}}
				return unionSources(canonicalSourcePaths(f1, env), canonicalSourcePaths(f2, env))
			}
			if rec.Kind == ExprCall && (rec.Op == "promote_quorum" || rec.Op == "promote_verified") {
				fInner := &Expr{Kind: ExprCall, Op: "get", Name: e.Name, Args: []*Expr{rec.Args[0]}}
				return canonicalSourcePaths(fInner, env)
			}
			base := canonicalSourcePaths(rec, env)
			if len(base) == 0 {
				return nil
			}
			out := make([]string, len(base))
			for i, b := range base {
				out[i] = b + "." + e.Name
			}
			return out
		case "at":
			vec := e.Args[0]
			idx := e.Args[1]
			if vec.Kind == ExprCall && vec.Op == "vec_lit" {
				if idx.Kind == ExprInt && idx.Int >= 0 && int(idx.Int) < len(vec.Args) {
					arg := vec.Args[idx.Int]
					if len(arg.OpinionSources) > 0 {
						return slices.Clone(arg.OpinionSources)
					}
					return canonicalSourcePaths(arg, env)
				}
				var all []string
				for _, arg := range vec.Args {
					s := arg.OpinionSources
					if len(s) == 0 {
						s = canonicalSourcePaths(arg, env)
					}
					all = unionSources(all, s)
				}
				return all
			}
			if vec.Kind == ExprCall && vec.Op == "if" {
				a1 := &Expr{Kind: ExprCall, Op: "at", Args: []*Expr{vec.Args[1], idx}}
				a2 := &Expr{Kind: ExprCall, Op: "at", Args: []*Expr{vec.Args[2], idx}}
				return unionSources(canonicalSourcePaths(a1, env), canonicalSourcePaths(a2, env))
			}
			if vec.Kind == ExprCall && (vec.Op == "promote_quorum" || vec.Op == "promote_verified") {
				aInner := &Expr{Kind: ExprCall, Op: "at", Args: []*Expr{vec.Args[0], idx}}
				return canonicalSourcePaths(aInner, env)
			}
			base := canonicalSourcePaths(vec, env)
			if len(base) == 0 {
				return nil
			}
			suffix := "[*]"
			if idx.Kind == ExprInt {
				suffix = fmt.Sprintf("[%d]", idx.Int)
			}
			out := make([]string, len(base))
			for i, b := range base {
				out[i] = b + suffix
			}
			return out
		}
	}
	return slices.Clone(e.OpinionSources)
}

func emitTaintDiag(field string, actualEp, targetEp EpistemicLevel, span Span, unit string, diags *[]Diagnostic) {
	taintHint := "先使用 (promote_quorum 值 意見 最小信任 最大無知) 或 (promote_verified 值 條件) 晉升，或將輸出標記為 (epistemic claim)"
	if actualEp == EpGrounded {
		taintHint = fmt.Sprintf("promote_quorum 僅能將資料晉升至 grounded（低於輸出欄位要求的 %s）；請將輸出欄位標記改為 (epistemic grounded)，或改用 (promote_verified 值 條件) 晉升至 verified", targetEp.String())
	}
	*diags = append(*diags, makeDiag("E_EPISTEMIC_TAINT_VIOLATION", unit, span,
		fmt.Sprintf("emit %s 的認知等級為 %s，違反目標輸出欄位要求（上限 %s）", field, actualEp.String(), targetEp.String()),
		taintHint, "error",
		map[string]any{"field": field, "actual_epistemic": actualEp.String(), "allowed_max": targetEp.String()}))
}

func effectiveTargetFieldEpistemic(parentTarget, childTarget RType) EpistemicLevel {
	if childTarget.ExplicitEpistemic {
		if parentTarget.ExplicitEpistemic && parentTarget.Epistemic < childTarget.Epistemic {
			return parentTarget.Epistemic
		}
		return childTarget.Epistemic
	}
	return parentTarget.Epistemic
}

// checkStructuralEpistemic 遞迴檢核實際運算式／複合型別（record / vec）之所有層級認知等級不得超過目標欄位宣告上限，
// 徹底封堵透過 record / vec 包裝夾帶未晉升 untrusted / claim 欄位之洗白路徑（CORE-4）。
func checkStructuralEpistemic(actualEp EpistemicLevel, actual, target RType, span Span, field, unit string, diags *[]Diagnostic) {
	effActual := EpistemicJoin(actualEp, actual.Epistemic)
	switch target.Kind {
	case TyRecord:
		if actual.Kind == TyRecord && len(actual.Fields) == len(target.Fields) {
			if effActual > target.Epistemic && !recordHasLooserExplicitField(target) {
				emitTaintDiag(field, effActual, target.Epistemic, span, unit, diags)
				return
			}
			for i := range target.Fields {
				wantEp := effectiveTargetFieldEpistemic(target, target.Fields[i].Ty)
				tf := target.Fields[i].Ty
				tf.Epistemic = wantEp
				tf.ExplicitEpistemic = true
				af := actual.Fields[i].Ty
				checkStructuralEpistemic(EpistemicJoin(effActual, af.Epistemic), af, tf, span, field+"."+target.Fields[i].Name, unit, diags)
			}
			return
		}
	case TyVec:
		if actual.Kind == TyVec && actual.Elem != nil && target.Elem != nil {
			if effActual > target.Epistemic && !target.Elem.ExplicitEpistemic {
				emitTaintDiag(field, effActual, target.Epistemic, span, unit, diags)
				return
			}
			wantEp := effectiveTargetFieldEpistemic(target, *target.Elem)
			te := *target.Elem
			te.Epistemic = wantEp
			te.ExplicitEpistemic = true
			ae := *actual.Elem
			checkStructuralEpistemic(EpistemicJoin(effActual, ae.Epistemic), ae, te, span, field+"[*]", unit, diags)
			return
		}
	}
	if effActual > target.Epistemic {
		emitTaintDiag(field, effActual, target.Epistemic, span, unit, diags)
	}
}

func recordHasLooserExplicitField(rec RType) bool {
	if rec.Kind != TyRecord {
		return false
	}
	for _, f := range rec.Fields {
		if f.Ty.ExplicitEpistemic && f.Ty.Epistemic > rec.Epistemic {
			return true
		}
		if f.Ty.Kind == TyRecord && recordHasLooserExplicitField(f.Ty) {
			return true
		}
		if f.Ty.Kind == TyVec && f.Ty.Elem != nil && f.Ty.Elem.ExplicitEpistemic && f.Ty.Elem.Epistemic > rec.Epistemic {
			return true
		}
	}
	return false
}

func infer(e *Expr, env *checkEnv, unit string, diags *[]Diagnostic) *RType {
	set := func(t *RType) *RType {
		if t != nil {
			e.Ty = t
		}
		return t
	}
	switch e.Kind {
	case ExprInt:
		e.Epistemic = EpAxiom
		return set(&RType{Kind: TyInt, Min: e.Int, Max: e.Int, Epistemic: EpAxiom})
	case ExprDec:
		e.Epistemic = EpAxiom
		return set(&RType{Kind: TyDecLit, Lit: e.Str, Epistemic: EpAxiom})
	case ExprStr:
		e.Epistemic = EpAxiom
		return set(&RType{Kind: TyStrLit, Lit: e.Str, Epistemic: EpAxiom})
	case ExprBool:
		e.Epistemic = EpAxiom
		return set(&RType{Kind: TyBool, Epistemic: EpAxiom})
	case ExprVar:
		if t, ok := env.types[e.Name]; ok {
			cp := cloneRTypeDeep(t)
			e.Epistemic = cp.Epistemic
			if cp.Kind == TyOpinion {
				e.OpinionSources = canonicalSourcePaths(e, env)
			}
			if cp.Kind == TyDecLit && env.letDecLits != nil {
				if orig, okO := env.letDecLits[e.Name]; okO {
					e.decLitOrigin = orig
					e.decLitScope = env.types
				}
			}
			return set(&cp)
		}
		if !env.bad[e.Name] {
			hint := "在 (inputs ...) 加上 (" + e.Name + " <型別>)，不要依賴外部變數"
			if parts := strings.SplitN(e.Name, ".", 2); len(parts) == 2 {
				if recTy, ok := env.types[parts[0]]; ok && recTy.Kind == TyRecord {
					hint = fmt.Sprintf("record 欄位不可使用點號，請改用 (get %s %s)", parts[0], parts[1])
				}
			}
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, e.Span,
				"變數 "+e.Name+" 不在此區塊的 (inputs ...) 內；每個區塊只能存取自己宣告的輸入",
				hint, "error", nil))
		}
		return nil
	case ExprCall:
		return set(inferCall(e, env, unit, diags))
	}
	return nil
}

func inferCall(e *Expr, env *checkEnv, unit string, diags *[]Diagnostic) *RType {
	castErr := func(msg, hint string) *RType {
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, e.Span, msg, hint, "error", nil))
		return nil
	}

	// 區域綁定 (let ((x val)) body)：先推導 val，再於擴展環境中綁定 x 推導 body
	if e.Op == "let" {
		if !reIdent.MatchString(e.Name) || reservedWords[e.Name] {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, e.Span, "let 區域變數名稱 "+e.Name+" 不合法（小寫英數底線、不可是保留字）", "", "error", nil))
			return nil
		}
		valExpr := e.Args[0]
		valTy := infer(valExpr, env, unit, diags)
		if valTy == nil {
			return nil
		}
		innerTypes := make(map[string]RType, len(env.types)+1)
		for k, v := range env.types {
			innerTypes[k] = v
		}
		boundTy := taintRTypeDownward(*valTy, EpistemicJoin(valExpr.Epistemic, valTy.Epistemic))
		innerTypes[e.Name] = boundTy

		innerBad := make(map[string]bool, len(env.bad))
		for k, v := range env.bad {
			innerBad[k] = v
		}
		delete(innerBad, e.Name)

		innerSources := make(map[string][]string, len(env.varSources)+1)
		for k, v := range env.varSources {
			innerSources[k] = v
		}
		valSrc := valExpr.OpinionSources
		if len(valSrc) == 0 {
			valSrc = canonicalSourcePaths(valExpr, env)
		}
		innerSources[e.Name] = valSrc

		innerDecLits := make(map[string]*Expr, len(env.letDecLits)+1)
		for k, v := range env.letDecLits {
			innerDecLits[k] = v
		}
		if valTy.Kind == TyDecLit {
			innerDecLits[e.Name] = valExpr
		} else {
			delete(innerDecLits, e.Name)
		}

		innerLitOps := make(map[string]bool, len(env.letLitOpinions)+1)
		for k, v := range env.letLitOpinions {
			innerLitOps[k] = v
		}
		innerLitOps[e.Name] = containsLiteralOpinionEnv(valExpr, env.letLitOpinions)

		innerEnv := &checkEnv{
			types:             innerTypes,
			bad:               innerBad,
			varSources:        innerSources,
			letFrames:         env.withFrame(letFrame{name: e.Name, val: valExpr}),
			letDecLits:        innerDecLits,
			letLitOpinions:    innerLitOps,
			ctx:               env.ctx,
			promotions:        env.promotions,
			indexBounds:       env.indexBounds,
			scaleMulOverflows: env.scaleMulOverflows,
			scope:             env.scope,
			requireIdx:        env.requireIdx,
			pathGuards:        env.pathGuards,
		}
		bodyExpr := e.Args[1]
		bodyTy := infer(bodyExpr, innerEnv, unit, diags)
		if bodyTy == nil {
			return nil
		}
		// 若區域綁定為未與具體 decimal 統一之小數字面量（且主體未直接回傳該 TyDecLit 供外層統一），預設以其自身精度定型，確保各目標語言產生器取得明確定點整數值
		if valExpr.Ty != nil && valExpr.Ty.Kind == TyDecLit && bodyTy.Kind != TyDecLit {
			defScale := max(fracLength(valTy.Lit), 1)
			stampDecLit(valExpr, defScale, unit, diags)
		}
		cp := cloneRTypeDeep(*bodyTy)
		e.Epistemic = bodyExpr.Epistemic
		cp.Epistemic = EpistemicJoin(cp.Epistemic, bodyExpr.Epistemic)
		e.OpinionSources = bodyExpr.OpinionSources
		if cp.Kind == TyOpinion && len(e.OpinionSources) == 0 {
			e.OpinionSources = canonicalSourcePaths(bodyExpr, innerEnv)
		}
		return &cp
	}

	// 有界向量量詞需先推導 vec 運算式，再以擴展環境綁定迭代變數推導布林主體
	if e.Op == "forall_vec" || e.Op == "exists_vec" {
		if !reIdent.MatchString(e.Name) || reservedWords[e.Name] {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, e.Span, e.Op+" 迭代變數名稱 "+e.Name+" 不合法（小寫英數底線、不可是保留字）", "", "error", nil))
			return nil
		}
		vecExpr := e.Args[0]
		vecTy := infer(vecExpr, env, unit, diags)
		if vecTy == nil {
			return nil
		}
		if vecTy.Kind != TyVec || vecTy.Elem == nil {
			return castErr(e.Op+" 第 2 參數必須是 vec，但這是 "+typeLabel(*vecTy), "")
		}
		innerTypes := make(map[string]RType, len(env.types)+1)
		for k, v := range env.types {
			innerTypes[k] = v
		}
		elemTy := taintRTypeDownward(*vecTy.Elem, EpistemicJoin(vecExpr.Epistemic, vecTy.Epistemic))
		innerTypes[e.Name] = elemTy
		innerBad := make(map[string]bool, len(env.bad))
		for k, v := range env.bad {
			innerBad[k] = v
		}
		delete(innerBad, e.Name)
		innerSources := make(map[string][]string, len(env.varSources)+1)
		for k, v := range env.varSources {
			innerSources[k] = v
		}
		var elemSources []string
		if vecExpr.Kind == ExprCall && vecExpr.Op == "vec_lit" {
			for _, arg := range vecExpr.Args {
				s := arg.OpinionSources
				if len(s) == 0 {
					s = canonicalSourcePaths(arg, env)
				}
				elemSources = unionSources(elemSources, s)
			}
		} else {
			for _, bp := range canonicalSourcePaths(vecExpr, env) {
				elemSources = append(elemSources, bp+"[*]")
			}
		}
		innerSources[e.Name] = elemSources
		innerLitOps := make(map[string]bool, len(env.letLitOpinions))
		for k, v := range env.letLitOpinions {
			innerLitOps[k] = v
		}
		delete(innerLitOps, e.Name)
		innerDecLits := make(map[string]*Expr, len(env.letDecLits))
		for k, v := range env.letDecLits {
			innerDecLits[k] = v
		}
		delete(innerDecLits, e.Name)
		innerEnv := &checkEnv{
			types:             innerTypes,
			bad:               innerBad,
			varSources:        innerSources,
			letFrames:         env.withFrame(letFrame{name: e.Name}),
			letDecLits:        innerDecLits,
			letLitOpinions:    innerLitOps,
			ctx:               env.ctx,
			promotions:        env.promotions,
			indexBounds:       env.indexBounds,
			scaleMulOverflows: env.scaleMulOverflows,
			scope:             env.scope,
			requireIdx:        env.requireIdx,
			pathGuards:        env.pathGuards,
		}
		bodyExpr := e.Args[1]
		bodyTy := infer(bodyExpr, innerEnv, unit, diags)
		if bodyTy == nil {
			return nil
		}
		if bodyTy.Kind != TyBool {
			return castErr(e.Op+" 第 3 參數（條件）必須是 bool，但這是 "+typeLabel(*bodyTy), "寫成明確的布林比較式")
		}
		joinedEp := EpistemicJoin(vecExpr.Epistemic, bodyExpr.Epistemic)
		e.Epistemic = joinedEp
		e.OpinionSources = unionSources(vecExpr.OpinionSources, bodyExpr.OpinionSources)
		return &RType{Kind: TyBool, Epistemic: joinedEp}
	}

	tys := make([]*RType, len(e.Args))
	joinedEp := EpAxiom
	var joinedSources []string
	for i, arg := range e.Args {
		argEnv := env
		switch e.Op {
		case "and":
			if i > 0 {
				guards := make([]PathGuard, len(env.pathGuards), len(env.pathGuards)+i)
				copy(guards, env.pathGuards)
				for j := 0; j < i; j++ {
					guards = append(guards, PathGuard{Expr: env.wrapLetFrames(e.Args[j]), Negated: false})
				}
				argEnv = env.withGuards(guards)
			}
		case "or":
			if i > 0 {
				guards := make([]PathGuard, len(env.pathGuards), len(env.pathGuards)+i)
				copy(guards, env.pathGuards)
				for j := 0; j < i; j++ {
					guards = append(guards, PathGuard{Expr: env.wrapLetFrames(e.Args[j]), Negated: true})
				}
				argEnv = env.withGuards(guards)
			}
		case "implies":
			if i == 1 {
				argEnv = env.withGuard(PathGuard{Expr: env.wrapLetFrames(e.Args[0]), Negated: false})
			}
		case "if":
			if i == 1 {
				argEnv = env.withGuard(PathGuard{Expr: env.wrapLetFrames(e.Args[0]), Negated: false})
			} else if i == 2 {
				argEnv = env.withGuard(PathGuard{Expr: env.wrapLetFrames(e.Args[0]), Negated: true})
			}
		}
		t := infer(arg, argEnv, unit, diags)
		if t == nil {
			return nil
		}
		tys[i] = t
		joinedEp = EpistemicJoin(joinedEp, arg.Epistemic)
		joinedSources = unionSources(joinedSources, arg.OpinionSources)
	}
	e.Epistemic = joinedEp
	e.OpinionSources = joinedSources

	if e.Op == "vec_lit" {
		if e.VecElemRef == nil || env.ctx == nil {
			return nil
		}
		elemTy := resolveRef(*e.VecElemRef, "", unit, env.ctx)
		if elemTy == nil {
			return nil
		}
		if len(e.Args) > 1024 {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, e.Span, fmt.Sprintf("vec_lit 元素個數 %d 超出上限 1024", len(e.Args)), "", "error", nil))
			return nil
		}
		actualElemTy := cloneRTypeDeep(*elemTy)
		actualElemEp := EpAxiom
		for i, arg := range e.Args {
			checkEmitExpr(arg, *tys[i], *elemTy, arg.Span, fmt.Sprintf("vec_lit[%d]", i), unit, diags)
			if elemTy.ExplicitEpistemic {
				checkStructuralEpistemic(arg.Epistemic, *tys[i], *elemTy, arg.Span, fmt.Sprintf("vec_lit[%d]", i), unit, diags)
			}
			actualElemEp = EpistemicJoin(actualElemEp, EpistemicJoin(arg.Epistemic, deepEpistemic(*tys[i])))
			if i == 0 {
				actualElemTy = taintRTypeDownward(*tys[i], arg.Epistemic)
			} else if actualElemTy.Kind == tys[i].Kind {
				actualElemTy = joinRTypeEpistemic(actualElemTy, taintRTypeDownward(*tys[i], arg.Epistemic), EpAxiom)
			}
		}
		// 保留元素宣告型別（供 strlit/declit 正規化後保持一致），但將實際最高元素污點回寫至 Elem
		outElem := cloneRTypeDeep(*elemTy)
		if len(e.Args) > 0 {
			if actualElemTy.Kind == outElem.Kind {
				outElem = joinRTypeEpistemic(outElem, actualElemTy, EpAxiom)
				outElem.Epistemic = EpistemicJoin(outElem.Epistemic, actualElemEp)
			} else {
				outElem = taintRTypeDownward(outElem, actualElemEp)
			}
		}
		n := int64(len(e.Args))
		e.Epistemic = EpAxiom
		if len(e.Args) > 0 && !elemTy.ExplicitEpistemic {
			e.Epistemic = EpistemicJoin(joinedEp, actualElemEp)
		}
		return &RType{Kind: TyVec, Min: n, Max: n, Elem: &outElem, Epistemic: e.Epistemic}
	}

	if e.Op == "record_lit" {
		if env.ctx == nil {
			return nil
		}
		recTy := resolveNamed(e.Name, e.Span, unit, env.ctx)
		if recTy == nil || recTy.Kind != TyRecord {
			*diags = append(*diags, makeDiag("E_UNKNOWN_TYPE", unit, e.Span, "record_lit 的型別 "+e.Name+" 必須是已宣告的 record 型別", "", "error", nil))
			return nil
		}
		fieldMap := map[string]RType{}
		for _, rf := range recTy.Fields {
			fieldMap[rf.Name] = rf.Ty
		}
		actualFields := map[string]RType{}
		seen := map[string]bool{}
		for i, fn := range e.FieldNames {
			target, ok := fieldMap[fn]
			if !ok {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, e.Args[i].Span, "record "+e.Name+" 沒有欄位 "+fn, "", "error", nil))
				return nil
			}
			if seen[fn] {
				*diags = append(*diags, makeDiag("E_DUPLICATE", unit, e.Args[i].Span, "record_lit 重複指定欄位 "+fn, "", "error", nil))
				return nil
			}
			seen[fn] = true
			checkEmitExpr(e.Args[i], *tys[i], target, e.Args[i].Span, fn, unit, diags)
			if target.ExplicitEpistemic {
				checkStructuralEpistemic(e.Args[i].Epistemic, *tys[i], target, e.Args[i].Span, e.Name+"."+fn, unit, diags)
			}
			ft := cloneRTypeDeep(target)
			if tys[i].Kind == target.Kind {
				ft = taintRTypeDownward(*tys[i], e.Args[i].Epistemic)
				ft.ExplicitEpistemic = target.ExplicitEpistemic
			} else {
				ft = taintRTypeDownward(ft, e.Args[i].Epistemic)
			}
			actualFields[fn] = ft
		}
		for _, rf := range recTy.Fields {
			if !seen[rf.Name] {
				*diags = append(*diags, makeDiag("E_MISSING_OUTPUT", unit, e.Span, "record_lit "+e.Name+" 缺少欄位 "+rf.Name, "", "error", nil))
				return nil
			}
		}
		cp := cloneRTypeDeep(*recTy)
		for i := range cp.Fields {
			if af, ok := actualFields[cp.Fields[i].Name]; ok {
				cp.Fields[i].Ty = af
			}
		}
		// 若 record 型別本身允許較寬鬆欄位（Mixed），外層維持 Grounded 並由各欄位精確攜帶各自污點；否則整體繼承 joinedEp
		if recordHasLooserExplicitField(*recTy) {
			cp.Epistemic = EpGrounded
			e.Epistemic = EpGrounded
		} else {
			cp.Epistemic = EpistemicJoin(joinedEp, deepEpistemic(cp))
			e.Epistemic = cp.Epistemic
		}
		return &cp
	}

	a := *tys[0]
	var b RType
	if len(tys) > 1 {
		b = *tys[1]
	}

	switch e.Op {
	case "at":
		if a.Kind != TyVec || a.Elem == nil {
			return castErr("at 第 1 參數必須是 vec，但這是 "+typeLabel(a), "")
		}
		if b.Kind != TyInt {
			return castErr("at 第 2 參數（索引）必須是 int，但這是 "+typeLabel(b), "")
		}
		if env.indexBounds != nil {
			*env.indexBounds = append(*env.indexBounds, IndexBoundObligation{
				VecExpr:    env.wrapLetFrames(e.Args[0]),
				IdxExpr:    env.wrapLetFrames(e.Args[1]),
				Span:       e.Span,
				Scope:      env.scope,
				RequireIdx: env.requireIdx,
				PathGuards: slices.Clone(env.pathGuards),
			})
		}
		cp := taintRTypeDownward(*a.Elem, EpistemicJoin(joinedEp, a.Epistemic))
		e.Epistemic = cp.Epistemic
		if cp.Kind == TyOpinion {
			e.OpinionSources = canonicalSourcePaths(e, env)
		}
		return &cp

	case "vec_sum":
		if a.Kind != TyVec || a.Elem == nil {
			return castErr("vec_sum 只能用在 vec，但這是 "+typeLabel(a), "")
		}
		ep := EpistemicJoin(joinedEp, deepEpistemic(a))
		e.Epistemic = ep
		if a.Elem.Kind == TyInt {
			cp := wideInt
			cp.Epistemic = ep
			return &cp
		}
		if a.Elem.Kind == TyDecimal {
			return &RType{Kind: TyDecimal, Min: -10_000_000_000, Max: 10_000_000_000, Scale: a.Elem.Scale, Epistemic: ep}
		}
		return castErr("vec_sum 的元素型別必須是 int 或 decimal，但這是 "+typeLabel(*a.Elem), "")

	case "vec_map_sum":
		if a.Kind != TyVec || a.Elem == nil || a.Elem.Kind != TyRecord {
			return castErr("vec_map_sum 第 1 參數必須是 record 元素的 vec，但這是 "+typeLabel(a), "")
		}
		for _, f := range a.Elem.Fields {
			if f.Name == e.Name {
				ep := EpistemicJoin(joinedEp, EpistemicJoin(a.Epistemic, EpistemicJoin(a.Elem.Epistemic, deepEpistemic(f.Ty))))
				e.Epistemic = ep
				if f.Ty.Kind == TyInt {
					cp := wideInt
					cp.Epistemic = ep
					return &cp
				}
				if f.Ty.Kind == TyDecimal {
					return &RType{Kind: TyDecimal, Min: -10_000_000_000, Max: 10_000_000_000, Scale: f.Ty.Scale, Epistemic: ep}
				}
				return castErr("vec_map_sum 的目標欄位 "+e.Name+" 必須是 int 或 decimal，但這是 "+typeLabel(f.Ty), "")
			}
		}
		*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, e.Span, "record "+a.Elem.Name+" 不存在欄位 "+e.Name, "", "error", nil))
		return nil

	case "get":
		if a.Kind != TyRecord {
			return castErr("get 只能用在 record 型別，但這是 "+typeLabel(a), "確保第一個參數為 record 型別變數或表達式")
		}
		for _, f := range a.Fields {
			if f.Name == e.Name {
				cp := taintRTypeDownward(f.Ty, EpistemicJoin(e.Args[0].Epistemic, a.Epistemic))
				e.Epistemic = cp.Epistemic
				if cp.Kind == TyOpinion {
					e.OpinionSources = canonicalSourcePaths(e, env)
				}
				return &cp
			}
		}
		*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, e.Span, "record "+a.Name+" 不存在欄位 "+e.Name, "", "error", nil))
		return nil

	case "scale_mul":
		if a.Kind != TyInt && a.Kind != TyDecimal {
			return castErr("scale_mul 第 1 參數必須是 int 或 decimal，但這是 "+typeLabel(a), "")
		}
		if e.Args[1].Kind != ExprInt || e.Args[2].Kind != ExprInt {
			*diags = append(*diags, makeDiag("E_NONLINEAR_ARITH_FORBIDDEN", unit, e.Span,
				"scale_mul 的分子與分母必須為編譯期整數字面量（禁止變數×變數非線性算術，以維持 QF_LIA 可判定性）",
				"將第 2、3 個參數改為整數常數，例如 (scale_mul price 9500 10000 round_half_even)", "error", nil))
			return nil
		}
		if e.Args[2].Int <= 0 {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, e.Args[2].Span, "scale_mul 分母必須是正整數 (> 0)", "", "error", nil))
			return nil
		}
		lo, errLo := ScaleMulExactChecked(a.Min, e.Args[1].Int, e.Args[2].Int, e.RoundMode)
		hi, errHi := ScaleMulExactChecked(a.Max, e.Args[1].Int, e.Args[2].Int, e.RoundMode)
		if errLo != nil || errHi != nil {
			if a.Min == a.Max {
				*diags = append(*diags, makeDiag("E_INT64_OVERFLOW", unit, e.Span,
					fmt.Sprintf("scale_mul 常數計算結果超出 64 位元整數範圍（%d * %d / %d）", a.Min, e.Args[1].Int, e.Args[2].Int),
					"縮小乘數或調整輸入範圍避免 64 位元溢位", "error", nil))
				return nil
			}
			// 符號運算式若端點可能溢位 int64，先以飽和界限繼續推導並登記 Z3 溢位證明義務（於前置條件下精確驗證）
			lo = ScaleMulExact(a.Min, e.Args[1].Int, e.Args[2].Int, e.RoundMode)
			hi = ScaleMulExact(a.Max, e.Args[1].Int, e.Args[2].Int, e.RoundMode)
			if env.scaleMulOverflows != nil {
				*env.scaleMulOverflows = append(*env.scaleMulOverflows, ScaleMulOverflowObligation{
					Expr:       env.wrapLetFrames(e),
					Span:       e.Span,
					Scope:      env.scope,
					RequireIdx: env.requireIdx,
					PathGuards: slices.Clone(env.pathGuards),
				})
			}
		}
		if a.Kind == TyInt {
			return &RType{Kind: TyInt, Min: min(lo, hi), Max: max(lo, hi), Epistemic: joinedEp}
		}
		return &RType{Kind: TyDecimal, Min: min(lo, hi), Max: max(lo, hi), Scale: a.Scale, Epistemic: joinedEp}

	case "mul_bounded":
		var r0, r1 RType
		resKind := TyInt
		resScale := 0
		switch {
		case a.Kind == TyInt && b.Kind == TyInt:
			r0, r1 = a, b
		case isDecKind(a) && b.Kind == TyInt:
			if a.Kind == TyDecimal {
				r0 = a
			} else {
				sc := max(fracLength(a.Lit), 1)
				st := stampDecLit(e.Args[0], sc, unit, diags)
				if st == nil {
					return nil
				}
				r0 = *st
			}
			r1 = b
			resKind = TyDecimal
			resScale = r0.Scale
		case a.Kind == TyInt && isDecKind(b):
			r0 = a
			if b.Kind == TyDecimal {
				r1 = b
			} else {
				sc := max(fracLength(b.Lit), 1)
				st := stampDecLit(e.Args[1], sc, unit, diags)
				if st == nil {
					return nil
				}
				r1 = *st
			}
			resKind = TyDecimal
			resScale = r1.Scale
		default:
			hint := "mul_bounded 支援 (int, int)、(decimal, int) 或 (int, decimal)"
			if isDecKind(a) && isDecKind(b) {
				hint = "兩個 decimal 相乘涉及小數位數捨入，請將其一改為整數比例並搭配 (scale_mul 數值 分子 分母 round_half_even)"
			}
			return castErr("mul_bounded 只能用在 (int, int)、(decimal, int) 或 (int, decimal)，但這是 ("+typeLabel(a)+", "+typeLabel(b)+")", hint)
		}
		corners := [4]*big.Int{
			new(big.Int).Mul(big.NewInt(r0.Min), big.NewInt(r1.Min)),
			new(big.Int).Mul(big.NewInt(r0.Min), big.NewInt(r1.Max)),
			new(big.Int).Mul(big.NewInt(r0.Max), big.NewInt(r1.Min)),
			new(big.Int).Mul(big.NewInt(r0.Max), big.NewInt(r1.Max)),
		}
		loBig, hiBig := corners[0], corners[0]
		for _, c := range corners[1:] {
			if c.Cmp(loBig) < 0 {
				loBig = c
			}
			if c.Cmp(hiBig) > 0 {
				hiBig = c
			}
		}
		if !loBig.IsInt64() || !hiBig.IsInt64() {
			if r0.Min == r0.Max && r1.Min == r1.Max {
				*diags = append(*diags, makeDiag("E_INT64_OVERFLOW", unit, e.Span,
					fmt.Sprintf("mul_bounded 常數計算結果超出 64 位元整數範圍（%d * %d）", r0.Min, r1.Min),
					"縮小乘數或調整輸入範圍避免 64 位元溢位", "error", nil))
				return nil
			}
			if env.scaleMulOverflows != nil {
				*env.scaleMulOverflows = append(*env.scaleMulOverflows, ScaleMulOverflowObligation{
					Expr:       env.wrapLetFrames(e),
					Span:       e.Span,
					Scope:      env.scope,
					RequireIdx: env.requireIdx,
					PathGuards: slices.Clone(env.pathGuards),
				})
			}
		}
		lo, hi := clampBigInt64(loBig), clampBigInt64(hiBig)
		if resKind == TyDecimal {
			return &RType{Kind: TyDecimal, Min: lo, Max: hi, Scale: resScale, Epistemic: joinedEp}
		}
		return &RType{Kind: TyInt, Min: lo, Max: hi, Epistemic: joinedEp}

	case "opinion":
		for i, t := range tys {
			if t.Kind != TyInt {
				return castErr(fmt.Sprintf("opinion 第 %d 個參數必須是 int (0..1000000)，但這是 %s", i+1, typeLabel(*t)),
					"opinion 四個參數皆須為 0..1000000 的 ppm 整數且 b+d+u=1000000（例如 0.7/0.2/0.1/0.5 請改寫為 (opinion 700000 200000 100000 500000)）")
			}
		}
		if e.Args[0].Kind == ExprInt && e.Args[1].Kind == ExprInt && e.Args[2].Kind == ExprInt && e.Args[3].Kind == ExprInt {
			ov := OpinionVal{B: e.Args[0].Int, D: e.Args[1].Int, U: e.Args[2].Int, A: e.Args[3].Int}
			if !ov.Valid() {
				*diags = append(*diags, makeDiag("E_OPINION_SIMPLEX", unit, e.Span,
					fmt.Sprintf("opinion(%d, %d, %d, %d) 違反主觀邏輯單純形公理（各分量須在 0..1000000 且 b + d + u = 1000000）", ov.B, ov.D, ov.U, ov.A),
					"調整 b、d、u 使三者總和等於 1000000", "error", nil))
				return nil
			}
		}
		e.OpinionSources = nil
		return &RType{Kind: TyOpinion, Epistemic: joinedEp}

	case "belief", "disbelief", "uncertainty", "expected_prob":
		if a.Kind != TyOpinion {
			return castErr(e.Op+" 只能用在 opinion 型別，但這是 "+typeLabel(a), "")
		}
		return &RType{Kind: TyInt, Min: 0, Max: OpinionScale, Epistemic: joinedEp}

	case "consensus":
		if a.Kind != TyOpinion || b.Kind != TyOpinion {
			return castErr("consensus 只能融合兩個 opinion，但這是 ("+typeLabel(a)+", "+typeLabel(b)+")", "")
		}
		src0 := e.Args[0].OpinionSources
		if len(src0) == 0 {
			src0 = canonicalSourcePaths(e.Args[0], env)
		}
		src1 := e.Args[1].OpinionSources
		if len(src1) == 0 {
			src1 = canonicalSourcePaths(e.Args[1], env)
		}
		overlap := sourcesOverlap(src0, src1)
		if len(overlap) > 0 {
			*diags = append(*diags, makeDiag("E_EPISTEMIC_ECHO_CHAMBER", unit, e.Span,
				"禁止對具備共同證據祖先的主觀意見做累積共識融合（防女巫回音室效應）：重疊來源 "+strings.Join(overlap, ", "),
				"確保 consensus 的兩個 opinion 來自完全獨立的證據輸入", "error",
				map[string]any{"overlapping_sources": overlap}))
			return nil
		}
		e.OpinionSources = unionSources(src0, src1)
		return &RType{Kind: TyOpinion, Epistemic: joinedEp}

	case "decay":
		if a.Kind != TyOpinion {
			return castErr("decay 第 1 參數必須是 opinion，但這是 "+typeLabel(a), "")
		}
		if e.Args[1].Kind != ExprInt || e.Args[1].Int < 0 || e.Args[1].Int > OpinionScale {
			*diags = append(*diags, makeDiag("E_NONLINEAR_ARITH_FORBIDDEN", unit, e.Args[1].Span,
				"decay 第 2 參數必須是 0..1000000 的整數衰減係數字面量（ppm）",
				"例如 (decay op 800000) 代表保留 80% 證據質量並將 20% 轉回無知度 u", "error", nil))
			return nil
		}
		e.OpinionSources = canonicalSourcePaths(e.Args[0], env)
		return &RType{Kind: TyOpinion, Epistemic: joinedEp}

	case "promote_quorum":
		if b.Kind != TyOpinion {
			return castErr("promote_quorum 第 2 參數必須是 opinion，但這是 "+typeLabel(b), "")
		}
		if e.Args[2].Kind != ExprInt || e.Args[3].Kind != ExprInt ||
			e.Args[2].Int < 0 || e.Args[2].Int > OpinionScale ||
			e.Args[3].Int < 0 || e.Args[3].Int > OpinionScale {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, e.Span,
				"promote_quorum 第 3、4 參數（min_belief, max_uncertainty）必須是 0..1000000 的整數字面量", "", "error", nil))
			return nil
		}
		if containsLiteralOpinionEnv(e.Args[1], env.letLitOpinions) {
			*diags = append(*diags, makeDiag("E_EPISTEMIC_TAINT_VIOLATION", unit, e.Args[1].Span,
				"promote_quorum 禁止使用自造常數 (opinion ...) 作為共識證據（防止以硬編碼高信任度洗白未驗證資料）",
				"請改用由外部輸入或獨立多方 consensus 傳入的 opinion 證據", "error",
				map[string]any{"reason": "literal_opinion"}))
			return nil
		}
		if e.Args[1].Epistemic > EpGrounded {
			*diags = append(*diags, makeDiag("E_EPISTEMIC_TAINT_VIOLATION", unit, e.Args[1].Span,
				fmt.Sprintf("promote_quorum 的 opinion 證據本身認知等級為 %s，不可作為共識晉升依據", e.Args[1].Epistemic.String()),
				"opinion 證據必須至少為 grounded 等級", "error",
				map[string]any{"reason": "untrusted_opinion", "actual_epistemic": e.Args[1].Epistemic.String()}))
			return nil
		}
		if env.promotions != nil {
			*env.promotions = append(*env.promotions, PromotionObligation{
				Kind:           "quorum",
				OpExpr:         env.wrapLetFrames(e.Args[1]),
				MinBelief:      e.Args[2].Int,
				MaxUncertainty: e.Args[3].Int,
				Span:           e.Span,
				Scope:          env.scope,
			})
		}
		cp := promoteRTypeEpistemic(a, EpGrounded)
		e.Epistemic = cp.Epistemic
		if cp.Kind == TyOpinion {
			e.OpinionSources = canonicalSourcePaths(e.Args[0], env)
		}
		return &cp

	case "promote_verified":
		if b.Kind != TyBool {
			return castErr("promote_verified 第 2 參數必須是 bool 驗證條件，但這是 "+typeLabel(b), "")
		}
		wrappedGuard := env.wrapLetFrames(e.Args[1])
		if reason := checkVerifiedGuardReason(wrappedGuard); reason != "" {
			*diags = append(*diags, makeDiag("E_EPISTEMIC_TAINT_VIOLATION", unit, e.Args[1].Span,
				fmt.Sprintf("promote_verified 拒絕無效或偽造守衛條件（%s）：禁止使用常數 true、恆真式或裸 untrusted/claim 布林作為驗證守衛", reason),
				"改用具體數值／範圍／邊界比較條件（例如 (and (>= x 1) (<= x 1000))）或 grounded/verified 驗證旗標", "error",
				map[string]any{"reason": reason}))
			return nil
		}
		if env.promotions != nil {
			*env.promotions = append(*env.promotions, PromotionObligation{
				Kind:      "verified",
				GuardExpr: wrappedGuard,
				Span:      e.Span,
				Scope:     env.scope,
			})
		}
		cp := promoteRTypeEpistemic(a, EpVerified)
		e.Epistemic = cp.Epistemic
		if cp.Kind == TyOpinion {
			e.OpinionSources = canonicalSourcePaths(e.Args[0], env)
		}
		return &cp

	case "=", "!=":
		cmpEp := EpistemicJoin(joinedEp, EpistemicJoin(deepEpistemic(a), deepEpistemic(b)))
		e.Epistemic = cmpEp
		if isDecKind(a) || isDecKind(b) {
			if _, _, ok := unifyDecimalPair(e.Args[0], a, e.Args[1], b, unit, e.Span, diags); ok {
				return &RType{Kind: TyBool, Epistemic: cmpEp}
			}
			return nil
		}
		r := comparable(a, b)
		if r == "ok" {
			return &RType{Kind: TyBool, Epistemic: cmpEp}
		}
		if r == "not_member" {
			*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, e.Span, "字串字面量不是該 enum 的成員", "只能和 enum 宣告過的成員比較", "error", nil))
			return nil
		}
		return castErr("無法比較 "+typeLabel(a)+" 與 "+typeLabel(b)+"：本語言禁止隱式轉換", "兩邊必須是同一型別；需要不同型別請在輸入端宣告正確的型別")
	case "<", "<=", ">", ">=":
		if (a.Kind == TyInt && b.Kind == TyInt) || (a.Kind == TyDate && b.Kind == TyDate) {
			return &RType{Kind: TyBool, Epistemic: joinedEp}
		}
		if isDecKind(a) || isDecKind(b) {
			if _, _, ok := unifyDecimalPair(e.Args[0], a, e.Args[1], b, unit, e.Span, diags); ok {
				return &RType{Kind: TyBool, Epistemic: joinedEp}
			}
			return nil
		}
		return castErr(e.Op+" 只能比較 (int, int)、(decimal, decimal) 或 (date, date)，但這是 ("+typeLabel(a)+", "+typeLabel(b)+")", "兩邊改成同為 int、同 scale 的 decimal 或同為 date")
	case "+":
		allInt := true
		anyDec := false
		for _, t := range tys {
			if t.Kind != TyInt {
				allInt = false
			}
			if isDecKind(*t) {
				anyDec = true
			}
		}
		if allInt {
			lo, hi := tys[0].Min, tys[0].Max
			for i := 1; i < len(tys); i++ {
				lo, hi = intAddSubBounds("+", lo, hi, tys[i].Min, tys[i].Max)
			}
			return &RType{Kind: TyInt, Min: lo, Max: hi, Epistemic: joinedEp}
		}
		if anyDec {
			scale := 0
			hasConcreteDec := false
			for i, t := range tys {
				if !isDecKind(*t) {
					hint := "所有加法參數都必須同為 int 或同為相同 scale 的 decimal"
					if e.Args[i] != nil && e.Args[i].Kind == ExprInt {
						hint = fmt.Sprintf("不可將整數字面量與 decimal 混用，請補上小數點（例如將 %d 改寫為 %d.00）", e.Args[i].Int, e.Args[i].Int)
					}
					return castErr("無法混用 decimal 與 "+typeLabel(*t)+"（禁止隱式轉換）", hint)
				}
				if t.Kind == TyDecimal {
					if hasConcreteDec && t.Scale != scale {
						return castErr(fmt.Sprintf("兩個 decimal 的小數位數不同（scale %d vs %d，禁止隱式轉換）", scale, t.Scale), "讓所有加法項使用相同的 decimal scale")
					}
					scale = t.Scale
					hasConcreteDec = true
				}
			}
			if !hasConcreteDec {
				scale = 1
				for _, t := range tys {
					if t.Kind == TyDecLit {
						scale = max(scale, fracLength(t.Lit))
					}
				}
			}
			var decLo, decHi int64
			for i, t := range tys {
				var rt RType
				if t.Kind != TyDecimal {
					st := stampDecLit(e.Args[i], scale, unit, diags)
					if st == nil {
						return nil
					}
					rt = *st
				} else {
					rt = *t
				}
				if i == 0 {
					decLo, decHi = rt.Min, rt.Max
				} else {
					decLo, decHi = intAddSubBounds("+", decLo, decHi, rt.Min, rt.Max)
				}
			}
			return &RType{Kind: TyDecimal, Min: decLo, Max: decHi, Scale: scale, Epistemic: joinedEp}
		}
		labels := make([]string, len(tys))
		for i, t := range tys {
			labels[i] = typeLabel(*t)
		}
		return castErr("+ 只能用在 (int, ...) 或 (decimal, ...)，但這是 ("+strings.Join(labels, ", ")+")", "所有參數都改成 int 或相同 scale 的 decimal")
	case "-":
		if a.Kind == TyInt && b.Kind == TyInt {
			lo, hi := intAddSubBounds("-", a.Min, a.Max, b.Min, b.Max)
			return &RType{Kind: TyInt, Min: lo, Max: hi, Epistemic: joinedEp}
		}
		if isDecKind(a) || isDecKind(b) {
			r0, r1, ok := unifyDecimalPair(e.Args[0], a, e.Args[1], b, unit, e.Span, diags)
			if !ok {
				return nil
			}
			lo, hi := intAddSubBounds("-", r0.Min, r0.Max, r1.Min, r1.Max)
			return &RType{Kind: TyDecimal, Min: lo, Max: hi, Scale: r0.Scale, Epistemic: joinedEp}
		}
		return castErr("- 只能用在 (int, int) 或 (decimal, decimal)，但這是 ("+typeLabel(a)+", "+typeLabel(b)+")", "兩邊都改成 int 或相同 scale 的 decimal")
	case "len":
		if a.Kind == TyStr || a.Kind == TyStrLit {
			return &RType{Kind: TyInt, Min: 0, Max: math.MaxInt64 / 2, Epistemic: joinedEp}
		}
		if a.Kind == TyVec {
			return &RType{Kind: TyInt, Min: a.Min, Max: a.Max, Epistemic: joinedEp}
		}
		return castErr("len 只能用在 str 或 vec，但這是 "+typeLabel(a), "len 的參數必須是 str 或 vec 型別的輸入")
	case "and", "or", "not", "implies":
		for _, t := range tys {
			if t.Kind != TyBool {
				return castErr(e.Op+" 的每個參數都必須是 bool，但出現 "+typeLabel(*t), "把非 bool 的值先寫成明確的比較式，例如 (> x 0)")
			}
		}
		return &RType{Kind: TyBool, Epistemic: joinedEp}
	case "date":
		return &RType{Kind: TyDate, Epistemic: EpAxiom}
	case "date_diff":
		if a.Kind == TyDate && b.Kind == TyDate {
			return &RType{Kind: TyInt, Min: dayMin - dayMax, Max: dayMax - dayMin, Epistemic: joinedEp}
		}
		return castErr("date_diff 只能用在 (date, date)，但這是 ("+typeLabel(a)+", "+typeLabel(b)+")", "兩個參數都必須是 date 型別或 (date \"YYYY-MM-DD\")")
	case "in":
		inEp := joinedEp
		for _, t := range tys {
			inEp = EpistemicJoin(inEp, deepEpistemic(*t))
		}
		e.Epistemic = inEp
		if isDecKind(a) {
			scale := 0
			if a.Kind == TyDecimal {
				scale = a.Scale
			} else {
				scale = fracLength(a.Lit)
				for i := 1; i < len(tys); i++ {
					it := *tys[i]
					if it.Kind == TyDecimal {
						scale = it.Scale
						break
					}
					if it.Kind == TyDecLit {
						scale = max(scale, fracLength(it.Lit))
					}
				}
				scale = max(scale, 1)
				if stampDecLit(e.Args[0], scale, unit, diags) == nil {
					return nil
				}
			}
			for i := 1; i < len(tys); i++ {
				item := *tys[i]
				if !isDecKind(item) {
					return castErr("in 無法比較 "+typeLabel(a)+" 與 "+typeLabel(item)+"：本語言禁止隱式轉換", "in 的所有候選值都必須與第一個參數同型別")
				}
				if item.Kind == TyDecimal && item.Scale != scale {
					return castErr("in 無法比較不同小數位數的 decimal", "所有候選值必須同 scale")
				}
				if item.Kind == TyDecLit && stampDecLit(e.Args[i], scale, unit, diags) == nil {
					return nil
				}
			}
			return &RType{Kind: TyBool, Epistemic: inEp}
		}
		for i := 1; i < len(tys); i++ {
			item := *tys[i]
			r := comparable(a, item)
			if r == "not_member" {
				valid := ""
				if a.Kind == TyEnum {
					valid = "（合法成員：" + strings.Join(a.Values, ", ") + "）"
				}
				*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, e.Args[i].Span, "字串字面量不是該 enum 的成員"+valid, "只能使用 enum 宣告過的成員", "error", nil))
				return nil
			}
			if r == "bad" {
				return castErr("in 無法比較 "+typeLabel(a)+" 與 "+typeLabel(item)+"：本語言禁止隱式轉換", "in 的所有候選值都必須與第一個參數同型別")
			}
		}
		return &RType{Kind: TyBool, Epistemic: inEp}
	case "min", "max":
		if a.Kind == TyInt && b.Kind == TyInt {
			return &RType{Kind: TyInt, Min: min(a.Min, b.Min), Max: max(a.Max, b.Max), Epistemic: joinedEp}
		}
		if isDecKind(a) || isDecKind(b) {
			r0, r1, ok := unifyDecimalPair(e.Args[0], a, e.Args[1], b, unit, e.Span, diags)
			if !ok {
				return nil
			}
			return &RType{Kind: TyDecimal, Min: min(r0.Min, r1.Min), Max: max(r0.Max, r1.Max), Scale: r0.Scale, Epistemic: joinedEp}
		}
		return castErr(e.Op+" 只能用在 (int, int) 或 (decimal, decimal)，但這是 ("+typeLabel(a)+", "+typeLabel(b)+")", "兩邊都改成 int 或相同 scale 的 decimal")
	case "abs":
		absVal := func(v int64) int64 {
			if v == math.MinInt64 {
				return math.MaxInt64
			}
			if v < 0 {
				return -v
			}
			return v
		}
		if a.Kind == TyInt {
			aMin, aMax := absVal(a.Min), absVal(a.Max)
			minAbs := min(aMin, aMax)
			if a.Min <= 0 && a.Max >= 0 {
				minAbs = 0
			}
			return &RType{Kind: TyInt, Min: minAbs, Max: max(aMin, aMax), Epistemic: joinedEp}
		}
		if a.Kind == TyDecimal {
			aMin, aMax := absVal(a.Min), absVal(a.Max)
			minAbs := min(aMin, aMax)
			if a.Min <= 0 && a.Max >= 0 {
				minAbs = 0
			}
			return &RType{Kind: TyDecimal, Min: minAbs, Max: max(aMin, aMax), Scale: a.Scale, Epistemic: joinedEp}
		}
		if a.Kind == TyDecLit {
			scale := max(fracLength(a.Lit), 1)
			stamped := stampDecLit(e.Args[0], scale, unit, diags)
			if stamped == nil {
				return nil
			}
			v := absVal(stamped.Min)
			return &RType{Kind: TyDecimal, Min: v, Max: v, Scale: scale, Epistemic: joinedEp}
		}
		return castErr("abs 只能用在 int 或 decimal，但這是 "+typeLabel(a), "abs 的參數必須是 int 或 decimal")
	case "trim", "upper", "lower":
		if a.Kind == TyStr {
			minL := a.Min
			if e.Op == "trim" {
				minL = 0
			}
			return &RType{Kind: TyStr, Min: minL, Max: a.Max, Epistemic: joinedEp}
		}
		if a.Kind == TyStrLit {
			l := int64(utf8.RuneCountInString(a.Lit))
			minL := l
			if e.Op == "trim" {
				minL = 0
			}
			return &RType{Kind: TyStr, Min: minL, Max: l, Epistemic: joinedEp}
		}
		return castErr(e.Op+" 只能用在 str，但這是 "+typeLabel(a), e.Op+" 的參數必須是 str")
	case "if":
		th := *tys[1]
		el := *tys[2]
		if a.Kind != TyBool {
			return castErr("if 的第 1 個條件參數必須是 bool，但這是 "+typeLabel(a), "寫成明確的比較式")
		}
		if th.Kind == TyStrLit && el.Kind == TyStrLit {
			l1 := int64(utf8.RuneCountInString(th.Lit))
			l2 := int64(utf8.RuneCountInString(el.Lit))
			return &RType{Kind: TyStr, Min: min(l1, l2), Max: max(l1, l2), Epistemic: joinedEp}
		}
		if (th.Kind == TyStrLit && el.Kind == TyStr) || (el.Kind == TyStrLit && th.Kind == TyStr) {
			lit, st := th, el
			if el.Kind == TyStrLit {
				lit, st = el, th
			}
			l := int64(utf8.RuneCountInString(lit.Lit))
			return &RType{Kind: TyStr, Min: min(l, st.Min), Max: max(l, st.Max), Epistemic: joinedEp}
		}
		if (th.Kind == TyStrLit && el.Kind == TyEnum) || (el.Kind == TyStrLit && th.Kind == TyEnum) {
			lit, en := th, el
			if el.Kind == TyStrLit {
				lit, en = el, th
			}
			if !slices.Contains(en.Values, lit.Lit) {
				*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, e.Span, `字串 "`+lit.Lit+`" 不是 enum `+en.Name+" 的成員", "", "error", nil))
				return nil
			}
			cp := en
			cp.Epistemic = joinedEp
			return &cp
		}
		if isDecKind(th) || isDecKind(el) {
			r0, r1, ok := unifyDecimalPair(e.Args[1], th, e.Args[2], el, unit, e.Span, diags)
			if !ok {
				return nil
			}
			return &RType{Kind: TyDecimal, Min: min(r0.Min, r1.Min), Max: max(r0.Max, r1.Max), Scale: r0.Scale, Epistemic: joinedEp}
		}
		if th.Kind != el.Kind {
			return castErr("if 的兩個分支型別不同："+typeLabel(th)+" 與 "+typeLabel(el)+"（禁止隱式轉換）", "兩個分支必須回傳相同型別")
		}
		if th.Kind == TyInt {
			return &RType{Kind: TyInt, Min: min(th.Min, el.Min), Max: max(th.Max, el.Max), Epistemic: joinedEp}
		}
		if th.Kind == TyStr {
			return &RType{Kind: TyStr, Min: min(th.Min, el.Min), Max: max(th.Max, el.Max), Epistemic: joinedEp}
		}
		if th.Kind == TyEnum && !sameEnum(th, el) {
			return castErr("if 兩個分支的 enum 型別不同", "改用同一個 enum 型別")
		}
		if th.Kind == TyRecord {
			if !sameRecord(th, el) {
				return castErr("if 兩個分支的 record 型別不同", "改用同一個 record 型別")
			}
			joinedRec := joinRTypeEpistemic(th, el, e.Args[0].Epistemic)
			e.Epistemic = joinedRec.Epistemic
			return &joinedRec
		}
		if th.Kind == TyVec {
			if th.Elem == nil || el.Elem == nil || !sameStrictType(*th.Elem, *el.Elem) {
				return castErr("if 兩個分支的 vec 元素型別不同", "改用相同元素型別的 vec")
			}
			joinedVec := joinRTypeEpistemic(th, el, e.Args[0].Epistemic)
			e.Epistemic = joinedVec.Epistemic
			return &joinedVec
		}
		cp := th
		cp.Epistemic = joinedEp
		if cp.Kind == TyOpinion {
			e.OpinionSources = unionSources(canonicalSourcePaths(e.Args[1], env), canonicalSourcePaths(e.Args[2], env))
		}
		return &cp
	}
	return nil
}

func checkFieldList(fields []InputDecl, what, unit string, ctx *typeCtx, env *checkEnv) []ResolvedField {
	seen := map[string]bool{}
	var resolved []ResolvedField
	var totalLeaves int64
	leafLimitReported := false
	for _, f := range fields {
		if !reIdent.MatchString(f.Name) || reservedWords[f.Name] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, f.Span, what+"名稱 "+f.Name+" 不合法（小寫英數底線、不可是保留字）", "", "error", nil))
		}
		if seen[f.Name] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, f.Span, "重複的"+what+"名稱 "+f.Name, "", "error", nil))
			continue
		}
		seen[f.Name] = true
		ty := resolveRef(f.Type, "", unit, ctx)
		if ty != nil {
			if f.ExplicitEpistemic {
				cp := cloneRTypeDeep(*ty)
				cp.Epistemic = f.Epistemic
				cp.ExplicitEpistemic = true
				ty = &cp
			}
			// 若是輸入參數，將外層較不可信的認知污點向下單調傳播至複合欄位（record / vec），避免內部欄位讀出時遺失外層污點
			if env != nil && ty.Epistemic > EpGrounded {
				tainted := taintRTypeDownward(*ty, ty.Epistemic)
				ty = &tainted
			}
			if env != nil {
				fl := typeLeafCount(*ty)
				if !leafLimitReported && (fl > MaxTypeSmtLeaves || totalLeaves+fl > MaxTypeSmtLeaves) {
					leafLimitReported = true
					*ctx.diags = append(*ctx.diags, makeDiag("E_TYPE_EXPANSION_LIMIT", unit, f.Span,
						fmt.Sprintf("單元 %s 的輸入展平後總 SMT 葉節點數超過上限 %d", unit, MaxTypeSmtLeaves),
						"減少單一單元的複合輸入展開規模或拆分為多個單元", "error",
						map[string]any{"max_leaves": MaxTypeSmtLeaves}))
				}
				totalLeaves += fl
				env.types[f.Name] = *ty
			}
			resolved = append(resolved, ResolvedField{Name: f.Name, Ty: *ty})
		} else if env != nil {
			env.bad[f.Name] = true
		}
	}
	return resolved
}

func checkRequiresList(requires []RequireClause, unit string, env *checkEnv, diags *[]Diagnostic, forbidTaint bool) {
	codes := map[string]bool{}
	for i, req := range requires {
		if strings.TrimSpace(req.Code) == "" {
			*diags = append(*diags, makeDiag("E_EMPTY_ERROR_CODE", unit, req.Span, "條件的錯誤碼不可為空", "", "error", nil))
		} else if codes[req.Code] {
			*diags = append(*diags, makeDiag("E_DUPLICATE", unit, req.Span, "同一個區塊內錯誤碼重複："+req.Code, "每條條件都要有獨一無二的錯誤碼", "error", nil))
		}
		codes[req.Code] = true
		reqEnv := env
		if env.scope == "require" {
			reqEnv = env.withScope("require", i)
		}
		ty := infer(req.Expr, reqEnv, unit, diags)
		if ty != nil && ty.Kind != TyBool {
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, req.Span, "條件必須是 bool，但這是 "+typeLabel(*ty), "寫成明確的比較式，例如 (> x 0)", "error", nil))
		}
		if forbidTaint && req.Expr != nil && req.Expr.Epistemic > EpGrounded {
			*diags = append(*diags, makeDiag("E_EPISTEMIC_TAINT_VIOLATION", unit, req.Span,
				fmt.Sprintf("記憶不變量 %s 直接引用未晉升的 %s 認知等級運算式（禁止將推測/幻覺直接固化為核心記憶）", req.Code, req.Expr.Epistemic.String()),
				"請先透過 (promote_quorum ...) 或 (promote_verified ...) 晉升該值", "error",
				map[string]any{"actual_epistemic": req.Expr.Epistemic.String(), "required_max": EpGrounded.String()}))
		}
	}
}

func checkEnumEmitExpr(expr *Expr, targetEnum RType, env *checkEnv, field, unit string, diags *[]Diagnostic) bool {
	if expr.Kind == ExprStr {
		if !slices.Contains(targetEnum.Values, expr.Str) {
			name := targetEnum.Name
			if name == "" {
				name = field
			}
			*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, expr.Span,
				"emit "+field+` 的值 "`+expr.Str+`" 不是 enum `+name+" 的成員",
				"合法成員："+strings.Join(targetEnum.Values, ", "), "error", nil))
			return false
		}
		cp := targetEnum
		expr.Ty = &cp
		expr.Epistemic = EpAxiom
		return true
	}
	if expr.Kind == ExprCall && expr.Op == "if" {
		cond, th, el := expr.Args[0], expr.Args[1], expr.Args[2]
		condTy := infer(cond, env, unit, diags)
		ok := true
		if condTy != nil && condTy.Kind != TyBool {
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, cond.Span, "if 的第 1 個條件參數必須是 bool，但這是 "+typeLabel(*condTy), "寫成明確的比較式", "error", nil))
			ok = false
		} else if condTy == nil {
			ok = false
		}
		okTh := checkEnumEmitExpr(th, targetEnum, env.withGuard(PathGuard{Expr: cond, Negated: false}), field, unit, diags)
		okEl := checkEnumEmitExpr(el, targetEnum, env.withGuard(PathGuard{Expr: cond, Negated: true}), field, unit, diags)
		if ok && okTh && okEl {
			cp := targetEnum
			expr.Ty = &cp
			expr.Epistemic = EpistemicJoin(cond.Epistemic, EpistemicJoin(th.Epistemic, el.Epistemic))
			return true
		}
		return false
	}
	actual := infer(expr, env, unit, diags)
	if actual == nil {
		return false
	}
	if actual.Kind == TyEnum && sameEnum(*actual, targetEnum) {
		return true
	}
	*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, expr.Span,
		"emit "+field+" 型別不符：需要 "+typeLabel(targetEnum)+"，但算出 "+typeLabel(*actual)+"（禁止隱式轉換）", "", "error", nil))
	return false
}

func checkEmitExpr(expr *Expr, actual, target RType, span Span, field, unit string, diags *[]Diagnostic) {
	if actual.Kind == TyStrLit {
		if target.Kind == TyStr {
			return
		}
		if target.Kind == TyEnum {
			if !slices.Contains(target.Values, actual.Lit) {
				*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, span, "emit "+field+` 的值 "`+actual.Lit+`" 不是該 enum 的成員`, "", "error", nil))
			}
			return
		}
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" 需要 "+typeLabel(target)+"，不能給字串字面量（禁止隱式轉換）", "", "error", nil))
		return
	}
	if actual.Kind == TyDecLit {
		if target.Kind == TyDecimal {
			stampDecLit(expr, target.Scale, unit, diags)
			return
		}
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" 需要 "+typeLabel(target)+"，不能給小數字面量（禁止隱式轉換）", "", "error", nil))
		return
	}
	if actual.Kind == TyVec && target.Kind == TyVec {
		if actual.Elem == nil || target.Elem == nil || !sameStrictType(*actual.Elem, *target.Elem) {
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" 向量元素型別不符：需要 "+typeLabel(target)+"，但算出 "+typeLabel(actual)+"（禁止隱式轉換）", "", "error", nil))
			return
		}
		if actual.Min < target.Min || actual.Max > target.Max {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span,
				fmt.Sprintf("emit %s 向量長度範圍 %d..%d 超出目標宣告範圍 %d..%d", field, actual.Min, actual.Max, target.Min, target.Max),
				"調整向量長度範圍或元素個數以符合目標宣告", "error", nil))
			return
		}
		return
	}
	if !sameStrictType(actual, target) {
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" 型別不符：需要 "+typeLabel(target)+"，但算出 "+typeLabel(actual)+"（禁止隱式轉換）", "", "error", nil))
	}
}

func checkRule(rule *RuleDecl, ctx *typeCtx, seen map[string]bool) {
	unit := rule.Name
	if !isAllowedDeclIdent(rule.Name, rule.SourceFile) {
		*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, rule.Span, "rule 名稱必須是小寫英數底線（以字母開頭）", "", "error", nil))
	}
	if seen[rule.Name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, rule.Span, "重複的 rule / transform / memory 名稱 "+rule.Name, "", "error", nil))
	}
	seen[rule.Name] = true
	var proms []PromotionObligation
	var idxBounds []IndexBoundObligation
	var scaleOvfs []ScaleMulOverflowObligation
	env := &checkEnv{types: map[string]RType{}, bad: map[string]bool{}, ctx: ctx, promotions: &proms, indexBounds: &idxBounds, scaleMulOverflows: &scaleOvfs, scope: "require", requireIdx: -1}
	rule.Resolved = checkFieldList(rule.Inputs, "輸入", unit, ctx, env)
	checkRequiresList(rule.Requires, unit, env, ctx.diags, false)
	rule.Promotions = proms
	rule.IndexBounds = idxBounds
	rule.ScaleMulOverflows = scaleOvfs
}

func checkMemory(mem *MemoryDecl, ctx *typeCtx, seen map[string]bool) {
	unit := mem.Name
	if !isAllowedDeclIdent(mem.Name, mem.SourceFile) {
		*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, mem.Span, "memory 名稱必須是小寫英數底線（以字母開頭）", "", "error", nil))
	}
	if seen[mem.Name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, mem.Span, "重複的 rule / transform / memory 名稱 "+mem.Name, "", "error", nil))
	}
	seen[mem.Name] = true
	if mem.Epoch < 0 {
		*ctx.diags = append(*ctx.diags, makeDiag("E_TYPE_RANGE", unit, mem.Span, "memory epoch 必須是 >= 0 的整數", "", "error", nil))
	}
	if mem.Evolution != "tighten" && mem.Evolution != "relax" && mem.Evolution != "invariant" {
		*ctx.diags = append(*ctx.diags, makeDiag("E_SYNTAX", unit, mem.Span, "memory evolution 只允許 tighten、relax 或 invariant", "", "error", nil))
	}
	var proms []PromotionObligation
	var idxBounds []IndexBoundObligation
	var scaleOvfs []ScaleMulOverflowObligation
	env := &checkEnv{types: map[string]RType{}, bad: map[string]bool{}, ctx: ctx, promotions: &proms, indexBounds: &idxBounds, scaleMulOverflows: &scaleOvfs, scope: "require", requireIdx: -1}
	mem.Resolved = checkFieldList(mem.Inputs, "輸入", unit, ctx, env)
	checkRequiresList(mem.Invariants, unit, env, ctx.diags, true)
	mem.Promotions = proms
	mem.IndexBounds = idxBounds
	mem.ScaleMulOverflows = scaleOvfs
}

func checkTransform(tr *TransformDecl, ctx *typeCtx, seen map[string]bool) {
	unit := tr.Name
	if !isAllowedDeclIdent(tr.Name, tr.SourceFile) {
		*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, tr.Span, "transform 名稱必須是小寫英數底線（以字母開頭）", "", "error", nil))
	}
	if seen[tr.Name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, tr.Span, "重複的 rule / transform / memory 名稱 "+tr.Name, "", "error", nil))
	}
	seen[tr.Name] = true
	var proms []PromotionObligation
	var idxBounds []IndexBoundObligation
	var scaleOvfs []ScaleMulOverflowObligation
	env := &checkEnv{types: map[string]RType{}, bad: map[string]bool{}, ctx: ctx, promotions: &proms, indexBounds: &idxBounds, scaleMulOverflows: &scaleOvfs, scope: "require", requireIdx: -1}
	tr.ResolvedInputs = checkFieldList(tr.Inputs, "輸入", unit, ctx, env)
	tr.ResolvedOutputs = checkFieldList(tr.Outputs, "輸出", unit, ctx, nil)
	checkRequiresList(tr.Requires, unit, env, ctx.diags, false)

	outMap := map[string]RType{}
	for _, o := range tr.ResolvedOutputs {
		outMap[o.Name] = o.Ty
	}
	declaredOut := map[string]bool{}
	for _, o := range tr.Outputs {
		declaredOut[o.Name] = true
	}
	emitEnv := env.withScope("emit", -1)
	emitted := map[string]bool{}
	for _, em := range tr.Emits {
		target, ok := outMap[em.Field]
		if !ok {
			if !declaredOut[em.Field] {
				*ctx.diags = append(*ctx.diags, makeDiag("E_ISOLATION_VIOLATION", unit, em.Span, "emit 的欄位 "+em.Field+" 不在此 transform 的 (outputs ...) 內", "", "error", nil))
			}
			continue
		}
		if emitted[em.Field] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, em.Span, "輸出欄位 "+em.Field+" 被 emit 超過一次", "", "error", nil))
			continue
		}
		emitted[em.Field] = true
		diagBefore := len(*ctx.diags)
		var actualTy *RType
		if target.Kind == TyEnum {
			if checkEnumEmitExpr(em.Expr, target, emitEnv, em.Field, unit, ctx.diags) && em.Expr != nil {
				actualTy = em.Expr.Ty
			}
		} else if actual := infer(em.Expr, emitEnv, unit, ctx.diags); actual != nil {
			actualTy = actual
			checkEmitExpr(em.Expr, *actual, target, em.Span, em.Field, unit, ctx.diags)
		}
		// 認知污點借用檢查（含遞迴 record / vec 結構污點檢核）：未晉升的 claim / untrusted 不可直接或透過複合結構流入高可信輸出欄位
		alreadyTaintErr := false
		for i := diagBefore; i < len(*ctx.diags); i++ {
			if (*ctx.diags)[i].Code == "E_EPISTEMIC_TAINT_VIOLATION" {
				alreadyTaintErr = true
				break
			}
		}
		if !alreadyTaintErr && em.Expr != nil {
			if actualTy != nil {
				checkStructuralEpistemic(em.Expr.Epistemic, *actualTy, target, em.Span, em.Field, unit, ctx.diags)
			} else if em.Expr.Epistemic > target.Epistemic {
				emitTaintDiag(em.Field, em.Expr.Epistemic, target.Epistemic, em.Span, unit, ctx.diags)
			}
		}
	}
	for _, o := range tr.Outputs {
		if !emitted[o.Name] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_MISSING_OUTPUT", unit, tr.Span, "輸出欄位 "+o.Name+" 沒有對應的 (emit "+o.Name+" ...)", "補上 (emit "+o.Name+" <運算式>)", "error", nil))
		}
	}

	// 檢查 ensures 後置條件（可同時存取 inputs 與 outputs）
	if len(tr.Ensures) > 0 {
		ensTypes := map[string]RType{}
		for k, v := range env.types {
			ensTypes[k] = v
		}
		for _, o := range tr.ResolvedOutputs {
			ensTypes[o.Name] = o.Ty
		}
		ensEnv := &checkEnv{types: ensTypes, bad: env.bad, ctx: ctx, promotions: &proms, indexBounds: &idxBounds, scaleMulOverflows: &scaleOvfs, scope: "ensures", requireIdx: -1}
		checkRequiresList(tr.Ensures, unit, ensEnv, ctx.diags, false)
	}
	tr.Promotions = proms
	tr.IndexBounds = idxBounds
	tr.ScaleMulOverflows = scaleOvfs
}

func checkFlow(flow FlowDecl, seen, knownRules, importAliases map[string]bool, diags *[]Diagnostic) {
	unit := flow.Name
	if !isAllowedDeclIdent(flow.Name, flow.SourceFile) {
		*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, flow.Span, "flow 名稱必須是小寫英數底線（以字母開頭）", "", "error", nil))
	}
	if seen[flow.Name] {
		*diags = append(*diags, makeDiag("E_DUPLICATE", unit, flow.Span, "重複的 flow 名稱 "+flow.Name, "", "error", nil))
	}
	seen[flow.Name] = true

	dupCheck := func(names []string, what string) map[string]bool {
		set := map[string]bool{}
		for _, n := range names {
			if !reIdent.MatchString(n) {
				*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, flow.Span, what+" 名稱 "+n+" 不合法（小寫英數底線）", "", "error", nil))
			}
			if set[n] {
				sp, ok := flow.StateSpans[n]
				if !ok {
					sp = flow.Span
				}
				*diags = append(*diags, makeDiag("E_DUPLICATE", unit, sp, "重複的"+what+" "+n, "", "error", nil))
			}
			set[n] = true
		}
		return set
	}

	states := dupCheck(flow.States, "狀態")
	effects := dupCheck(flow.Effects, "副作用")
	gates := dupCheck(flow.Gates, "閘門")
	budgets := map[string]int64{}
	for _, b := range flow.Budgets {
		if !reIdent.MatchString(b.Name) {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, b.Span, "budget 名稱 "+b.Name+" 不合法（小寫英數底線）", "", "error", nil))
		}
		if _, dup := budgets[b.Name]; dup {
			*diags = append(*diags, makeDiag("E_DUPLICATE", unit, b.Span, "重複的 budget "+b.Name, "", "error", nil))
		}
		if b.Limit < 1 {
			*diags = append(*diags, makeDiag("E_BAD_MAX_LOOPS", unit, b.Span, "budget "+b.Name+" 的上限必須是 >= 1 的整數", "", "error", nil))
		}
		budgets[b.Name] = b.Limit
	}
	if len(flow.States) == 0 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, flow.Span, "states 不可為空", "", "error", nil))
	}
	if flow.Start != "" && !states[flow.Start] {
		*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, flow.Span, "start 狀態 "+flow.Start+" 不在 states 內", "", "error", nil))
	}
	for _, e := range flow.Ends {
		if !states[e] {
			*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, flow.Span, "ends 狀態 "+e+" 不在 states 內", "", "error", nil))
		}
	}
	for _, rg := range flow.RequireGates {
		if !effects[rg.Effect] {
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, rg.Span, "require_gate 的副作用 "+rg.Effect+" 沒有在本 flow 的 (effects ...) 宣告", "在 flow 加上 (effects ... "+rg.Effect+")", "error", nil))
		}
		if !gates[rg.Gate] {
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, rg.Span, "require_gate 的閘門 "+rg.Gate+" 沒有在本 flow 的 (gates ...) 宣告", "在 flow 加上 (gates ... "+rg.Gate+")", "error", nil))
		}
	}
	unknownRuleDiag := func(rn string, span Span, ctxLabel string) Diagnostic {
		if dot := strings.IndexByte(rn, '.'); dot > 0 && importAliases[rn[:dot]] {
			return makeDiag("E_IMPORT_SYMBOL_NOT_FOUND", unit, span,
				fmt.Sprintf("%s 指定的命名空間 %q 中找不到規則／記憶 %q", ctxLabel, rn[:dot], rn[dot+1:]),
				"確認目標模組有宣告該規則／記憶且拼寫正確", "error", nil)
		}
		return makeDiag("E_UNKNOWN_RULE", unit, span, ctxLabel+" 指定的規則／記憶 "+rn+" 不存在於此檔案", "先在同檔案宣告 (rule "+rn+" ...) / (memory "+rn+" ...) 或 (transform "+rn+" ...)", "error", nil)
	}
	for _, rr := range flow.RequireRules {
		if !effects[rr.Effect] {
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, rr.Span, "require_rule 的副作用 "+rr.Effect+" 沒有在本 flow 的 (effects ...) 宣告", "在 flow 加上 (effects ... "+rr.Effect+")", "error", nil))
		}
		if !knownRules[rr.Rule] {
			*diags = append(*diags, unknownRuleDiag(rr.Rule, rr.Span, "require_rule"))
		}
	}
	keys := map[string]bool{}
	for _, edge := range flow.Edges {
		if !states[edge.From] {
			*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, edge.Span, "edge 來源狀態 "+edge.From+" 不在 states 內", "", "error", nil))
		}
		if !states[edge.To] {
			*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, edge.Span, "edge 目標狀態 "+edge.To+" 不在 states 內", "", "error", nil))
		}
		for _, g := range edge.Passes {
			if !gates[g] {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "passes 的閘門 "+g+" 沒有在本 flow 的 (gates ...) 宣告", "在 flow 加上 (gates ... "+g+")", "error", nil))
			}
		}
		for _, g := range edge.ClearsGates {
			if !gates[g] {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "clears_gates 的閘門 "+g+" 沒有在本 flow 的 (gates ...) 宣告", "在 flow 加上 (gates ... "+g+")", "error", nil))
			}
		}
		for _, rn := range edge.ClearsRules {
			if !knownRules[rn] {
				*diags = append(*diags, unknownRuleDiag(rn, edge.Span, "clears_rules"))
			}
		}
		for _, ef := range edge.Effects {
			if !effects[ef] {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "effects 的副作用 "+ef+" 沒有在本 flow 的 (effects ...) 宣告", "在 flow 加上 (effects ... "+ef+")", "error", nil))
			}
		}
		for _, rn := range edge.RequiresRules {
			if !knownRules[rn] {
				*diags = append(*diags, unknownRuleDiag(rn, edge.Span, "requires_rule"))
			}
		}
		for _, b := range edge.UsesBudgets {
			if _, ok := budgets[b]; !ok {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "uses_budget 的預算 "+b+" 沒有在本 flow 的 (budget "+b+" N) 宣告", "在 flow 加上 (budget "+b+" <次數>)", "error", nil))
			}
		}
		if edge.MaxLoops != nil && *edge.MaxLoops < 1 {
			*diags = append(*diags, makeDiag("E_BAD_MAX_LOOPS", unit, edge.Span, "max_loops 必須是 >= 1 的整數", "", "error", nil))
		}
		if strings.TrimSpace(edge.Action) == "" {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, edge.Span, "edge 的 action 不可為空字串", "提供非空的動作名稱，例如 (action \"submit\")", "error", nil))
		}
		key := edge.From + "\x00" + edge.Action
		if keys[key] {
			*diags = append(*diags, makeDiag("E_NONDETERMINISTIC_EDGE", unit, edge.Span, `狀態 `+edge.From+` 已經有 action "`+edge.Action+`"，同一個動作不可有兩條出邊`, "改用不同的 action 名稱", "error", nil))
		}
		keys[key] = true
	}
}

func checkProtocol(proto *ProtocolDecl, ctx *typeCtx, seen, knownRules map[string]bool) {
	unit := proto.Name
	diags := ctx.diags
	if !isAllowedDeclIdent(proto.Name, proto.SourceFile) {
		*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, proto.Span, "protocol 名稱必須是小寫英數底線", "", "error", nil))
	}
	if seen[proto.Name] {
		*diags = append(*diags, makeDiag("E_DUPLICATE", unit, proto.Span, "重複的 protocol 名稱 "+proto.Name, "", "error", nil))
	}
	seen[proto.Name] = true

	roles := map[string]bool{}
	for _, r := range proto.Roles {
		if !reIdent.MatchString(r) {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, proto.Span, "role 名稱 "+r+" 不合法", "", "error", nil))
		}
		if roles[r] {
			*diags = append(*diags, makeDiag("E_DUPLICATE", unit, proto.Span, "重複的角色 "+r, "", "error", nil))
		}
		roles[r] = true
	}
	if len(roles) < 2 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, proto.Span, "protocol 至少需要 2 個角色", "", "error", nil))
	}

	budgets := map[string]int64{}
	for _, b := range proto.Budgets {
		if !reIdent.MatchString(b.Name) {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, b.Span, "protocol budget 名稱 "+b.Name+" 不合法（小寫英數底線）", "", "error", nil))
		}
		if _, dup := budgets[b.Name]; dup {
			*diags = append(*diags, makeDiag("E_DUPLICATE", unit, b.Span, "重複的 protocol budget "+b.Name, "每個 budget 名稱在同一個 protocol 內必須唯一", "error", nil))
		}
		if b.Limit < 1 {
			*diags = append(*diags, makeDiag("E_BAD_MAX_LOOPS", unit, b.Span, "protocol budget "+b.Name+" 必須 >= 1", "", "error", nil))
		}
		budgets[b.Name] = b.Limit
	}

	allStepIDs := map[string]bool{}
	var checkSeq func(nodes []ProtoNode, informed map[string]bool, hasPrev bool, requiredStarter string, visibleSteps map[string]bool) (map[string]bool, bool)
	checkSeq = func(nodes []ProtoNode, informed map[string]bool, hasPrev bool, requiredStarter string, visibleSteps map[string]bool) (map[string]bool, bool) {
		curInformed := map[string]bool{}
		for k, v := range informed {
			curInformed[k] = v
		}
		curVisible := map[string]bool{}
		for k, v := range visibleSteps {
			curVisible[k] = v
		}
		curHasPrev := hasPrev
		terminates := true
		for i := range nodes {
			n := &nodes[i]
			switch n.Kind {
			case "step":
				if n.ID == "" {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, n.Span, "step 缺少識別 ID", "", "error", nil))
				} else {
					if !reIdent.MatchString(n.ID) {
						*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, n.Span, "step ID "+n.ID+" 不合法（小寫英數底線）", "", "error", nil))
					}
					if allStepIDs[n.ID] {
						*diags = append(*diags, makeDiag("E_DUPLICATE", unit, n.Span, "重複的 step ID "+n.ID, "", "error", nil))
					} else {
						allStepIDs[n.ID] = true
						curVisible[n.ID] = true
					}
				}
				if n.MsgName == "" {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, n.Span, "step "+n.ID+" 缺少訊息名稱", "", "error", nil))
				} else if !reTypeName.MatchString(n.MsgName) {
					*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, n.Span, "step "+n.ID+" 的訊息名稱 "+n.MsgName+" 不合法（英數底線且以字母開頭）", "", "error", nil))
				}
				if !roles[n.From] {
					*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, n.Span, "step "+n.ID+" 的發送角色 "+n.From+" 不在 (roles ...) 內", "", "error", nil))
				}
				if !roles[n.To] {
					*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, n.Span, "step "+n.ID+" 的接收角色 "+n.To+" 不在 (roles ...) 內", "", "error", nil))
				}
				if n.From != "" && n.From == n.To {
					*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span, "step "+n.ID+" 的 from 與 to 不可為同一角色", "", "error", nil))
				}
				// MPST 因果可實現性檢查
				if i == 0 && requiredStarter != "" && n.From != requiredStarter {
					*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span,
						fmt.Sprintf("choice (at %s) 的分支第一步必須由 %s 發起，但 step %s 由 %s 發起（會導致分散式死鎖）", requiredStarter, requiredStarter, n.ID, n.From),
						"將此分支第一步的 (from ...) 改為 "+requiredStarter, "error", nil))
				} else if curHasPrev && !curInformed[n.From] {
					*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span,
						fmt.Sprintf("step %s 由角色 %s 發起，但該角色未參與前一步通訊，無法得知觸發時機（MPST 不可投影／死鎖）", n.ID, n.From),
						"先由已參與前一步的角色發送通知給 "+n.From, "error", nil))
				}
				if n.PayloadType.IsNamed || n.PayloadType.Spec.Kind != "" {
					n.ResolvedPayload = resolveRef(n.PayloadType, "", unit, ctx)
				}
				for _, rn := range n.RequiresRules {
					if !knownRules[rn] {
						if dot := strings.IndexByte(rn, '.'); dot > 0 && ctx.importAliases[rn[:dot]] {
							*diags = append(*diags, makeDiag("E_IMPORT_SYMBOL_NOT_FOUND", unit, n.Span,
								fmt.Sprintf("step %s 指定的命名空間 %q 中找不到規則／記憶 %q", n.ID, rn[:dot], rn[dot+1:]), "", "error", nil))
						} else {
							*diags = append(*diags, makeDiag("E_UNKNOWN_RULE", unit, n.Span, "step "+n.ID+" 指定的規則／記憶 "+rn+" 不存在", "", "error", nil))
						}
					}
				}
				// 下一步只有本步參與者（from 或 to）自然知曉本步已完成
				curInformed = map[string]bool{n.From: true, n.To: true}
				curHasPrev = true

			case "choice":
				if !roles[n.AtRole] {
					*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, n.Span, "choice 的決策角色 "+n.AtRole+" 不在 (roles ...) 內", "", "error", nil))
				} else if curHasPrev && !curInformed[n.AtRole] {
					*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span,
						"choice 決策角色 "+n.AtRole+" 未參與前一步通訊，無法決定分支", "", "error", nil))
				}
				if len(n.Branches) < 2 {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, n.Span, "choice 至少需要 2 個 (branch ...)", "", "error", nil))
				}
				bNames := map[string]bool{}
				var termBranchEnds []map[string]bool
				for bi := range n.Branches {
					br := &n.Branches[bi]
					if !reIdent.MatchString(br.Name) {
						*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, br.Span, "choice 分支名稱 "+br.Name+" 不合法（小寫英數底線）", "", "error", nil))
					}
					if bNames[br.Name] {
						*diags = append(*diags, makeDiag("E_DUPLICATE", unit, br.Span, "choice 內重複的分支名 "+br.Name, "", "error", nil))
					}
					bNames[br.Name] = true
					brEnd, brTerm := checkSeq(br.Nodes, map[string]bool{n.AtRole: true}, true, n.AtRole, curVisible)
					if brTerm {
						termBranchEnds = append(termBranchEnds, brEnd)
					}
				}
				curHasPrev = true
				if len(termBranchEnds) == 0 {
					terminates = false
					curInformed = map[string]bool{}
				} else {
					// choice 結束後，僅在所有未以 loop_to 結束之分支中都知曉狀態的角色才可安全發起後續步驟
					joined := map[string]bool{}
					for r := range termBranchEnds[0] {
						inAll := true
						for _, bm := range termBranchEnds[1:] {
							if !bm[r] {
								inAll = false
								break
							}
						}
						if inAll {
							joined[r] = true
						}
					}
					curInformed = joined
				}

			case "loop_to":
				if !curVisible[n.LoopTarget] {
					if allStepIDs[n.LoopTarget] {
						*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span,
							"loop_to 目標 "+n.LoopTarget+" 位於其他 choice 分支，禁止跨分支跳轉逃逸",
							"loop_to 只能跳回同分支或外層祖先路徑上已宣告的 step ID", "error", nil))
					} else {
						*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span, "loop_to 目標 "+n.LoopTarget+" 尚未在先前步驟中宣告", "", "error", nil))
					}
				}
				if len(n.UsesBudgets) == 0 {
					*diags = append(*diags, makeDiag("E_PROTOCOL_UNBOUNDED_LOOP", unit, n.Span,
						"loop_to "+n.LoopTarget+" 缺少 (uses_budget <名稱>)，會造成無窮 Agent 協商迴圈",
						"在 protocol 宣告 (budget max_turns N) 並在 loop_to 加上 (uses_budget max_turns)", "error", nil))
				}
				for _, b := range n.UsesBudgets {
					if _, ok := budgets[b]; !ok {
						*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, n.Span, "loop_to 使用未宣告的 budget "+b, "", "error", nil))
					}
				}
				terminates = false
			}
		}
		return curInformed, terminates
	}
	checkSeq(proto.Nodes, nil, false, "", nil)
}

func hasUnsafeModuleOrCommentChars(s string) bool {
	for _, r := range s {
		if r < 0x20 || r == 0x7f || r == '\u2028' || r == '\u2029' {
			return true
		}
	}
	return false
}

func tagDiagsFile(diags *[]Diagnostic, start int, file string) {
	if file == "" {
		return
	}
	for i := start; i < len(*diags); i++ {
		if (*diags)[i].File == "" {
			(*diags)[i].File = file
		}
	}
}

func CheckProgram(ast *ProgramAst) []Diagnostic {
	var diags []Diagnostic
	if ast.Module != "" && hasUnsafeModuleOrCommentChars(ast.Module) {
		diags = append(diags, makeDiag("E_BAD_IDENTIFIER", "module", Span{Line: 1, Col: 1}, "module 名稱不可包含換行或控制字元", "移除 module 字串中的換行與不可見控制字元", "error", nil))
	}
	ctx := &typeCtx{decls: map[string]TypeDecl{}, cache: map[string]*RType{}, visiting: map[string]bool{}, importAliases: ast.ImportAliases, diags: &diags}

	for _, decl := range ast.Types {
		start := len(diags)
		if !isAllowedTypeDeclName(decl.Name, decl.SourceFile) || reservedTypes[decl.Name] {
			diags = append(diags, makeDiag("E_BAD_IDENTIFIER", decl.Name, decl.Span, "型別名稱 "+decl.Name+" 不合法（英數底線、不可是內建保留型別）", "", "error", nil))
		}
		if _, dup := ctx.decls[decl.Name]; dup {
			diags = append(diags, makeDiag("E_DUPLICATE", decl.Name, decl.Span, "重複的型別名稱 "+decl.Name, "", "error", nil))
			tagDiagsFile(&diags, start, decl.SourceFile)
			continue
		}
		ctx.decls[decl.Name] = decl
		tagDiagsFile(&diags, start, decl.SourceFile)
	}
	for _, decl := range ast.Types {
		if _, ok := ctx.decls[decl.Name]; ok {
			start := len(diags)
			resolveNamed(decl.Name, decl.Span, decl.Name, ctx)
			tagDiagsFile(&diags, start, decl.SourceFile)
		}
	}

	ruleNames := map[string]bool{}
	for i := range ast.Rules {
		start := len(diags)
		checkRule(&ast.Rules[i], ctx, ruleNames)
		tagDiagsFile(&diags, start, ast.Rules[i].SourceFile)
	}
	for i := range ast.Transforms {
		start := len(diags)
		checkTransform(&ast.Transforms[i], ctx, ruleNames)
		tagDiagsFile(&diags, start, ast.Transforms[i].SourceFile)
	}
	for i := range ast.Memories {
		start := len(diags)
		checkMemory(&ast.Memories[i], ctx, ruleNames)
		tagDiagsFile(&diags, start, ast.Memories[i].SourceFile)
	}
	flowNames := map[string]bool{}
	for _, flow := range ast.Flows {
		start := len(diags)
		checkFlow(flow, flowNames, ruleNames, ast.ImportAliases, &diags)
		tagDiagsFile(&diags, start, flow.SourceFile)
	}
	protoNames := map[string]bool{}
	for i := range ast.Protocols {
		start := len(diags)
		checkProtocol(&ast.Protocols[i], ctx, protoNames, ruleNames)
		tagDiagsFile(&diags, start, ast.Protocols[i].SourceFile)
	}
	if len(ast.Worlds) > 0 {
		diags = append(diags, VerifyWorlds(ast)...)
	}
	return diags
}
