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

// DiffStatus describes how a unit changed from the old spec to the new spec.
type DiffStatus string

const (
	DiffLooser    DiffStatus = "looser"     // at least one input is accepted by the new version and rejected by the old
	DiffRemoved   DiffStatus = "removed"    // unit is absent in the new version
	DiffUnknown   DiffStatus = "unknown"    // could not determine whether the unit became looser
	DiffTighter   DiffStatus = "tighter"    // not looser, and rejects some inputs previously accepted
	DiffNotLooser DiffStatus = "not_looser" // not looser, but could not determine whether it became tighter
	DiffAdded     DiffStatus = "added"
	DiffSame      DiffStatus = "same" // accepts the exact same set of inputs
)

// DiffReport is the comparison result between two specs; its schema is documented in docs/INTEGRATION.md.
type DiffReport struct {
	Ok    bool       `json:"ok"` // true when no unit became looser, was removed, or is unknown
	Old   string     `json:"old"`
	New   string     `json:"new"`
	Units []UnitDiff `json:"units"`
}

// UnitDiff is the comparison result for a single unit.
type UnitDiff struct {
	Kind    string     `json:"kind"`
	Name    string     `json:"name"`
	Status  DiffStatus `json:"status"`
	Looser  []DiffItem `json:"looser,omitempty"`  // accepted by new, rejected by old
	Tighter []DiffItem `json:"tighter,omitempty"` // accepted by old, rejected by new
	Unknown []DiffItem `json:"unknown,omitempty"` // inconclusive
}

// DiffItem represents a single difference: a violated condition (Code) in the rejecting version,
// or an unreadable field (Field, e.g., lines[].qty) and its reason.
// Example is a concrete input where the two versions disagree. When inconclusive, Example is omitted and Message explains why.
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
	key        string // units with the same key across versions are matched as the same unit
	content    any    // meUnitSpec for rule and memory; AST decl for other kinds
}

// diffUnits lists every unit in a spec. Units are compiled first so parameter order and imported names (b.cap vs b__cap) match canonically.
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
			group, content = "rule", spec // both validate inputs identically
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

// diffSameContent compares the content of two units, ignoring spans, notes, authors, and alias names (resolved types are compared separately).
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

// DiffSpecs compares every unit across two specs. For rule and memory, it finds every loosening and confirms
// each counterexample by running both versions through the interpreter; other kinds only check for content changes.
// Returns ErrZ3Unavailable if Z3 is needed but not found.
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
			d.Unknown = []DiffItem{{Message: "content changed; alang diff only compares rule and memory"}}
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
		item.Message = "could not determine whether it became looser. " + item.Message
		d.Unknown = append(d.Unknown, item)
	}
	for _, item := range unsure {
		if !slices.ContainsFunc(unknown, func(o DiffItem) bool { return o.Code == item.Code && o.Field == item.Field }) {
			item.Message = "could not determine whether it became tighter. " + item.Message
			d.Unknown = append(d.Unknown, item)
		}
	}
	return nil
}

// diffWidened returns inputs accepted by accept and rejected by refuse: at most one per clause and per stricter field of refuse.
// An unnamed accept means the rule was removed, so only clauses are checked.
func diffWidened(accept, refuse meUnitSpec) (found, unknown []DiffItem, err error) {
	found, unknown, err = newRuleDiffer(accept, refuse).run()
	if err != nil || len(unknown) == 0 {
		return found, unknown, err
	}
	// For inconclusive items, retry with simplified rules to guess an example.
	// Any guessed example is still verified by the interpreter against the original rules; failing to guess does not prove none exists.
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

// diffGuessItems is the maximum number of list elements considered when guessing an example for very long vectors.
const diffGuessItems = 8

// diffSimpler rewrites a rule into a form easier for Z3: strips trim/upper/lower and caps very long vectors to their first few elements.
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

// ruleDiffer encodes two versions of a rule into a single Z3 problem to find inputs accepted by accept and rejected by refuse.
type ruleDiffer struct {
	accept, refuse         meUnitSpec // rules encoded for Z3
	realAccept, realRefuse meUnitSpec // original rules used to confirm examples

	input    RType           // fields to populate in the example: accept's fields plus fields only in refuse
	missing  map[string]bool // fields present only in refuse, e.g., lines[].gift
	scales   map[string]int  // when decimal scales differ across versions, both use the larger scale
	links    map[string]bool // equalities linking the same value when named differently across versions
	preamble string          // SMT preamble encoding inputs accepted by accept and how refuse reads them
	short    []string        // preferences keeping vectors short
}

func newRuleDiffer(accept, refuse meUnitSpec) *ruleDiffer {
	return &ruleDiffer{
		accept: accept, refuse: refuse, realAccept: accept, realRefuse: refuse,
		missing: map[string]bool{}, scales: map[string]int{}, links: map[string]bool{},
	}
}

// diffGap represents a single place where refuse is stricter than accept.
type diffGap struct {
	path    string // e.g., lines[].qty
	bad     string // Z3 condition: readable by accept, rejected by refuse
	missing bool   // accept does not have this field, so omitting it is accepted
	retyped bool   // the two versions have incompatible value kinds, e.g., number vs string
}

type diffQuestion struct {
	item   DiffItem
	assume []string // constraints the found input must satisfy
	prefer []string // soft preferences so the example isolates this single difference
	omit   string   // field to omit from the example
}

func (d *ruleDiffer) run() (found, unknown []DiffItem, err error) {
	questions, unknown, err := d.questions()
	if err != nil {
		return nil, []DiffItem{{Message: "Z3 does not support this rule construct: " + err.Error()}}, nil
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
			q.item.Message = "Z3 did not find an answer within the step limit"
		case d.example(&q):
			found = append(found, q.item)
			continue
		default:
			q.item.Message = "could not find an interpreter-confirmed example"
		}
		unknown = append(unknown, q.item)
	}
	return found, unknown, nil
}

// diffMaxGaps is the maximum number of differing fields compared individually per rule.
const diffMaxGaps = 100

// questions builds the list of Z3 queries. Identical fields and clauses are skipped; unencodable ones go into unknown.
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
		// When a field changes kind, refuse rejects every value accept can read, hiding other differences;
		// two incompatible value kinds also cannot share one SMT problem.
		gaps = slices.DeleteFunc(gaps, func(g diffGap) bool { return !g.retyped })
		clauses, d.links = nil, nil
		unknown = append(unknown, DiffItem{Message: "a field changed type kind; other fields and clauses were not compared"})
	}
	if len(gaps)+len(clauses) == 0 {
		return nil, nil, nil
	}

	holds, unsupported := d.encode(gaps, clauses)
	var reads []string // refuse can read every field
	for _, g := range gaps {
		if !g.missing {
			reads = append(reads, "(not "+g.bad+")")
		}
	}
	for i, g := range gaps {
		if i == diffMaxGaps {
			unknown = append(unknown, DiffItem{Message: fmt.Sprintf("%d additional differing fields were not compared", len(gaps)-i)})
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
			item.Message = "Z3 does not support this clause construct: " + unsupported[i].Error()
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

// unchanged reports whether accept already contains a clause identical to e; if so, any input accepted by accept satisfies e.
func (d *ruleDiffer) unchanged(e *Expr) bool {
	sameInputs := slices.EqualFunc(d.accept.resolved, d.refuse.resolved, func(a, b ResolvedField) bool {
		return a.Name == b.Name && diffReadsSame(&a.Ty, &b.Ty)
	})
	if !sameInputs && diffUses(e, "consensus") {
		return false // consensus depends on an opinion's input slot index, which may shift if other fields changed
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

// diffReadsSame reports whether two types parse the same input into identical values (bounds may differ).
func diffReadsSame(a, b *RType) bool {
	if a == nil || b == nil {
		return a == b
	}
	return a.Kind == b.Kind && a.Scale == b.Scale && diffReadsSame(a.Elem, b.Elem) &&
		slices.EqualFunc(a.Fields, b.Fields, func(x, y ResolvedField) bool {
			return x.Name == y.Name && diffReadsSame(&x.Ty, &y.Ty)
		})
}

// merge returns the type schema to populate for examples: accept's fields plus fields present only in refuse.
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

// compare walks a value read by refuse, returning every place where refuse is stricter than accept,
// and links the value's symbols across both versions.
// a is its location in the example, r is its location in refuse; when refuse did not declare this location, r holds only the type.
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
				d.compare(diffElem(a, i), diffElem(r, i), "") // refuse declares elements individually; just link each element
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

// diffElem returns the reference to element i of a list; if undeclared, returns only its type.
func diffElem(list meInputRef, i int64) meInputRef {
	switch {
	case list.key != "" && list.isArray():
		return list.arrayElem(smtInt(i))
	case list.key != "" && i < meUnrolledElems(list.ty):
		return meInputRef{key: structuredElemKey(list.key, i), idx: list.idx, ty: list.ty.Elem}
	}
	return meInputRef{ty: list.ty.Elem}
}

// encode builds the Z3 problem preamble, binds each gap condition to a boolean symbol,
// and returns the symbol for each refuse clause (empty when unsupported, with the reason in unsupported).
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
		_ = meCollectDeclsAndDomain(structuredUserKey(f.Name), f.Ty, d.scales, true, decls, new([]string), nil) // declarations only
	}
	for _, c := range d.accept.clauses {
		if smt, err := meSmtClause(c.Expr, accept); err == nil {
			conds = append(conds, smt) // skip unsupported clauses here; examples are confirmed by the interpreter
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

// ask returns Z3's answer for each question: "sat" if such an input exists, "unsat" otherwise.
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

// example finds a concrete counterexample for q.item, accepting it only after interpreter confirmation.
func (d *ruleDiffer) example(q *diffQuestion) bool {
	for _, extra := range [][]string{slices.Concat(q.prefer, d.short), q.prefer, d.short, nil} {
		input := d.solve(slices.Concat(q.assume, extra), q.omit)
		// Round-trip through JSON to verify the exact printed representation
		var printed map[string]any
		raw, err := json.Marshal(input)
		if err == nil && mcpDecodeNumberJSON(raw, &printed) == nil && printed != nil && d.confirm(q, printed) {
			q.item.Example = input
			return true
		}
	}
	return false
}

// confirm runs both versions in the interpreter: accept must accept, and refuse must reject on the queried clause or field.
func (d *ruleDiffer) confirm(q *diffQuestion, input map[string]any) bool {
	env, errs := validateInputsVM(d.realAccept.resolved, input)
	if len(errs) > 0 || len(failedClausesVM(d.realAccept.clauses, env)) > 0 {
		return false
	}
	env, errs = validateInputsVM(d.realRefuse.resolved, input)
	if q.item.Field == "" {
		return len(errs) == 0 && slices.ContainsFunc(failedClausesVM(d.realRefuse.clauses, env), func(f failedClause) bool { return f.Code == q.item.Code })
	}
	for _, text := range errs { // e.g., lines[2].qty:out_of_range
		where, reason, _ := strings.Cut(text, ":")
		if reDiffIndex.ReplaceAllString(where, "[]") == q.item.Field {
			q.item.Reason = cmp.Or(q.item.Reason, reason)
			return true
		}
	}
	return false
}

var reDiffIndex = regexp.MustCompile(`\[\d+\]`)

// diffMaxValues is the maximum number of values in a single counterexample.
const diffMaxValues = 20_000

// solve queries Z3 for a concrete input, returning nil if none is found.
// It queries list lengths first, fixes them, then queries elements (repeating for nested lists).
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

// diffReader assembles a concrete input map from Z3's model values.
type diffReader struct {
	scales  *meSmtEnv
	omit    string   // field to omit
	terms   []string // SMT expressions for each read value
	values  map[string]smtSx
	lengths map[string]int64 // list lengths; -1 means not yet queried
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
				elem = min(i, meUnrolledElems(ref.ty)-1) // for lists with only the first element declared, reuse it for all items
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

// diffInt parses a Z3 integer S-expression, where negative numbers are represented as (- 5).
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

// diffNumber converts an integer scaled by 10^scale back to an exact decimal json.Number without trailing zeros.
func diffNumber(n *big.Int, scale int) json.Number {
	text := new(big.Rat).SetFrac(n, mePow10Big(scale)).FloatString(scale)
	if scale > 0 {
		text = strings.TrimRight(strings.TrimRight(text, "0"), ".")
	}
	return json.Number(text)
}

// Text formats the diff report as human-readable text, placing actionable changes first.
func (r DiffReport) Text() string {
	var sb strings.Builder
	var totals []string
	for _, group := range []struct {
		status DiffStatus
		label  string
		brief  bool // list names only on a single line
	}{
		{DiffLooser, "looser", false}, {DiffRemoved, "removed", false}, {DiffUnknown, "unknown", false},
		{DiffTighter, "tighter", false}, {DiffNotLooser, "not_looser", false}, {DiffAdded, "added", true}, {DiffSame, "same", true},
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
			looser := "accepted by new, rejected by old"
			if u.Status == DiffRemoved {
				looser = "rejected by old"
			}
			diffTextItems(&sb, u.Looser, looser)
			diffTextItems(&sb, u.Tighter, "accepted by old, rejected by new")
			diffTextItems(&sb, u.Unknown, "")
		}
		if len(names) == 0 {
			continue
		}
		if group.brief {
			fmt.Fprintf(&sb, "%s %s\n", group.label, strings.Join(names, ", "))
		}
		totals = append(totals, fmt.Sprintf("%s %d", group.label, len(names)))
	}
	if len(r.Units) == 0 {
		return "Neither spec contains any units.\n"
	}
	fmt.Fprintf(&sb, "\nTotal %d units: %s\n", len(r.Units), strings.Join(totals, ", "))
	return sb.String()
}

// diffTextWidth is the maximum number of characters shown for an example in text output.
const diffTextWidth = 400

// diffReasonText maps validation error reasons to plain-English labels; unlisted reasons default to type mismatch.
var diffReasonText = map[string]string{
	"missing": "missing", "out_of_range": "out of range", "bad_precision": "too many decimal places",
	"bad_length": "invalid length", "not_in_enum": "not in enum", "not_integer": "not an integer",
}

func diffTextItems(sb *strings.Builder, items []DiffItem, result string) {
	for _, item := range items {
		name, about := item.Code, strings.Join(strings.Fields(item.Note), " ")
		if item.Field != "" {
			name = "field " + item.Field
		}
		if item.Reason != "" {
			about = cmp.Or(diffReasonText[item.Reason], "type mismatch")
		}
		if about != "" {
			name += " (" + about + ")"
		}
		if item.Message != "" {
			fmt.Fprintf(sb, "  %s\n", strings.TrimPrefix(name+": "+item.Message, ": "))
			continue
		}
		var example bytes.Buffer
		enc := json.NewEncoder(&example)
		enc.SetEscapeHTML(false)
		_ = enc.Encode(item.Example)
		text := strings.TrimSpace(example.String())
		if utf8.RuneCountInString(text) > diffTextWidth {
			text = string([]rune(text)[:diffTextWidth]) + "... (use --json for the full example)"
		}
		fmt.Fprintf(sb, "  %s\n    %s: %s\n", name, result, text)
	}
}
