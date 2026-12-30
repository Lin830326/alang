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
	// MaxTypeSmtLeaves caps the flattened SMT leaf count of a single type or unit input, blocking Billion Laughs (T0..T25) and 32^5 nested vec DoS while easily handling 100-field ERP schemas (R2-CORE-6 / CORE-10).
	MaxTypeSmtLeaves int64 = 8192
)

type typeCtx struct {
	decls         map[string]TypeDecl
	cache         map[string]*RType
	visiting      map[string]bool
	importAliases map[string]bool
	diags         *[]Diagnostic
}

// letFrame represents a local name visible at the current position: let bindings have a value; quantifier loop variables have no single value (val is nil).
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

// withFrame records a new local name binding.
func (e *checkEnv) withFrame(fr letFrame) []letFrame {
	return append(slices.Clone(e.letFrames), fr)
}

// quantifierElemName is not a valid identifier and will never collide with any input field name.
func quantifierElemName(name string) string { return name + "[*]" }

// wrapLetFrames preserves the meaning of target outside its original scope: let names are wrapped back around their values;
// quantifier loop variables are renamed to unique names so they cannot be mistaken for same-named input fields during proof.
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

// renameFreeVar returns the expression with free variable name renamed; returns the original node if unused.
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
			continue // inner name is a different shadowed variable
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
		return `string literal "` + t.Lit + `"`
	case TyDecLit:
		return "decimal literal " + t.Lit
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
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(int %d %d) min is greater than max", spec.Min, spec.Max), "", "error", nil))
			return nil
		}
		return &RType{Kind: TyInt, Min: spec.Min, Max: spec.Max, Epistemic: EpGrounded, smtLeaves: 1}
	case TyDecimal:
		if spec.Scale < 1 || spec.Scale > 6 {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, "(decimal ...) scale must be an integer between 1 and 6", "Use (int min max) for integers; decimal scale must be in 1..6", "error", nil))
			return nil
		}
		minVal, minErr := scaleDecimalRaw(spec.MinRaw, spec.Scale)
		maxVal, maxErr := scaleDecimalRaw(spec.MaxRaw, spec.Scale)
		if minErr != "" || maxErr != "" {
			badPrec := minErr == "precision" || maxErr == "precision"
			code := "E_TYPE_RANGE"
			msg := "(decimal ...) scaled bounds exceed safe range (+/-10^10)"
			if badPrec {
				code = "E_DECIMAL_PRECISION"
				msg = fmt.Sprintf("(decimal ...) bound fractional digits exceed scale %d", spec.Scale)
			}
			*diags = append(*diags, makeDiag(code, unit, span, msg, "", "error", nil))
			return nil
		}
		if minVal > maxVal {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(decimal %s %s %d) min is greater than max", spec.MinRaw, spec.MaxRaw, spec.Scale), "", "error", nil))
			return nil
		}
		return &RType{Kind: TyDecimal, Min: minVal, Max: maxVal, Scale: spec.Scale, Epistemic: EpGrounded, smtLeaves: 1}
	case TyStr:
		if spec.Min < 0 || spec.Min > spec.Max {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(str %d %d) invalid length range (requires 0 <= min <= max)", spec.Min, spec.Max), "", "error", nil))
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
			*diags = append(*diags, makeDiag("E_TYPE_ENUM", unit, span, "enum cannot be empty", "", "error", nil))
			return nil
		}
		seen := map[string]bool{}
		for _, v := range spec.Values {
			if seen[v] {
				*diags = append(*diags, makeDiag("E_TYPE_ENUM", unit, span, "duplicate enum member", "", "error", nil))
				return nil
			}
			seen[v] = true
		}
		return &RType{Kind: TyEnum, Values: spec.Values, Name: name, Epistemic: EpGrounded, smtLeaves: 1}
	case TyRecord:
		if len(spec.Fields) == 0 {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, span, "record must have at least one field", "", "error", nil))
			return nil
		}
		seen := map[string]bool{}
		var resolved []ResolvedField
		var totalLeaves int64
		for _, f := range spec.Fields {
			if !reIdent.MatchString(f.Name) {
				*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, f.Span, "invalid record field name "+f.Name+" (must be lowercase alphanumeric/underscore)", "", "error", nil))
				continue
			}
			if seen[f.Name] {
				*diags = append(*diags, makeDiag("E_DUPLICATE", unit, f.Span, "duplicate record field name: "+f.Name, "", "error", nil))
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
					fmt.Sprintf("flattened record type SMT leaf count exceeds limit %d (prevents exponential type DAG blowup)", MaxTypeSmtLeaves),
					"Reduce deeply nested record/vec expansions or split into smaller units", "error",
					map[string]any{"max_leaves": MaxTypeSmtLeaves}))
				return nil
			}
			totalLeaves += fl
			resolved = append(resolved, ResolvedField{Name: f.Name, Ty: *ft})
		}
		return &RType{Kind: TyRecord, Name: name, Fields: resolved, Epistemic: EpGrounded, smtLeaves: totalLeaves}
	case TyVec:
		if spec.Min < 0 || spec.Min > spec.Max || spec.Max > 1024 {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(vec ...) invalid length range (requires 0 <= min <= max <= 1024), got %d..%d", spec.Min, spec.Max), "", "error", nil))
			return nil
		}
		if spec.Elem == nil {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, span, "vec is missing element type", "", "error", nil))
			return nil
		}
		elemTy := resolveRef(*spec.Elem, "", unit, ctx)
		if elemTy == nil {
			return nil
		}
		elemLeaves := typeLeafCount(*elemTy)
		if elemLeaves > MaxTypeSmtLeaves {
			*diags = append(*diags, makeDiag("E_TYPE_EXPANSION_LIMIT", unit, span,
				fmt.Sprintf("flattened vec element type SMT leaf count exceeds limit %d", MaxTypeSmtLeaves),
				"Simplify nested element type structure", "error",
				map[string]any{"max_leaves": MaxTypeSmtLeaves}))
			return nil
		}
		vecLeaves := int64(1) // vec.len itself accounts for 1 SMT leaf node
		if spec.Max <= maxVecUnroll {
			if spec.Max > 0 && (elemLeaves > MaxTypeSmtLeaves || 1+spec.Max*elemLeaves > MaxTypeSmtLeaves) {
				*diags = append(*diags, makeDiag("E_TYPE_EXPANSION_LIMIT", unit, span,
					fmt.Sprintf("flattened nested vec SMT leaf count (1 + %d * %d) exceeds limit %d (prevents exponential expansion attack)", spec.Max, elemLeaves, MaxTypeSmtLeaves),
					"Reduce vec nesting depth or lower max length per level", "error",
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
				fmt.Sprintf("type %q not found in namespace %q", name[dot+1:], name[:dot]),
				"Verify the target module declares this type and check spelling", "error", nil))
			return nil
		}
		*ctx.diags = append(*ctx.diags, makeDiag("E_UNKNOWN_TYPE", unit, span, "undeclared type "+name, "Declare with (type "+name+" ...) first, or write an inline type", "error", nil))
		return nil
	}
	if ctx.visiting[name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_TYPE_CYCLE", unit, decl.Span, "cyclic type reference in "+name+" (unbounded recursive types are forbidden to preserve decidability)", "", "error", nil))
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

// deepEpistemic recursively computes the highest (least trusted) epistemic taint level of a composite type (record / vec) and all its inner fields/elements.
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

// cloneRTypeDeep deep-copies an RType to avoid mutating cached Fields/Elem pointers.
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

// taintRTypeDownward monotonically propagates a less-trusted outer epistemic taint downward into composite types without lowering existing less-trusted fields.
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

// promoteRTypeEpistemic promotes a type (including inner fields/elements) to at least targetLevel after passing a promote_quorum / promote_verified gate.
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

// joinRTypeEpistemic recursively merges the types and inner record field / vec element epistemic levels of both if-branches so no taint is lost.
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
		msg := "decimal literal " + expr.Str + " exceeds safe range"
		hint := ""
		if reason == "precision" {
			code = "E_DECIMAL_PRECISION"
			msg = fmt.Sprintf("decimal literal %s exceeds target decimal scale %d", expr.Str, scale)
			hint = "Reduce fractional digits or increase the decimal scale"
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
		hint := "Both operands must be int or decimal with the same scale"
		if e0 != nil && e0.Kind == ExprInt && isDecKind(t1) {
			hint = fmt.Sprintf("Cannot mix integer literal with decimal; add a decimal point (e.g. write %d.00 instead of %d)", e0.Int, e0.Int)
		} else if e1 != nil && e1.Kind == ExprInt && isDecKind(t0) {
			hint = fmt.Sprintf("Cannot mix integer literal with decimal; add a decimal point (e.g. write %d.00 instead of %d)", e1.Int, e1.Int)
		}
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span,
			"cannot mix "+typeLabel(t0)+" and "+typeLabel(t1)+" (implicit casts are forbidden)",
			hint, "error", nil))
		return nil, nil, false
	}
	if t0.Kind == TyDecimal && t1.Kind == TyDecimal {
		if t0.Scale != t1.Scale {
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span,
				fmt.Sprintf("decimal scale mismatch (scale %d vs %d; implicit casts are forbidden)", t0.Scale, t1.Scale),
				"Use the same decimal scale on both sides", "error", nil))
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

// checkVerifiedGuardReason checks whether the boolean guard of promote_verified is forged or invalid,
// returning an empty string if valid or a rejection reason code otherwise.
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
			// Forbid forging guards via (= u_bool true) / (!= u_bool false) on untrusted/claim booleans.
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

// canonicalSourcePaths tracks subjective logic evidence source paths across arbitrarily nested var / get / at / record_lit / vec_lit / if / decay / consensus / forall_vec expressions.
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
	taintHint := "Promote first using (promote_quorum val opinion min_belief max_uncertainty) or (promote_verified val cond), or mark the output as (epistemic claim)"
	if actualEp == EpGrounded {
		taintHint = fmt.Sprintf("promote_quorum can only promote data to grounded (lower than required output level %s); mark the output as (epistemic grounded) or use (promote_verified val cond) to promote to verified", targetEp.String())
	}
	*diags = append(*diags, makeDiag("E_EPISTEMIC_TAINT_VIOLATION", unit, span,
		fmt.Sprintf("emit %s has epistemic level %s, violating target output requirement (max %s)", field, actualEp.String(), targetEp.String()),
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

// checkStructuralEpistemic recursively verifies that all levels of an expression/composite type (record / vec) do not exceed the target field's declared epistemic ceiling,
// closing laundering paths that smuggle unpromoted untrusted/claim fields inside record/vec wrappers (CORE-4).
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
			hint := "Add (" + e.Name + " <type>) to (inputs ...); do not reference external variables"
			if parts := strings.SplitN(e.Name, ".", 2); len(parts) == 2 {
				if recTy, ok := env.types[parts[0]]; ok && recTy.Kind == TyRecord {
					hint = fmt.Sprintf("Dot notation is not allowed for record fields; use (get %s %s) instead", parts[0], parts[1])
				}
			}
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, e.Span,
				"variable "+e.Name+" is not in this unit's (inputs ...); each unit may only access its own declared inputs",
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

	// Local binding (let ((x val)) body): infer val first, then infer body with x bound in an extended environment.
	if e.Op == "let" {
		if !reIdent.MatchString(e.Name) || reservedWords[e.Name] {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, e.Span, "invalid let local variable name "+e.Name+" (must be lowercase alphanumeric/underscore and not a reserved word)", "", "error", nil))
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
		// If a local binding is an un-unified decimal literal (and the body does not return TyDecLit directly for outer unification), default to its own precision so target emitters get a concrete fixed-point integer value.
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

	// Bounded vector quantifiers infer the vec expression first, then infer the boolean body with the loop variable bound in an extended environment.
	if e.Op == "forall_vec" || e.Op == "exists_vec" {
		if !reIdent.MatchString(e.Name) || reservedWords[e.Name] {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, e.Span, "invalid "+e.Op+" loop variable name "+e.Name+" (must be lowercase alphanumeric/underscore and not a reserved word)", "", "error", nil))
			return nil
		}
		vecExpr := e.Args[0]
		vecTy := infer(vecExpr, env, unit, diags)
		if vecTy == nil {
			return nil
		}
		if vecTy.Kind != TyVec || vecTy.Elem == nil {
			return castErr(e.Op+" argument 2 must be vec, got "+typeLabel(*vecTy), "")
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
			return castErr(e.Op+" argument 3 (condition) must be bool, got "+typeLabel(*bodyTy), "Write an explicit boolean comparison")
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
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, e.Span, fmt.Sprintf("vec_lit element count %d exceeds limit 1024", len(e.Args)), "", "error", nil))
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
		// Preserve declared element type (for consistency after strlit/declit normalization), but write the highest actual element taint back to Elem.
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
			*diags = append(*diags, makeDiag("E_UNKNOWN_TYPE", unit, e.Span, "record_lit type "+e.Name+" must be a declared record type", "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, e.Args[i].Span, "record "+e.Name+" has no field "+fn, "", "error", nil))
				return nil
			}
			if seen[fn] {
				*diags = append(*diags, makeDiag("E_DUPLICATE", unit, e.Args[i].Span, "record_lit duplicate field "+fn, "", "error", nil))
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
				*diags = append(*diags, makeDiag("E_MISSING_OUTPUT", unit, e.Span, "record_lit "+e.Name+" is missing field "+rf.Name, "", "error", nil))
				return nil
			}
		}
		cp := cloneRTypeDeep(*recTy)
		for i := range cp.Fields {
			if af, ok := actualFields[cp.Fields[i].Name]; ok {
				cp.Fields[i].Ty = af
			}
		}
		// If the record type itself permits looser fields (Mixed), keep outer Grounded and let each field carry its own exact taint; otherwise inherit joinedEp.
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
			return castErr("at argument 1 must be vec, got "+typeLabel(a), "")
		}
		if b.Kind != TyInt {
			return castErr("at argument 2 (index) must be int, got "+typeLabel(b), "")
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
			return castErr("vec_sum can only be applied to vec, got "+typeLabel(a), "")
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
		return castErr("vec_sum element type must be int or decimal, got "+typeLabel(*a.Elem), "")

	case "vec_map_sum":
		if a.Kind != TyVec || a.Elem == nil || a.Elem.Kind != TyRecord {
			return castErr("vec_map_sum argument 1 must be a vec of records, got "+typeLabel(a), "")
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
				return castErr("vec_map_sum target field "+e.Name+" must be int or decimal, got "+typeLabel(f.Ty), "")
			}
		}
		*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, e.Span, "record "+a.Elem.Name+" has no field "+e.Name, "", "error", nil))
		return nil

	case "get":
		if a.Kind != TyRecord {
			return castErr("get can only be applied to record types, got "+typeLabel(a), "Ensure the first argument is a record variable or expression")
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
		*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, e.Span, "record "+a.Name+" has no field "+e.Name, "", "error", nil))
		return nil

	case "scale_mul":
		if a.Kind != TyInt && a.Kind != TyDecimal {
			return castErr("scale_mul argument 1 must be int or decimal, got "+typeLabel(a), "")
		}
		if e.Args[1].Kind != ExprInt || e.Args[2].Kind != ExprInt {
			*diags = append(*diags, makeDiag("E_NONLINEAR_ARITH_FORBIDDEN", unit, e.Span,
				"scale_mul numerator and denominator must be compile-time integer literals (nonlinear variable*variable arithmetic is forbidden to preserve QF_LIA decidability)",
				"Use integer constants for arguments 2 and 3, e.g. (scale_mul price 9500 10000 round_half_even)", "error", nil))
			return nil
		}
		if e.Args[2].Int <= 0 {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, e.Args[2].Span, "scale_mul denominator must be a positive integer (> 0)", "", "error", nil))
			return nil
		}
		lo, errLo := ScaleMulExactChecked(a.Min, e.Args[1].Int, e.Args[2].Int, e.RoundMode)
		hi, errHi := ScaleMulExactChecked(a.Max, e.Args[1].Int, e.Args[2].Int, e.RoundMode)
		if errLo != nil || errHi != nil {
			if a.Min == a.Max {
				*diags = append(*diags, makeDiag("E_INT64_OVERFLOW", unit, e.Span,
					fmt.Sprintf("scale_mul constant result overflows 64-bit integer range (%d * %d / %d)", a.Min, e.Args[1].Int, e.Args[2].Int),
					"Reduce the multiplier or adjust input bounds to avoid 64-bit overflow", "error", nil))
				return nil
			}
			// If symbolic endpoints may overflow int64, continue inference with saturated bounds and register a Z3 overflow proof obligation under preconditions.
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
			hint := "mul_bounded supports (int, int), (decimal, int), or (int, decimal)"
			if isDecKind(a) && isDecKind(b) {
				hint = "Multiplying two decimals involves fractional rounding; convert one to an integer ratio and use (scale_mul value num denom round_half_even)"
			}
			return castErr("mul_bounded only supports (int, int), (decimal, int), or (int, decimal), got ("+typeLabel(a)+", "+typeLabel(b)+")", hint)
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
					fmt.Sprintf("mul_bounded constant result overflows 64-bit integer range (%d * %d)", r0.Min, r1.Min),
					"Reduce the multiplier or adjust input bounds to avoid 64-bit overflow", "error", nil))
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
				return castErr(fmt.Sprintf("opinion argument %d must be int (0..1000000), got %s", i+1, typeLabel(*t)),
					"All four opinion arguments must be ppm integers in 0..1000000 with b+d+u=1000000 (e.g. write 0.7/0.2/0.1/0.5 as (opinion 700000 200000 100000 500000))")
			}
		}
		if e.Args[0].Kind == ExprInt && e.Args[1].Kind == ExprInt && e.Args[2].Kind == ExprInt && e.Args[3].Kind == ExprInt {
			ov := OpinionVal{B: e.Args[0].Int, D: e.Args[1].Int, U: e.Args[2].Int, A: e.Args[3].Int}
			if !ov.Valid() {
				*diags = append(*diags, makeDiag("E_OPINION_SIMPLEX", unit, e.Span,
					fmt.Sprintf("opinion(%d, %d, %d, %d) violates subjective logic simplex axioms (each component must be in 0..1000000 and b + d + u = 1000000)", ov.B, ov.D, ov.U, ov.A),
					"Adjust b, d, u so their sum equals 1000000", "error", nil))
				return nil
			}
		}
		e.OpinionSources = nil
		return &RType{Kind: TyOpinion, Epistemic: joinedEp}

	case "belief", "disbelief", "uncertainty", "expected_prob":
		if a.Kind != TyOpinion {
			return castErr(e.Op+" can only be applied to opinion, got "+typeLabel(a), "")
		}
		return &RType{Kind: TyInt, Min: 0, Max: OpinionScale, Epistemic: joinedEp}

	case "consensus":
		if a.Kind != TyOpinion || b.Kind != TyOpinion {
			return castErr("consensus can only fuse two opinions, got ("+typeLabel(a)+", "+typeLabel(b)+")", "")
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
				"cumulative consensus fusion on subjective opinions sharing common evidence ancestry is forbidden (Sybil echo-chamber protection): overlapping sources "+strings.Join(overlap, ", "),
				"Ensure the two opinions passed to consensus come from completely independent evidence inputs", "error",
				map[string]any{"overlapping_sources": overlap}))
			return nil
		}
		e.OpinionSources = unionSources(src0, src1)
		return &RType{Kind: TyOpinion, Epistemic: joinedEp}

	case "decay":
		if a.Kind != TyOpinion {
			return castErr("decay argument 1 must be opinion, got "+typeLabel(a), "")
		}
		if e.Args[1].Kind != ExprInt || e.Args[1].Int < 0 || e.Args[1].Int > OpinionScale {
			*diags = append(*diags, makeDiag("E_NONLINEAR_ARITH_FORBIDDEN", unit, e.Args[1].Span,
				"decay argument 2 must be an integer decay factor literal in 0..1000000 (ppm)",
				"For example, (decay op 800000) retains 80% of evidence mass and returns 20% to uncertainty u", "error", nil))
			return nil
		}
		e.OpinionSources = canonicalSourcePaths(e.Args[0], env)
		return &RType{Kind: TyOpinion, Epistemic: joinedEp}

	case "promote_quorum":
		if b.Kind != TyOpinion {
			return castErr("promote_quorum argument 2 must be opinion, got "+typeLabel(b), "")
		}
		if e.Args[2].Kind != ExprInt || e.Args[3].Kind != ExprInt ||
			e.Args[2].Int < 0 || e.Args[2].Int > OpinionScale ||
			e.Args[3].Int < 0 || e.Args[3].Int > OpinionScale {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, e.Span,
				"promote_quorum arguments 3 and 4 (min_belief, max_uncertainty) must be integer literals in 0..1000000", "", "error", nil))
			return nil
		}
		if containsLiteralOpinionEnv(e.Args[1], env.letLitOpinions) {
			*diags = append(*diags, makeDiag("E_EPISTEMIC_TAINT_VIOLATION", unit, e.Args[1].Span,
				"promote_quorum forbids using a self-constructed constant (opinion ...) as consensus evidence (prevents laundering unverified data with hardcoded high belief)",
				"Use opinion evidence supplied from external inputs or independent multi-party consensus", "error",
				map[string]any{"reason": "literal_opinion"}))
			return nil
		}
		if e.Args[1].Epistemic > EpGrounded {
			*diags = append(*diags, makeDiag("E_EPISTEMIC_TAINT_VIOLATION", unit, e.Args[1].Span,
				fmt.Sprintf("promote_quorum opinion evidence itself has epistemic level %s and cannot justify quorum promotion", e.Args[1].Epistemic.String()),
				"opinion evidence must be at least grounded", "error",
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
			return castErr("promote_verified argument 2 must be a bool verification condition, got "+typeLabel(b), "")
		}
		wrappedGuard := env.wrapLetFrames(e.Args[1])
		if reason := checkVerifiedGuardReason(wrappedGuard); reason != "" {
			*diags = append(*diags, makeDiag("E_EPISTEMIC_TAINT_VIOLATION", unit, e.Args[1].Span,
				fmt.Sprintf("promote_verified rejected invalid or forged guard (%s): constant true, tautologies, or bare untrusted/claim booleans are forbidden", reason),
				"Use concrete numeric/range/bound comparisons (e.g. (and (>= x 1) (<= x 1000))) or a grounded/verified verification flag", "error",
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
			*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, e.Span, "string literal is not a member of this enum", "Only compare against members declared in the enum", "error", nil))
			return nil
		}
		return castErr("cannot compare "+typeLabel(a)+" and "+typeLabel(b)+": implicit casts are forbidden", "Both sides must have the same type; declare the proper type at the input boundary if needed")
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
		return castErr(e.Op+" can only compare (int, int), (decimal, decimal), or (date, date), got ("+typeLabel(a)+", "+typeLabel(b)+")", "Ensure both sides are int, same-scale decimal, or date")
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
					hint := "All addition operands must be int or decimal with the same scale"
					if e.Args[i] != nil && e.Args[i].Kind == ExprInt {
						hint = fmt.Sprintf("Cannot mix integer literal with decimal; add a decimal point (e.g. write %d.00 instead of %d)", e.Args[i].Int, e.Args[i].Int)
					}
					return castErr("cannot mix decimal and "+typeLabel(*t)+" (implicit casts are forbidden)", hint)
				}
				if t.Kind == TyDecimal {
					if hasConcreteDec && t.Scale != scale {
						return castErr(fmt.Sprintf("decimal scale mismatch (scale %d vs %d; implicit casts are forbidden)", scale, t.Scale), "Use the same decimal scale for all addition operands")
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
		return castErr("+ can only be applied to (int, ...) or (decimal, ...), got ("+strings.Join(labels, ", ")+")", "Ensure all operands are int or same-scale decimal")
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
		return castErr("- can only be applied to (int, int) or (decimal, decimal), got ("+typeLabel(a)+", "+typeLabel(b)+")", "Ensure both sides are int or same-scale decimal")
	case "len":
		if a.Kind == TyStr || a.Kind == TyStrLit {
			return &RType{Kind: TyInt, Min: 0, Max: math.MaxInt64 / 2, Epistemic: joinedEp}
		}
		if a.Kind == TyVec {
			return &RType{Kind: TyInt, Min: a.Min, Max: a.Max, Epistemic: joinedEp}
		}
		return castErr("len can only be applied to str or vec, got "+typeLabel(a), "len requires a str or vec input")
	case "and", "or", "not", "implies":
		for _, t := range tys {
			if t.Kind != TyBool {
				return castErr("every argument of "+e.Op+" must be bool, got "+typeLabel(*t), "Write an explicit comparison for non-bool values, e.g. (> x 0)")
			}
		}
		return &RType{Kind: TyBool, Epistemic: joinedEp}
	case "date":
		return &RType{Kind: TyDate, Epistemic: EpAxiom}
	case "date_diff":
		if a.Kind == TyDate && b.Kind == TyDate {
			return &RType{Kind: TyInt, Min: dayMin - dayMax, Max: dayMax - dayMin, Epistemic: joinedEp}
		}
		return castErr("date_diff can only be applied to (date, date), got ("+typeLabel(a)+", "+typeLabel(b)+")", "Both arguments must be date or (date \"YYYY-MM-DD\")")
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
					return castErr("in cannot compare "+typeLabel(a)+" and "+typeLabel(item)+": implicit casts are forbidden", "All candidates in `in` must match the first argument's type")
				}
				if item.Kind == TyDecimal && item.Scale != scale {
					return castErr("in cannot compare decimals with different scales", "All candidates must have the same scale")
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
					valid = " (valid members: " + strings.Join(a.Values, ", ") + ")"
				}
				*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, e.Args[i].Span, "string literal is not a member of this enum"+valid, "Only use members declared in the enum", "error", nil))
				return nil
			}
			if r == "bad" {
				return castErr("in cannot compare "+typeLabel(a)+" and "+typeLabel(item)+": implicit casts are forbidden", "All candidates in `in` must match the first argument's type")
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
		return castErr(e.Op+" can only be applied to (int, int) or (decimal, decimal), got ("+typeLabel(a)+", "+typeLabel(b)+")", "Ensure both sides are int or same-scale decimal")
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
		return castErr("abs can only be applied to int or decimal, got "+typeLabel(a), "abs requires an int or decimal argument")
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
		return castErr(e.Op+" can only be applied to str, got "+typeLabel(a), e.Op+" requires a str argument")
	case "if":
		th := *tys[1]
		el := *tys[2]
		if a.Kind != TyBool {
			return castErr("if condition (argument 1) must be bool, got "+typeLabel(a), "Write an explicit comparison")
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
				*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, e.Span, `string "`+lit.Lit+`" is not a member of enum `+en.Name, "", "error", nil))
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
			return castErr("if branches have different types: "+typeLabel(th)+" vs "+typeLabel(el)+" (implicit casts are forbidden)", "Both branches must return the same type")
		}
		if th.Kind == TyInt {
			return &RType{Kind: TyInt, Min: min(th.Min, el.Min), Max: max(th.Max, el.Max), Epistemic: joinedEp}
		}
		if th.Kind == TyStr {
			return &RType{Kind: TyStr, Min: min(th.Min, el.Min), Max: max(th.Max, el.Max), Epistemic: joinedEp}
		}
		if th.Kind == TyEnum && !sameEnum(th, el) {
			return castErr("if branches have different enum types", "Use the same enum type in both branches")
		}
		if th.Kind == TyRecord {
			if !sameRecord(th, el) {
				return castErr("if branches have different record types", "Use the same record type in both branches")
			}
			joinedRec := joinRTypeEpistemic(th, el, e.Args[0].Epistemic)
			e.Epistemic = joinedRec.Epistemic
			return &joinedRec
		}
		if th.Kind == TyVec {
			if th.Elem == nil || el.Elem == nil || !sameStrictType(*th.Elem, *el.Elem) {
				return castErr("if branches have different vec element types", "Use vectors with the same element type in both branches")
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
			*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, f.Span, "invalid "+what+" name "+f.Name+" (must be lowercase alphanumeric/underscore and not a reserved word)", "", "error", nil))
		}
		if seen[f.Name] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, f.Span, "duplicate "+what+" name "+f.Name, "", "error", nil))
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
			// For input parameters, monotonically propagate outer less-trusted epistemic taint downward into composite fields (record/vec) so inner reads do not lose outer taint.
			if env != nil && ty.Epistemic > EpGrounded {
				tainted := taintRTypeDownward(*ty, ty.Epistemic)
				ty = &tainted
			}
			if env != nil {
				fl := typeLeafCount(*ty)
				if !leafLimitReported && (fl > MaxTypeSmtLeaves || totalLeaves+fl > MaxTypeSmtLeaves) {
					leafLimitReported = true
					*ctx.diags = append(*ctx.diags, makeDiag("E_TYPE_EXPANSION_LIMIT", unit, f.Span,
						fmt.Sprintf("total flattened SMT leaf count of unit %s inputs exceeds limit %d", unit, MaxTypeSmtLeaves),
						"Reduce composite input expansion size in a single unit or split into multiple units", "error",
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
			*diags = append(*diags, makeDiag("E_EMPTY_ERROR_CODE", unit, req.Span, "condition error code cannot be empty", "", "error", nil))
		} else if codes[req.Code] {
			*diags = append(*diags, makeDiag("E_DUPLICATE", unit, req.Span, "duplicate error code in unit: "+req.Code, "Each condition must have a unique error code", "error", nil))
		}
		codes[req.Code] = true
		reqEnv := env
		if env.scope == "require" {
			reqEnv = env.withScope("require", i)
		}
		ty := infer(req.Expr, reqEnv, unit, diags)
		if ty != nil && ty.Kind != TyBool {
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, req.Span, "condition must be bool, got "+typeLabel(*ty), "Write an explicit comparison, e.g. (> x 0)", "error", nil))
		}
		if forbidTaint && req.Expr != nil && req.Expr.Epistemic > EpGrounded {
			*diags = append(*diags, makeDiag("E_EPISTEMIC_TAINT_VIOLATION", unit, req.Span,
				fmt.Sprintf("memory invariant %s directly references an unpromoted %s epistemic expression (crystallizing speculation/hallucination into core memory is forbidden)", req.Code, req.Expr.Epistemic.String()),
				"Promote the value first via (promote_quorum ...) or (promote_verified ...)", "error",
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
				"emit "+field+` value "`+expr.Str+`" is not a member of enum `+name,
				"Valid members: "+strings.Join(targetEnum.Values, ", "), "error", nil))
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
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, cond.Span, "if condition (argument 1) must be bool, got "+typeLabel(*condTy), "Write an explicit comparison", "error", nil))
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
		"emit "+field+" type mismatch: expected "+typeLabel(targetEnum)+", got "+typeLabel(*actual)+" (implicit casts are forbidden)", "", "error", nil))
	return false
}

func checkEmitExpr(expr *Expr, actual, target RType, span Span, field, unit string, diags *[]Diagnostic) {
	if actual.Kind == TyStrLit {
		if target.Kind == TyStr {
			return
		}
		if target.Kind == TyEnum {
			if !slices.Contains(target.Values, actual.Lit) {
				*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, span, "emit "+field+` value "`+actual.Lit+`" is not a member of this enum`, "", "error", nil))
			}
			return
		}
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" expects "+typeLabel(target)+", cannot pass string literal (implicit casts are forbidden)", "", "error", nil))
		return
	}
	if actual.Kind == TyDecLit {
		if target.Kind == TyDecimal {
			stampDecLit(expr, target.Scale, unit, diags)
			return
		}
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" expects "+typeLabel(target)+", cannot pass decimal literal (implicit casts are forbidden)", "", "error", nil))
		return
	}
	if actual.Kind == TyVec && target.Kind == TyVec {
		if actual.Elem == nil || target.Elem == nil || !sameStrictType(*actual.Elem, *target.Elem) {
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" vector element type mismatch: expected "+typeLabel(target)+", got "+typeLabel(actual)+" (implicit casts are forbidden)", "", "error", nil))
			return
		}
		if actual.Min < target.Min || actual.Max > target.Max {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span,
				fmt.Sprintf("emit %s vector length range %d..%d exceeds declared target range %d..%d", field, actual.Min, actual.Max, target.Min, target.Max),
				"Adjust vector length range or element count to match the target declaration", "error", nil))
			return
		}
		return
	}
	if !sameStrictType(actual, target) {
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" type mismatch: expected "+typeLabel(target)+", got "+typeLabel(actual)+" (implicit casts are forbidden)", "", "error", nil))
	}
}

func checkRule(rule *RuleDecl, ctx *typeCtx, seen map[string]bool) {
	unit := rule.Name
	if !isAllowedDeclIdent(rule.Name, rule.SourceFile) {
		*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, rule.Span, "rule name must be lowercase alphanumeric/underscore starting with a letter", "", "error", nil))
	}
	if seen[rule.Name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, rule.Span, "duplicate rule / transform / memory name "+rule.Name, "", "error", nil))
	}
	seen[rule.Name] = true
	var proms []PromotionObligation
	var idxBounds []IndexBoundObligation
	var scaleOvfs []ScaleMulOverflowObligation
	env := &checkEnv{types: map[string]RType{}, bad: map[string]bool{}, ctx: ctx, promotions: &proms, indexBounds: &idxBounds, scaleMulOverflows: &scaleOvfs, scope: "require", requireIdx: -1}
	rule.Resolved = checkFieldList(rule.Inputs, "input", unit, ctx, env)
	checkRequiresList(rule.Requires, unit, env, ctx.diags, false)
	rule.Promotions = proms
	rule.IndexBounds = idxBounds
	rule.ScaleMulOverflows = scaleOvfs
}

func checkMemory(mem *MemoryDecl, ctx *typeCtx, seen map[string]bool) {
	unit := mem.Name
	if !isAllowedDeclIdent(mem.Name, mem.SourceFile) {
		*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, mem.Span, "memory name must be lowercase alphanumeric/underscore starting with a letter", "", "error", nil))
	}
	if seen[mem.Name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, mem.Span, "duplicate rule / transform / memory name "+mem.Name, "", "error", nil))
	}
	seen[mem.Name] = true
	if mem.Epoch < 0 {
		*ctx.diags = append(*ctx.diags, makeDiag("E_TYPE_RANGE", unit, mem.Span, "memory epoch must be an integer >= 0", "", "error", nil))
	}
	if mem.Evolution != "tighten" && mem.Evolution != "relax" && mem.Evolution != "invariant" {
		*ctx.diags = append(*ctx.diags, makeDiag("E_SYNTAX", unit, mem.Span, "memory evolution must be tighten, relax, or invariant", "", "error", nil))
	}
	var proms []PromotionObligation
	var idxBounds []IndexBoundObligation
	var scaleOvfs []ScaleMulOverflowObligation
	env := &checkEnv{types: map[string]RType{}, bad: map[string]bool{}, ctx: ctx, promotions: &proms, indexBounds: &idxBounds, scaleMulOverflows: &scaleOvfs, scope: "require", requireIdx: -1}
	mem.Resolved = checkFieldList(mem.Inputs, "input", unit, ctx, env)
	checkRequiresList(mem.Invariants, unit, env, ctx.diags, true)
	mem.Promotions = proms
	mem.IndexBounds = idxBounds
	mem.ScaleMulOverflows = scaleOvfs
}

func checkTransform(tr *TransformDecl, ctx *typeCtx, seen map[string]bool) {
	unit := tr.Name
	if !isAllowedDeclIdent(tr.Name, tr.SourceFile) {
		*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, tr.Span, "transform name must be lowercase alphanumeric/underscore starting with a letter", "", "error", nil))
	}
	if seen[tr.Name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, tr.Span, "duplicate rule / transform / memory name "+tr.Name, "", "error", nil))
	}
	seen[tr.Name] = true
	var proms []PromotionObligation
	var idxBounds []IndexBoundObligation
	var scaleOvfs []ScaleMulOverflowObligation
	env := &checkEnv{types: map[string]RType{}, bad: map[string]bool{}, ctx: ctx, promotions: &proms, indexBounds: &idxBounds, scaleMulOverflows: &scaleOvfs, scope: "require", requireIdx: -1}
	tr.ResolvedInputs = checkFieldList(tr.Inputs, "input", unit, ctx, env)
	tr.ResolvedOutputs = checkFieldList(tr.Outputs, "output", unit, ctx, nil)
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
				*ctx.diags = append(*ctx.diags, makeDiag("E_ISOLATION_VIOLATION", unit, em.Span, "emit field "+em.Field+" is not declared in this transform's (outputs ...)", "", "error", nil))
			}
			continue
		}
		if emitted[em.Field] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, em.Span, "output field "+em.Field+" emitted more than once", "", "error", nil))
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
		// Epistemic taint check (including recursive record/vec structural checks): unpromoted claim/untrusted values cannot flow directly or through composites into higher-trust output fields.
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
			*ctx.diags = append(*ctx.diags, makeDiag("E_MISSING_OUTPUT", unit, tr.Span, "output field "+o.Name+" has no corresponding (emit "+o.Name+" ...)", "Add (emit "+o.Name+" <expr>)", "error", nil))
		}
	}

	// Check ensures postconditions (can access both inputs and outputs).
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
		*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, flow.Span, "flow name must be lowercase alphanumeric/underscore starting with a letter", "", "error", nil))
	}
	if seen[flow.Name] {
		*diags = append(*diags, makeDiag("E_DUPLICATE", unit, flow.Span, "duplicate flow name "+flow.Name, "", "error", nil))
	}
	seen[flow.Name] = true

	dupCheck := func(names []string, what string) map[string]bool {
		set := map[string]bool{}
		for _, n := range names {
			if !reIdent.MatchString(n) {
				*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, flow.Span, "invalid "+what+" name "+n+" (must be lowercase alphanumeric/underscore)", "", "error", nil))
			}
			if set[n] {
				sp, ok := flow.StateSpans[n]
				if !ok {
					sp = flow.Span
				}
				*diags = append(*diags, makeDiag("E_DUPLICATE", unit, sp, "duplicate "+what+" "+n, "", "error", nil))
			}
			set[n] = true
		}
		return set
	}

	states := dupCheck(flow.States, "state")
	effects := dupCheck(flow.Effects, "effect")
	gates := dupCheck(flow.Gates, "gate")
	budgets := map[string]int64{}
	for _, b := range flow.Budgets {
		if !reIdent.MatchString(b.Name) {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, b.Span, "invalid budget name "+b.Name+" (must be lowercase alphanumeric/underscore)", "", "error", nil))
		}
		if _, dup := budgets[b.Name]; dup {
			*diags = append(*diags, makeDiag("E_DUPLICATE", unit, b.Span, "duplicate budget "+b.Name, "", "error", nil))
		}
		if b.Limit < 1 {
			*diags = append(*diags, makeDiag("E_BAD_MAX_LOOPS", unit, b.Span, "budget "+b.Name+" limit must be an integer >= 1", "", "error", nil))
		}
		budgets[b.Name] = b.Limit
	}
	if len(flow.States) == 0 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, flow.Span, "states cannot be empty", "", "error", nil))
	}
	if flow.Start != "" && !states[flow.Start] {
		*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, flow.Span, "start state "+flow.Start+" is not in states", "", "error", nil))
	}
	for _, e := range flow.Ends {
		if !states[e] {
			*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, flow.Span, "ends state "+e+" is not in states", "", "error", nil))
		}
	}
	for _, rg := range flow.RequireGates {
		if !effects[rg.Effect] {
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, rg.Span, "require_gate effect "+rg.Effect+" is not declared in this flow's (effects ...)", "Add (effects ... "+rg.Effect+") to the flow", "error", nil))
		}
		if !gates[rg.Gate] {
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, rg.Span, "require_gate gate "+rg.Gate+" is not declared in this flow's (gates ...)", "Add (gates ... "+rg.Gate+") to the flow", "error", nil))
		}
	}
	unknownRuleDiag := func(rn string, span Span, ctxLabel string) Diagnostic {
		if dot := strings.IndexByte(rn, '.'); dot > 0 && importAliases[rn[:dot]] {
			return makeDiag("E_IMPORT_SYMBOL_NOT_FOUND", unit, span,
				fmt.Sprintf("%s: rule/memory %q not found in namespace %q", ctxLabel, rn[dot+1:], rn[:dot]),
				"Verify the target module declares this rule/memory and check spelling", "error", nil)
		}
		return makeDiag("E_UNKNOWN_RULE", unit, span, ctxLabel+" references unknown rule/memory "+rn+" in this file", "Declare (rule "+rn+" ...) / (memory "+rn+" ...) or (transform "+rn+" ...) in the same file", "error", nil)
	}
	for _, rr := range flow.RequireRules {
		if !effects[rr.Effect] {
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, rr.Span, "require_rule effect "+rr.Effect+" is not declared in this flow's (effects ...)", "Add (effects ... "+rr.Effect+") to the flow", "error", nil))
		}
		if !knownRules[rr.Rule] {
			*diags = append(*diags, unknownRuleDiag(rr.Rule, rr.Span, "require_rule"))
		}
	}
	keys := map[string]bool{}
	for _, edge := range flow.Edges {
		if !states[edge.From] {
			*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, edge.Span, "edge source state "+edge.From+" is not in states", "", "error", nil))
		}
		if !states[edge.To] {
			*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, edge.Span, "edge target state "+edge.To+" is not in states", "", "error", nil))
		}
		for _, g := range edge.Passes {
			if !gates[g] {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "passes gate "+g+" is not declared in this flow's (gates ...)", "Add (gates ... "+g+") to the flow", "error", nil))
			}
		}
		for _, g := range edge.ClearsGates {
			if !gates[g] {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "clears_gates gate "+g+" is not declared in this flow's (gates ...)", "Add (gates ... "+g+") to the flow", "error", nil))
			}
		}
		for _, rn := range edge.ClearsRules {
			if !knownRules[rn] {
				*diags = append(*diags, unknownRuleDiag(rn, edge.Span, "clears_rules"))
			}
		}
		for _, ef := range edge.Effects {
			if !effects[ef] {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "effects effect "+ef+" is not declared in this flow's (effects ...)", "Add (effects ... "+ef+") to the flow", "error", nil))
			}
		}
		for _, rn := range edge.RequiresRules {
			if !knownRules[rn] {
				*diags = append(*diags, unknownRuleDiag(rn, edge.Span, "requires_rule"))
			}
		}
		for _, b := range edge.UsesBudgets {
			if _, ok := budgets[b]; !ok {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "uses_budget budget "+b+" is not declared in this flow's (budget "+b+" N)", "Add (budget "+b+" <count>) to the flow", "error", nil))
			}
		}
		if edge.MaxLoops != nil && *edge.MaxLoops < 1 {
			*diags = append(*diags, makeDiag("E_BAD_MAX_LOOPS", unit, edge.Span, "max_loops must be an integer >= 1", "", "error", nil))
		}
		if strings.TrimSpace(edge.Action) == "" {
			*diags = append(*diags, makeDiag("E_SYNTAX", unit, edge.Span, "edge action cannot be empty", "Provide a non-empty action name, e.g. (action \"submit\")", "error", nil))
		}
		key := edge.From + "\x00" + edge.Action
		if keys[key] {
			*diags = append(*diags, makeDiag("E_NONDETERMINISTIC_EDGE", unit, edge.Span, `state `+edge.From+` already has action "`+edge.Action+`"; an action cannot have two outgoing edges`, "Use a different action name", "error", nil))
		}
		keys[key] = true
	}
}

func checkProtocol(proto *ProtocolDecl, ctx *typeCtx, seen, knownRules map[string]bool) {
	unit := proto.Name
	diags := ctx.diags
	if !isAllowedDeclIdent(proto.Name, proto.SourceFile) {
		*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, proto.Span, "protocol name must be lowercase alphanumeric/underscore", "", "error", nil))
	}
	if seen[proto.Name] {
		*diags = append(*diags, makeDiag("E_DUPLICATE", unit, proto.Span, "duplicate protocol name "+proto.Name, "", "error", nil))
	}
	seen[proto.Name] = true

	roles := map[string]bool{}
	for _, r := range proto.Roles {
		if !reIdent.MatchString(r) {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, proto.Span, "invalid role name "+r, "", "error", nil))
		}
		if roles[r] {
			*diags = append(*diags, makeDiag("E_DUPLICATE", unit, proto.Span, "duplicate role "+r, "", "error", nil))
		}
		roles[r] = true
	}
	if len(roles) < 2 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, proto.Span, "protocol requires at least 2 roles", "", "error", nil))
	}

	budgets := map[string]int64{}
	for _, b := range proto.Budgets {
		if !reIdent.MatchString(b.Name) {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, b.Span, "invalid protocol budget name "+b.Name+" (must be lowercase alphanumeric/underscore)", "", "error", nil))
		}
		if _, dup := budgets[b.Name]; dup {
			*diags = append(*diags, makeDiag("E_DUPLICATE", unit, b.Span, "duplicate protocol budget "+b.Name, "Each budget name must be unique within a protocol", "error", nil))
		}
		if b.Limit < 1 {
			*diags = append(*diags, makeDiag("E_BAD_MAX_LOOPS", unit, b.Span, "protocol budget "+b.Name+" must be >= 1", "", "error", nil))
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
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, n.Span, "step is missing an identifier ID", "", "error", nil))
				} else {
					if !reIdent.MatchString(n.ID) {
						*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, n.Span, "invalid step ID "+n.ID+" (must be lowercase alphanumeric/underscore)", "", "error", nil))
					}
					if allStepIDs[n.ID] {
						*diags = append(*diags, makeDiag("E_DUPLICATE", unit, n.Span, "duplicate step ID "+n.ID, "", "error", nil))
					} else {
						allStepIDs[n.ID] = true
						curVisible[n.ID] = true
					}
				}
				if n.MsgName == "" {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, n.Span, "step "+n.ID+" is missing a message name", "", "error", nil))
				} else if !reTypeName.MatchString(n.MsgName) {
					*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, n.Span, "step "+n.ID+" message name "+n.MsgName+" is invalid (alphanumeric/underscore starting with a letter)", "", "error", nil))
				}
				if !roles[n.From] {
					*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, n.Span, "step "+n.ID+" sender role "+n.From+" is not in (roles ...)", "", "error", nil))
				}
				if !roles[n.To] {
					*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, n.Span, "step "+n.ID+" receiver role "+n.To+" is not in (roles ...)", "", "error", nil))
				}
				if n.From != "" && n.From == n.To {
					*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span, "step "+n.ID+" from and to cannot be the same role", "", "error", nil))
				}
				// MPST causal realizability check
				if i == 0 && requiredStarter != "" && n.From != requiredStarter {
					*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span,
						fmt.Sprintf("first step of a choice (at %s) branch must be sent by %s, but step %s is sent by %s (causes distributed deadlock)", requiredStarter, requiredStarter, n.ID, n.From),
						"Change (from ...) of this branch's first step to "+requiredStarter, "error", nil))
				} else if curHasPrev && !curInformed[n.From] {
					*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span,
						fmt.Sprintf("step %s is initiated by role %s, which did not participate in the previous step and cannot know when to trigger (unprojectable MPST / deadlock)", n.ID, n.From),
						"Have a role from the previous step send a notification to "+n.From+" first", "error", nil))
				}
				if n.PayloadType.IsNamed || n.PayloadType.Spec.Kind != "" {
					n.ResolvedPayload = resolveRef(n.PayloadType, "", unit, ctx)
				}
				for _, rn := range n.RequiresRules {
					if !knownRules[rn] {
						if dot := strings.IndexByte(rn, '.'); dot > 0 && ctx.importAliases[rn[:dot]] {
							*diags = append(*diags, makeDiag("E_IMPORT_SYMBOL_NOT_FOUND", unit, n.Span,
								fmt.Sprintf("step %s: rule/memory %q not found in namespace %q", n.ID, rn[dot+1:], rn[:dot]), "", "error", nil))
						} else {
							*diags = append(*diags, makeDiag("E_UNKNOWN_RULE", unit, n.Span, "step "+n.ID+" references unknown rule/memory "+rn, "", "error", nil))
						}
					}
				}
				// Only participants of this step (from or to) naturally know it has completed.
				curInformed = map[string]bool{n.From: true, n.To: true}
				curHasPrev = true

			case "choice":
				if !roles[n.AtRole] {
					*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, n.Span, "choice decider role "+n.AtRole+" is not in (roles ...)", "", "error", nil))
				} else if curHasPrev && !curInformed[n.AtRole] {
					*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span,
						"choice decider role "+n.AtRole+" did not participate in the previous step and cannot decide the branch", "", "error", nil))
				}
				if len(n.Branches) < 2 {
					*diags = append(*diags, makeDiag("E_SYNTAX", unit, n.Span, "choice requires at least 2 (branch ...) clauses", "", "error", nil))
				}
				bNames := map[string]bool{}
				var termBranchEnds []map[string]bool
				for bi := range n.Branches {
					br := &n.Branches[bi]
					if !reIdent.MatchString(br.Name) {
						*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, br.Span, "invalid choice branch name "+br.Name+" (must be lowercase alphanumeric/underscore)", "", "error", nil))
					}
					if bNames[br.Name] {
						*diags = append(*diags, makeDiag("E_DUPLICATE", unit, br.Span, "duplicate branch name "+br.Name+" in choice", "", "error", nil))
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
					// After choice, only roles that know the state across all non-loop_to branches can safely initiate subsequent steps.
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
							"loop_to target "+n.LoopTarget+" is in another choice branch; cross-branch jump escape is forbidden",
							"loop_to may only jump back to a step ID declared in the same branch or an enclosing ancestor path", "error", nil))
					} else {
						*diags = append(*diags, makeDiag("E_PROTOCOL_CAUSAL_GAP", unit, n.Span, "loop_to target "+n.LoopTarget+" has not been declared in any prior step", "", "error", nil))
					}
				}
				if len(n.UsesBudgets) == 0 {
					*diags = append(*diags, makeDiag("E_PROTOCOL_UNBOUNDED_LOOP", unit, n.Span,
						"loop_to "+n.LoopTarget+" is missing (uses_budget <name>), which would cause an unbounded agent negotiation loop",
						"Declare (budget max_turns N) in the protocol and add (uses_budget max_turns) to loop_to", "error", nil))
				}
				for _, b := range n.UsesBudgets {
					if _, ok := budgets[b]; !ok {
						*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, n.Span, "loop_to uses undeclared budget "+b, "", "error", nil))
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
		diags = append(diags, makeDiag("E_BAD_IDENTIFIER", "module", Span{Line: 1, Col: 1}, "module name cannot contain newlines or control characters", "Remove newlines and invisible control characters from the module string", "error", nil))
	}
	ctx := &typeCtx{decls: map[string]TypeDecl{}, cache: map[string]*RType{}, visiting: map[string]bool{}, importAliases: ast.ImportAliases, diags: &diags}

	for _, decl := range ast.Types {
		start := len(diags)
		if !isAllowedTypeDeclName(decl.Name, decl.SourceFile) || reservedTypes[decl.Name] {
			diags = append(diags, makeDiag("E_BAD_IDENTIFIER", decl.Name, decl.Span, "invalid type name "+decl.Name+" (must be alphanumeric/underscore and not a reserved built-in type)", "", "error", nil))
		}
		if _, dup := ctx.decls[decl.Name]; dup {
			diags = append(diags, makeDiag("E_DUPLICATE", decl.Name, decl.Span, "duplicate type name "+decl.Name, "", "error", nil))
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
