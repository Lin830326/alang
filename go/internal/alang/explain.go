package alang

import (
	"encoding/json"
	"fmt"
	"math"
	"sort"
	"strconv"
	"strings"
)

// explainEscapeFences escapes Markdown code fences (``` and ~~~) to prevent spec strings from escaping and injecting top-level directives (EMIT-8).
func explainEscapeFences(s string) string {
	for strings.Contains(s, "```") {
		s = strings.ReplaceAll(s, "```", "\\`\\`\\`")
	}
	for strings.Contains(s, "~~~") {
		s = strings.ReplaceAll(s, "~~~", "\\~\\~\\~")
	}
	return s
}

// explainSanitizeInline sanitizes single-line Markdown dynamic fields by stripping newlines and escaping code fences.
func explainSanitizeInline(s string) string {
	s = strings.ReplaceAll(s, "\r\n", " ")
	s = strings.ReplaceAll(s, "\r", " ")
	s = strings.ReplaceAll(s, "\n", " ")
	s = strings.ReplaceAll(s, "\u2028", " ")
	s = strings.ReplaceAll(s, "\u2029", " ")
	return explainEscapeFences(s)
}

func explainEscCell(s string) string {
	s = explainSanitizeInline(s)
	s = strings.ReplaceAll(s, "|", `\|`)
	return s
}

func explainFormatType(ty RType) string {
	var base string
	switch ty.Kind {
	case TyInt:
		if ty.Min <= math.MinInt64/4 && ty.Max >= math.MaxInt64/4 {
			base = "integer"
		} else {
			base = fmt.Sprintf("integer (%d .. %d)", ty.Min, ty.Max)
		}
	case TyDecimal:
		div := float64(pow10(ty.Scale))
		base = fmt.Sprintf("decimal (%s .. %s, scale %d)",
			strconv.FormatFloat(float64(ty.Min)/div, 'f', -1, 64),
			strconv.FormatFloat(float64(ty.Max)/div, 'f', -1, 64),
			ty.Scale)
	case TyStr:
		base = fmt.Sprintf("string (length %d .. %d)", ty.Min, ty.Max)
	case TyBool:
		base = "boolean (true / false)"
	case TyDate:
		base = "date (YYYY-MM-DD)"
	case TyEnum:
		prefix := ""
		if ty.Name != "" {
			prefix = ty.Name + ": "
		}
		base = prefix + "enum (" + strings.Join(ty.Values, " / ") + ")"
	case TyStrLit:
		base = "string " + jsonQ(ty.Lit)
	case TyDecLit:
		base = "decimal " + ty.Lit
	case TyOpinion:
		base = "subjective logic opinion (b, d, u, a in [0..1000000], b+d+u=1000000)"
	case TyRecord:
		parts := make([]string, len(ty.Fields))
		for i, f := range ty.Fields {
			parts[i] = f.Name + ": " + explainFormatType(f.Ty)
		}
		prefix := "record"
		if ty.Name != "" {
			prefix = "record " + ty.Name
		}
		base = prefix + " { " + strings.Join(parts, "; ") + " }"
	case TyVec:
		elem := "any"
		if ty.Elem != nil {
			elem = explainFormatType(*ty.Elem)
		}
		base = fmt.Sprintf("bounded vector vec<%s> (length %d .. %d)", elem, ty.Min, ty.Max)
	default:
		base = string(ty.Kind)
	}
	if ty.ExplicitEpistemic {
		base += " [epistemic: " + ty.Epistemic.String() + "]"
	}
	return base
}

func explainFormatTypeRef(ref TypeRef) string {
	if ref.IsNamed {
		res := "alias -> `" + ref.Name + "`"
		if ref.ExplicitEpistemic {
			res += " [epistemic: " + ref.Epistemic.String() + "]"
		}
		return res
	}
	s := ref.Spec
	switch s.Kind {
	case TyInt:
		return explainFormatType(RType{Kind: TyInt, Min: s.Min, Max: s.Max, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic})
	case TyDecimal:
		res := fmt.Sprintf("decimal (%s .. %s, scale %d)", s.MinRaw, s.MaxRaw, s.Scale)
		if ref.ExplicitEpistemic {
			res += " [epistemic: " + ref.Epistemic.String() + "]"
		}
		return res
	case TyStr:
		return explainFormatType(RType{Kind: TyStr, Min: s.Min, Max: s.Max, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic})
	case TyBool:
		return explainFormatType(RType{Kind: TyBool, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic})
	case TyDate:
		return explainFormatType(RType{Kind: TyDate, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic})
	case TyOpinion:
		return explainFormatType(RType{Kind: TyOpinion, Epistemic: ref.Epistemic, ExplicitEpistemic: ref.ExplicitEpistemic})
	case TyEnum:
		return "enum (" + strings.Join(s.Values, " / ") + ")"
	case TyRecord:
		parts := make([]string, len(s.Fields))
		for i, f := range s.Fields {
			parts[i] = f.Name + ": " + explainFormatTypeRef(f.Type)
		}
		return "record { " + strings.Join(parts, "; ") + " }"
	case TyVec:
		elem := "any"
		if s.Elem != nil {
			elem = explainFormatTypeRef(*s.Elem)
		}
		return fmt.Sprintf("bounded vector vec<%s> (length %d .. %d)", elem, s.Min, s.Max)
	default:
		return string(s.Kind)
	}
}

func explainFormatExpr(e *Expr, wrapComplex bool) string {
	if e == nil {
		return ""
	}
	wrap := func(s string) string {
		if wrapComplex {
			return "(" + s + ")"
		}
		return s
	}
	switch e.Kind {
	case ExprInt:
		return fmt.Sprintf("%d", e.Int)
	case ExprDec:
		return e.Str
	case ExprStr:
		return jsonQ(e.Str)
	case ExprBool:
		if e.Bool {
			return "true"
		}
		return "false"
	case ExprVar:
		return e.Name
	case ExprCall:
		switch e.Op {
		case "=":
			return wrap(explainFormatExpr(e.Args[0], false) + " = " + explainFormatExpr(e.Args[1], false))
		case "!=":
			return wrap(explainFormatExpr(e.Args[0], false) + " != " + explainFormatExpr(e.Args[1], false))
		case "<":
			return wrap(explainFormatExpr(e.Args[0], false) + " < " + explainFormatExpr(e.Args[1], false))
		case "<=":
			return wrap(explainFormatExpr(e.Args[0], false) + " <= " + explainFormatExpr(e.Args[1], false))
		case ">":
			return wrap(explainFormatExpr(e.Args[0], false) + " > " + explainFormatExpr(e.Args[1], false))
		case ">=":
			return wrap(explainFormatExpr(e.Args[0], false) + " >= " + explainFormatExpr(e.Args[1], false))
		case "+":
			parts := make([]string, len(e.Args))
			for i, a := range e.Args {
				parts[i] = explainFormatExpr(a, true)
			}
			return wrap(strings.Join(parts, " + "))
		case "-":
			return wrap(explainFormatExpr(e.Args[0], true) + " - " + explainFormatExpr(e.Args[1], true))
		case "mul_bounded":
			return wrap(explainFormatExpr(e.Args[0], true) + " * " + explainFormatExpr(e.Args[1], true))
		case "let":
			return fmt.Sprintf("let %s = %s in %s", e.Name, explainFormatExpr(e.Args[0], false), explainFormatExpr(e.Args[1], false))
		case "and":
			parts := make([]string, len(e.Args))
			for i, a := range e.Args {
				parts[i] = explainFormatExpr(a, true)
			}
			return wrap(strings.Join(parts, " AND "))
		case "or":
			parts := make([]string, len(e.Args))
			for i, a := range e.Args {
				parts[i] = explainFormatExpr(a, true)
			}
			return wrap(strings.Join(parts, " OR "))
		case "not":
			return "NOT " + explainFormatExpr(e.Args[0], true)
		case "implies":
			return wrap("if " + explainFormatExpr(e.Args[0], true) + " then " + explainFormatExpr(e.Args[1], true))
		case "if":
			return wrap("if " + explainFormatExpr(e.Args[0], false) + " then " + explainFormatExpr(e.Args[1], false) + " else " + explainFormatExpr(e.Args[2], false))
		case "len":
			return "len(" + explainFormatExpr(e.Args[0], false) + ")"
		case "trim":
			return "trim(" + explainFormatExpr(e.Args[0], false) + ")"
		case "upper":
			return "upper(" + explainFormatExpr(e.Args[0], false) + ")"
		case "lower":
			return "lower(" + explainFormatExpr(e.Args[0], false) + ")"
		case "date":
			if e.Args[0].Kind == ExprStr {
				return e.Args[0].Str
			}
			return "date(" + explainFormatExpr(e.Args[0], false) + ")"
		case "date_diff":
			return "date_diff(" + explainFormatExpr(e.Args[0], false) + ", " + explainFormatExpr(e.Args[1], false) + ")"
		case "in":
			items := make([]string, len(e.Args)-1)
			for i := 1; i < len(e.Args); i++ {
				items[i-1] = explainFormatExpr(e.Args[i], false)
			}
			return wrap(explainFormatExpr(e.Args[0], false) + " in {" + strings.Join(items, ", ") + "}")
		case "min":
			return "min(" + explainFormatExpr(e.Args[0], false) + ", " + explainFormatExpr(e.Args[1], false) + ")"
		case "max":
			return "max(" + explainFormatExpr(e.Args[0], false) + ", " + explainFormatExpr(e.Args[1], false) + ")"
		case "abs":
			return "abs(" + explainFormatExpr(e.Args[0], false) + ")"
		case "get":
			return explainFormatExpr(e.Args[0], false) + "." + e.Name
		case "record_lit":
			parts := make([]string, len(e.FieldNames))
			for i, fn := range e.FieldNames {
				parts[i] = fn + "=" + explainFormatExpr(e.Args[i], false)
			}
			return e.Name + "{" + strings.Join(parts, ", ") + "}"
		case "scale_mul":
			return fmt.Sprintf("scale_mul(%s * %s / %s, %s)",
				explainFormatExpr(e.Args[0], false),
				explainFormatExpr(e.Args[1], false),
				explainFormatExpr(e.Args[2], false),
				e.RoundMode)
		case "opinion":
			return fmt.Sprintf("opinion(b=%s, d=%s, u=%s, a=%s)",
				explainFormatExpr(e.Args[0], false),
				explainFormatExpr(e.Args[1], false),
				explainFormatExpr(e.Args[2], false),
				explainFormatExpr(e.Args[3], false))
		case "belief":
			return "belief(" + explainFormatExpr(e.Args[0], false) + ")"
		case "disbelief":
			return "disbelief(" + explainFormatExpr(e.Args[0], false) + ")"
		case "uncertainty":
			return "uncertainty(" + explainFormatExpr(e.Args[0], false) + ")"
		case "expected_prob":
			return "expected_prob(" + explainFormatExpr(e.Args[0], false) + ")"
		case "decay":
			return "decay(" + explainFormatExpr(e.Args[0], false) + ", " + explainFormatExpr(e.Args[1], false) + ")"
		case "consensus":
			return "consensus(" + explainFormatExpr(e.Args[0], false) + " (+) " + explainFormatExpr(e.Args[1], false) + ")"
		case "promote_quorum":
			return fmt.Sprintf("promote_quorum(%s; opinion=%s, b>=%s, u<=%s)",
				explainFormatExpr(e.Args[0], false),
				explainFormatExpr(e.Args[1], false),
				explainFormatExpr(e.Args[2], false),
				explainFormatExpr(e.Args[3], false))
		case "promote_verified":
			return fmt.Sprintf("promote_verified(%s; cond=%s)",
				explainFormatExpr(e.Args[0], false),
				explainFormatExpr(e.Args[1], false))
		case "vec_lit":
			parts := make([]string, len(e.Args))
			for i, a := range e.Args {
				parts[i] = explainFormatExpr(a, false)
			}
			return "[" + strings.Join(parts, ", ") + "]"
		case "at":
			return explainFormatExpr(e.Args[0], true) + "[" + explainFormatExpr(e.Args[1], false) + "]"
		case "vec_sum":
			return "sum(" + explainFormatExpr(e.Args[0], false) + ")"
		case "vec_map_sum":
			return "sum(" + explainFormatExpr(e.Args[0], false) + "." + e.Name + ")"
		case "forall_vec":
			return wrap("forall " + e.Name + " in " + explainFormatExpr(e.Args[0], false) + ": " + explainFormatExpr(e.Args[1], true))
		case "exists_vec":
			return wrap("exists " + e.Name + " in " + explainFormatExpr(e.Args[0], false) + ": " + explainFormatExpr(e.Args[1], true))
		}
	}
	return ""
}

func explainFormatInputs(vals map[string]any) string {
	if vals == nil {
		return "(none)"
	}
	if len(vals) == 0 {
		return "(no inputs)"
	}
	keys := make([]string, 0, len(vals))
	for k := range vals {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, 0, len(keys))
	for _, k := range keys {
		b, _ := json.Marshal(vals[k])
		parts = append(parts, "`"+explainEscCell(k+"="+string(b))+"`")
	}
	return strings.Join(parts, ", ")
}

func explainFormatProperty(p string) string {
	if p == "all_requires_satisfiable" {
		return "All rule conditions are jointly satisfiable (no contradiction)"
	}
	if p == "no_dead_requires" {
		return "No dead or redundant conditions (every clause enforces an independent constraint)"
	}
	if strings.HasPrefix(p, "output_within_bounds:") {
		field := strings.TrimPrefix(p, "output_within_bounds:")
		return "Output field `" + field + "` is mathematically proven to stay within its declared bounds"
	}
	if strings.HasPrefix(p, "postcondition_proven:") || strings.HasPrefix(p, "postcondition_verified:") {
		code := strings.TrimPrefix(strings.TrimPrefix(p, "postcondition_proven:"), "postcondition_verified:")
		return "Postcondition `" + code + "` is mathematically proven for all valid inputs"
	}
	if strings.HasPrefix(p, "epistemic_promotion_proven:") || strings.HasPrefix(p, "promotion_verified:") {
		kind := strings.TrimPrefix(strings.TrimPrefix(p, "epistemic_promotion_proven:"), "promotion_verified:")
		return "Epistemic promotion gate (`" + kind + "`) is formally proven by Z3"
	}
	if p == "index_in_bounds" || strings.HasPrefix(p, "index_in_bounds:") {
		return "All vector index accesses (at ...) are mathematically proven in-bounds (0 <= idx < len(vec)) by Z3"
	}
	return p
}

func explainClauseLine(req RequireClause) string {
	line := "- " + explainSanitizeInline(explainFormatExpr(req.Expr, false)) + " (on violation: `" + explainSanitizeInline(req.Code) + "`)"
	if req.Note != "" {
		line += " — " + explainSanitizeInline(req.Note)
	}
	if req.Author != "" {
		line += " [authorized by: `" + explainSanitizeInline(req.Author) + "`]"
	}
	return line
}

func explainProofBlock(requires []RequireClause, proof *RuleProof, out *[]string) {
	if proof == nil {
		return
	}
	if len(proof.ProvenProperties) > 0 {
		*out = append(*out, "**Formal Verification Results (Z3)**", "")
		for _, prop := range proof.ProvenProperties {
			*out = append(*out, "- ✅ "+explainFormatProperty(prop))
		}
		*out = append(*out, "")
	}
	hasCex := false
	for _, req := range requires {
		if _, ok := proof.RequireCounterexamples[req.Code]; ok {
			hasCex = true
			break
		}
	}
	if proof.Witness != nil || hasCex {
		*out = append(*out, "**Z3 Verification Examples (for Business / PM Review)**", "", "| Scenario | Expected Outcome | Concrete Input Example |", "| --- | --- | --- |")
		if proof.Witness != nil {
			*out = append(*out, "| Valid case (satisfies all rules) | ✅ Should pass | "+explainFormatInputs(proof.Witness)+" |")
		}
		for _, req := range requires {
			if cex, ok := proof.RequireCounterexamples[req.Code]; ok {
				*out = append(*out, "| Violates `"+explainEscCell(req.Code)+"` | ❌ Should reject (`"+explainEscCell(req.Code)+"`) | "+explainFormatInputs(cex)+" |")
			}
		}
		*out = append(*out, "")
	}
}

func explainUnitSection(
	name, kindLabel string,
	inputs []ResolvedField,
	requires []RequireClause,
	outputs []ResolvedField,
	emits []EmitClause,
	ensures []RequireClause,
	proof *RuleProof,
	out *[]string,
) {
	*out = append(*out, "### "+kindLabel+" `"+name+"`", "", "**Input Fields**", "")
	if len(inputs) == 0 {
		*out = append(*out, "- (no input fields)")
	} else {
		*out = append(*out, "| Field | Type & Valid Range |", "| --- | --- |")
		for _, f := range inputs {
			*out = append(*out, "| `"+explainEscCell(f.Name)+"` | "+explainEscCell(explainFormatType(f.Ty))+" |")
		}
	}
	*out = append(*out, "", "**Required Business Rules**", "")
	if len(requires) == 0 {
		*out = append(*out, "- (no additional preconditions)")
	} else {
		for _, req := range requires {
			*out = append(*out, explainClauseLine(req))
		}
	}
	*out = append(*out, "")

	if len(outputs) > 0 {
		emitByField := map[string]*Expr{}
		for _, em := range emits {
			emitByField[em.Field] = em.Expr
		}
		*out = append(*out, "**Output Fields & Formulas**", "", "| Output Field | Type & Valid Range | Formula / Decision Logic |", "| --- | --- | --- |")
		for _, f := range outputs {
			formula := "—"
			if ex, ok := emitByField[f.Name]; ok {
				formula = explainFormatExpr(ex, false)
			}
			*out = append(*out, "| `"+explainEscCell(f.Name)+"` | "+explainEscCell(explainFormatType(f.Ty))+" | "+explainEscCell(formula)+" |")
		}
		*out = append(*out, "")
	}

	if len(ensures) > 0 {
		*out = append(*out, "**Output Postconditions (Ensures)**", "")
		for _, ens := range ensures {
			*out = append(*out, explainClauseLine(ens))
		}
		*out = append(*out, "")
	}

	explainProofBlock(requires, proof, out)
}

func explainMemorySection(mem MemoryDecl, proof *RuleProof, out *[]string) {
	*out = append(*out,
		"### Memory `"+explainSanitizeInline(mem.Name)+"`", "",
		fmt.Sprintf("- **Epoch**: `%d`", mem.Epoch),
		"- **Parent Hash**: `"+explainSanitizeInline(mem.ParentHash)+"`",
		"- **Evolution Policy**: `"+explainSanitizeInline(mem.Evolution)+"`",
		"",
		"**Input Fields**", "",
	)
	if len(mem.Resolved) == 0 {
		*out = append(*out, "- (no input fields)")
	} else {
		*out = append(*out, "| Field | Type & Valid Range |", "| --- | --- |")
		for _, f := range mem.Resolved {
			*out = append(*out, "| `"+explainEscCell(f.Name)+"` | "+explainEscCell(explainFormatType(f.Ty))+" |")
		}
	}
	*out = append(*out, "", "**Crystallized Invariants (and Provenance)**", "")
	if len(mem.Invariants) == 0 {
		*out = append(*out, "- (no invariants)")
	} else {
		for _, inv := range mem.Invariants {
			*out = append(*out, explainClauseLine(inv))
		}
	}
	*out = append(*out, "")
	explainProofBlock(mem.Invariants, proof, out)
}

func explainFlowSection(flow FlowDecl, out *[]string) {
	wrapList := func(items []string, empty string) string {
		if len(items) == 0 {
			return empty
		}
		parts := make([]string, len(items))
		for i, item := range items {
			parts[i] = "`" + item + "`"
		}
		return strings.Join(parts, ", ")
	}

	formatGates := func(gates []string, principals map[string]string) string {
		if len(gates) == 0 {
			return "(none)"
		}
		parts := make([]string, len(gates))
		for i, g := range gates {
			pr := principals[g]
			if pr != "" && pr != "any" {
				parts[i] = "`" + g + "` (principal: `" + pr + "`)"
			} else {
				parts[i] = "`" + g + "`"
			}
		}
		return strings.Join(parts, ", ")
	}

	*out = append(*out,
		"### Flow `"+flow.Name+"`", "",
		"- **Start State**: `"+flow.Start+"`",
		"- **End States**: "+wrapList(flow.Ends, "(none)"),
		"- **Declared Effects**: "+wrapList(flow.Effects, "(none)"),
		"- **Human / Safety Gates**: "+formatGates(flow.Gates, flow.GatePrincipals),
		"",
		"**Safety Guarantees (Static Graph Proof)**", "",
		"- ✅ All states are reachable from the start state with no dead-ends or orphan states, and every cycle has a bounded loop limit.",
	)

	var boundGates []string
	for _, g := range flow.Gates {
		pr := flow.GatePrincipals[g]
		if pr != "" && pr != "any" {
			boundGates = append(boundGates, "`"+g+"` -> `"+pr+"`")
		}
	}
	if len(boundGates) > 0 {
		*out = append(*out, "- 🔐 Principal-Bound Gates: "+strings.Join(boundGates, ", ")+" (only the authorized principal may sign to pass).")
	}

	gatesByEffect := map[string][]string{}
	rulesByEffect := map[string][]string{}
	var guardedOrder []string
	seenEff := map[string]bool{}
	addEff := func(eff string) {
		if !seenEff[eff] {
			seenEff[eff] = true
			guardedOrder = append(guardedOrder, eff)
		}
	}
	for _, rg := range flow.RequireGates {
		gatesByEffect[rg.Effect] = append(gatesByEffect[rg.Effect], rg.Gate)
		addEff(rg.Effect)
	}
	for _, rr := range flow.RequireRules {
		rulesByEffect[rr.Effect] = append(rulesByEffect[rr.Effect], rr.Rule)
		addEff(rr.Effect)
	}
	for _, eff := range guardedOrder {
		var parts []string
		if gs := gatesByEffect[eff]; len(gs) > 0 {
			parts = append(parts, "gates "+formatGates(gs, flow.GatePrincipals))
		}
		if rs := rulesByEffect[eff]; len(rs) > 0 {
			parts = append(parts, "rules "+wrapList(rs, ""))
		}
		*out = append(*out, "- 🛡️ Before triggering effect `"+eff+"`, every execution path must satisfy: "+strings.Join(parts, " AND ")+".")
	}

	*out = append(*out, "", "**State Transition Table**", "",
		"| Source State | Action | Target State | Required Rules | Passed Gates | Effects | Loop Limit / Modifiers |",
		"| --- | --- | --- | --- | --- | --- | --- |")
	fmtCellList := func(items []string) string {
		if len(items) == 0 {
			return "—"
		}
		parts := make([]string, len(items))
		for i, x := range items {
			parts[i] = "`" + explainEscCell(x) + "`"
		}
		return strings.Join(parts, ", ")
	}
	fmtPassList := func(items []string) string {
		if len(items) == 0 {
			return "—"
		}
		parts := make([]string, len(items))
		for i, x := range items {
			pr := flow.GatePrincipals[x]
			if pr != "" && pr != "any" {
				parts[i] = "`" + explainEscCell(x) + "` (" + pr + ")"
			} else {
				parts[i] = "`" + explainEscCell(x) + "`"
			}
		}
		return strings.Join(parts, ", ")
	}
	for _, e := range flow.Edges {
		var maxParts []string
		if e.MaxLoops != nil {
			maxParts = append(maxParts, fmt.Sprintf("%d times", *e.MaxLoops))
		}
		if len(e.UsesBudgets) > 0 {
			maxParts = append(maxParts, "budget "+fmtCellList(e.UsesBudgets))
		}
		if len(e.ClearsGates) > 0 {
			maxParts = append(maxParts, "clears gates "+fmtCellList(e.ClearsGates))
		}
		if len(e.ClearsRules) > 0 {
			maxParts = append(maxParts, "clears rules "+fmtCellList(e.ClearsRules))
		}
		maxL := "—"
		if len(maxParts) > 0 {
			maxL = strings.Join(maxParts, "; ")
		}
		*out = append(*out, fmt.Sprintf("| `%s` | `%s` | `%s` | %s | %s | %s | %s |",
			explainEscCell(e.From), explainEscCell(e.Action), explainEscCell(e.To),
			fmtCellList(e.RequiresRules), fmtPassList(e.Passes), fmtCellList(e.Effects), maxL))
	}
	*out = append(*out, "")

	mmd := explainEscapeFences(strings.TrimSpace(EmitMermaid(ProgramAst{Flows: []FlowDecl{flow}})))
	if mmd != "" {
		*out = append(*out, "```mermaid", mmd, "```", "")
	}
}

// EmitProtocolMermaid renders a multi-party session protocol (ProtocolDecl) as a Mermaid sequenceDiagram.
func EmitProtocolMermaid(proto ProtocolDecl) string {
	var out []string
	out = append(out, "sequenceDiagram")
	for _, r := range proto.Roles {
		out = append(out, "  participant "+r)
	}
	firstRole, lastRole := "", ""
	if len(proto.Roles) > 0 {
		firstRole = proto.Roles[0]
		lastRole = proto.Roles[len(proto.Roles)-1]
	}
	var walk func(nodes []ProtoNode, indent string)
	walk = func(nodes []ProtoNode, indent string) {
		for _, n := range nodes {
			switch n.Kind {
			case "step":
				payload := explainSanitizeInline(formatTypeRefSExpr(n.PayloadType))
				label := n.ID + ": " + n.MsgName
				if payload != "" {
					label += " (" + payload + ")"
				}
				if len(n.RequiresRules) > 0 {
					label += " [rule: " + strings.Join(n.RequiresRules, ",") + "]"
				}
				out = append(out, fmt.Sprintf("%s%s->>%s: %s", indent, n.From, n.To, label))
			case "choice":
				for i, br := range n.Branches {
					kw := "else"
					if i == 0 {
						kw = "alt"
					}
					out = append(out, fmt.Sprintf("%s%s %s: %s", indent, kw, n.AtRole, br.Name))
					walk(br.Nodes, indent+"  ")
				}
				out = append(out, indent+"end")
			case "loop_to":
				budgets := strings.Join(n.UsesBudgets, ", ")
				out = append(out, fmt.Sprintf("%sloop back to %s [budget: %s]", indent, n.LoopTarget, budgets))
				if firstRole != "" && lastRole != "" {
					out = append(out, fmt.Sprintf("%s  Note over %s,%s: Loop back to step %s (budget: %s)", indent, firstRole, lastRole, n.LoopTarget, budgets))
				}
				out = append(out, indent+"end")
			}
		}
	}
	walk(proto.Nodes, "  ")
	return strings.Join(out, "\n")
}

func explainProtocolSection(proto ProtocolDecl, out *[]string) {
	roleParts := make([]string, len(proto.Roles))
	for i, r := range proto.Roles {
		roleParts[i] = "`" + r + "`"
	}
	*out = append(*out,
		"### Protocol `"+proto.Name+"`", "",
		"- **Roles**: "+strings.Join(roleParts, ", "),
	)
	if len(proto.Budgets) > 0 {
		bParts := make([]string, len(proto.Budgets))
		for i, b := range proto.Budgets {
			bParts[i] = fmt.Sprintf("`%s` (limit %d)", b.Name, b.Limit)
		}
		*out = append(*out, "- **Negotiation Budgets**: "+strings.Join(bParts, ", "))
	}
	if proto.DeadlineMs > 0 {
		*out = append(*out, fmt.Sprintf("- **Timeout (deadline_ms)**: `%d ms`", proto.DeadlineMs))
	}
	*out = append(*out,
		"- **Safety Guarantee**: ✅ Passed MPST causal realizability check (deadlock-free) and bounded-loop verification.",
		"",
		"```mermaid",
		explainEscapeFences(EmitProtocolMermaid(proto)),
		"```",
		"",
	)
}

// EmitExplain translates a verified AST and its Z3 proofs into a human-readable Markdown acceptance specification.
func EmitExplain(res CompileResult, sourceName string) string {
	ast := res.Ast
	safeSource := explainSanitizeInline(sourceName)
	safeModule := explainSanitizeInline(ast.Module)
	title := safeSource
	if safeModule != "" {
		title = safeModule
	}
	proofMap := make(map[string]*RuleProof, len(res.Proofs))
	for i := range res.Proofs {
		p := &res.Proofs[i]
		proofMap[p.Unit] = p
	}

	z3Badge := "⚪ Static and graph checks passed (add `--z3` to generate concrete verification examples)"
	if res.Summary.Z3 == "ok" {
		z3Badge = "✅ Passed Z3 formal verification (with generated example table)"
	}
	modNote := ""
	if safeModule != "" {
		modNote = " (module `" + safeModule + "`)"
	}

	stats := fmt.Sprintf("%d rules, %d transforms, %d flows", len(ast.Rules), len(ast.Transforms), len(ast.Flows))
	if len(ast.Memories) > 0 {
		stats += fmt.Sprintf(", %d memories", len(ast.Memories))
	}
	if len(ast.Protocols) > 0 {
		stats += fmt.Sprintf(", %d protocols", len(ast.Protocols))
	}

	out := []string{
		"# Specification Acceptance Guide: " + title, "",
		"- **Source**: `" + safeSource + "`" + modNote,
		"- **Units**: " + stats,
		"- **Verification Status**: " + z3Badge,
	}
	if len(ast.Imports) > 0 {
		impParts := make([]string, len(ast.Imports))
		for i, imp := range ast.Imports {
			safeImpPath := explainSanitizeInline(imp.Path)
			if imp.PinSHA256 != "" {
				impParts[i] = fmt.Sprintf("`%s` (SHA-256: `%s...`)", safeImpPath, explainSanitizeInline(imp.PinSHA256[:min(12, len(imp.PinSHA256))]))
			} else {
				impParts[i] = "`" + safeImpPath + "`"
			}
		}
		out = append(out, "- **Imported Modules**: "+strings.Join(impParts, ", "))
	}
	out = append(out, "")

	secIdx := 1
	if len(ast.Types) > 0 {
		out = append(out, fmt.Sprintf("## %d. Shared Types & Domain Definitions", secIdx), "", "| Type Name | Definition & Valid Range |", "| --- | --- |")
		secIdx++
		for _, t := range ast.Types {
			out = append(out, "| `"+explainEscCell(t.Name)+"` | "+explainEscCell(explainFormatTypeRef(t.Ref))+" |")
		}
		out = append(out, "")
	}

	if len(ast.Rules) > 0 || len(ast.Transforms) > 0 {
		out = append(out, fmt.Sprintf("## %d. Business Rules & Transforms", secIdx), "")
		secIdx++
		for _, r := range ast.Rules {
			explainUnitSection(r.Name, "Rule", r.Resolved, r.Requires, nil, nil, nil, proofMap[r.Name], &out)
		}
		for _, tr := range ast.Transforms {
			explainUnitSection(tr.Name, "Transform", tr.ResolvedInputs, tr.Requires, tr.ResolvedOutputs, tr.Emits, tr.Ensures, proofMap[tr.Name], &out)
		}
	}

	if len(ast.Memories) > 0 {
		out = append(out, fmt.Sprintf("## %d. Crystallized Memories", secIdx), "")
		secIdx++
		for _, m := range ast.Memories {
			explainMemorySection(m, proofMap[m.Name], &out)
		}
	}

	if len(ast.Flows) > 0 {
		out = append(out, fmt.Sprintf("## %d. State Flows & Safety Guarantees", secIdx), "")
		secIdx++
		for _, f := range ast.Flows {
			explainFlowSection(f, &out)
		}
	}

	if len(ast.Protocols) > 0 {
		out = append(out, fmt.Sprintf("## %d. Multi-Party Session Protocols", secIdx), "")
		for _, p := range ast.Protocols {
			explainProtocolSection(p, &out)
		}
	}

	return strings.TrimRight(strings.Join(out, "\n"), "\n") + "\n"
}
