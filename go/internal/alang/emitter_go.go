package alang

import (
	"fmt"
	"strconv"
	"strings"
)

func goExpr(e *Expr) string {
	switch e.Kind {
	case ExprInt:
		return fmt.Sprintf("int64(%d)", e.Int)
	case ExprDec:
		v := int64(0)
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			v = e.Ty.Min
		}
		return fmt.Sprintf("int64(%d)", v)
	case ExprStr:
		return jsonQ(e.Str)
	case ExprBool:
		if e.Bool {
			return "true"
		}
		return "false"
	case ExprVar:
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return "_dec_" + e.Name
		}
		return "in." + pascal(e.Name)
	case ExprCall:
		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = goExpr(arg)
		}
		switch e.Op {
		case "=":
			return "(" + a[0] + " == " + a[1] + ")"
		case "!=":
			return "(" + a[0] + " != " + a[1] + ")"
		case "<", "<=", ">", ">=", "+", "-":
			return "(" + a[0] + " " + e.Op + " " + a[1] + ")"
		case "len":
			return "int64(utf8.RuneCountInString(" + a[0] + "))"
		case "trim":
			return "strings.TrimSpace(" + a[0] + ")"
		case "upper":
			return "strings.ToUpper(" + a[0] + ")"
		case "lower":
			return "strings.ToLower(" + a[0] + ")"
		case "if":
			// 透過泛型 inline helper 避免匿名函式重複
			return fmt.Sprintf("alangIf(%s, %s, %s)", a[0], a[1], a[2])
		case "and":
			return "(" + strings.Join(a, " && ") + ")"
		case "or":
			return "(" + strings.Join(a, " || ") + ")"
		case "not":
			return "(!" + a[0] + ")"
		case "implies":
			return "(!" + a[0] + " || " + a[1] + ")"
		case "date":
			return a[0]
		case "date_diff":
			return "dateDiff(" + a[0] + ", " + a[1] + ")"
		case "in":
			if len(a) == 2 {
				return "(" + a[0] + " == " + a[1] + ")"
			}
			checks := make([]string, len(a)-1)
			for i := 1; i < len(a); i++ {
				checks[i-1] = "(" + a[0] + " == " + a[i] + ")"
			}
			return "(" + strings.Join(checks, " || ") + ")"
		case "min":
			return "min(" + a[0] + ", " + a[1] + ")"
		case "max":
			return "max(" + a[0] + ", " + a[1] + ")"
		case "abs":
			return "alangAbs(" + a[0] + ")"
		}
	}
	return "false"
}

func goType(ty RType) string {
	switch ty.Kind {
	case TyInt:
		return "int64"
	case TyDecimal, TyDecLit:
		return "float64"
	case TyBool:
		return "bool"
	default:
		return "string"
	}
}

func goTypeChecks(varExpr, fieldName string, ty RType, errPrefix string, captureDec bool) []string {
	push := func(r string) string { return "errors = append(errors, " + jsonQ(errPrefix+fieldName+":"+r) + ")" }
	switch ty.Kind {
	case TyInt:
		return []string{fmt.Sprintf("if %s < %d || %s > %d { %s }", varExpr, ty.Min, varExpr, ty.Max, push("out_of_range"))}
	case TyDecimal:
		scVar, errVar := "_sc_"+fieldName, "_scErr_"+fieldName
		if errPrefix != "" {
			scVar, errVar = "_outSc_"+fieldName, "_outScErr_"+fieldName
		}
		lines := []string{
			fmt.Sprintf("if %s, %s := toDecimal(%s, %d); %s != \"\" {", scVar, errVar, varExpr, ty.Scale, errVar),
			fmt.Sprintf("\terrors = append(errors, %s+%s)", jsonQ(errPrefix+fieldName+":"), errVar),
			fmt.Sprintf("} else if %s < %d || %s > %d {", scVar, ty.Min, scVar, ty.Max),
			"\t" + push("out_of_range"),
		}
		if captureDec {
			lines = append(lines, "} else {", fmt.Sprintf("\t_dec_%s = %s", fieldName, scVar))
		}
		lines = append(lines, "}")
		return lines
	case TyStr:
		return []string{fmt.Sprintf("if rLen := int64(utf8.RuneCountInString(%s)); rLen < %d || rLen > %d { %s }", varExpr, ty.Min, ty.Max, push("bad_length"))}
	case TyDate:
		return []string{"if !isIsoDate(" + varExpr + ") { " + push("bad_date") + " }"}
	case TyEnum:
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = varExpr + " == " + jsonQ(v)
		}
		return []string{"if !(" + strings.Join(parts, " || ") + ") { " + push("not_in_enum") + " }"}
	}
	return nil
}

func usesExprOp(e *Expr, opSet map[string]bool) bool {
	if e == nil || e.Kind != ExprCall {
		return false
	}
	if opSet[e.Op] {
		return true
	}
	for _, a := range e.Args {
		if usesExprOp(a, opSet) {
			return true
		}
	}
	return false
}

func EmitGo(ast ProgramAst, sourceName, pkgName string) string {
	if pkgName == "" {
		pkgName = "alangspec"
	}
	// 精確計算需要的標準庫 import（Go 不允許任何未使用的 import）
	needDate := false
	needDateDiff := false
	needAbs := false
	needStrLen := false
	needStrings := false
	needIf := false
	needMath := usesDecimalAst(ast)
	needSlices := len(ast.Flows) > 0

	scanTy := func(ty RType) {
		if ty.Kind == TyDate {
			needDate = true
		}
		if ty.Kind == TyStr {
			needStrLen = true
		}
	}
	scanExpr := func(e *Expr) {
		if usesExprOp(e, map[string]bool{"len": true}) {
			needStrLen = true
		}
		if usesExprOp(e, map[string]bool{"trim": true, "upper": true, "lower": true}) {
			needStrings = true
		}
		if usesExprOp(e, map[string]bool{"if": true}) {
			needIf = true
		}
		if usesExprOp(e, map[string]bool{"date_diff": true}) {
			needDate = true
			needDateDiff = true
		}
		if usesExprOp(e, map[string]bool{"abs": true}) {
			needAbs = true
		}
	}
	for _, r := range ast.Rules {
		for _, f := range r.Resolved {
			scanTy(f.Ty)
		}
		for _, req := range r.Requires {
			scanExpr(req.Expr)
		}
	}
	for _, tr := range ast.Transforms {
		for _, f := range tr.ResolvedInputs {
			scanTy(f.Ty)
		}
		for _, f := range tr.ResolvedOutputs {
			scanTy(f.Ty)
		}
		for _, req := range tr.Requires {
			scanExpr(req.Expr)
		}
		for _, em := range tr.Emits {
			scanExpr(em.Expr)
		}
	}
	for _, flow := range ast.Flows {
		for _, e := range flow.Edges {
			if len(e.RequiresRules) > 0 {
				needDate = needDate || false
			}
		}
	}

	var imports []string
	if needMath {
		imports = append(imports, `"math"`)
	}
	if needSlices {
		imports = append(imports, `"slices"`)
	}
	if needStrings {
		imports = append(imports, `"strings"`)
	}
	if needDate {
		imports = append(imports, `"time"`)
	}
	if needStrLen {
		imports = append(imports, `"unicode/utf8"`)
	}

	modNote := ""
	if ast.Module != "" {
		modNote = "（module " + ast.Module + "）"
	}
	out := []string{
		"// Code generated by alang. DO NOT EDIT.",
		"// 來源：" + sourceName + modNote,
		"package " + pkgName,
		"",
	}
	if len(imports) > 0 {
		out = append(out, "import (")
		for _, imp := range imports {
			out = append(out, "\t"+imp)
		}
		out = append(out, ")", "")
	}
	if needDate {
		out = append(out,
			"func isIsoDate(v string) bool {",
			"\tif len(v) != 10 { return false }",
			"\t_, err := time.Parse(\"2006-01-02\", v)",
			"\treturn err == nil",
			"}",
			"",
		)
	}
	if needDateDiff {
		out = append(out,
			"func dateDiff(a, b string) int64 {",
			"\tta, _ := time.Parse(\"2006-01-02\", a)",
			"\ttb, _ := time.Parse(\"2006-01-02\", b)",
			"\treturn (ta.Unix() - tb.Unix()) / 86400",
			"}",
			"",
		)
	}
	if needAbs {
		out = append(out,
			"func alangAbs(v int64) int64 {",
			"\tif v < 0 { return -v }",
			"\treturn v",
			"}",
			"",
		)
	}
	if needIf {
		out = append(out,
			"func alangIf[T any](cond bool, a, b T) T {",
			"\tif cond { return a }",
			"\treturn b",
			"}",
			"",
		)
	}
	if needMath {
		out = append(out,
			"func toDecimal(value float64, scale int) (int64, string) {",
			"\tif math.IsNaN(value) || math.IsInf(value, 0) { return 0, \"not_number\" }",
			"\tmult := math.Pow10(scale)",
			"\traw := value * mult",
			"\trounded := math.Round(raw)",
			"\tif math.IsNaN(raw) || math.IsInf(raw, 0) || math.Abs(raw-rounded) > 1e-4 { return 0, \"bad_precision\" }",
			"\treturn int64(rounded), \"\"",
			"}",
			"",
			"func fromDecimal(scaled int64, scale int) float64 {",
			"\treturn float64(scaled) / math.Pow10(scale)",
			"}",
			"",
		)
	}
	if len(ast.Rules) > 0 {
		out = append(out,
			"type RuleResult struct {",
			"\tOk     bool",
			"\tErrors []string",
			"}",
		)
	}

	for _, rule := range ast.Rules {
		P := pascal(rule.Name)
		out = append(out, "", "// ---------- rule "+rule.Name+" ----------", "type "+P+"Input struct {")
		for _, f := range rule.Resolved {
			out = append(out, "\t"+pascal(f.Name)+" "+goType(f.Ty))
		}
		out = append(out, "}", "", "func Check"+P+"(in "+P+"Input) RuleResult {", "\tvar errors []string")
		for _, f := range rule.Resolved {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "\tvar _dec_"+f.Name+" int64")
			}
		}
		for _, f := range rule.Resolved {
			for _, l := range goTypeChecks("in."+pascal(f.Name), f.Name, f.Ty, "", true) {
				out = append(out, "\t"+l)
			}
		}
		out = append(out, "\tif len(errors) > 0 { return RuleResult{Ok: false, Errors: errors} }")
		for _, req := range rule.Requires {
			out = append(out, "\tif !("+goExpr(req.Expr)+") { errors = append(errors, "+jsonQ(req.Code)+") }")
		}
		out = append(out, "\tif len(errors) > 0 { return RuleResult{Ok: false, Errors: errors} }", "\treturn RuleResult{Ok: true}", "}")
	}

	for _, tr := range ast.Transforms {
		P := pascal(tr.Name)
		out = append(out, "", "// ---------- transform "+tr.Name+" ----------", "type "+P+"Input struct {")
		for _, f := range tr.ResolvedInputs {
			out = append(out, "\t"+pascal(f.Name)+" "+goType(f.Ty))
		}
		out = append(out, "}", "", "type "+P+"Output struct {")
		for _, f := range tr.ResolvedOutputs {
			out = append(out, "\t"+pascal(f.Name)+" "+goType(f.Ty))
		}
		out = append(out, "}", "",
			"type "+P+"Result struct {", "\tOk     bool", "\tValue  "+P+"Output", "\tErrors []string", "}", "",
			"func Transform"+P+"(in "+P+"Input) "+P+"Result {", "\tvar errors []string")
		for _, f := range tr.ResolvedInputs {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "\tvar _dec_"+f.Name+" int64")
			}
		}
		for _, f := range tr.ResolvedInputs {
			for _, l := range goTypeChecks("in."+pascal(f.Name), f.Name, f.Ty, "", true) {
				out = append(out, "\t"+l)
			}
		}
		out = append(out, "\tif len(errors) > 0 { return "+P+"Result{Ok: false, Errors: errors} }")
		for _, req := range tr.Requires {
			out = append(out, "\tif !("+goExpr(req.Expr)+") { errors = append(errors, "+jsonQ(req.Code)+") }")
		}
		outTypes := map[string]RType{}
		for _, f := range tr.ResolvedOutputs {
			outTypes[f.Name] = f.Ty
		}
		out = append(out, "\tif len(errors) > 0 { return "+P+"Result{Ok: false, Errors: errors} }", "\tval := "+P+"Output{")
		for _, em := range tr.Emits {
			body := goExpr(em.Expr)
			if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
				body = fmt.Sprintf("fromDecimal(%s, %d)", body, oTy.Scale)
			}
			out = append(out, "\t\t"+pascal(em.Field)+": "+body+",")
		}
		out = append(out, "\t}")
		for _, f := range tr.ResolvedOutputs {
			for _, l := range goTypeChecks("val."+pascal(f.Name), f.Name, f.Ty, "output:", false) {
				out = append(out, "\t"+l)
			}
		}
		out = append(out, "\tif len(errors) > 0 { return "+P+"Result{Ok: false, Errors: errors} }", "\treturn "+P+"Result{Ok: true, Value: val}", "}")
	}

	ruleKind := map[string]string{}
	ruleType := map[string]string{}
	for _, r := range ast.Rules {
		ruleKind[r.Name] = "rule"
		ruleType[r.Name] = pascal(r.Name)
	}
	for _, t := range ast.Transforms {
		ruleKind[t.Name] = "transform"
		ruleType[t.Name] = pascal(t.Name)
	}

	for _, flow := range ast.Flows {
		P := pascal(flow.Name)
		U := pascal(flow.Name)
		usedSet := map[string]bool{}
		var usedRules []string
		addUsed := func(rn string) {
			if !usedSet[rn] {
				usedSet[rn] = true
				usedRules = append(usedRules, rn)
			}
		}
		for _, e := range flow.Edges {
			for _, rn := range e.RequiresRules {
				addUsed(rn)
			}
		}
		for _, rr := range flow.RequireRules {
			addUsed(rr.Rule)
		}

		out = append(out, "", "// ---------- flow "+flow.Name+" ----------",
			"type "+P+"HistoryItem struct {", "\tFrom    string", "\tTo      string", "\tAction  string", "\tEffects []string", "}", "",
			"type "+P+"Context struct {",
			"\tState       string",
			"\tPassedGates []string",
			"\tPassedRules []string",
			"\tLoopCounts  map[string]int",
			"\tHistory     []"+P+"HistoryItem",
			"}", "",
			"type "+P+"StepResult struct {",
			"\tOk         bool",
			"\tCtx        "+P+"Context",
			"\tEffects    []string",
			"\tError      string",
			"\tRuleErrors []string",
			"}", "",
			"type "+P+"Edge struct {",
			"\tFrom          string",
			"\tTo            string",
			"\tAction        string",
			"\tPasses        []string",
			"\tClearsGates   []string",
			"\tClearsRules   []string",
			"\tEffects       []string",
			"\tRequiresRules []string",
			"\tUsesBudgets   []string",
			"\tHasMaxLoops   bool",
			"\tMaxLoops      int",
			"}", "",
			"var alang"+U+"Edges = []"+P+"Edge{")
		for _, e := range flow.Edges {
			hasMax := "false"
			maxVal := "0"
			if e.MaxLoops != nil {
				hasMax = "true"
				maxVal = strconv.FormatInt(*e.MaxLoops, 10)
			}
			out = append(out, fmt.Sprintf("\t{From: %s, To: %s, Action: %s, Passes: %s, ClearsGates: %s, ClearsRules: %s, Effects: %s, RequiresRules: %s, UsesBudgets: %s, HasMaxLoops: %s, MaxLoops: %s},",
				jsonQ(e.From), jsonQ(e.To), jsonQ(e.Action), goStrSlice(e.Passes), goStrSlice(e.ClearsGates), goStrSlice(e.ClearsRules), goStrSlice(e.Effects), goStrSlice(e.RequiresRules), goStrSlice(e.UsesBudgets), hasMax, maxVal))
		}
		out = append(out, "}", "")
		var budgetParts []string
		for _, b := range flow.Budgets {
			budgetParts = append(budgetParts, fmt.Sprintf("%s: %d", jsonQ(b.Name), b.Limit))
		}
		out = append(out, "var alang"+U+"Budgets = map[string]int{"+strings.Join(budgetParts, ", ")+"}")
		gatesByEff := map[string][]string{}
		for _, rg := range flow.RequireGates {
			gatesByEff[rg.Effect] = append(gatesByEff[rg.Effect], rg.Gate)
		}
		rulesByEff := map[string][]string{}
		for _, rr := range flow.RequireRules {
			rulesByEff[rr.Effect] = append(rulesByEff[rr.Effect], rr.Rule)
		}
		out = append(out, "var alang"+U+"EffectGates = "+goStrSliceMap(gatesByEff))
		out = append(out, "var alang"+U+"EffectRules = "+goStrSliceMap(rulesByEff))
		out = append(out, "var alang"+U+"RuleCheckers = map[string]func(any) (bool, []string){")
		for _, rn := range usedRules {
			k := ruleKind[rn]
			rt := ruleType[rn]
			if k == "rule" {
				out = append(out, "\t"+jsonQ(rn)+": func(v any) (bool, []string) {",
					"\t\tin, ok := v.("+rt+"Input)",
					"\t\tif !ok { return false, []string{\"invalid_rule_input_type\"} }",
					"\t\tr := Check"+rt+"(in)",
					"\t\treturn r.Ok, r.Errors",
					"\t},")
			} else if k == "transform" {
				out = append(out, "\t"+jsonQ(rn)+": func(v any) (bool, []string) {",
					"\t\tin, ok := v.("+rt+"Input)",
					"\t\tif !ok { return false, []string{\"invalid_rule_input_type\"} }",
					"\t\tr := Transform"+rt+"(in)",
					"\t\treturn r.Ok, r.Errors",
					"\t},")
			}
		}
		out = append(out, "}", "",
			"func Create"+P+"() "+P+"Context {",
			"\treturn "+P+"Context{State: "+jsonQ(flow.Start)+", LoopCounts: map[string]int{}}",
			"}", "",
			"func Step"+P+"(ctx "+P+"Context, action string, ruleInputs map[string]any) "+P+"StepResult {",
			"\tvar edge *"+P+"Edge",
			"\tfor i := range alang"+U+"Edges {",
			"\t\tif alang"+U+"Edges[i].From == ctx.State && alang"+U+"Edges[i].Action == action { edge = &alang"+U+"Edges[i]; break }",
			"\t}",
			"\tif edge == nil { return "+P+"StepResult{Ok: false, Error: \"illegal_transition\"} }",
			"\tkey := edge.From + \"->\" + edge.To + \":\" + edge.Action",
			"\tused := ctx.LoopCounts[key]",
			"\tif edge.HasMaxLoops && used >= edge.MaxLoops { return "+P+"StepResult{Ok: false, Error: \"loop_limit_exceeded\"} }",
			"\tfor _, b := range edge.UsesBudgets {",
			"\t\tif ctx.LoopCounts[\"budget:\"+b] >= alang"+U+"Budgets[b] { return "+P+"StepResult{Ok: false, Error: \"loop_limit_exceeded\"} }",
			"\t}",
			"\tfor _, rn := range edge.RequiresRules {",
			"\t\tfn := alang"+U+"RuleCheckers[rn]",
			"\t\tvar raw any",
			"\t\tif ruleInputs != nil { raw = ruleInputs[rn] }",
			"\t\tif fn == nil || raw == nil { return "+P+"StepResult{Ok: false, Error: \"rule_failed:\" + rn, RuleErrors: []string{\"missing_rule_input\"}} }",
			"\t\tif ok, errs := fn(raw); !ok { return "+P+"StepResult{Ok: false, Error: \"rule_failed:\" + rn, RuleErrors: errs} }",
			"\t}",
			"\tvar gates []string",
			"\tfor _, g := range ctx.PassedGates { if !slices.Contains(edge.ClearsGates, g) { gates = append(gates, g) } }",
			"\tfor _, g := range edge.Passes { if !slices.Contains(gates, g) { gates = append(gates, g) } }",
			"\tvar rules []string",
			"\tfor _, rn := range ctx.PassedRules { if !slices.Contains(edge.ClearsRules, rn) { rules = append(rules, rn) } }",
			"\tfor _, rn := range edge.RequiresRules { if !slices.Contains(rules, rn) { rules = append(rules, rn) } }",
			"\tfor _, eff := range edge.Effects {",
			"\t\tfor _, g := range alang"+U+"EffectGates[eff] {",
			"\t\t\tif !slices.Contains(gates, g) { return "+P+"StepResult{Ok: false, Error: \"gate_missing:\" + g} }",
			"\t\t}",
			"\t\tfor _, rn := range alang"+U+"EffectRules[eff] {",
			"\t\t\tif !slices.Contains(rules, rn) { return "+P+"StepResult{Ok: false, Error: \"rule_missing:\" + rn} }",
			"\t\t}",
			"\t}",
			"\tnextLoops := make(map[string]int, len(ctx.LoopCounts)+1+len(edge.UsesBudgets))",
			"\tfor k, v := range ctx.LoopCounts { nextLoops[k] = v }",
			"\tnextLoops[key] = used + 1",
			"\tfor _, b := range edge.UsesBudgets { nextLoops[\"budget:\"+b] = ctx.LoopCounts[\"budget:\"+b] + 1 }",
			"\thist := append(slices.Clone(ctx.History), "+P+"HistoryItem{From: edge.From, To: edge.To, Action: edge.Action, Effects: slices.Clone(edge.Effects)})",
			"\treturn "+P+"StepResult{",
			"\t\tOk: true,",
			"\t\tCtx: "+P+"Context{State: edge.To, PassedGates: gates, PassedRules: rules, LoopCounts: nextLoops, History: hist},",
			"\t\tEffects: slices.Clone(edge.Effects),",
			"\t}",
			"}")
	}

	out = append(out, "")
	return strings.Join(out, "\n")
}

func goStrSlice(items []string) string {
	if len(items) == 0 {
		return "nil"
	}
	parts := make([]string, len(items))
	for i, s := range items {
		parts[i] = jsonQ(s)
	}
	return "[]string{" + strings.Join(parts, ", ") + "}"
}

func goStrSliceMap(m map[string][]string) string {
	if len(m) == 0 {
		return "map[string][]string{}"
	}
	var parts []string
	for k, v := range m {
		parts = append(parts, jsonQ(k)+": "+goStrSlice(v))
	}
	return "map[string][]string{" + strings.Join(parts, ", ") + "}"
}
