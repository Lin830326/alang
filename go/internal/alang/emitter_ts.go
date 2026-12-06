package alang

import (
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
)

func pascal(name string) string {
	var sb strings.Builder
	for _, p := range strings.Split(name, "_") {
		if p != "" {
			sb.WriteString(strings.ToUpper(p[:1]) + p[1:])
		}
	}
	return sb.String()
}

func jsonQ(v any) string {
	b, _ := json.Marshal(v)
	return string(b)
}

func tsJs(e *Expr) string {
	switch e.Kind {
	case ExprInt:
		if e.Int < 0 {
			return fmt.Sprintf("(%d)", e.Int)
		}
		return strconv.FormatInt(e.Int, 10)
	case ExprDec:
		v := int64(0)
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			v = e.Ty.Min
		}
		if v < 0 {
			return fmt.Sprintf("(%d)", v)
		}
		return strconv.FormatInt(v, 10)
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
		return "input." + e.Name
	case ExprCall:
		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = tsJs(arg)
		}
		switch e.Op {
		case "=":
			return "(" + a[0] + " === " + a[1] + ")"
		case "!=":
			return "(" + a[0] + " !== " + a[1] + ")"
		case "<", "<=", ">", ">=", "+", "-":
			return "(" + a[0] + " " + e.Op + " " + a[1] + ")"
		case "len":
			return "codePoints(" + a[0] + ")"
		case "trim":
			return "(" + a[0] + ".trim())"
		case "upper":
			return "(" + a[0] + ".toUpperCase())"
		case "lower":
			return "(" + a[0] + ".toLowerCase())"
		case "if":
			return "(" + a[0] + " ? " + a[1] + " : " + a[2] + ")"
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
				return "(" + a[0] + " === " + a[1] + ")"
			}
			checks := make([]string, len(a)-1)
			for i := 1; i < len(a); i++ {
				checks[i-1] = "(" + a[0] + " === " + a[i] + ")"
			}
			return "(" + strings.Join(checks, " || ") + ")"
		case "min":
			return "Math.min(" + a[0] + ", " + a[1] + ")"
		case "max":
			return "Math.max(" + a[0] + ", " + a[1] + ")"
		case "abs":
			return "Math.abs(" + a[0] + ")"
		}
	}
	return "false"
}

func tsType(ty RType) string {
	switch ty.Kind {
	case TyInt, TyDecimal, TyDecLit:
		return "number"
	case TyBool:
		return "boolean"
	case TyEnum:
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = jsonQ(v)
		}
		return strings.Join(parts, " | ")
	default:
		return "string"
	}
}

func tsTypeChecks(prefix, name string, ty RType, errPrefix string, captureDec bool) []string {
	v := prefix + name
	push := func(r string) string { return "errors.push(" + jsonQ(errPrefix+name+":"+r) + ");" }
	switch ty.Kind {
	case TyInt:
		return []string{
			"if (typeof " + v + " !== 'number' || !Number.isInteger(" + v + ")) " + push("not_integer"),
			fmt.Sprintf("else if (%s < %d || %s > %d) %s", v, ty.Min, v, ty.Max, push("out_of_range")),
		}
	case TyDecimal:
		resVar := "_r_" + name
		if errPrefix != "" {
			resVar = "_out_" + name
		}
		lines := []string{
			fmt.Sprintf("const %s = toDecimal(%s, %d);", resVar, v, ty.Scale),
			fmt.Sprintf("if (!%s.ok) errors.push(%s + %s.reason);", resVar, jsonQ(errPrefix+name+":"), resVar),
			fmt.Sprintf("else if (%s.scaled < %d || %s.scaled > %d) %s", resVar, ty.Min, resVar, ty.Max, push("out_of_range")),
		}
		if captureDec {
			lines = append(lines, fmt.Sprintf("else _dec_%s = %s.scaled;", name, resVar))
		}
		return lines
	case TyStr:
		return []string{
			"if (typeof " + v + " !== 'string') " + push("not_string"),
			fmt.Sprintf("else if (codePoints(%s) < %d || codePoints(%s) > %d) %s", v, ty.Min, v, ty.Max, push("bad_length")),
		}
	case TyBool:
		return []string{"if (typeof " + v + " !== 'boolean') " + push("not_boolean")}
	case TyDate:
		return []string{"if (!isIsoDate(" + v + ")) " + push("bad_date")}
	case TyEnum:
		parts := make([]string, len(ty.Values))
		for i, val := range ty.Values {
			parts[i] = jsonQ(val)
		}
		return []string{"if (![" + strings.Join(parts, ", ") + "].includes(" + v + " as string)) " + push("not_in_enum")}
	}
	return nil
}

func usesDecimalAst(ast ProgramAst) bool {
	has := func(fields []ResolvedField) bool {
		for _, f := range fields {
			if f.Ty.Kind == TyDecimal {
				return true
			}
		}
		return false
	}
	for _, r := range ast.Rules {
		if has(r.Resolved) {
			return true
		}
	}
	for _, t := range ast.Transforms {
		if has(t.ResolvedInputs) || has(t.ResolvedOutputs) {
			return true
		}
	}
	return false
}

func EmitTypeScript(ast ProgramAst, sourceName string) string {
	var out []string
	modNote := ""
	if ast.Module != "" {
		modNote = "（module " + ast.Module + "）"
	}
	out = append(out,
		"// 由 alang 自動產生，請勿手動修改。",
		"// 來源："+sourceName+modNote,
		"// 此檔已通過 alang 靜態檢查與形式化驗證；零外部依賴。",
		"",
		"const codePoints = (s: string): number => Array.from(s).length;",
		"",
		"function isIsoDate(value: unknown): value is string {",
		"  if (typeof value !== 'string' || !/^\\d{4}-\\d{2}-\\d{2}$/.test(value)) return false;",
		"  const d = new Date(value + 'T00:00:00Z');",
		"  return !Number.isNaN(d.getTime()) && d.toISOString().slice(0, 10) === value;",
		"}",
		"",
		"function dateDiff(a: string, b: string): number {",
		"  return Math.round((Date.parse(a + 'T00:00:00Z') - Date.parse(b + 'T00:00:00Z')) / 86_400_000);",
		"}",
	)
	if usesDecimalAst(ast) {
		out = append(out,
			"",
			"function toDecimal(value: unknown, scale: number): { ok: true; scaled: number } | { ok: false; reason: 'not_number' | 'bad_precision' } {",
			"  if (typeof value !== 'number' || !Number.isFinite(value)) return { ok: false, reason: 'not_number' };",
			"  const raw = value * 10 ** scale;",
			"  const rounded = Math.round(raw);",
			"  if (!Number.isFinite(raw) || Math.abs(raw - rounded) > 1e-4) return { ok: false, reason: 'bad_precision' };",
			"  return { ok: true, scaled: rounded };",
			"}",
			"",
			"const fromDecimal = (scaled: number, scale: number): number => Math.round(scaled) / 10 ** scale;",
		)
	}
	out = append(out,
		"",
		"export type RuleResult = { ok: true } | { ok: false; errors: string[] };",
	)

	for _, rule := range ast.Rules {
		P := pascal(rule.Name)
		out = append(out, "", "// ---------- rule "+rule.Name+" ----------", "export interface "+P+"Input {")
		for _, f := range rule.Resolved {
			out = append(out, "  "+f.Name+": "+tsType(f.Ty)+";")
		}
		out = append(out, "}", "", "export function check_"+rule.Name+"(input: "+P+"Input): RuleResult {", "  const errors: string[] = [];")
		for _, f := range rule.Resolved {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "  let _dec_"+f.Name+" = 0;")
			}
		}
		for _, f := range rule.Resolved {
			for _, l := range tsTypeChecks("input.", f.Name, f.Ty, "", true) {
				out = append(out, "  "+l)
			}
		}
		out = append(out, "  if (errors.length > 0) return { ok: false, errors };")
		for _, req := range rule.Requires {
			out = append(out, "  if (!"+tsJs(req.Expr)+") errors.push("+jsonQ(req.Code)+");")
		}
		out = append(out, "  return errors.length === 0 ? { ok: true } : { ok: false, errors };", "}")
	}

	for _, tr := range ast.Transforms {
		P := pascal(tr.Name)
		out = append(out, "", "// ---------- transform "+tr.Name+" ----------", "export interface "+P+"Input {")
		for _, f := range tr.ResolvedInputs {
			out = append(out, "  "+f.Name+": "+tsType(f.Ty)+";")
		}
		out = append(out, "}", "", "export interface "+P+"Output {")
		for _, f := range tr.ResolvedOutputs {
			out = append(out, "  "+f.Name+": "+tsType(f.Ty)+";")
		}
		out = append(out, "}", "",
			"export type "+P+"Result = { ok: true; value: "+P+"Output } | { ok: false; errors: string[] };", "",
			"export function transform_"+tr.Name+"(input: "+P+"Input): "+P+"Result {", "  const errors: string[] = [];")
		for _, f := range tr.ResolvedInputs {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "  let _dec_"+f.Name+" = 0;")
			}
		}
		for _, f := range tr.ResolvedInputs {
			for _, l := range tsTypeChecks("input.", f.Name, f.Ty, "", true) {
				out = append(out, "  "+l)
			}
		}
		out = append(out, "  if (errors.length > 0) return { ok: false, errors };")
		for _, req := range tr.Requires {
			out = append(out, "  if (!"+tsJs(req.Expr)+") errors.push("+jsonQ(req.Code)+");")
		}
		outTypes := map[string]RType{}
		for _, f := range tr.ResolvedOutputs {
			outTypes[f.Name] = f.Ty
		}
		out = append(out, "  if (errors.length > 0) return { ok: false, errors };", "  const value: "+P+"Output = {")
		for _, em := range tr.Emits {
			body := tsJs(em.Expr)
			if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
				body = fmt.Sprintf("fromDecimal(%s, %d)", body, oTy.Scale)
			}
			out = append(out, "    "+em.Field+": "+body+",")
		}
		out = append(out, "  };")
		for _, f := range tr.ResolvedOutputs {
			for _, l := range tsTypeChecks("value.", f.Name, f.Ty, "output:", false) {
				out = append(out, "  "+l)
			}
		}
		out = append(out, "  return errors.length === 0 ? { ok: true, value } : { ok: false, errors };", "}")
	}

	fnByRule := map[string]string{}
	for _, r := range ast.Rules {
		fnByRule[r.Name] = "check_" + r.Name
	}
	for _, t := range ast.Transforms {
		fnByRule[t.Name] = "transform_" + t.Name
	}

	for _, flow := range ast.Flows {
		P := pascal(flow.Name)
		U := strings.ToUpper(flow.Name)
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

		stateUnion := make([]string, len(flow.States))
		for i, s := range flow.States {
			stateUnion[i] = jsonQ(s)
		}
		out = append(out, "", "// ---------- flow "+flow.Name+" ----------",
			"export type "+P+"State = "+strings.Join(stateUnion, " | ")+";", "",
			"export interface "+P+"Context {",
			"  state: "+P+"State;",
			"  passedGates: string[];",
			"  passedRules: string[];",
			"  loopCounts: Record<string, number>;",
			"  history: { from: "+P+"State; to: "+P+"State; action: string; effects: string[] }[];",
			"}", "",
			"interface "+P+"Edge {",
			"  from: "+P+"State;",
			"  to: "+P+"State;",
			"  action: string;",
			"  passes: string[];",
			"  clearsGates: string[];",
			"  clearsRules: string[];",
			"  effects: string[];",
			"  requiresRules: string[];",
			"  usesBudgets: string[];",
			"  maxLoops: number | null;",
			"}", "",
			"const "+U+"_EDGES: "+P+"Edge[] = [")
		nonNil := func(s []string) []string {
			if s == nil {
				return []string{}
			}
			return s
		}
		for _, e := range flow.Edges {
			obj := map[string]any{
				"from": e.From, "to": e.To, "action": e.Action,
				"passes": nonNil(e.Passes), "clearsGates": nonNil(e.ClearsGates), "clearsRules": nonNil(e.ClearsRules),
				"effects": nonNil(e.Effects), "requiresRules": nonNil(e.RequiresRules), "usesBudgets": nonNil(e.UsesBudgets),
				"maxLoops": e.MaxLoops,
			}
			out = append(out, "  "+jsonQ(obj)+",")
		}
		budgetLimits := map[string]int64{}
		for _, b := range flow.Budgets {
			budgetLimits[b.Name] = b.Limit
		}
		gatesByEff := map[string][]string{}
		for _, rg := range flow.RequireGates {
			gatesByEff[rg.Effect] = append(gatesByEff[rg.Effect], rg.Gate)
		}
		rulesByEff := map[string][]string{}
		for _, rr := range flow.RequireRules {
			rulesByEff[rr.Effect] = append(rulesByEff[rr.Effect], rr.Rule)
		}
		out = append(out, "];", "",
			"const "+U+"_BUDGETS: Record<string, number> = "+jsonQ(budgetLimits)+";",
			"const "+U+"_EFFECT_GATES: Record<string, string[]> = "+jsonQ(gatesByEff)+";",
			"const "+U+"_EFFECT_RULES: Record<string, string[]> = "+jsonQ(rulesByEff)+";",
			"const "+U+"_RULE_CHECKERS: Record<string, (input: never) => { ok: boolean; errors?: string[] }> = {")
		for _, rn := range usedRules {
			if fn, ok := fnByRule[rn]; ok {
				out = append(out, "  "+jsonQ(rn)+": "+fn+" as (input: never) => { ok: boolean; errors?: string[] },")
			}
		}
		out = append(out, "};", "",
			"export type "+P+"Step = { ok: true; ctx: "+P+"Context; effects: string[] } | { ok: false; error: string; ruleErrors?: string[] };", "",
			"export function create_"+flow.Name+"(): "+P+"Context {",
			"  return { state: "+jsonQ(flow.Start)+", passedGates: [], passedRules: [], loopCounts: {}, history: [] };",
			"}", "",
			"export function step_"+flow.Name+"(ctx: "+P+"Context, action: string, ruleInputs?: Record<string, unknown>): "+P+"Step {",
			"  const edge = "+U+"_EDGES.find((e) => e.from === ctx.state && e.action === action);",
			"  if (!edge) return { ok: false, error: 'illegal_transition' };",
			"  const key = edge.from + '->' + edge.to + ':' + edge.action;",
			"  const used = ctx.loopCounts[key] ?? 0;",
			"  if (edge.maxLoops !== null && used >= edge.maxLoops) return { ok: false, error: 'loop_limit_exceeded' };",
			"  for (const b of edge.usesBudgets) {",
			"    if ((ctx.loopCounts['budget:' + b] ?? 0) >= ("+U+"_BUDGETS[b] ?? 0)) return { ok: false, error: 'loop_limit_exceeded' };",
			"  }",
			"  for (const rn of edge.requiresRules) {",
			"    const fn = "+U+"_RULE_CHECKERS[rn];",
			"    const raw = ruleInputs?.[rn];",
			"    if (!fn || raw === null || typeof raw !== 'object') return { ok: false, error: 'rule_failed:' + rn, ruleErrors: ['missing_rule_input'] };",
			"    const res = fn(raw as never);",
			"    if (!res.ok) return { ok: false, error: 'rule_failed:' + rn, ruleErrors: res.errors ?? [] };",
			"  }",
			"  const clearedGates = new Set(edge.clearsGates);",
			"  const clearedRules = new Set(edge.clearsRules);",
			"  const gates = Array.from(new Set([...ctx.passedGates.filter((g) => !clearedGates.has(g)), ...edge.passes]));",
			"  const rules = Array.from(new Set([...ctx.passedRules.filter((r) => !clearedRules.has(r)), ...edge.requiresRules]));",
			"  for (const effect of edge.effects) {",
			"    for (const gate of "+U+"_EFFECT_GATES[effect] ?? []) {",
			"      if (!gates.includes(gate)) return { ok: false, error: 'gate_missing:' + gate };",
			"    }",
			"    for (const rn of "+U+"_EFFECT_RULES[effect] ?? []) {",
			"      if (!rules.includes(rn)) return { ok: false, error: 'rule_missing:' + rn };",
			"    }",
			"  }",
			"  const nextLoops: Record<string, number> = { ...ctx.loopCounts, [key]: used + 1 };",
			"  for (const b of edge.usesBudgets) nextLoops['budget:' + b] = (ctx.loopCounts['budget:' + b] ?? 0) + 1;",
			"  return {",
			"    ok: true,",
			"    ctx: {",
			"      state: edge.to,",
			"      passedGates: gates,",
			"      passedRules: rules,",
			"      loopCounts: nextLoops,",
			"      history: [...ctx.history, { from: edge.from, to: edge.to, action: edge.action, effects: edge.effects }],",
			"    },",
			"    effects: edge.effects,",
			"  };",
			"}")
	}

	out = append(out, "")
	return strings.Join(out, "\n")
}

func EmitMermaid(ast ProgramAst) string {
	var out []string
	for _, flow := range ast.Flows {
		out = append(out, "%% flow "+flow.Name, "stateDiagram-v2", "  [*] --> "+flow.Start)
		for _, e := range flow.Edges {
			tags := []string{e.Action}
			if len(e.Passes) > 0 {
				tags = append(tags, "passes "+strings.Join(e.Passes, "+"))
			}
			if len(e.ClearsGates) > 0 {
				tags = append(tags, "clears_gates "+strings.Join(e.ClearsGates, "+"))
			}
			if len(e.ClearsRules) > 0 {
				tags = append(tags, "clears_rules "+strings.Join(e.ClearsRules, "+"))
			}
			if len(e.RequiresRules) > 0 {
				tags = append(tags, "rule "+strings.Join(e.RequiresRules, "+"))
			}
			if len(e.Effects) > 0 {
				tags = append(tags, "effect "+strings.Join(e.Effects, "+"))
			}
			if len(e.UsesBudgets) > 0 {
				tags = append(tags, "budget "+strings.Join(e.UsesBudgets, "+"))
			}
			if e.MaxLoops != nil {
				tags = append(tags, fmt.Sprintf("max %d", *e.MaxLoops))
			}
			out = append(out, "  "+e.From+" --> "+e.To+": "+strings.Join(tags, " / "))
		}
		for _, s := range flow.Ends {
			out = append(out, "  "+s+" --> [*]")
		}
		out = append(out, "")
	}
	return strings.Join(out, "\n")
}
