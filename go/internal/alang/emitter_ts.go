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
	case ExprStr:
		return jsonQ(e.Str)
	case ExprBool:
		if e.Bool {
			return "true"
		}
		return "false"
	case ExprVar:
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
	case TyInt:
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

func tsTypeChecks(prefix, name string, ty RType, errPrefix string) []string {
	v := prefix + name
	push := func(r string) string { return "errors.push(" + jsonQ(errPrefix+name+":"+r) + ");" }
	switch ty.Kind {
	case TyInt:
		return []string{
			"if (typeof " + v + " !== 'number' || !Number.isInteger(" + v + ")) " + push("not_integer"),
			fmt.Sprintf("else if (%s < %d || %s > %d) %s", v, ty.Min, v, ty.Max, push("out_of_range")),
		}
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
			for _, l := range tsTypeChecks("input.", f.Name, f.Ty, "") {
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
			for _, l := range tsTypeChecks("input.", f.Name, f.Ty, "") {
				out = append(out, "  "+l)
			}
		}
		out = append(out, "  if (errors.length > 0) return { ok: false, errors };")
		for _, req := range tr.Requires {
			out = append(out, "  if (!"+tsJs(req.Expr)+") errors.push("+jsonQ(req.Code)+");")
		}
		out = append(out, "  if (errors.length > 0) return { ok: false, errors };", "  const value: "+P+"Output = {")
		for _, em := range tr.Emits {
			out = append(out, "    "+em.Field+": "+tsJs(em.Expr)+",")
		}
		out = append(out, "  };")
		for _, f := range tr.ResolvedOutputs {
			for _, l := range tsTypeChecks("value.", f.Name, f.Ty, "output:") {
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
			"  effects: string[];",
			"  requiresRules: string[];",
			"  maxLoops: number | null;",
			"}", "",
			"const "+U+"_EDGES: "+P+"Edge[] = [")
		for _, e := range flow.Edges {
			passes := e.Passes
			if passes == nil {
				passes = []string{}
			}
			effects := e.Effects
			if effects == nil {
				effects = []string{}
			}
			reqs := e.RequiresRules
			if reqs == nil {
				reqs = []string{}
			}
			obj := map[string]any{
				"from": e.From, "to": e.To, "action": e.Action,
				"passes": passes, "effects": effects, "requiresRules": reqs, "maxLoops": e.MaxLoops,
			}
			out = append(out, "  "+jsonQ(obj)+",")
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
			"  for (const rn of edge.requiresRules) {",
			"    const fn = "+U+"_RULE_CHECKERS[rn];",
			"    const raw = ruleInputs?.[rn];",
			"    if (!fn || raw === null || typeof raw !== 'object') return { ok: false, error: 'rule_failed:' + rn, ruleErrors: ['missing_rule_input'] };",
			"    const res = fn(raw as never);",
			"    if (!res.ok) return { ok: false, error: 'rule_failed:' + rn, ruleErrors: res.errors ?? [] };",
			"  }",
			"  const gates = Array.from(new Set([...ctx.passedGates, ...edge.passes]));",
			"  const rules = Array.from(new Set([...ctx.passedRules, ...edge.requiresRules]));",
			"  for (const effect of edge.effects) {",
			"    for (const gate of "+U+"_EFFECT_GATES[effect] ?? []) {",
			"      if (!gates.includes(gate)) return { ok: false, error: 'gate_missing:' + gate };",
			"    }",
			"    for (const rn of "+U+"_EFFECT_RULES[effect] ?? []) {",
			"      if (!rules.includes(rn)) return { ok: false, error: 'rule_missing:' + rn };",
			"    }",
			"  }",
			"  return {",
			"    ok: true,",
			"    ctx: {",
			"      state: edge.to,",
			"      passedGates: gates,",
			"      passedRules: rules,",
			"      loopCounts: { ...ctx.loopCounts, [key]: used + 1 },",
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
			if len(e.RequiresRules) > 0 {
				tags = append(tags, "rule "+strings.Join(e.RequiresRules, "+"))
			}
			if len(e.Effects) > 0 {
				tags = append(tags, "effect "+strings.Join(e.Effects, "+"))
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
