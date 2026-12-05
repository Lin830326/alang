package alang

import (
	"fmt"
	"strconv"
	"strings"
)

func pyExpr(e *Expr) string {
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
			return "True"
		}
		return "False"
	case ExprVar:
		return "_in_" + e.Name
	case ExprCall:
		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = pyExpr(arg)
		}
		switch e.Op {
		case "=":
			return "(" + a[0] + " == " + a[1] + ")"
		case "!=":
			return "(" + a[0] + " != " + a[1] + ")"
		case "<", "<=", ">", ">=", "+", "-":
			return "(" + a[0] + " " + e.Op + " " + a[1] + ")"
		case "len":
			return "len(" + a[0] + ")"
		case "trim":
			return "(" + a[0] + ".strip())"
		case "upper":
			return "(" + a[0] + ".upper())"
		case "lower":
			return "(" + a[0] + ".lower())"
		case "if":
			return "(" + a[1] + " if " + a[0] + " else " + a[2] + ")"
		case "and":
			return "(" + strings.Join(a, " and ") + ")"
		case "or":
			return "(" + strings.Join(a, " or ") + ")"
		case "not":
			return "(not " + a[0] + ")"
		case "implies":
			return "((not " + a[0] + ") or " + a[1] + ")"
		case "date":
			return a[0]
		case "date_diff":
			return "_date_diff(" + a[0] + ", " + a[1] + ")"
		case "in":
			if len(a) == 2 {
				return "(" + a[0] + " == " + a[1] + ")"
			}
			checks := make([]string, len(a)-1)
			for i := 1; i < len(a); i++ {
				checks[i-1] = "(" + a[0] + " == " + a[i] + ")"
			}
			return "(" + strings.Join(checks, " or ") + ")"
		case "min":
			return "min(" + a[0] + ", " + a[1] + ")"
		case "max":
			return "max(" + a[0] + ", " + a[1] + ")"
		case "abs":
			return "abs(" + a[0] + ")"
		}
	}
	return "False"
}

func pyType(ty RType) string {
	switch ty.Kind {
	case TyInt:
		return "int"
	case TyBool:
		return "bool"
	default:
		return "str"
	}
}

func pyTypeChecks(varExpr, name string, ty RType, errPrefix string) []string {
	push := func(r string) string { return "errors.append(" + jsonQ(errPrefix+name+":"+r) + ")" }
	switch ty.Kind {
	case TyInt:
		return []string{
			"if type(" + varExpr + ") is not int:",
			"    " + push("not_integer"),
			fmt.Sprintf("elif %s < %d or %s > %d:", varExpr, ty.Min, varExpr, ty.Max),
			"    " + push("out_of_range"),
		}
	case TyStr:
		return []string{
			"if type(" + varExpr + ") is not str:",
			"    " + push("not_string"),
			fmt.Sprintf("elif len(%s) < %d or len(%s) > %d:", varExpr, ty.Min, varExpr, ty.Max),
			"    " + push("bad_length"),
		}
	case TyBool:
		return []string{"if type(" + varExpr + ") is not bool:", "    " + push("not_boolean")}
	case TyDate:
		return []string{"if not _is_iso_date(" + varExpr + "):", "    " + push("bad_date")}
	case TyEnum:
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = jsonQ(v)
		}
		suffix := ""
		if len(parts) == 1 {
			suffix = ","
		}
		return []string{
			"if type(" + varExpr + ") is not str or " + varExpr + " not in (" + strings.Join(parts, ", ") + suffix + "):",
			"    " + push("not_in_enum"),
		}
	}
	return nil
}

func emitPyDataclass(className string, fields []ResolvedField, out *[]string) {
	*out = append(*out, "@dataclass(frozen=True)", "class "+className+":")
	if len(fields) == 0 {
		*out = append(*out, "    pass")
	} else {
		for _, f := range fields {
			*out = append(*out, "    "+f.Name+": "+pyType(f.Ty))
		}
	}
	*out = append(*out, "")
}

func EmitPython(ast ProgramAst, sourceName string) string {
	modNote := ""
	if ast.Module != "" {
		modNote = "（module " + ast.Module + "）"
	}
	out := []string{
		"# 由 alang 自動產生，請勿手動修改。",
		"# 來源：" + sourceName + modNote,
		"# 此檔已通過 alang 靜態檢查與形式化驗證；零外部依賴。",
		"from __future__ import annotations",
		"",
		"import datetime",
		"import re",
		"from dataclasses import dataclass, field",
		"from typing import Any",
		"",
		`_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")`,
		"",
		"def _is_iso_date(value: Any) -> bool:",
		"    if type(value) is not str or _ISO_DATE_RE.fullmatch(value) is None:",
		"        return False",
		"    try:",
		"        datetime.date.fromisoformat(value)",
		"        return True",
		"    except ValueError:",
		"        return False",
		"",
		"def _date_diff(a: str, b: str) -> int:",
		"    return (datetime.date.fromisoformat(a) - datetime.date.fromisoformat(b)).days",
		"",
		"def _get(data: Any, name: str) -> Any:",
		"    return data.get(name) if isinstance(data, dict) else getattr(data, name, None)",
	}

	for _, rule := range ast.Rules {
		P := pascal(rule.Name)
		out = append(out, "", "# ---------- rule "+rule.Name+" ----------")
		emitPyDataclass(P+"Input", rule.Resolved, &out)
		out = append(out, "def check_"+rule.Name+"(data: "+P+"Input | dict[str, Any]) -> dict[str, Any]:", "    errors: list[str] = []")
		for _, f := range rule.Resolved {
			out = append(out, "    _in_"+f.Name+" = _get(data, "+jsonQ(f.Name)+")")
		}
		for _, f := range rule.Resolved {
			for _, l := range pyTypeChecks("_in_"+f.Name, f.Name, f.Ty, "") {
				out = append(out, "    "+l)
			}
		}
		out = append(out, "    if errors:", `        return {"ok": False, "errors": errors}`)
		for _, req := range rule.Requires {
			out = append(out, "    if not "+pyExpr(req.Expr)+":", "        errors.append("+jsonQ(req.Code)+")")
		}
		out = append(out, `    return {"ok": True} if not errors else {"ok": False, "errors": errors}`)
	}

	for _, tr := range ast.Transforms {
		P := pascal(tr.Name)
		out = append(out, "", "# ---------- transform "+tr.Name+" ----------")
		emitPyDataclass(P+"Input", tr.ResolvedInputs, &out)
		emitPyDataclass(P+"Output", tr.ResolvedOutputs, &out)
		out = append(out, "def transform_"+tr.Name+"(data: "+P+"Input | dict[str, Any]) -> dict[str, Any]:", "    errors: list[str] = []")
		for _, f := range tr.ResolvedInputs {
			out = append(out, "    _in_"+f.Name+" = _get(data, "+jsonQ(f.Name)+")")
		}
		for _, f := range tr.ResolvedInputs {
			for _, l := range pyTypeChecks("_in_"+f.Name, f.Name, f.Ty, "") {
				out = append(out, "    "+l)
			}
		}
		out = append(out, "    if errors:", `        return {"ok": False, "errors": errors}`)
		for _, req := range tr.Requires {
			out = append(out, "    if not "+pyExpr(req.Expr)+":", "        errors.append("+jsonQ(req.Code)+")")
		}
		out = append(out, "    if errors:", `        return {"ok": False, "errors": errors}`, "    value: dict[str, Any] = {")
		for _, em := range tr.Emits {
			out = append(out, "        "+jsonQ(em.Field)+": "+pyExpr(em.Expr)+",")
		}
		out = append(out, "    }")
		for _, f := range tr.ResolvedOutputs {
			for _, l := range pyTypeChecks("value["+jsonQ(f.Name)+"]", f.Name, f.Ty, "output:") {
				out = append(out, "    "+l)
			}
		}
		out = append(out, `    return {"ok": True, "value": value} if not errors else {"ok": False, "errors": errors}`)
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

		out = append(out, "", "# ---------- flow "+flow.Name+" ----------",
			"@dataclass(frozen=True)", "class "+P+"Context:",
			"    state: str",
			"    passed_gates: list[str] = field(default_factory=list)",
			"    passed_rules: list[str] = field(default_factory=list)",
			"    loop_counts: dict[str, int] = field(default_factory=dict)",
			"    history: list[dict[str, Any]] = field(default_factory=list)", "",
			"_"+U+"_EDGES: list[dict[str, Any]] = [")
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
			head := jsonQ(map[string]any{
				"from": e.From, "to": e.To, "action": e.Action,
				"passes": passes, "effects": effects, "requires_rules": reqs,
			})
			maxStr := "None"
			if e.MaxLoops != nil {
				maxStr = strconv.FormatInt(*e.MaxLoops, 10)
			}
			out = append(out, "    "+head[:len(head)-1]+`, "max_loops": `+maxStr+"},")
		}
		gatesByEff := map[string][]string{}
		for _, rg := range flow.RequireGates {
			gatesByEff[rg.Effect] = append(gatesByEff[rg.Effect], rg.Gate)
		}
		rulesByEff := map[string][]string{}
		for _, rr := range flow.RequireRules {
			rulesByEff[rr.Effect] = append(rulesByEff[rr.Effect], rr.Rule)
		}
		out = append(out, "]",
			"_"+U+"_EFFECT_GATES: dict[str, list[str]] = "+jsonQ(gatesByEff),
			"_"+U+"_EFFECT_RULES: dict[str, list[str]] = "+jsonQ(rulesByEff),
			"_"+U+"_RULE_CHECKERS: dict[str, Any] = {")
		for _, rn := range usedRules {
			if fn, ok := fnByRule[rn]; ok {
				out = append(out, "    "+jsonQ(rn)+": "+fn+",")
			}
		}
		out = append(out, "}", "",
			"def create_"+flow.Name+"() -> "+P+"Context:",
			"    return "+P+"Context(state="+jsonQ(flow.Start)+")", "",
			"def step_"+flow.Name+"(ctx: "+P+"Context, action: str, rule_inputs: dict[str, Any] | None = None) -> dict[str, Any]:",
			`    edge = next((e for e in _`+U+`_EDGES if e["from"] == ctx.state and e["action"] == action), None)`,
			"    if edge is None:",
			`        return {"ok": False, "error": "illegal_transition"}`,
			`    key = f'{edge["from"]}->{edge["to"]}:{edge["action"]}'`,
			"    used = ctx.loop_counts.get(key, 0)",
			`    if edge["max_loops"] is not None and used >= edge["max_loops"]:`,
			`        return {"ok": False, "error": "loop_limit_exceeded"}`,
			`    for rn in edge["requires_rules"]:`,
			"        fn = _"+U+"_RULE_CHECKERS.get(rn)",
			"        raw = rule_inputs.get(rn) if isinstance(rule_inputs, dict) else None",
			"        if fn is None or raw is None:",
			`            return {"ok": False, "error": f"rule_failed:{rn}", "rule_errors": ["missing_rule_input"]}`,
			"        res = fn(raw)",
			`        if not res.get("ok"):`,
			`            return {"ok": False, "error": f"rule_failed:{rn}", "rule_errors": res.get("errors", [])}`,
			`    gates = list(dict.fromkeys([*ctx.passed_gates, *edge["passes"]]))`,
			`    rules = list(dict.fromkeys([*ctx.passed_rules, *edge["requires_rules"]]))`,
			`    for effect in edge["effects"]:`,
			`        for gate in _`+U+`_EFFECT_GATES.get(effect, []):`,
			"            if gate not in gates:",
			`                return {"ok": False, "error": f"gate_missing:{gate}"}`,
			`        for rn in _`+U+`_EFFECT_RULES.get(effect, []):`,
			"            if rn not in rules:",
			`                return {"ok": False, "error": f"rule_missing:{rn}"}`,
			"    new_ctx = "+P+"Context(",
			`        state=edge["to"],`,
			"        passed_gates=gates,",
			"        passed_rules=rules,",
			"        loop_counts={**ctx.loop_counts, key: used + 1},",
			`        history=[*ctx.history, {"from": edge["from"], "to": edge["to"], "action": edge["action"], "effects": list(edge["effects"])}],`,
			"    )",
			`    return {"ok": True, "ctx": new_ctx, "effects": list(edge["effects"])}`)
	}

	out = append(out, "")
	return strings.Join(out, "\n")
}
