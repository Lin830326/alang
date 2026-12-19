package alang

import (
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
)

func pyExpr(e *Expr) string {
	seq := 0
	return pyExprCtx(e, nil, &seq)
}

func pyExprCtx(e *Expr, bound map[string]string, seq *int) string {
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
			return "True"
		}
		return "False"
	case ExprVar:
		if bound != nil {
			if rep, ok := bound[e.Name]; ok {
				return rep
			}
		}
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return "_dec_" + e.Name
		}
		return "_in_" + e.Name
	case ExprCall:
		if e.Op == "forall_vec" || e.Op == "exists_vec" {
			vecPy := pyExprCtx(e.Args[0], bound, seq)
			*seq++
			iterVar := fmt.Sprintf("_q%d_%s", *seq, e.Name)
			var elemTy *RType
			if e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				elemTy = e.Args[0].Ty.Elem
			}
			nextBound := make(map[string]string, len(bound)+1)
			for k, v := range bound {
				nextBound[k] = v
			}
			fn := "all"
			if e.Op == "exists_vec" {
				fn = "any"
			}
			if elemTy != nil && elemTy.Kind == TyDecimal {
				nextBound[e.Name] = fmt.Sprintf("int(round((%s) * %d))", iterVar, pow10(elemTy.Scale))
			} else {
				nextBound[e.Name] = iterVar
			}
			bodyPy := pyExprCtx(e.Args[1], nextBound, seq)
			return fmt.Sprintf("%s(%s for %s in %s)", fn, bodyPy, iterVar, vecPy)
		}

		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = pyExprCtx(arg, bound, seq)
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
		case "get":
			base := a[0] + "[" + jsonQ(e.Name) + "]"
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("int(round((%s) * %d))", base, pow10(e.Ty.Scale))
			}
			return base
		case "record_lit":
			fieldTypes := map[string]RType{}
			if e.Ty != nil {
				for _, rf := range e.Ty.Fields {
					fieldTypes[rf.Name] = rf.Ty
				}
			}
			parts := make([]string, len(e.FieldNames))
			for i, fn := range e.FieldNames {
				val := a[i]
				if ft, ok := fieldTypes[fn]; ok && ft.Kind == TyDecimal {
					val = fmt.Sprintf("_from_decimal(%s, %d)", val, ft.Scale)
				}
				parts[i] = jsonQ(fn) + ": " + val
			}
			return "{" + strings.Join(parts, ", ") + "}"
		case "vec_lit":
			isDecElem := e.Ty != nil && e.Ty.Kind == TyVec && e.Ty.Elem != nil && e.Ty.Elem.Kind == TyDecimal
			elemScale := 0
			if isDecElem {
				elemScale = e.Ty.Elem.Scale
			}
			parts := make([]string, len(a))
			for i, val := range a {
				if isDecElem {
					parts[i] = fmt.Sprintf("_from_decimal(%s, %d)", val, elemScale)
				} else {
					parts[i] = val
				}
			}
			return "[" + strings.Join(parts, ", ") + "]"
		case "at":
			base := "(" + a[0] + "[" + a[1] + "])"
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("int(round(%s * %d))", base, pow10(e.Ty.Scale))
			}
			return base
		case "vec_sum":
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				*seq++
				el := fmt.Sprintf("_v%d", *seq)
				return fmt.Sprintf("sum(int(round((%s) * %d)) for %s in %s)", el, pow10(e.Ty.Scale), el, a[0])
			}
			return "sum(" + a[0] + ")"
		case "vec_map_sum":
			*seq++
			el := fmt.Sprintf("_el%d", *seq)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("sum(int(round((%s[%s]) * %d)) for %s in %s)", el, jsonQ(e.Name), pow10(e.Ty.Scale), el, a[0])
			}
			return fmt.Sprintf("sum(%s[%s] for %s in %s)", el, jsonQ(e.Name), el, a[0])
		case "scale_mul":
			return fmt.Sprintf("_scale_mul(%s, %s, %s, %s)", a[0], a[1], a[2], jsonQ(e.RoundMode))
		case "opinion":
			return fmt.Sprintf(`{"b": %s, "d": %s, "u": %s, "a": %s}`, a[0], a[1], a[2], a[3])
		case "belief":
			return "(" + a[0] + `["b"])`
		case "disbelief":
			return "(" + a[0] + `["d"])`
		case "uncertainty":
			return "(" + a[0] + `["u"])`
		case "expected_prob":
			return "_opinion_expected_prob(" + a[0] + ")"
		case "decay":
			return "_opinion_decay(" + a[0] + ", " + a[1] + ")"
		case "consensus":
			return "_opinion_consensus(" + a[0] + ", " + a[1] + ")"
		case "promote_quorum", "promote_verified":
			return a[0]
		}
	}
	return "False"
}

func pyType(ty RType) string {
	switch ty.Kind {
	case TyInt:
		return "int"
	case TyDecimal, TyDecLit:
		return "float"
	case TyBool:
		return "bool"
	case TyRecord:
		return "dict[str, Any]"
	case TyVec:
		if ty.Elem == nil {
			return "list[Any]"
		}
		return "list[" + pyType(*ty.Elem) + "]"
	case TyOpinion:
		return "dict[str, int]"
	default:
		return "str"
	}
}

func pyTypeChecksDyn(varExpr, labelExpr, varID string, ty RType, captureName string, seq *int) []string {
	push := func(r string) string {
		if strings.HasPrefix(labelExpr, `"`) && strings.HasSuffix(labelExpr, `"`) {
			var s string
			_ = json.Unmarshal([]byte(labelExpr), &s)
			return "errors.append(" + jsonQ(s+":"+r) + ")"
		}
		return "errors.append(" + labelExpr + " + " + jsonQ(":"+r) + ")"
	}
	pushDyn := func(suffixExpr string) string {
		if strings.HasPrefix(labelExpr, `"`) && strings.HasSuffix(labelExpr, `"`) {
			var s string
			_ = json.Unmarshal([]byte(labelExpr), &s)
			return "errors.append(" + jsonQ(s+":") + " + str(" + suffixExpr + "))"
		}
		return "errors.append(" + labelExpr + ` + ":" + str(` + suffixExpr + "))"
	}
	switch ty.Kind {
	case TyInt:
		return []string{
			"if type(" + varExpr + ") is not int:",
			"    " + push("not_integer"),
			fmt.Sprintf("elif %s < %d or %s > %d:", varExpr, ty.Min, varExpr, ty.Max),
			"    " + push("out_of_range"),
		}
	case TyDecimal:
		okVar, valVar := "_ok_"+varID, "_val_"+varID
		lines := []string{
			fmt.Sprintf("%s, %s = _to_decimal(%s, %d)", okVar, valVar, varExpr, ty.Scale),
			"if not " + okVar + ":",
			"    " + pushDyn(valVar),
			fmt.Sprintf("elif int(%s) < %d or int(%s) > %d:", valVar, ty.Min, valVar, ty.Max),
			"    " + push("out_of_range"),
		}
		if captureName != "" {
			lines = append(lines, "else:", fmt.Sprintf("    _dec_%s = int(%s)", captureName, valVar))
		}
		return lines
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
	case TyOpinion:
		return []string{
			"if not isinstance(" + varExpr + ", dict):",
			"    " + push("not_opinion"),
			"elif not _is_valid_opinion(" + varExpr + "):",
			"    " + push("bad_opinion"),
		}
	case TyRecord:
		lines := []string{
			"if not isinstance(" + varExpr + ", dict):",
			"    " + push("not_record"),
			"else:",
		}
		for _, rf := range ty.Fields {
			*seq++
			subID := fmt.Sprintf("f%d_%s", *seq, rf.Name)
			rfVar := "_rf_" + subID
			var subLabel string
			if strings.HasPrefix(labelExpr, `"`) && strings.HasSuffix(labelExpr, `"`) {
				var s string
				_ = json.Unmarshal([]byte(labelExpr), &s)
				subLabel = jsonQ(s + "." + rf.Name)
			} else {
				subLabel = labelExpr + " + " + jsonQ("."+rf.Name)
			}
			lines = append(lines, fmt.Sprintf("    %s = %s.get(%s)", rfVar, varExpr, jsonQ(rf.Name)))
			for _, l := range pyTypeChecksDyn(rfVar, subLabel, subID, rf.Ty, "", seq) {
				lines = append(lines, "    "+l)
			}
		}
		return lines
	case TyVec:
		lines := []string{
			"if not isinstance(" + varExpr + ", list):",
			"    " + push("not_vec"),
			fmt.Sprintf("elif len(%s) < %d or len(%s) > %d:", varExpr, ty.Min, varExpr, ty.Max),
			"    " + push("bad_length"),
		}
		if ty.Elem != nil {
			*seq++
			idxVar := fmt.Sprintf("_i%d", *seq)
			elVar := fmt.Sprintf("_el%d", *seq)
			subID := fmt.Sprintf("e%d", *seq)
			var subLabel string
			if strings.HasPrefix(labelExpr, `"`) && strings.HasSuffix(labelExpr, `"`) {
				var s string
				_ = json.Unmarshal([]byte(labelExpr), &s)
				subLabel = fmt.Sprintf(`(%s + "[" + str(%s) + "]")`, jsonQ(s), idxVar)
			} else {
				subLabel = fmt.Sprintf(`(%s + "[" + str(%s) + "]")`, labelExpr, idxVar)
			}
			lines = append(lines,
				"else:",
				fmt.Sprintf("    for %s, %s in enumerate(%s):", idxVar, elVar, varExpr),
			)
			for _, l := range pyTypeChecksDyn(elVar, subLabel, subID, *ty.Elem, "", seq) {
				lines = append(lines, "        "+l)
			}
		}
		return lines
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
		modNote = "（module " + sanitizeCommentText(ast.Module) + "）"
	}
	out := []string{
		"# 由 alang 自動產生，請勿手動修改。",
		"# 來源：" + sanitizeCommentText(sourceName) + modNote,
		"# 此檔已通過 alang 靜態檢查與形式化驗證；零外部依賴。",
		"from __future__ import annotations",
		"",
		"import datetime",
		"import math",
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
	}
	if usesDecimalAst(ast) {
		out = append(out,
			"",
			"def _to_decimal(value: Any, scale: int) -> tuple[bool, int | str]:",
			"    if type(value) is bool or type(value) not in (int, float) or not math.isfinite(value):",
			`        return (False, "not_number")`,
			"    raw = value * (10 ** scale)",
			"    rounded = round(raw)",
			"    if not math.isfinite(raw) or abs(raw - rounded) > 1e-4:",
			`        return (False, "bad_precision")`,
			"    return (True, int(rounded))",
			"",
			"def _from_decimal(scaled: int, scale: int) -> float:",
			"    return round(scaled) / (10 ** scale)",
		)
	}
	if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"scale_mul": true}) }) {
		out = append(out,
			"",
			"def _scale_mul(val: int, num: int, denom: int, mode: str) -> int:",
			"    if denom <= 0:",
			"        return 0",
			"    q, r = divmod(int(val) * int(num), int(denom))",
			`    if mode == "round_ceil":`,
			"        if r != 0:",
			"            q += 1",
			`    elif mode == "round_half_even":`,
			"        two_r = r * 2",
			"        if two_r > denom:",
			"            q += 1",
			"        elif two_r == denom and (q & 1) != 0:",
			"            q += 1",
			"    return q",
		)
	}
	if usesOpinionAst(ast) {
		out = append(out,
			"",
			"def _is_valid_opinion(v: Any) -> bool:",
			"    if not isinstance(v, dict):",
			"        return False",
			`    for k in ("b", "d", "u", "a"):`,
			"        val = v.get(k)",
			"        if type(val) is not int or val < 0 or val > 1_000_000:",
			"            return False",
			`    return v["b"] + v["d"] + v["u"] == 1_000_000`,
		)
		if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"expected_prob": true}) }) {
			out = append(out,
				"",
				"def _opinion_expected_prob(o: dict[str, int]) -> int:",
				`    return int(o["b"]) + (int(o["u"]) * int(o["a"])) // 1_000_000`,
			)
		}
		if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"decay": true}) }) {
			out = append(out,
				"",
				"def _opinion_decay(o: dict[str, int], factor: int) -> dict[str, int]:",
				"    f = max(0, min(1_000_000, int(factor)))",
				`    nb = (int(o["b"]) * f) // 1_000_000`,
				`    nd = (int(o["d"]) * f) // 1_000_000`,
				"    nu = max(0, 1_000_000 - nb - nd)",
				`    res: dict[str, int] = {"b": nb, "d": nd, "u": nu, "a": int(o["a"])}`,
				`    if "ancestry" in o:`,
				`        res["ancestry"] = int(o["ancestry"])`,
				"    return res",
			)
		}
		if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"consensus": true}) }) {
			out = append(out,
				"",
				"def _opinion_consensus(w1: dict[str, int], w2: dict[str, int]) -> dict[str, int]:",
				"    S = 1_000_000",
				`    a1 = int(w1.get("ancestry", 0))`,
				`    a2 = int(w2.get("ancestry", 0))`,
				"    if a1 != 0 and a2 != 0 and (a1 & a2) != 0:",
				`        raise ValueError("E_EPISTEMIC_ECHO_CHAMBER")`,
				"    anc = a1 | a2",
				`    b1, d1, u1, ba1 = int(w1["b"]), int(w1["d"]), int(w1["u"]), int(w1["a"])`,
				`    b2, d2, u2, ba2 = int(w2["b"]), int(w2["d"]), int(w2["u"]), int(w2["a"])`,
				"    def _mk(b: int, d: int, u: int, a: int) -> dict[str, int]:",
				`        res: dict[str, int] = {"b": b, "d": d, "u": u, "a": a}`,
				"        if anc != 0:",
				`            res["ancestry"] = anc`,
				"        return res",
				"    if u1 == 0 and u2 == 0:",
				"        b = (b1 + b2) // 2",
				"        return _mk(b, S - b, 0, (ba1 + ba2) // 2)",
				"    k = u1 * S + u2 * S - u1 * u2",
				"    if k <= 0:",
				"        b = (b1 + b2) // 2",
				"        return _mk(b, S - b, 0, (ba1 + ba2) // 2)",
				"    nb = ((b1 * u2 + b2 * u1) * S) // k",
				"    nd = ((d1 * u2 + d2 * u1) * S) // k",
				"    nu = S - nb - nd",
				"    if nu < 0:",
				"        nu = 0",
				"        if nb + nd > S:",
				"            nd = S - nb",
				"    na = (ba1 + ba2) // 2",
				"    return _mk(nb, nd, nu, na)",
			)
		}
	}
	out = append(out,
		"",
		"def _get(data: Any, name: str) -> Any:",
		"    return data.get(name) if isinstance(data, dict) else getattr(data, name, None)",
	)

	emitPyCheckUnit := func(kind, name string, resolved []ResolvedField, clauses []RequireClause) {
		P := pascal(name)
		out = append(out, "", "# ---------- "+kind+" "+name+" ----------")
		emitPyDataclass(P+"Input", resolved, &out)
		out = append(out, "def check_"+name+"(data: "+P+"Input | dict[str, Any]) -> dict[str, Any]:", "    errors: list[str] = []")
		for _, f := range resolved {
			out = append(out, "    _in_"+f.Name+" = _get(data, "+jsonQ(f.Name)+")")
		}
		for _, f := range resolved {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "    _dec_"+f.Name+" = 0")
			}
		}
		seq := 0
		for _, f := range resolved {
			capName := ""
			if f.Ty.Kind == TyDecimal {
				capName = f.Name
			}
			for _, l := range pyTypeChecksDyn("_in_"+f.Name, jsonQ(f.Name), f.Name, f.Ty, capName, &seq) {
				out = append(out, "    "+l)
			}
		}
		out = append(out, "    if errors:", `        return {"ok": False, "errors": errors}`)
		if unitUsesConsensus(clauses, nil) {
			out = append(out, "    try:")
			for _, req := range clauses {
				out = append(out, "        if not "+pyExprCtx(req.Expr, nil, &seq)+":", "            errors.append("+jsonQ(req.Code)+")")
			}
			out = append(out,
				"    except ValueError as _e:",
				"        errors.append(str(_e))",
				`        return {"ok": False, "errors": errors}`,
			)
		} else {
			for _, req := range clauses {
				out = append(out, "    if not "+pyExprCtx(req.Expr, nil, &seq)+":", "        errors.append("+jsonQ(req.Code)+")")
			}
		}
		out = append(out, `    return {"ok": True} if not errors else {"ok": False, "errors": errors}`)
	}

	for _, rule := range ast.Rules {
		emitPyCheckUnit("rule", rule.Name, rule.Resolved, rule.Requires)
	}
	for _, mem := range ast.Memories {
		emitPyCheckUnit("memory", mem.Name, mem.Resolved, mem.Invariants)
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
			if f.Ty.Kind == TyDecimal {
				out = append(out, "    _dec_"+f.Name+" = 0")
			}
		}
		seq := 0
		for _, f := range tr.ResolvedInputs {
			capName := ""
			if f.Ty.Kind == TyDecimal {
				capName = f.Name
			}
			for _, l := range pyTypeChecksDyn("_in_"+f.Name, jsonQ(f.Name), f.Name, f.Ty, capName, &seq) {
				out = append(out, "    "+l)
			}
		}
		out = append(out, "    if errors:", `        return {"ok": False, "errors": errors}`)
		hasCons := unitUsesConsensus(tr.Requires, tr.Emits)
		ind := "    "
		if hasCons {
			out = append(out, "    try:")
			ind = "        "
		}
		for _, req := range tr.Requires {
			out = append(out, ind+"if not "+pyExprCtx(req.Expr, nil, &seq)+":", ind+"    errors.append("+jsonQ(req.Code)+")")
		}
		outTypes := map[string]RType{}
		for _, f := range tr.ResolvedOutputs {
			outTypes[f.Name] = f.Ty
		}
		out = append(out, ind+"if errors:", ind+`    return {"ok": False, "errors": errors}`, ind+"value: dict[str, Any] = {")
		for _, em := range tr.Emits {
			body := pyExprCtx(em.Expr, nil, &seq)
			if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
				body = fmt.Sprintf("_from_decimal(%s, %d)", body, oTy.Scale)
			}
			out = append(out, ind+"    "+jsonQ(em.Field)+": "+body+",")
		}
		out = append(out, ind+"}")
		for _, f := range tr.ResolvedOutputs {
			for _, l := range pyTypeChecksDyn("value["+jsonQ(f.Name)+"]", jsonQ("output:"+f.Name), "out_"+f.Name, f.Ty, "", &seq) {
				out = append(out, ind+l)
			}
		}
		out = append(out, ind+`return {"ok": True, "value": value} if not errors else {"ok": False, "errors": errors}`)
		if hasCons {
			out = append(out,
				"    except ValueError as _e:",
				"        errors.append(str(_e))",
				`        return {"ok": False, "errors": errors}`,
			)
		}
	}

	fnByRule := map[string]string{}
	for _, r := range ast.Rules {
		fnByRule[r.Name] = "check_" + r.Name
	}
	for _, m := range ast.Memories {
		fnByRule[m.Name] = "check_" + m.Name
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
		nonNil := func(s []string) []string {
			if s == nil {
				return []string{}
			}
			return s
		}
		for _, e := range flow.Edges {
			head := jsonQ(map[string]any{
				"from": e.From, "to": e.To, "action": e.Action,
				"passes": nonNil(e.Passes), "clears_gates": nonNil(e.ClearsGates), "clears_rules": nonNil(e.ClearsRules),
				"effects": nonNil(e.Effects), "requires_rules": nonNil(e.RequiresRules), "uses_budgets": nonNil(e.UsesBudgets),
			})
			maxStr := "None"
			if e.MaxLoops != nil {
				maxStr = strconv.FormatInt(*e.MaxLoops, 10)
			}
			out = append(out, "    "+head[:len(head)-1]+`, "max_loops": `+maxStr+"},")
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
		out = append(out, "]",
			"_"+U+"_BUDGETS: dict[str, int] = "+jsonQ(budgetLimits),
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
			`    for b in edge["uses_budgets"]:`,
			`        if ctx.loop_counts.get(f"budget:{b}", 0) >= _`+U+`_BUDGETS.get(b, 0):`,
			`            return {"ok": False, "error": "loop_limit_exceeded"}`,
			`    for rn in edge["requires_rules"]:`,
			"        fn = _"+U+"_RULE_CHECKERS.get(rn)",
			"        raw = rule_inputs.get(rn) if isinstance(rule_inputs, dict) else None",
			"        if fn is None or raw is None:",
			`            return {"ok": False, "error": f"rule_failed:{rn}", "rule_errors": ["missing_rule_input"]}`,
			"        res = fn(raw)",
			`        if not res.get("ok"):`,
			`            return {"ok": False, "error": f"rule_failed:{rn}", "rule_errors": res.get("errors", [])}`,
			`    cleared_gates = set(edge["clears_gates"])`,
			`    cleared_rules = set(edge["clears_rules"])`,
			`    gates = list(dict.fromkeys([*[g for g in ctx.passed_gates if g not in cleared_gates], *edge["passes"]]))`,
			`    rules = list(dict.fromkeys([*[r for r in ctx.passed_rules if r not in cleared_rules], *edge["requires_rules"]]))`,
			`    for effect in edge["effects"]:`,
			`        for gate in _`+U+`_EFFECT_GATES.get(effect, []):`,
			"            if gate not in gates:",
			`                return {"ok": False, "error": f"gate_missing:{gate}"}`,
			`        for rn in _`+U+`_EFFECT_RULES.get(effect, []):`,
			"            if rn not in rules:",
			`                return {"ok": False, "error": f"rule_missing:{rn}"}`,
			`    next_loops = {**ctx.loop_counts, key: used + 1}`,
			`    for b in edge["uses_budgets"]:`,
			`        next_loops[f"budget:{b}"] = ctx.loop_counts.get(f"budget:{b}", 0) + 1`,
			"    new_ctx = "+P+"Context(",
			`        state=edge["to"],`,
			"        passed_gates=gates,",
			"        passed_rules=rules,",
			"        loop_counts=next_loops,",
			`        history=[*ctx.history, {"from": edge["from"], "to": edge["to"], "action": edge["action"], "effects": list(edge["effects"])}],`,
			"    )",
			`    return {"ok": True, "ctx": new_ctx, "effects": list(edge["effects"])}`)
	}

	out = append(out, "")
	return strings.Join(out, "\n")
}
