package alang

import (
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
)

var pyKeywords = map[string]bool{
	"False": true, "None": true, "True": true,
	"and": true, "as": true, "assert": true, "async": true, "await": true,
	"break": true, "class": true, "continue": true, "def": true, "del": true,
	"elif": true, "else": true, "except": true, "finally": true, "for": true,
	"from": true, "global": true, "if": true, "import": true, "in": true,
	"is": true, "lambda": true, "nonlocal": true, "not": true, "or": true,
	"pass": true, "raise": true, "return": true, "try": true, "while": true,
	"with": true, "yield": true, "match": true, "case": true,
}

// pyFieldIdentMap generates safe, collision-free identifiers for Python @dataclass fields (appending an underscore only for keywords to preserve DX).
func pyFieldIdentMap(fields []ResolvedField) map[string]string {
	used := make(map[string]bool, len(fields))
	res := make(map[string]string, len(fields))
	for _, f := range fields {
		if !pyKeywords[f.Name] {
			used[f.Name] = true
			res[f.Name] = f.Name
		}
	}
	for _, f := range fields {
		if _, ok := res[f.Name]; ok {
			continue
		}
		cand := f.Name + "_"
		if !used[cand] {
			used[cand] = true
			res[f.Name] = cand
			continue
		}
		for i := 2; ; i++ {
			cand = fmt.Sprintf("%s_%d", f.Name, i)
			if !used[cand] {
				used[cand] = true
				res[f.Name] = cand
				break
			}
		}
	}
	return res
}

func usesVecMapSumKind(e *Expr, wantDec bool) bool {
	if e == nil || e.Kind != ExprCall {
		return false
	}
	if e.Op == "vec_map_sum" {
		isDec := e.Ty != nil && e.Ty.Kind == TyDecimal
		if isDec == wantDec {
			return true
		}
	}
	for _, a := range e.Args {
		if usesVecMapSumKind(a, wantDec) {
			return true
		}
	}
	return false
}

// pyEqExpr generates type-aware equality comparison: values containing AlangOpinion (including nested in Record/Vec) compare only (b, d, u, a), ignoring ancestry.
func pyEqExpr(lhs, rhs string, ty *RType, seq *int) string {
	if ty == nil || !typeHasKind(*ty, TyOpinion) {
		return "(" + lhs + " == " + rhs + ")"
	}
	switch ty.Kind {
	case TyOpinion:
		return "_opinion_eq(" + lhs + ", " + rhs + ")"
	case TyRecord:
		*seq++
		aVar := fmt.Sprintf("_ea%d", *seq)
		bVar := fmt.Sprintf("_eb%d", *seq)
		if len(ty.Fields) == 0 {
			return "True"
		}
		parts := make([]string, len(ty.Fields))
		for i, f := range ty.Fields {
			ft := f.Ty
			parts[i] = pyEqExpr(aVar+"["+jsonQ(f.Name)+"]", bVar+"["+jsonQ(f.Name)+"]", &ft, seq)
		}
		return fmt.Sprintf("(lambda %s, %s: (%s))(%s, %s)", aVar, bVar, strings.Join(parts, " and "), lhs, rhs)
	case TyVec:
		if ty.Elem == nil {
			return "(" + lhs + " == " + rhs + ")"
		}
		*seq++
		aVar := fmt.Sprintf("_va%d", *seq)
		bVar := fmt.Sprintf("_vb%d", *seq)
		ea := fmt.Sprintf("_xa%d", *seq)
		eb := fmt.Sprintf("_xb%d", *seq)
		elEq := pyEqExpr(ea, eb, ty.Elem, seq)
		return fmt.Sprintf("(lambda %s, %s: len(%s) == len(%s) and all(%s for %s, %s in zip(%s, %s)))(%s, %s)",
			aVar, bVar, aVar, bVar, elEq, ea, eb, aVar, bVar, lhs, rhs)
	default:
		return "(" + lhs + " == " + rhs + ")"
	}
}

// pyNormAncestryExpr recursively fills in V8 default ancestry bitmasks for AlangOpinion values in input (non-destructive copy, matching VM).
func pyNormAncestryExpr(valExpr string, ty RType, seq *int) string {
	if !typeHasKind(ty, TyOpinion) {
		return valExpr
	}
	switch ty.Kind {
	case TyOpinion:
		return "_with_default_ancestry(" + valExpr + ", _op_slot)"
	case TyRecord:
		*seq++
		rVar := fmt.Sprintf("_nr%d", *seq)
		var overrides []string
		for _, f := range ty.Fields {
			if typeHasKind(f.Ty, TyOpinion) {
				overrides = append(overrides, jsonQ(f.Name)+": "+pyNormAncestryExpr(rVar+"["+jsonQ(f.Name)+"]", f.Ty, seq))
			}
		}
		return fmt.Sprintf("(lambda %s: {**%s, %s})(%s)", rVar, rVar, strings.Join(overrides, ", "), valExpr)
	case TyVec:
		if ty.Elem == nil {
			return valExpr
		}
		*seq++
		elVar := fmt.Sprintf("_ne%d", *seq)
		return fmt.Sprintf("[%s for %s in %s]", pyNormAncestryExpr(elVar, *ty.Elem, seq), elVar, valExpr)
	default:
		return valExpr
	}
}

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
		if e.Op == "let" {
			valPy := pyExprCtx(e.Args[0], bound, seq)
			*seq++
			varName := fmt.Sprintf("_l%d_%s", *seq, e.Name)
			nextBound := make(map[string]string, len(bound)+1)
			for k, v := range bound {
				nextBound[k] = v
			}
			nextBound[e.Name] = varName
			bodyPy := pyExprCtx(e.Args[1], nextBound, seq)
			return fmt.Sprintf("(lambda %s: %s)(%s)", varName, bodyPy, valPy)
		}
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
				nextBound[e.Name] = fmt.Sprintf("_dec_scaled(%s, %d)", iterVar, elemTy.Scale)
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
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && typeHasKind(*e.Args[0].Ty, TyOpinion) {
				return pyEqExpr(a[0], a[1], e.Args[0].Ty, seq)
			}
			return "(" + a[0] + " == " + a[1] + ")"
		case "!=":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && typeHasKind(*e.Args[0].Ty, TyOpinion) {
				return "(not " + pyEqExpr(a[0], a[1], e.Args[0].Ty, seq) + ")"
			}
			return "(" + a[0] + " != " + a[1] + ")"
		case "<", "<=", ">", ">=":
			return "(" + a[0] + " " + e.Op + " " + a[1] + ")"
		case "+":
			acc := a[0]
			for i := 1; i < len(a); i++ {
				acc = "_chk_i64(" + acc + " + " + a[i] + ")"
			}
			return acc
		case "-":
			return "_chk_i64(" + a[0] + " - " + a[1] + ")"
		case "mul_bounded":
			return "_chk_i64(" + a[0] + " * " + a[1] + ")"
		case "len":
			return "len(" + a[0] + ")"
		case "trim":
			return "(" + a[0] + ".strip(_WHITE_SPACE))"
		case "upper":
			return "(" + a[0] + ".translate(_UPPER))"
		case "lower":
			return "(" + a[0] + ".translate(_LOWER))"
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
			hasOp := len(e.Args) >= 1 && e.Args[0].Ty != nil && typeHasKind(*e.Args[0].Ty, TyOpinion)
			if len(a) == 2 {
				if hasOp {
					return pyEqExpr(a[0], a[1], e.Args[0].Ty, seq)
				}
				return "(" + a[0] + " == " + a[1] + ")"
			}
			if hasOp {
				*seq++
				tVar := fmt.Sprintf("_in_t%d", *seq)
				checks := make([]string, len(a)-1)
				for i := 1; i < len(a); i++ {
					checks[i-1] = pyEqExpr(tVar, a[i], e.Args[0].Ty, seq)
				}
				return fmt.Sprintf("(lambda %s: (%s))(%s)", tVar, strings.Join(checks, " or "), a[0])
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
			return "_chk_i64(abs(" + a[0] + "))"
		case "get":
			base := a[0] + "[" + jsonQ(e.Name) + "]"
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("_dec_scaled(%s, %d)", base, e.Ty.Scale)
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
			base := "_alang_at(" + a[0] + ", " + a[1] + ")"
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("_dec_scaled(%s, %d)", base, e.Ty.Scale)
			}
			return base
		case "vec_sum":
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("_vec_sum_dec(%s, %d)", a[0], e.Ty.Scale)
			}
			return "_vec_sum_int(" + a[0] + ")"
		case "vec_map_sum":
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("_vec_map_sum_dec(%s, %s, %d)", a[0], jsonQ(e.Name), e.Ty.Scale)
			}
			return fmt.Sprintf("_vec_map_sum_int(%s, %s)", a[0], jsonQ(e.Name))
		case "scale_mul":
			return fmt.Sprintf("_scale_mul(%s, %s, %s, %s)", a[0], a[1], a[2], jsonQ(e.RoundMode))
		case "opinion":
			return fmt.Sprintf("_make_opinion(%s, %s, %s, %s)", a[0], a[1], a[2], a[3])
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
		case "promote_quorum":
			return fmt.Sprintf("((%s) if _check_quorum(%s, %s, %s) else None)", a[0], a[1], a[2], a[3])
		case "promote_verified":
			return fmt.Sprintf("((%s) if _check_verified(%s) else None)", a[0], a[1])
		}
	}
	return "False"
}

func pyType(ty RType) string {
	switch ty.Kind {
	case TyInt:
		return "int"
	case TyDecimal, TyDecLit:
		return "float | Decimal | str"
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

func pyTypeChecksDyn(varExpr, labelExpr, varID string, ty RType, captureVar string, seq *int) []string {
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
		if captureVar != "" {
			lines = append(lines, "else:", fmt.Sprintf("    %s = int(%s)", captureVar, valVar))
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

func emitPyDataclass(className string, fields []ResolvedField, out *[]string) map[string]string {
	attrMap := pyFieldIdentMap(fields)
	*out = append(*out, "@dataclass(frozen=True)", "class "+className+":")
	if len(fields) == 0 {
		*out = append(*out, "    pass")
	} else {
		for _, f := range fields {
			*out = append(*out, "    "+attrMap[f.Name]+": "+pyType(f.Ty))
		}
	}
	*out = append(*out, "")
	return attrMap
}

func EmitPython(ast ProgramAst, sourceName string) string {
	modNote := ""
	if ast.Module != "" {
		modNote = " (module " + sanitizeCommentText(ast.Module) + ")"
	}
	needDec := usesDecimalAst(ast)
	needScaleMul := astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"scale_mul": true}) })
	needVecSumInt := astAnyEmittedExpr(ast, func(e *Expr) bool { return usesVecSumKind(e, false) })
	needVecSumDec := astAnyEmittedExpr(ast, func(e *Expr) bool { return usesVecSumKind(e, true) })
	needVecMapSumInt := astAnyEmittedExpr(ast, func(e *Expr) bool { return usesVecMapSumKind(e, false) })
	needVecMapSumDec := astAnyEmittedExpr(ast, func(e *Expr) bool { return usesVecMapSumKind(e, true) })
	needChkI64 := needScaleMul || needVecSumInt || needVecSumDec || needVecMapSumInt || needVecMapSumDec ||
		astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"+": true, "-": true, "abs": true, "mul_bounded": true}) })
	needAt := astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"at": true}) })
	needPromoteVerified := astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"promote_verified": true}) })
	needPromoteQuorum := astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"promote_quorum": true}) })
	needMakeOpinion := astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"opinion": true}) })

	typingImport := "from typing import Any"
	if len(ast.Flows) > 0 {
		typingImport = "from typing import Any, Callable"
	}
	out := []string{
		"# Auto-generated by alang; do not edit manually.",
		"# Source: " + sanitizeCommentText(sourceName) + modNote,
		"# Verified by alang static checks and formal verification; zero external dependencies.",
		"from __future__ import annotations",
		"",
		"import datetime",
		"import math",
		"import re",
		"from dataclasses import dataclass, field",
	}
	if needDec {
		out = append(out, "from decimal import Decimal, InvalidOperation")
	}
	out = append(out,
		typingImport,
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
	)
	out = append(out, pyTextHelpers(ast)...)
	if needDec || needChkI64 {
		out = append(out,
			"",
			"_I64_MIN = -9223372036854775808",
			"_I64_MAX = 9223372036854775807",
		)
	}
	if needChkI64 {
		out = append(out,
			"",
			"def _chk_i64(v: int) -> int:",
			"    if v < _I64_MIN or v > _I64_MAX:",
			`        raise ValueError("E_INT64_OVERFLOW")`,
			"    return v",
		)
	}
	if needAt {
		out = append(out,
			"",
			"def _alang_at(xs: list[Any], idx: int) -> Any:",
			"    if type(idx) is not int or idx < 0 or idx >= len(xs):",
			`        raise ValueError("E_INDEX_OUT_OF_BOUNDS")`,
			"    return xs[idx]",
		)
	}
	if needDec {
		out = append(out,
			"",
			`_DEC_STR_RE = re.compile(r"^-?\d+(?:\.\d+)?$")`,
			"",
			"def _to_decimal(value: Any, scale: int) -> tuple[bool, int | str]:",
			"    if type(value) is bool:",
			`        return (False, "not_number")`,
			"    factor = 10 ** scale",
			"    if type(value) is int:",
			"        try:",
			"            if not math.isfinite(float(value)):",
			`                return (False, "not_number")`,
			"        except OverflowError:",
			`            return (False, "not_number")`,
			"        scaled = value * factor",
			"        if scaled < _I64_MIN or scaled > _I64_MAX:",
			`            return (False, "out_of_range")`,
			"        return (True, scaled)",
			"    if isinstance(value, Decimal):",
			"        if not value.is_finite():",
			`            return (False, "not_number")`,
			"        if value == 0:",
			"            return (True, 0)",
			"        if value.adjusted() > 308:",
			`            return (False, "not_number")`,
			"        if value.adjusted() < -scale:",
			`            return (False, "bad_precision")`,
			"        try:",
			"            scaled_d = value * Decimal(factor)",
			"            if scaled_d != scaled_d.to_integral_value():",
			`                return (False, "bad_precision")`,
			"            scaled_i = int(scaled_d)",
			"        except (OverflowError, InvalidOperation, ValueError):",
			`            return (False, "not_number")`,
			"        if scaled_i < _I64_MIN or scaled_i > _I64_MAX:",
			`            return (False, "out_of_range")`,
			"        return (True, scaled_i)",
			"    if type(value) is str:",
			"        if _DEC_STR_RE.fullmatch(value) is None:",
			`            return (False, "not_number")`,
			"        try:",
			"            d = Decimal(value)",
			"        except (InvalidOperation, ValueError):",
			`            return (False, "not_number")`,
			"        if d == 0:",
			"            return (True, 0)",
			"        if d.adjusted() > 308:",
			`            return (False, "not_number")`,
			"        if d.adjusted() < -scale:",
			`            return (False, "bad_precision")`,
			"        scaled_d = d * Decimal(factor)",
			"        if scaled_d != scaled_d.to_integral_value():",
			`            return (False, "bad_precision")`,
			"        scaled_i = int(scaled_d)",
			"        if scaled_i < _I64_MIN or scaled_i > _I64_MAX:",
			`            return (False, "out_of_range")`,
			"        return (True, scaled_i)",
			"    if type(value) is float:",
			"        if not math.isfinite(value):",
			`            return (False, "not_number")`,
			"        raw = value * factor",
			"        if not math.isfinite(raw):",
			`            return (False, "not_number")`,
			"        rounded = round(raw)",
			"        tol = max(1e-9, abs(raw) * 1e-12)",
			"        if abs(raw - rounded) > tol:",
			`            return (False, "bad_precision")`,
			"        if rounded < _I64_MIN or rounded > _I64_MAX:",
			`            return (False, "out_of_range")`,
			"        return (True, int(rounded))",
			`    return (False, "not_number")`,
			"",
			"def _dec_scaled(value: Any, scale: int) -> int:",
			"    ok, res = _to_decimal(value, scale)",
			"    if not ok:",
			`        raise ValueError(f"E_BAD_DECIMAL:{res}")`,
			"    return int(res)",
			"",
			"def _from_decimal(scaled: int, scale: int) -> float:",
			"    return round(scaled) / (10 ** scale)",
		)
	}
	if needVecSumInt {
		out = append(out,
			"",
			"def _vec_sum_int(xs: list[int]) -> int:",
			"    acc = 0",
			"    for x in xs:",
			"        acc = _chk_i64(acc + int(x))",
			"    return acc",
		)
	}
	if needVecSumDec {
		out = append(out,
			"",
			"def _vec_sum_dec(xs: list[Any], scale: int) -> int:",
			"    acc = 0",
			"    for x in xs:",
			"        acc = _chk_i64(acc + _dec_scaled(x, scale))",
			"    return acc",
		)
	}
	if needVecMapSumInt {
		out = append(out,
			"",
			"def _vec_map_sum_int(xs: list[dict[str, Any]], key: str) -> int:",
			"    acc = 0",
			"    for el in xs:",
			"        acc = _chk_i64(acc + int(el[key]))",
			"    return acc",
		)
	}
	if needVecMapSumDec {
		out = append(out,
			"",
			"def _vec_map_sum_dec(xs: list[dict[str, Any]], key: str, scale: int) -> int:",
			"    acc = 0",
			"    for el in xs:",
			"        acc = _chk_i64(acc + _dec_scaled(el[key], scale))",
			"    return acc",
		)
	}
	if needScaleMul {
		out = append(out,
			"",
			"def _scale_mul(val: int, num: int, denom: int, mode: str) -> int:",
			"    if denom <= 0:",
			`        raise ValueError("E_INT64_OVERFLOW")`,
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
			"    return _chk_i64(q)",
		)
	}
	if needPromoteVerified {
		out = append(out,
			"",
			"def _check_verified(guard: bool) -> bool:",
			"    if not guard:",
			`        raise ValueError("E_UNPROVEN_PROMOTION_GATE")`,
			"    return True",
		)
	}
	if needPromoteQuorum {
		out = append(out,
			"",
			"def _check_quorum(op: dict[str, int], min_b: int, max_u: int) -> bool:",
			`    if int(op["b"]) < int(min_b) or int(op["u"]) > int(max_u):`,
			`        raise ValueError("E_UNPROVEN_PROMOTION_GATE")`,
			"    return True",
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
			`    if "ancestry" in v and v["ancestry"] is not None:`,
			`        anc = v["ancestry"]`,
			"        if type(anc) is not int or anc < 0:",
			"            return False",
			`    return v["b"] + v["d"] + v["u"] == 1_000_000`,
			"",
			"def _with_default_ancestry(o: dict[str, int], slot: list[int]) -> dict[str, int]:",
			"    idx = slot[0]",
			"    slot[0] = idx + 1",
			`    anc = o.get("ancestry")`,
			"    res = dict(o)",
			"    if anc is None or int(anc) == 0:",
			`        res["ancestry"] = 1 << (idx % 64)`,
			"    else:",
			`        res["ancestry"] = int(anc)`,
			"    return res",
			"",
			"def _opinion_eq(a: dict[str, int], b: dict[str, int]) -> bool:",
			`    return a["b"] == b["b"] and a["d"] == b["d"] and a["u"] == b["u"] and a["a"] == b["a"]`,
		)
		if needMakeOpinion {
			out = append(out,
				"",
				"def _make_opinion(b: int, d: int, u: int, a: int) -> dict[str, int]:",
				"    if b < 0 or b > 1_000_000 or d < 0 or d > 1_000_000 or u < 0 or u > 1_000_000 or a < 0 or a > 1_000_000 or b + d + u != 1_000_000:",
				`        raise ValueError("E_OPINION_SIMPLEX")`,
				`    return {"b": b, "d": d, "u": u, "a": a}`,
			)
		}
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
				`    anc = o.get("ancestry")`,
				"    if anc is not None and int(anc) != 0:",
				`        res["ancestry"] = int(anc)`,
				"    return res",
			)
		}
		if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"consensus": true}) }) {
			out = append(out,
				"",
				"def _opinion_consensus(w1: dict[str, int], w2: dict[str, int]) -> dict[str, int]:",
				"    S = 1_000_000",
				`    a1 = int(w1.get("ancestry") or 0)`,
				`    a2 = int(w2.get("ancestry") or 0)`,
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
		"def _get(data: Any, name: str, attr: str | None = None) -> Any:",
		"    if isinstance(data, dict):",
		"        return data.get(name)",
		"    return getattr(data, attr if attr is not None else name, None)",
	)

	emitPyCheckUnit := func(kind, name string, resolved []ResolvedField, clauses []RequireClause) {
		P := pascal(name)
		out = append(out, "", "# ---------- "+kind+" "+name+" ----------")
		attrMap := emitPyDataclass(P+"Input", resolved, &out)
		out = append(out, "def check_"+sanitizeCodeIdent(name)+"(data: "+P+"Input | dict[str, Any]) -> dict[str, Any]:", "    errors: list[str] = []")
		for _, f := range resolved {
			if attr := attrMap[f.Name]; attr != f.Name {
				out = append(out, fmt.Sprintf("    _in_%s = _get(data, %s, %s)", f.Name, jsonQ(f.Name), jsonQ(attr)))
			} else {
				out = append(out, "    _in_"+f.Name+" = _get(data, "+jsonQ(f.Name)+")")
			}
		}
		for _, f := range resolved {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "    _dec_"+f.Name+" = 0")
			}
		}
		seq := 0
		for _, f := range resolved {
			capVar := ""
			if f.Ty.Kind == TyDecimal {
				capVar = "_dec_" + f.Name
			}
			for _, l := range pyTypeChecksDyn("_in_"+f.Name, jsonQ(f.Name), f.Name, f.Ty, capVar, &seq) {
				out = append(out, "    "+l)
			}
		}
		out = append(out, "    if errors:", `        return {"ok": False, "errors": errors}`)
		baseBound := map[string]string{}
		hasOpInput := false
		for _, f := range resolved {
			if typeHasKind(f.Ty, TyOpinion) {
				if !hasOpInput {
					out = append(out, "    _op_slot = [0]")
					hasOpInput = true
				}
				normVar := "_op_" + f.Name
				out = append(out, "    "+normVar+" = "+pyNormAncestryExpr("_in_"+f.Name, f.Ty, &seq))
				baseBound[f.Name] = normVar
			}
		}
		for _, req := range clauses {
			exprPy := pyExprCtx(req.Expr, baseBound, &seq)
			if exprCanRuntimeFail(req.Expr) {
				out = append(out,
					"    try:",
					"        if not "+exprPy+":",
					"            errors.append("+jsonQ(req.Code)+")",
					"    except ValueError as _e:",
					"        errors.append(str(_e))",
				)
			} else {
				out = append(out, "    if not "+exprPy+":", "        errors.append("+jsonQ(req.Code)+")")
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
		inAttrMap := emitPyDataclass(P+"Input", tr.ResolvedInputs, &out)
		emitPyDataclass(P+"Output", tr.ResolvedOutputs, &out)
		out = append(out, "def transform_"+sanitizeCodeIdent(tr.Name)+"(data: "+P+"Input | dict[str, Any]) -> dict[str, Any]:", "    errors: list[str] = []")
		for _, f := range tr.ResolvedInputs {
			if attr := inAttrMap[f.Name]; attr != f.Name {
				out = append(out, fmt.Sprintf("    _in_%s = _get(data, %s, %s)", f.Name, jsonQ(f.Name), jsonQ(attr)))
			} else {
				out = append(out, "    _in_"+f.Name+" = _get(data, "+jsonQ(f.Name)+")")
			}
		}
		for _, f := range tr.ResolvedInputs {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "    _dec_"+f.Name+" = 0")
			}
		}
		seq := 0
		for _, f := range tr.ResolvedInputs {
			capVar := ""
			if f.Ty.Kind == TyDecimal {
				capVar = "_dec_" + f.Name
			}
			for _, l := range pyTypeChecksDyn("_in_"+f.Name, jsonQ(f.Name), f.Name, f.Ty, capVar, &seq) {
				out = append(out, "    "+l)
			}
		}
		out = append(out, "    if errors:", `        return {"ok": False, "errors": errors}`)
		baseBound := map[string]string{}
		hasOpInput := false
		for _, f := range tr.ResolvedInputs {
			if typeHasKind(f.Ty, TyOpinion) {
				if !hasOpInput {
					out = append(out, "    _op_slot = [0]")
					hasOpInput = true
				}
				normVar := "_op_" + f.Name
				out = append(out, "    "+normVar+" = "+pyNormAncestryExpr("_in_"+f.Name, f.Ty, &seq))
				baseBound[f.Name] = normVar
			}
		}
		for _, req := range tr.Requires {
			exprPy := pyExprCtx(req.Expr, baseBound, &seq)
			if exprCanRuntimeFail(req.Expr) {
				out = append(out,
					"    try:",
					"        if not "+exprPy+":",
					"            errors.append("+jsonQ(req.Code)+")",
					"    except ValueError as _e:",
					"        errors.append(str(_e))",
				)
			} else {
				out = append(out, "    if not "+exprPy+":", "        errors.append("+jsonQ(req.Code)+")")
			}
		}
		outTypes := map[string]RType{}
		for _, f := range tr.ResolvedOutputs {
			outTypes[f.Name] = f.Ty
		}
		out = append(out, "    if errors:", `        return {"ok": False, "errors": errors}`)
		emitsCanFail := false
		for _, em := range tr.Emits {
			if exprCanRuntimeFail(em.Expr) {
				emitsCanFail = true
				break
			}
		}
		ind := "    "
		if emitsCanFail {
			out = append(out, "    try:")
			ind = "        "
		}
		out = append(out, ind+"value: dict[str, Any] = {")
		for _, em := range tr.Emits {
			body := pyExprCtx(em.Expr, baseBound, &seq)
			if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
				body = fmt.Sprintf("_from_decimal(%s, %d)", body, oTy.Scale)
			}
			out = append(out, ind+"    "+jsonQ(em.Field)+": "+body+",")
		}
		out = append(out, ind+"}")
		if emitsCanFail {
			out = append(out,
				"    except ValueError as _e:",
				"        errors.append(str(_e))",
				`        return {"ok": False, "errors": errors}`,
			)
		}
		hasEnsures := len(tr.Ensures) > 0
		if hasEnsures {
			for _, f := range tr.ResolvedOutputs {
				if f.Ty.Kind == TyDecimal {
					out = append(out, "    _out_dec_"+f.Name+" = 0")
				}
			}
		}
		for _, f := range tr.ResolvedOutputs {
			outCapVar := ""
			if hasEnsures && f.Ty.Kind == TyDecimal {
				outCapVar = "_out_dec_" + f.Name
			}
			for _, l := range pyTypeChecksDyn("value["+jsonQ(f.Name)+"]", jsonQ("output:"+f.Name), "out_"+f.Name, f.Ty, outCapVar, &seq) {
				out = append(out, "    "+l)
			}
		}
		if hasEnsures {
			out = append(out, "    if errors:", `        return {"ok": False, "errors": errors}`)
			ensBound := make(map[string]string, len(baseBound)+len(tr.ResolvedOutputs))
			for k, v := range baseBound {
				ensBound[k] = v
			}
			for _, f := range tr.ResolvedOutputs {
				if f.Ty.Kind == TyDecimal {
					ensBound[f.Name] = "_out_dec_" + f.Name
				} else {
					ensBound[f.Name] = "value[" + jsonQ(f.Name) + "]"
				}
			}
			for _, ens := range tr.Ensures {
				ensPy := pyExprCtx(ens.Expr, ensBound, &seq)
				if exprCanRuntimeFail(ens.Expr) {
					out = append(out,
						"    try:",
						"        if not "+ensPy+":",
						"            errors.append("+jsonQ(ens.Code)+")",
						"    except ValueError as _e:",
						"        errors.append(str(_e))",
					)
				} else {
					out = append(out, "    if not "+ensPy+":", "        errors.append("+jsonQ(ens.Code)+")")
				}
			}
		}
		out = append(out, `    return {"ok": True, "value": value} if not errors else {"ok": False, "errors": errors}`)
	}

	fnByRule := map[string]string{}
	for _, r := range ast.Rules {
		fnByRule[r.Name] = "check_" + sanitizeCodeIdent(r.Name)
	}
	for _, m := range ast.Memories {
		fnByRule[m.Name] = "check_" + sanitizeCodeIdent(m.Name)
	}
	for _, t := range ast.Transforms {
		fnByRule[t.Name] = "transform_" + sanitizeCodeIdent(t.Name)
	}

	for _, flow := range ast.Flows {
		P := pascal(flow.Name)
		safeFlow := sanitizeCodeIdent(flow.Name)
		U := strings.ToUpper(safeFlow)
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
		gatePrincipals := map[string]string{}
		for g, p := range flow.GatePrincipals {
			gatePrincipals[g] = p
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
			"_"+U+"_GATE_PRINCIPALS: dict[str, str] = "+jsonQ(gatePrincipals),
			"_"+U+"_EFFECT_GATES: dict[str, list[str]] = "+jsonQ(gatesByEff),
			"_"+U+"_EFFECT_RULES: dict[str, list[str]] = "+jsonQ(rulesByEff),
			"_"+U+"_RULE_CHECKERS: dict[str, Any] = {")
		for _, rn := range usedRules {
			if fn, ok := fnByRule[rn]; ok {
				out = append(out, "    "+jsonQ(rn)+": "+fn+",")
			}
		}
		out = append(out, "}", "",
			"def create_"+safeFlow+"() -> "+P+"Context:",
			"    return "+P+"Context(state="+jsonQ(flow.Start)+")", "",
			"def step_"+safeFlow+"(",
			"    ctx: "+P+"Context,",
			"    action: str,",
			"    rule_inputs: dict[str, Any] | None = None,",
			`    principal: str = "agent",`,
			"    authorize_gate: Callable[[str, str], bool] | None = None,",
			") -> dict[str, Any]:",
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
			`    caller_principal = (principal or "agent").strip().lower() or "agent"`,
			`    for gate in edge["passes"]:`,
			`        req_p = _`+U+`_GATE_PRINCIPALS.get(gate, "any")`,
			`        if req_p not in ("", "any"):`,
			"            allowed = bool(authorize_gate(gate, req_p)) if authorize_gate is not None else (caller_principal == req_p)",
			"            if not allowed:",
			`                return {"ok": False, "error": f"principal_forbidden:{gate}:requires_{req_p}"}`,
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
