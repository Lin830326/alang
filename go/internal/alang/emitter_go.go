package alang

import (
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
)

func goTypeComparable(ty RType) bool {
	switch ty.Kind {
	case TyVec:
		return false
	case TyRecord:
		for _, f := range ty.Fields {
			if !goTypeComparable(f.Ty) {
				return false
			}
		}
		return true
	default:
		return true
	}
}

var goLangKeywords = map[string]bool{
	"break": true, "case": true, "chan": true, "const": true, "continue": true,
	"default": true, "defer": true, "else": true, "fallthrough": true, "for": true,
	"func": true, "go": true, "goto": true, "if": true, "import": true,
	"interface": true, "map": true, "package": true, "range": true, "return": true,
	"select": true, "struct": true, "switch": true, "type": true, "var": true,
}

// sanitizeGoPkgName 嚴格驗證 Go package 名稱（僅允許 ^[a-z][a-z0-9_]*$ 且不得為 Go 保留字），非法則安全回退 "alangspec"。
func sanitizeGoPkgName(pkgName string) string {
	s := strings.TrimSpace(pkgName)
	if len(s) == 0 || goLangKeywords[s] {
		return "alangspec"
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if i == 0 {
			if c < 'a' || c > 'z' {
				return "alangspec"
			}
		} else {
			if !((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_') {
				return "alangspec"
			}
		}
	}
	return s
}

func usesReflectEq(e *Expr) bool {
	if e == nil || e.Kind != ExprCall {
		return false
	}
	if (e.Op == "=" || e.Op == "!=" || e.Op == "in") && len(e.Args) >= 1 && e.Args[0].Ty != nil && !goTypeComparable(*e.Args[0].Ty) {
		return true
	}
	for _, a := range e.Args {
		if usesReflectEq(a) {
			return true
		}
	}
	return false
}

func usesStrLenExpr(e *Expr) bool {
	if e == nil || e.Kind != ExprCall {
		return false
	}
	if e.Op == "len" {
		if len(e.Args) >= 1 && e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
			return usesStrLenExpr(e.Args[0])
		}
		return true
	}
	for _, a := range e.Args {
		if usesStrLenExpr(a) {
			return true
		}
	}
	return false
}

func tyNeedsGoCheck(ty RType) bool {
	switch ty.Kind {
	case TyBool:
		return false
	case TyRecord:
		for _, f := range ty.Fields {
			if tyNeedsGoCheck(f.Ty) {
				return true
			}
		}
		return false
	default:
		return true
	}
}

func tyUsesFmtForVec(ty RType) bool {
	switch ty.Kind {
	case TyVec:
		if ty.Elem != nil && tyNeedsGoCheck(*ty.Elem) {
			return true
		}
		if ty.Elem != nil {
			return tyUsesFmtForVec(*ty.Elem)
		}
		return false
	case TyRecord:
		for _, f := range ty.Fields {
			if tyUsesFmtForVec(f.Ty) {
				return true
			}
		}
	}
	return false
}

func exprUsesVar(e *Expr, name string) bool {
	if e == nil {
		return false
	}
	if e.Kind == ExprVar {
		return e.Name == name
	}
	if e.Kind == ExprCall {
		if e.Op == "forall_vec" || e.Op == "exists_vec" {
			if len(e.Args) >= 1 && exprUsesVar(e.Args[0], name) {
				return true
			}
			if e.Name != name && len(e.Args) >= 2 && exprUsesVar(e.Args[1], name) {
				return true
			}
			return false
		}
		for _, a := range e.Args {
			if exprUsesVar(a, name) {
				return true
			}
		}
	}
	return false
}

func usesVecSumKind(e *Expr, wantDec bool) bool {
	if e == nil || e.Kind != ExprCall {
		return false
	}
	if e.Op == "vec_sum" {
		isDec := e.Ty != nil && e.Ty.Kind == TyDecimal
		if isDec == wantDec {
			return true
		}
	}
	for _, a := range e.Args {
		if usesVecSumKind(a, wantDec) {
			return true
		}
	}
	return false
}

func goExpr(e *Expr) string {
	seq := 0
	return goExprCtx(e, nil, &seq)
}

func goExprCtx(e *Expr, bound map[string]string, seq *int) string {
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
		if bound != nil {
			if rep, ok := bound[e.Name]; ok {
				return rep
			}
		}
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return "_dec_" + e.Name
		}
		return "in." + pascal(e.Name)
	case ExprCall:
		if e.Op == "forall_vec" || e.Op == "exists_vec" {
			vecGo := goExprCtx(e.Args[0], bound, seq)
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
			used := exprUsesVar(e.Args[1], e.Name)
			var loopHead string
			if !used {
				nextBound[e.Name] = iterVar
				loopHead = fmt.Sprintf("for range %s { ", vecGo)
			} else if elemTy != nil && elemTy.Kind == TyDecimal {
				scaledVar := iterVar + "_dec"
				nextBound[e.Name] = scaledVar
				loopHead = fmt.Sprintf("for _, %s := range %s { %s := int64(math.Round((%s) * %d)); ", iterVar, vecGo, scaledVar, iterVar, pow10(elemTy.Scale))
			} else {
				nextBound[e.Name] = iterVar
				loopHead = fmt.Sprintf("for _, %s := range %s { ", iterVar, vecGo)
			}
			bodyGo := goExprCtx(e.Args[1], nextBound, seq)
			if e.Op == "forall_vec" {
				return fmt.Sprintf("func() bool { %sif !(%s) { return false } }; return true }()", loopHead, bodyGo)
			}
			return fmt.Sprintf("func() bool { %sif %s { return true } }; return false }()", loopHead, bodyGo)
		}

		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = goExprCtx(arg, bound, seq)
		}
		switch e.Op {
		case "=":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && !goTypeComparable(*e.Args[0].Ty) {
				return "reflect.DeepEqual(" + a[0] + ", " + a[1] + ")"
			}
			return "(" + a[0] + " == " + a[1] + ")"
		case "!=":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && !goTypeComparable(*e.Args[0].Ty) {
				return "(!reflect.DeepEqual(" + a[0] + ", " + a[1] + "))"
			}
			return "(" + a[0] + " != " + a[1] + ")"
		case "<", "<=", ">", ">=", "+", "-":
			return "(" + a[0] + " " + e.Op + " " + a[1] + ")"
		case "len":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				return "int64(len(" + a[0] + "))"
			}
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
			useReflect := len(e.Args) >= 1 && e.Args[0].Ty != nil && !goTypeComparable(*e.Args[0].Ty)
			if len(a) == 2 {
				if useReflect {
					return "reflect.DeepEqual(" + a[0] + ", " + a[1] + ")"
				}
				return "(" + a[0] + " == " + a[1] + ")"
			}
			checks := make([]string, len(a)-1)
			for i := 1; i < len(a); i++ {
				if useReflect {
					checks[i-1] = "reflect.DeepEqual(" + a[0] + ", " + a[i] + ")"
				} else {
					checks[i-1] = "(" + a[0] + " == " + a[i] + ")"
				}
			}
			return "(" + strings.Join(checks, " || ") + ")"
		case "min":
			return "min(" + a[0] + ", " + a[1] + ")"
		case "max":
			return "max(" + a[0] + ", " + a[1] + ")"
		case "abs":
			return "alangAbs(" + a[0] + ")"
		case "get":
			base := a[0] + "." + pascal(e.Name)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("int64(math.Round((%s) * %d))", base, pow10(e.Ty.Scale))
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
					val = fmt.Sprintf("fromDecimal(%s, %d)", val, ft.Scale)
				}
				parts[i] = pascal(fn) + ": " + val
			}
			return pascal(e.Name) + "{" + strings.Join(parts, ", ") + "}"
		case "vec_lit":
			sliceType := "[]any"
			if e.Ty != nil {
				sliceType = goType(*e.Ty)
			}
			isDecElem := e.Ty != nil && e.Ty.Kind == TyVec && e.Ty.Elem != nil && e.Ty.Elem.Kind == TyDecimal
			elemScale := 0
			if isDecElem {
				elemScale = e.Ty.Elem.Scale
			}
			parts := make([]string, len(a))
			for i, val := range a {
				if isDecElem {
					parts[i] = fmt.Sprintf("fromDecimal(%s, %d)", val, elemScale)
				} else {
					parts[i] = val
				}
			}
			return sliceType + "{" + strings.Join(parts, ", ") + "}"
		case "at":
			base := "(" + a[0] + "[" + a[1] + "])"
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("int64(math.Round(%s * %d))", base, pow10(e.Ty.Scale))
			}
			return base
		case "vec_sum":
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("alangVecSumDec(%s, %d)", a[0], pow10(e.Ty.Scale))
			}
			return "alangVecSumInt(" + a[0] + ")"
		case "vec_map_sum":
			*seq++
			sVar := fmt.Sprintf("_s%d", *seq)
			elVar := fmt.Sprintf("_el%d", *seq)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("func() int64 { var %s int64; for _, %s := range %s { %s += int64(math.Round((%s.%s) * %d)) }; return %s }()",
					sVar, elVar, a[0], sVar, elVar, pascal(e.Name), pow10(e.Ty.Scale), sVar)
			}
			return fmt.Sprintf("func() int64 { var %s int64; for _, %s := range %s { %s += %s.%s }; return %s }()",
				sVar, elVar, a[0], sVar, elVar, pascal(e.Name), sVar)
		case "scale_mul":
			return fmt.Sprintf("alangScaleMul(%s, %s, %s, %s)", a[0], a[1], a[2], jsonQ(e.RoundMode))
		case "opinion":
			return fmt.Sprintf("AlangOpinion{B: %s, D: %s, U: %s, A: %s}", a[0], a[1], a[2], a[3])
		case "belief":
			return "(" + a[0] + ".B)"
		case "disbelief":
			return "(" + a[0] + ".D)"
		case "uncertainty":
			return "(" + a[0] + ".U)"
		case "expected_prob":
			return "alangOpinionExpectedProb(" + a[0] + ")"
		case "decay":
			return "alangOpinionDecay(" + a[0] + ", " + a[1] + ")"
		case "consensus":
			return "alangOpinionConsensus(" + a[0] + ", " + a[1] + ")"
		case "promote_quorum", "promote_verified":
			return a[0]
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
	case TyRecord:
		if ty.Name != "" {
			return pascal(ty.Name)
		}
		parts := make([]string, len(ty.Fields))
		for i, f := range ty.Fields {
			parts[i] = pascal(f.Name) + " " + goType(f.Ty)
		}
		return "struct{ " + strings.Join(parts, "; ") + " }"
	case TyVec:
		if ty.Elem == nil {
			return "[]any"
		}
		return "[]" + goType(*ty.Elem)
	case TyOpinion:
		return "AlangOpinion"
	default:
		return "string"
	}
}

func goTypeChecksDyn(varExpr, labelExpr, varID string, ty RType, captureName string, seq *int) []string {
	push := func(r string) string {
		if strings.HasPrefix(labelExpr, `"`) && strings.HasSuffix(labelExpr, `"`) {
			var s string
			_ = json.Unmarshal([]byte(labelExpr), &s)
			return "errors = append(errors, " + jsonQ(s+":"+r) + ")"
		}
		return "errors = append(errors, " + labelExpr + "+" + jsonQ(":"+r) + ")"
	}
	pushDyn := func(suffixExpr string) string {
		if strings.HasPrefix(labelExpr, `"`) && strings.HasSuffix(labelExpr, `"`) {
			var s string
			_ = json.Unmarshal([]byte(labelExpr), &s)
			return "errors = append(errors, " + jsonQ(s+":") + "+" + suffixExpr + ")"
		}
		return "errors = append(errors, " + labelExpr + ` + ":" + ` + suffixExpr + ")"
	}
	switch ty.Kind {
	case TyInt:
		return []string{fmt.Sprintf("if %s < %d || %s > %d { %s }", varExpr, ty.Min, varExpr, ty.Max, push("out_of_range"))}
	case TyDecimal:
		scVar, errVar := "_sc_"+varID, "_scErr_"+varID
		lines := []string{
			fmt.Sprintf("if %s, %s := toDecimal(%s, %d); %s != \"\" {", scVar, errVar, varExpr, ty.Scale, errVar),
			"\t" + pushDyn(errVar),
			fmt.Sprintf("} else if %s < %d || %s > %d {", scVar, ty.Min, scVar, ty.Max),
			"\t" + push("out_of_range"),
		}
		if captureName != "" {
			lines = append(lines, "} else {", fmt.Sprintf("\t_dec_%s = %s", captureName, scVar))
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
	case TyOpinion:
		return []string{"if !isValidOpinion(" + varExpr + ") { " + push("bad_opinion") + " }"}
	case TyRecord:
		var lines []string
		for _, rf := range ty.Fields {
			*seq++
			subID := fmt.Sprintf("f%d_%s", *seq, rf.Name)
			var subLabel string
			if strings.HasPrefix(labelExpr, `"`) && strings.HasSuffix(labelExpr, `"`) {
				var s string
				_ = json.Unmarshal([]byte(labelExpr), &s)
				subLabel = jsonQ(s + "." + rf.Name)
			} else {
				subLabel = labelExpr + " + " + jsonQ("."+rf.Name)
			}
			lines = append(lines, goTypeChecksDyn(varExpr+"."+pascal(rf.Name), subLabel, subID, rf.Ty, "", seq)...)
		}
		return lines
	case TyVec:
		lines := []string{
			fmt.Sprintf("if vLen := int64(len(%s)); vLen < %d || vLen > %d { %s }", varExpr, ty.Min, ty.Max, push("bad_length")),
		}
		if ty.Elem != nil && tyNeedsGoCheck(*ty.Elem) {
			*seq++
			idxVar := fmt.Sprintf("_i%d", *seq)
			elVar := fmt.Sprintf("_el%d", *seq)
			subID := fmt.Sprintf("e%d", *seq)
			var subLabel string
			if strings.HasPrefix(labelExpr, `"`) && strings.HasSuffix(labelExpr, `"`) {
				var s string
				_ = json.Unmarshal([]byte(labelExpr), &s)
				subLabel = fmt.Sprintf(`fmt.Sprintf("%s[%%d]", %s)`, s, idxVar)
			} else {
				subLabel = fmt.Sprintf(`fmt.Sprintf("%%s[%%d]", %s, %s)`, labelExpr, idxVar)
			}
			elemLines := goTypeChecksDyn(elVar, subLabel, subID, *ty.Elem, "", seq)
			if len(elemLines) > 0 {
				lines = append(lines, fmt.Sprintf("} else { for %s, %s := range %s {", idxVar, elVar, varExpr))
				// 調整上一行把結尾 "}" 移除以銜接 else
				lines[0] = fmt.Sprintf("if vLen := int64(len(%s)); vLen < %d || vLen > %d { %s", varExpr, ty.Min, ty.Max, push("bad_length"))
				for _, l := range elemLines {
					lines = append(lines, "\t"+l)
				}
				lines = append(lines, "} }")
			}
		}
		return lines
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
	pkgName = sanitizeGoPkgName(pkgName)
	// 精確計算需要的標準庫 import（Go 不允許任何未使用的 import）
	needFmt := false
	needDate := false
	needDateDiff := false
	needAbs := false
	needStrLen := false
	needStrings := false
	needIf := false
	needMath := usesDecimalAst(ast)
	needScaleMul := false
	needVecSumInt := false
	needVecSumDec := false
	needConsensus := false
	needDecay := false
	needExpectedProb := false
	needOpinion := usesOpinionAst(ast)
	needReflect := false
	needSlices := len(ast.Flows) > 0

	scanTy := func(ty RType) {
		if typeHasKind(ty, TyDate) {
			needDate = true
		}
		if typeHasKind(ty, TyStr) {
			needStrLen = true
		}
		if tyUsesFmtForVec(ty) {
			needFmt = true
		}
	}
	scanExpr := func(e *Expr) {
		if usesStrLenExpr(e) {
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
		if usesExprOp(e, map[string]bool{"scale_mul": true}) {
			needScaleMul = true
		}
		if usesVecSumKind(e, false) {
			needVecSumInt = true
		}
		if usesVecSumKind(e, true) {
			needVecSumDec = true
			needMath = true
		}
		if usesExprOp(e, map[string]bool{"consensus": true}) {
			needConsensus = true
		}
		if usesExprOp(e, map[string]bool{"decay": true}) {
			needDecay = true
		}
		if usesExprOp(e, map[string]bool{"expected_prob": true}) {
			needExpectedProb = true
		}
		if usesReflectEq(e) {
			needReflect = true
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
	for _, m := range ast.Memories {
		for _, f := range m.Resolved {
			scanTy(f.Ty)
		}
		for _, inv := range m.Invariants {
			scanExpr(inv.Expr)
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

	var imports []string
	if needFmt {
		imports = append(imports, `"fmt"`)
	}
	if needMath {
		imports = append(imports, `"math"`)
	}
	if needScaleMul || needConsensus {
		imports = append(imports, `"math/big"`)
	}
	if needReflect {
		imports = append(imports, `"reflect"`)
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
		modNote = "（module " + sanitizeCommentText(ast.Module) + "）"
	}
	out := []string{
		"// Code generated by alang. DO NOT EDIT.",
		"// 來源：" + sanitizeCommentText(sourceName) + modNote,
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
			"\tif len(v) != 10 || v[:5] == \"0000-\" { return false }",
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
	if needVecSumInt {
		out = append(out,
			"func alangVecSumInt(xs []int64) int64 {",
			"\tvar total int64",
			"\tfor _, v := range xs { total += v }",
			"\treturn total",
			"}",
			"",
		)
	}
	if needVecSumDec {
		out = append(out,
			"func alangVecSumDec(xs []float64, mult float64) int64 {",
			"\tvar total int64",
			"\tfor _, v := range xs { total += int64(math.Round(v * mult)) }",
			"\treturn total",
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
	if needScaleMul {
		out = append(out,
			"func alangScaleMul(val, num, denom int64, mode string) int64 {",
			"\tif denom <= 0 { return 0 }",
			"\tp := new(big.Int).Mul(big.NewInt(val), big.NewInt(num))",
			"\td := big.NewInt(denom)",
			"\tq, r := new(big.Int), new(big.Int)",
			"\tq.DivMod(p, d, r)",
			"\tswitch mode {",
			"\tcase \"round_ceil\":",
			"\t\tif r.Sign() != 0 { q.Add(q, big.NewInt(1)) }",
			"\tcase \"round_half_even\":",
			"\t\ttwoR := new(big.Int).Lsh(r, 1)",
			"\t\tcmp := twoR.Cmp(d)",
			"\t\tif cmp > 0 || (cmp == 0 && q.Bit(0) == 1) { q.Add(q, big.NewInt(1)) }",
			"\t}",
			"\treturn q.Int64()",
			"}",
			"",
		)
	}
	if needOpinion {
		out = append(out,
			"type AlangOpinion struct {",
			"\tB        int64  `json:\"b\"`",
			"\tD        int64  `json:\"d\"`",
			"\tU        int64  `json:\"u\"`",
			"\tA        int64  `json:\"a\"`",
			"\tAncestry uint64 `json:\"ancestry,omitempty\"`",
			"}",
			"",
			"func isValidOpinion(o AlangOpinion) bool {",
			"\tif o.B < 0 || o.B > 1000000 || o.D < 0 || o.D > 1000000 || o.U < 0 || o.U > 1000000 || o.A < 0 || o.A > 1000000 {",
			"\t\treturn false",
			"\t}",
			"\treturn o.B+o.D+o.U == 1000000",
			"}",
			"",
		)
	}
	if needExpectedProb {
		out = append(out,
			"func alangOpinionExpectedProb(o AlangOpinion) int64 {",
			"\treturn o.B + (o.U*o.A)/1000000",
			"}",
			"",
		)
	}
	if needDecay {
		out = append(out,
			"func alangOpinionDecay(o AlangOpinion, factor int64) AlangOpinion {",
			"\tif factor < 0 { factor = 0 }",
			"\tif factor > 1000000 { factor = 1000000 }",
			"\tnb := (o.B * factor) / 1000000",
			"\tnd := (o.D * factor) / 1000000",
			"\tnu := 1000000 - nb - nd",
			"\tif nu < 0 { nu = 0 }",
			"\treturn AlangOpinion{B: nb, D: nd, U: nu, A: o.A, Ancestry: o.Ancestry}",
			"}",
			"",
		)
	}
	if needConsensus {
		out = append(out,
			"func alangOpinionConsensus(w1, w2 AlangOpinion) AlangOpinion {",
			"\tif w1.Ancestry != 0 && w2.Ancestry != 0 && (w1.Ancestry&w2.Ancestry) != 0 {",
			"\t\tpanic(\"E_EPISTEMIC_ECHO_CHAMBER\")",
			"\t}",
			"\tanc := w1.Ancestry | w2.Ancestry",
			"\tif w1.U == 0 && w2.U == 0 {",
			"\t\tb := (w1.B + w2.B) / 2",
			"\t\treturn AlangOpinion{B: b, D: 1000000 - b, U: 0, A: (w1.A + w2.A) / 2, Ancestry: anc}",
			"\t}",
			"\tS := big.NewInt(1000000)",
			"\tu1, u2 := big.NewInt(w1.U), big.NewInt(w2.U)",
			"\tb1, b2 := big.NewInt(w1.B), big.NewInt(w2.B)",
			"\td1, d2 := big.NewInt(w1.D), big.NewInt(w2.D)",
			"\tk := new(big.Int).Add(new(big.Int).Mul(u1, S), new(big.Int).Mul(u2, S))",
			"\tk.Sub(k, new(big.Int).Mul(u1, u2))",
			"\tif k.Sign() <= 0 {",
			"\t\tb := (w1.B + w2.B) / 2",
			"\t\treturn AlangOpinion{B: b, D: 1000000 - b, U: 0, A: (w1.A + w2.A) / 2, Ancestry: anc}",
			"\t}",
			"\tbNum := new(big.Int).Add(new(big.Int).Mul(b1, u2), new(big.Int).Mul(b2, u1))",
			"\tbNum.Mul(bNum, S)",
			"\tnb := new(big.Int).Div(bNum, k).Int64()",
			"\tdNum := new(big.Int).Add(new(big.Int).Mul(d1, u2), new(big.Int).Mul(d2, u1))",
			"\tdNum.Mul(dNum, S)",
			"\tnd := new(big.Int).Div(dNum, k).Int64()",
			"\tnu := 1000000 - nb - nd",
			"\tif nu < 0 {",
			"\t\tnu = 0",
			"\t\tif nb+nd > 1000000 { nd = 1000000 - nb }",
			"\t}",
			"\treturn AlangOpinion{B: nb, D: nd, U: nu, A: (w1.A + w2.A) / 2, Ancestry: anc}",
			"}",
			"",
		)
	}

	for _, rec := range resolveAstRecordTypes(ast) {
		out = append(out, "type "+pascal(rec.Name)+" struct {")
		for _, f := range rec.Fields {
			out = append(out, fmt.Sprintf("\t%s %s `json:\"%s\"`", pascal(f.Name), goType(f.Ty), f.Name))
		}
		out = append(out, "}", "")
	}

	if len(ast.Rules) > 0 || len(ast.Memories) > 0 {
		out = append(out,
			"type RuleResult struct {",
			"\tOk     bool     `json:\"ok\"`",
			"\tErrors []string `json:\"errors,omitempty\"`",
			"}",
		)
	}

	emitGoCheckUnit := func(kind, name string, resolved []ResolvedField, clauses []RequireClause) {
		P := pascal(name)
		hasCons := unitUsesConsensus(clauses, nil)
		out = append(out, "", "// ---------- "+kind+" "+name+" ----------", "type "+P+"Input struct {")
		for _, f := range resolved {
			out = append(out, fmt.Sprintf("\t%s %s `json:\"%s\"`", pascal(f.Name), goType(f.Ty), f.Name))
		}
		retSig := "RuleResult"
		if hasCons {
			retSig = "(res RuleResult)"
		}
		out = append(out, "}", "", "func Check"+P+"(in "+P+"Input) "+retSig+" {")
		if hasCons {
			out = append(out,
				"\tdefer func() {",
				"\t\tif r := recover(); r != nil {",
				"\t\t\tif s, ok := r.(string); ok { res = RuleResult{Ok: false, Errors: []string{s}}; return }",
				"\t\t\tpanic(r)",
				"\t\t}",
				"\t}()",
			)
		}
		out = append(out, "\tvar errors []string")
		for _, f := range resolved {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "\tvar _dec_"+f.Name+" int64")
			}
		}
		seq := 0
		for _, f := range resolved {
			capName := ""
			if f.Ty.Kind == TyDecimal {
				capName = f.Name
			}
			for _, l := range goTypeChecksDyn("in."+pascal(f.Name), jsonQ(f.Name), f.Name, f.Ty, capName, &seq) {
				out = append(out, "\t"+l)
			}
		}
		out = append(out, "\tif len(errors) > 0 { return RuleResult{Ok: false, Errors: errors} }")
		for _, req := range clauses {
			out = append(out, "\tif !("+goExprCtx(req.Expr, nil, &seq)+") { errors = append(errors, "+jsonQ(req.Code)+") }")
		}
		out = append(out, "\tif len(errors) > 0 { return RuleResult{Ok: false, Errors: errors} }", "\treturn RuleResult{Ok: true}", "}")
	}

	for _, rule := range ast.Rules {
		emitGoCheckUnit("rule", rule.Name, rule.Resolved, rule.Requires)
	}
	for _, mem := range ast.Memories {
		emitGoCheckUnit("memory", mem.Name, mem.Resolved, mem.Invariants)
	}

	for _, tr := range ast.Transforms {
		P := pascal(tr.Name)
		hasCons := unitUsesConsensus(tr.Requires, tr.Emits)
		out = append(out, "", "// ---------- transform "+tr.Name+" ----------", "type "+P+"Input struct {")
		for _, f := range tr.ResolvedInputs {
			out = append(out, fmt.Sprintf("\t%s %s `json:\"%s\"`", pascal(f.Name), goType(f.Ty), f.Name))
		}
		out = append(out, "}", "", "type "+P+"Output struct {")
		for _, f := range tr.ResolvedOutputs {
			out = append(out, fmt.Sprintf("\t%s %s `json:\"%s\"`", pascal(f.Name), goType(f.Ty), f.Name))
		}
		retSig := P + "Result"
		if hasCons {
			retSig = "(res " + P + "Result)"
		}
		out = append(out, "}", "",
			"type "+P+"Result struct {", "\tOk     bool     `json:\"ok\"`", "\tValue  "+P+"Output `json:\"value,omitempty\"`", "\tErrors []string `json:\"errors,omitempty\"`", "}", "",
			"func Transform"+P+"(in "+P+"Input) "+retSig+" {")
		if hasCons {
			out = append(out,
				"\tdefer func() {",
				"\t\tif r := recover(); r != nil {",
				"\t\t\tif s, ok := r.(string); ok { res = "+P+"Result{Ok: false, Errors: []string{s}}; return }",
				"\t\t\tpanic(r)",
				"\t\t}",
				"\t}()",
			)
		}
		out = append(out, "\tvar errors []string")
		for _, f := range tr.ResolvedInputs {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "\tvar _dec_"+f.Name+" int64")
			}
		}
		seq := 0
		for _, f := range tr.ResolvedInputs {
			capName := ""
			if f.Ty.Kind == TyDecimal {
				capName = f.Name
			}
			for _, l := range goTypeChecksDyn("in."+pascal(f.Name), jsonQ(f.Name), f.Name, f.Ty, capName, &seq) {
				out = append(out, "\t"+l)
			}
		}
		out = append(out, "\tif len(errors) > 0 { return "+P+"Result{Ok: false, Errors: errors} }")
		for _, req := range tr.Requires {
			out = append(out, "\tif !("+goExprCtx(req.Expr, nil, &seq)+") { errors = append(errors, "+jsonQ(req.Code)+") }")
		}
		outTypes := map[string]RType{}
		for _, f := range tr.ResolvedOutputs {
			outTypes[f.Name] = f.Ty
		}
		out = append(out, "\tif len(errors) > 0 { return "+P+"Result{Ok: false, Errors: errors} }", "\tval := "+P+"Output{")
		for _, em := range tr.Emits {
			body := goExprCtx(em.Expr, nil, &seq)
			if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
				body = fmt.Sprintf("fromDecimal(%s, %d)", body, oTy.Scale)
			}
			out = append(out, "\t\t"+pascal(em.Field)+": "+body+",")
		}
		out = append(out, "\t}")
		for _, f := range tr.ResolvedOutputs {
			for _, l := range goTypeChecksDyn("val."+pascal(f.Name), jsonQ("output:"+f.Name), "out_"+f.Name, f.Ty, "", &seq) {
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
	for _, m := range ast.Memories {
		ruleKind[m.Name] = "memory"
		ruleType[m.Name] = pascal(m.Name)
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
			"type "+P+"HistoryItem struct {", "\tFrom    string   `json:\"from\"`", "\tTo      string   `json:\"to\"`", "\tAction  string   `json:\"action\"`", "\tEffects []string `json:\"effects\"`", "}", "",
			"type "+P+"Context struct {",
			"\tState       string            `json:\"state\"`",
			"\tPassedGates []string          `json:\"passed_gates\"`",
			"\tPassedRules []string          `json:\"passed_rules\"`",
			"\tLoopCounts  map[string]int    `json:\"loop_counts\"`",
			"\tHistory     []"+P+"HistoryItem `json:\"history\"`",
			"}", "",
			"type "+P+"StepResult struct {",
			"\tOk         bool       `json:\"ok\"`",
			"\tCtx        "+P+"Context `json:\"ctx,omitempty\"`",
			"\tEffects    []string   `json:\"effects,omitempty\"`",
			"\tError      string     `json:\"error,omitempty\"`",
			"\tRuleErrors []string   `json:\"rule_errors,omitempty\"`",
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
			if k == "rule" || k == "memory" {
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
