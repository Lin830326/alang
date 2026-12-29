package alang

import (
	"encoding/json"
	"fmt"
	"sort"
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
	if (e.Op == "=" || e.Op == "!=" || e.Op == "in") && len(e.Args) >= 1 && e.Args[0].Ty != nil &&
		!goTypeComparable(*e.Args[0].Ty) && !typeHasKind(*e.Args[0].Ty, TyOpinion) {
		return true
	}
	for _, a := range e.Args {
		if usesReflectEq(a) {
			return true
		}
	}
	return false
}

func usesOpinionEq(e *Expr) bool {
	if e == nil || e.Kind != ExprCall {
		return false
	}
	if (e.Op == "=" || e.Op == "!=" || e.Op == "in") && len(e.Args) >= 1 && e.Args[0].Ty != nil &&
		typeHasKind(*e.Args[0].Ty, TyOpinion) {
		return true
	}
	for _, a := range e.Args {
		if usesOpinionEq(a) {
			return true
		}
	}
	return false
}

// goStructFieldMap 為 Go struct 欄位分配無碰撞的匯出識別字（一般情況保持純 PascalCase，僅在碰撞時加 _2/_3 尾綴）。
func goStructFieldMap(fields []ResolvedField) map[string]string {
	used := make(map[string]bool, len(fields))
	res := make(map[string]string, len(fields))
	for _, f := range fields {
		base := pascal(f.Name)
		if base == "" {
			base = "Field"
		}
		cand := base
		if used[cand] {
			for i := 2; ; i++ {
				cand = fmt.Sprintf("%s_%d", base, i)
				if !used[cand] {
					break
				}
			}
		}
		used[cand] = true
		res[f.Name] = cand
	}
	return res
}

type goTypeScope struct {
	hlp          string
	usedTypes    map[string]bool
	recordNames  map[string]string
	recordFields map[string]map[string]string
}

func (s *goTypeScope) fn(suffix string) string {
	if s != nil && s.hlp != "" {
		return s.hlp + suffix
	}
	return "alang" + suffix
}

func newGoTypeScope(ast ProgramAst, sourceName string, needOpinion, needRuleResult bool) *goTypeScope {
	s := &goTypeScope{
		hlp:          "alang" + stubGoPrefix(ast, sourceName),
		usedTypes:    map[string]bool{},
		recordNames:  map[string]string{},
		recordFields: map[string]map[string]string{},
	}
	if needOpinion {
		s.usedTypes["AlangOpinion"] = true
	}
	if needRuleResult {
		s.usedTypes["RuleResult"] = true
	}
	// 先保留所有單元產生的固定型別名，維持既有呼叫端完全相容
	for _, r := range ast.Rules {
		s.usedTypes[pascal(r.Name)+"Input"] = true
	}
	for _, m := range ast.Memories {
		s.usedTypes[pascal(m.Name)+"Input"] = true
	}
	for _, tr := range ast.Transforms {
		p := pascal(tr.Name)
		s.usedTypes[p+"Input"] = true
		s.usedTypes[p+"Output"] = true
		s.usedTypes[p+"Result"] = true
	}
	for _, fl := range ast.Flows {
		p := pascal(fl.Name)
		s.usedTypes[p+"HistoryItem"] = true
		s.usedTypes[p+"Context"] = true
		s.usedTypes[p+"StepResult"] = true
		s.usedTypes[p+"Edge"] = true
	}
	for _, rec := range resolveAstRecordTypes(ast) {
		base := pascal(rec.Name)
		if base == "" {
			base = "Record"
		}
		cand := base
		if s.usedTypes[cand] {
			cand = base + "Record"
			if s.usedTypes[cand] {
				for i := 2; ; i++ {
					cand = fmt.Sprintf("%sRecord%d", base, i)
					if !s.usedTypes[cand] {
						break
					}
				}
			}
		}
		s.usedTypes[cand] = true
		s.recordNames[rec.Name] = cand
		s.recordFields[rec.Name] = goStructFieldMap(rec.Fields)
	}
	return s
}

func (s *goTypeScope) recordGoName(name string) string {
	if s != nil {
		if n, ok := s.recordNames[name]; ok {
			return n
		}
	}
	return pascal(name)
}

func (s *goTypeScope) fieldGoName(recTy *RType, fieldName string) string {
	if recTy != nil && recTy.Kind == TyRecord {
		if s != nil && recTy.Name != "" {
			if fm, ok := s.recordFields[recTy.Name]; ok {
				if gn, ok2 := fm[fieldName]; ok2 {
					return gn
				}
			}
		}
		fm := goStructFieldMap(recTy.Fields)
		if gn, ok := fm[fieldName]; ok {
			return gn
		}
	}
	return pascal(fieldName)
}

func (s *goTypeScope) goType(ty RType) string {
	switch ty.Kind {
	case TyInt:
		return "int64"
	case TyDecimal, TyDecLit:
		return "float64"
	case TyBool:
		return "bool"
	case TyRecord:
		if ty.Name != "" {
			return s.recordGoName(ty.Name)
		}
		fm := goStructFieldMap(ty.Fields)
		parts := make([]string, len(ty.Fields))
		for i, f := range ty.Fields {
			parts[i] = fm[f.Name] + " " + s.goType(f.Ty)
		}
		return "struct{ " + strings.Join(parts, "; ") + " }"
	case TyVec:
		if ty.Elem == nil {
			return "[]any"
		}
		return "[]" + s.goType(*ty.Elem)
	case TyOpinion:
		return "AlangOpinion"
	default:
		return "string"
	}
}

func (s *goTypeScope) goExprValType(e *Expr) string {
	if e != nil && e.Ty != nil {
		switch e.Ty.Kind {
		case TyInt, TyDecimal, TyDecLit:
			return "int64"
		case TyBool:
			return "bool"
		case TyOpinion:
			return "AlangOpinion"
		case TyRecord, TyVec:
			return s.goType(*e.Ty)
		default:
			return "string"
		}
	}
	if e != nil {
		switch e.Kind {
		case ExprInt, ExprDec:
			return "int64"
		case ExprBool:
			return "bool"
		case ExprStr:
			return "string"
		}
	}
	return "int64"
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
		if e.Op == "forall_vec" || e.Op == "exists_vec" || e.Op == "let" {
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

// goEqExpr 生成型別感知相等比較：含 AlangOpinion（含巢狀於 Record/Vec 中）僅比較 (B, D, U, A) 忽略 Ancestry；
// 不含 AlangOpinion 之不可直接比較複合型別維持 reflect.DeepEqual。
func goEqExpr(lhs, rhs string, ty *RType, scope *goTypeScope, seq *int) string {
	if ty == nil {
		return "(" + lhs + " == " + rhs + ")"
	}
	if !typeHasKind(*ty, TyOpinion) {
		if !goTypeComparable(*ty) {
			return "reflect.DeepEqual(" + lhs + ", " + rhs + ")"
		}
		return "(" + lhs + " == " + rhs + ")"
	}
	switch ty.Kind {
	case TyOpinion:
		return scope.fn("OpinionEqual") + "(" + lhs + ", " + rhs + ")"
	case TyRecord:
		*seq++
		aVar := fmt.Sprintf("_ea%d", *seq)
		bVar := fmt.Sprintf("_eb%d", *seq)
		rtName := scope.goType(*ty)
		if len(ty.Fields) == 0 {
			return "true"
		}
		parts := make([]string, len(ty.Fields))
		for i, f := range ty.Fields {
			ft := f.Ty
			fn := scope.fieldGoName(ty, f.Name)
			parts[i] = goEqExpr(aVar+"."+fn, bVar+"."+fn, &ft, scope, seq)
		}
		return fmt.Sprintf("func(%s, %s %s) bool { return %s }(%s, %s)", aVar, bVar, rtName, strings.Join(parts, " && "), lhs, rhs)
	case TyVec:
		if ty.Elem == nil {
			return "reflect.DeepEqual(" + lhs + ", " + rhs + ")"
		}
		*seq++
		aVar := fmt.Sprintf("_va%d", *seq)
		bVar := fmt.Sprintf("_vb%d", *seq)
		idxVar := fmt.Sprintf("_vi%d", *seq)
		vtName := scope.goType(*ty)
		elEq := goEqExpr(aVar+"["+idxVar+"]", bVar+"["+idxVar+"]", ty.Elem, scope, seq)
		return fmt.Sprintf("func(%s, %s %s) bool { if len(%s) != len(%s) { return false }; for %s := range %s { if !(%s) { return false } }; return true }(%s, %s)",
			aVar, bVar, vtName, aVar, bVar, idxVar, aVar, elEq, lhs, rhs)
	default:
		return "(" + lhs + " == " + rhs + ")"
	}
}

// goNormAncestryExpr 為輸入中的 AlangOpinion 遞迴補齊 V8 預設 Ancestry 位元遮罩（非破壞性複製，對齊 VM）。
func goNormAncestryExpr(valExpr string, ty RType, scope *goTypeScope, seq *int) string {
	if !typeHasKind(ty, TyOpinion) {
		return valExpr
	}
	switch ty.Kind {
	case TyOpinion:
		return scope.fn("WithDefaultAncestry") + "(" + valExpr + ", &_opSlot)"
	case TyRecord:
		*seq++
		rVar := fmt.Sprintf("_nr%d", *seq)
		rtName := scope.goType(ty)
		var stmts []string
		for _, f := range ty.Fields {
			if typeHasKind(f.Ty, TyOpinion) {
				fn := scope.fieldGoName(&ty, f.Name)
				stmts = append(stmts, fmt.Sprintf("%s.%s = %s", rVar, fn, goNormAncestryExpr(rVar+"."+fn, f.Ty, scope, seq)))
			}
		}
		return fmt.Sprintf("func(%s %s) %s { %s; return %s }(%s)", rVar, rtName, rtName, strings.Join(stmts, "; "), rVar, valExpr)
	case TyVec:
		if ty.Elem == nil {
			return valExpr
		}
		*seq++
		xsVar := fmt.Sprintf("_nxs%d", *seq)
		outVar := fmt.Sprintf("_nout%d", *seq)
		iVar := fmt.Sprintf("_ni%d", *seq)
		vVar := fmt.Sprintf("_nv%d", *seq)
		vtName := scope.goType(ty)
		elNorm := goNormAncestryExpr(vVar, *ty.Elem, scope, seq)
		return fmt.Sprintf("func(%s %s) %s { %s := make(%s, len(%s)); for %s, %s := range %s { %s[%s] = %s }; return %s }(%s)",
			xsVar, vtName, vtName, outVar, vtName, xsVar, iVar, vVar, xsVar, outVar, iVar, elNorm, outVar, valExpr)
	default:
		return valExpr
	}
}

func goExpr(e *Expr) string {
	seq := 0
	return goExprCtx(e, nil, nil, nil, &seq)
}

func goExprCtx(e *Expr, bound map[string]string, inFields map[string]string, scope *goTypeScope, seq *int) string {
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
		if inFields != nil {
			if fn, ok := inFields[e.Name]; ok {
				return "in." + fn
			}
		}
		return "in." + pascal(e.Name)
	case ExprCall:
		if e.Op == "let" {
			valGo := goExprCtx(e.Args[0], bound, inFields, scope, seq)
			*seq++
			varName := fmt.Sprintf("_l%d_%s", *seq, e.Name)
			nextBound := make(map[string]string, len(bound)+1)
			for k, v := range bound {
				nextBound[k] = v
			}
			nextBound[e.Name] = varName
			bodyGo := goExprCtx(e.Args[1], nextBound, inFields, scope, seq)
			valTy := scope.goExprValType(e.Args[0])
			retTy := scope.goExprValType(e)
			paramName := varName
			if !exprUsesVar(e.Args[1], e.Name) {
				paramName = "_"
			}
			return fmt.Sprintf("func(%s %s) %s { return %s }(%s)", paramName, valTy, retTy, bodyGo, valGo)
		}
		if e.Op == "forall_vec" || e.Op == "exists_vec" {
			vecGo := goExprCtx(e.Args[0], bound, inFields, scope, seq)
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
			bodyGo := goExprCtx(e.Args[1], nextBound, inFields, scope, seq)
			if e.Op == "forall_vec" {
				return fmt.Sprintf("func() bool { %sif !(%s) { return false } }; return true }()", loopHead, bodyGo)
			}
			return fmt.Sprintf("func() bool { %sif %s { return true } }; return false }()", loopHead, bodyGo)
		}

		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = goExprCtx(arg, bound, inFields, scope, seq)
		}
		switch e.Op {
		case "=":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil {
				return goEqExpr(a[0], a[1], e.Args[0].Ty, scope, seq)
			}
			return "(" + a[0] + " == " + a[1] + ")"
		case "!=":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && (typeHasKind(*e.Args[0].Ty, TyOpinion) || !goTypeComparable(*e.Args[0].Ty)) {
				return "(!" + goEqExpr(a[0], a[1], e.Args[0].Ty, scope, seq) + ")"
			}
			return "(" + a[0] + " != " + a[1] + ")"
		case "<", "<=", ">", ">=":
			return "(" + a[0] + " " + e.Op + " " + a[1] + ")"
		case "+":
			acc := a[0]
			for i := 1; i < len(a); i++ {
				acc = scope.fn("Add") + "(" + acc + ", " + a[i] + ")"
			}
			return acc
		case "-":
			return scope.fn("Sub") + "(" + a[0] + ", " + a[1] + ")"
		case "mul_bounded":
			return scope.fn("Mul") + "(" + a[0] + ", " + a[1] + ")"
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
			// 延遲求值 thunk，確保未命中分支不會觸發越界或回音室 panic
			brTy := scope.goExprValType(e)
			return fmt.Sprintf("%s(%s, func() %s { return %s }, func() %s { return %s })", scope.fn("If"), a[0], brTy, a[1], brTy, a[2])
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
			return scope.fn("DateDiff") + "(" + a[0] + ", " + a[1] + ")"
		case "in":
			var targetTy *RType
			if len(e.Args) >= 1 {
				targetTy = e.Args[0].Ty
			}
			if len(a) == 2 {
				return goEqExpr(a[0], a[1], targetTy, scope, seq)
			}
			if targetTy != nil && typeHasKind(*targetTy, TyOpinion) {
				*seq++
				tVar := fmt.Sprintf("_inT%d", *seq)
				tTy := scope.goExprValType(e.Args[0])
				checks := make([]string, len(a)-1)
				for i := 1; i < len(a); i++ {
					checks[i-1] = goEqExpr(tVar, a[i], targetTy, scope, seq)
				}
				return fmt.Sprintf("func(%s %s) bool { return %s }(%s)", tVar, tTy, strings.Join(checks, " || "), a[0])
			}
			checks := make([]string, len(a)-1)
			for i := 1; i < len(a); i++ {
				checks[i-1] = goEqExpr(a[0], a[i], targetTy, scope, seq)
			}
			return "(" + strings.Join(checks, " || ") + ")"
		case "min":
			return "min(" + a[0] + ", " + a[1] + ")"
		case "max":
			return "max(" + a[0] + ", " + a[1] + ")"
		case "abs":
			return scope.fn("Abs") + "(" + a[0] + ")"
		case "get":
			var recTy *RType
			if len(e.Args) >= 1 {
				recTy = e.Args[0].Ty
			}
			base := a[0] + "." + scope.fieldGoName(recTy, e.Name)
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
					val = fmt.Sprintf("%s(%s, %d)", scope.fn("FromDecimal"), val, ft.Scale)
				}
				parts[i] = scope.fieldGoName(e.Ty, fn) + ": " + val
			}
			return scope.recordGoName(e.Name) + "{" + strings.Join(parts, ", ") + "}"
		case "vec_lit":
			sliceType := "[]any"
			if e.Ty != nil {
				sliceType = scope.goType(*e.Ty)
			}
			isDecElem := e.Ty != nil && e.Ty.Kind == TyVec && e.Ty.Elem != nil && e.Ty.Elem.Kind == TyDecimal
			elemScale := 0
			if isDecElem {
				elemScale = e.Ty.Elem.Scale
			}
			parts := make([]string, len(a))
			for i, val := range a {
				if isDecElem {
					parts[i] = fmt.Sprintf("%s(%s, %d)", scope.fn("FromDecimal"), val, elemScale)
				} else {
					parts[i] = val
				}
			}
			return sliceType + "{" + strings.Join(parts, ", ") + "}"
		case "at":
			base := fmt.Sprintf("%s(%s, %s)", scope.fn("At"), a[0], a[1])
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("int64(math.Round((%s) * %d))", base, pow10(e.Ty.Scale))
			}
			return base
		case "vec_sum":
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("%s(%s, %d)", scope.fn("VecSumDec"), a[0], pow10(e.Ty.Scale))
			}
			return scope.fn("VecSumInt") + "(" + a[0] + ")"
		case "vec_map_sum":
			*seq++
			sVar := fmt.Sprintf("_s%d", *seq)
			elVar := fmt.Sprintf("_el%d", *seq)
			var recTy *RType
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				recTy = e.Args[0].Ty.Elem
			}
			fName := scope.fieldGoName(recTy, e.Name)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("func() int64 { var %s int64; for _, %s := range %s { %s = %s(%s, int64(math.Round((%s.%s) * %d))) }; return %s }()",
					sVar, elVar, a[0], sVar, scope.fn("Add"), sVar, elVar, fName, pow10(e.Ty.Scale), sVar)
			}
			return fmt.Sprintf("func() int64 { var %s int64; for _, %s := range %s { %s = %s(%s, %s.%s) }; return %s }()",
				sVar, elVar, a[0], sVar, scope.fn("Add"), sVar, elVar, fName, sVar)
		case "scale_mul":
			return fmt.Sprintf("%s(%s, %s, %s, %s)", scope.fn("ScaleMul"), a[0], a[1], a[2], jsonQ(e.RoundMode))
		case "opinion":
			return fmt.Sprintf("%s(%s, %s, %s, %s)", scope.fn("MakeOpinion"), a[0], a[1], a[2], a[3])
		case "belief":
			return "(" + a[0] + ".B)"
		case "disbelief":
			return "(" + a[0] + ".D)"
		case "uncertainty":
			return "(" + a[0] + ".U)"
		case "expected_prob":
			return scope.fn("OpinionExpectedProb") + "(" + a[0] + ")"
		case "decay":
			return scope.fn("OpinionDecay") + "(" + a[0] + ", " + a[1] + ")"
		case "consensus":
			return scope.fn("OpinionConsensus") + "(" + a[0] + ", " + a[1] + ")"
		case "promote_quorum":
			valTy := scope.goExprValType(e)
			return fmt.Sprintf("%s(%s, %s, %s, func() %s { return %s })", scope.fn("PromoteQuorum"), a[1], a[2], a[3], valTy, a[0])
		case "promote_verified":
			valTy := scope.goExprValType(e)
			return fmt.Sprintf("%s(%s, func() %s { return %s })", scope.fn("PromoteVerified"), a[1], valTy, a[0])
		}
	}
	return "false"
}

func goType(ty RType) string {
	var s *goTypeScope
	return s.goType(ty)
}

func goTypeChecksDyn(varExpr, labelExpr, varID string, ty RType, captureVar string, scope *goTypeScope, seq *int) []string {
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
			fmt.Sprintf("if %s, %s := %s(%s, %d); %s != \"\" {", scVar, errVar, scope.fn("ToDecimal"), varExpr, ty.Scale, errVar),
			"\t" + pushDyn(errVar),
			fmt.Sprintf("} else if %s < %d || %s > %d {", scVar, ty.Min, scVar, ty.Max),
			"\t" + push("out_of_range"),
		}
		if captureVar != "" {
			lines = append(lines, "} else {", fmt.Sprintf("\t%s = %s", captureVar, scVar))
		}
		lines = append(lines, "}")
		return lines
	case TyStr:
		return []string{fmt.Sprintf("if rLen := int64(utf8.RuneCountInString(%s)); rLen < %d || rLen > %d { %s }", varExpr, ty.Min, ty.Max, push("bad_length"))}
	case TyDate:
		return []string{"if !" + scope.fn("IsIsoDate") + "(" + varExpr + ") { " + push("bad_date") + " }"}
	case TyEnum:
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = varExpr + " == " + jsonQ(v)
		}
		return []string{"if !(" + strings.Join(parts, " || ") + ") { " + push("not_in_enum") + " }"}
	case TyOpinion:
		return []string{"if !" + scope.fn("IsValidOpinion") + "(" + varExpr + ") { " + push("bad_opinion") + " }"}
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
			lines = append(lines, goTypeChecksDyn(varExpr+"."+scope.fieldGoName(&ty, rf.Name), subLabel, subID, rf.Ty, "", scope, seq)...)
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
			elemLines := goTypeChecksDyn(elVar, subLabel, subID, *ty.Elem, "", scope, seq)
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
	needAdd := false
	needSub := false
	needMul := false
	needAbs := false
	needAt := false
	needStrLen := false
	needStrings := len(ast.Flows) > 0
	needIf := false
	needMath := usesDecimalAst(ast)
	needScaleMul := false
	needVecSumInt := false
	needVecSumDec := false
	needConsensus := false
	needDecay := false
	needExpectedProb := false
	needMakeOpinion := false
	needOpinionEq := false
	needPromoteVerified := false
	needPromoteQuorum := false
	needOpinion := usesOpinionAst(ast)
	needWithDefaultAncestry := false
	needEvalClause := false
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
		if usesExprOp(e, map[string]bool{"+": true, "vec_sum": true, "vec_map_sum": true}) {
			needAdd = true
		}
		if usesExprOp(e, map[string]bool{"-": true}) {
			needSub = true
		}
		if usesExprOp(e, map[string]bool{"mul_bounded": true}) {
			needMul = true
		}
		if usesExprOp(e, map[string]bool{"abs": true}) {
			needAbs = true
		}
		if usesExprOp(e, map[string]bool{"at": true}) {
			needAt = true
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
		if usesExprOp(e, map[string]bool{"opinion": true}) {
			needMakeOpinion = true
		}
		if usesExprOp(e, map[string]bool{"promote_verified": true}) {
			needPromoteVerified = true
		}
		if usesExprOp(e, map[string]bool{"promote_quorum": true}) {
			needPromoteQuorum = true
		}
		if usesOpinionEq(e) {
			needOpinionEq = true
		}
		if usesReflectEq(e) {
			needReflect = true
		}
	}
	for _, r := range ast.Rules {
		for _, f := range r.Resolved {
			scanTy(f.Ty)
			if typeHasKind(f.Ty, TyOpinion) {
				needWithDefaultAncestry = true
			}
		}
		for _, req := range r.Requires {
			scanExpr(req.Expr)
			if exprCanRuntimeFail(req.Expr) {
				needEvalClause = true
			}
		}
	}
	for _, m := range ast.Memories {
		for _, f := range m.Resolved {
			scanTy(f.Ty)
			if typeHasKind(f.Ty, TyOpinion) {
				needWithDefaultAncestry = true
			}
		}
		for _, inv := range m.Invariants {
			scanExpr(inv.Expr)
			if exprCanRuntimeFail(inv.Expr) {
				needEvalClause = true
			}
		}
	}
	for _, tr := range ast.Transforms {
		for _, f := range tr.ResolvedInputs {
			scanTy(f.Ty)
			if typeHasKind(f.Ty, TyOpinion) {
				needWithDefaultAncestry = true
			}
		}
		for _, f := range tr.ResolvedOutputs {
			scanTy(f.Ty)
		}
		for _, req := range tr.Requires {
			scanExpr(req.Expr)
			if exprCanRuntimeFail(req.Expr) {
				needEvalClause = true
			}
		}
		for _, em := range tr.Emits {
			scanExpr(em.Expr)
		}
		for _, ens := range tr.Ensures {
			scanExpr(ens.Expr)
			if exprCanRuntimeFail(ens.Expr) {
				needEvalClause = true
			}
		}
	}

	scope := newGoTypeScope(ast, sourceName, needOpinion, len(ast.Rules) > 0 || len(ast.Memories) > 0)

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
			"func "+scope.fn("IsIsoDate")+"(v string) bool {",
			"\tif len(v) != 10 || v[:5] == \"0000-\" { return false }",
			"\t_, err := time.Parse(\"2006-01-02\", v)",
			"\treturn err == nil",
			"}",
			"",
		)
	}
	if needDateDiff {
		out = append(out,
			"func "+scope.fn("DateDiff")+"(a, b string) int64 {",
			"\tta, _ := time.Parse(\"2006-01-02\", a)",
			"\ttb, _ := time.Parse(\"2006-01-02\", b)",
			"\treturn (ta.Unix() - tb.Unix()) / 86400",
			"}",
			"",
		)
	}
	if needAdd {
		out = append(out,
			"func "+scope.fn("Add")+"(a, b int64) int64 {",
			"\ts := a + b",
			"\tif ((a ^ s) & (b ^ s)) < 0 { panic(\"E_INT64_OVERFLOW\") }",
			"\treturn s",
			"}",
			"",
		)
	}
	if needSub {
		out = append(out,
			"func "+scope.fn("Sub")+"(a, b int64) int64 {",
			"	d := a - b",
			"	if ((a ^ b) & (a ^ d)) < 0 { panic(\"E_INT64_OVERFLOW\") }",
			"	return d",
			"}",
			"",
		)
	}
	if needMul {
		out = append(out,
			"func "+scope.fn("Mul")+"(a, b int64) int64 {",
			"	if a == 0 || b == 0 { return 0 }",
			"	if (a == -1<<63 && b == -1) || (b == -1<<63 && a == -1) { panic(\"E_INT64_OVERFLOW\") }",
			"	p := a * b",
			"	if p/b != a { panic(\"E_INT64_OVERFLOW\") }",
			"	return p",
			"}",
			"",
		)
	}
	if needAbs {
		out = append(out,
			"func "+scope.fn("Abs")+"(v int64) int64 {",
			"\tif v == -1<<63 { panic(\"E_INT64_OVERFLOW\") }",
			"\tif v < 0 { return -v }",
			"\treturn v",
			"}",
			"",
		)
	}
	if needAt {
		out = append(out,
			"func "+scope.fn("At")+"[T any](xs []T, idx int64) T {",
			"\tif idx < 0 || idx >= int64(len(xs)) { panic(\"E_INDEX_OUT_OF_BOUNDS\") }",
			"\treturn xs[idx]",
			"}",
			"",
		)
	}
	if needIf {
		out = append(out,
			"func "+scope.fn("If")+"[T any](cond bool, a, b func() T) T {",
			"\tif cond { return a() }",
			"\treturn b()",
			"}",
			"",
		)
	}
	if needEvalClause {
		out = append(out,
			"func "+scope.fn("EvalClause")+"(fn func() bool, code string, errs *[]string) {",
			"\tdefer func() {",
			"\t\tif r := recover(); r != nil {",
			"\t\t\tif s, ok := r.(string); ok {",
			"\t\t\t\t*errs = append(*errs, s)",
			"\t\t\t\treturn",
			"\t\t\t}",
			"\t\t\tpanic(r)",
			"\t\t}",
			"\t}()",
			"\tif !fn() {",
			"\t\t*errs = append(*errs, code)",
			"\t}",
			"}",
			"",
		)
	}
	if needPromoteVerified {
		out = append(out,
			"func "+scope.fn("PromoteVerified")+"[T any](guard bool, val func() T) T {",
			"\tif !guard { panic(\"E_UNPROVEN_PROMOTION_GATE\") }",
			"\treturn val()",
			"}",
			"",
		)
	}
	if needPromoteQuorum {
		out = append(out,
			"func "+scope.fn("PromoteQuorum")+"[T any](op AlangOpinion, minB, maxU int64, val func() T) T {",
			"\tif op.B < minB || op.U > maxU { panic(\"E_UNPROVEN_PROMOTION_GATE\") }",
			"\treturn val()",
			"}",
			"",
		)
	}
	if needVecSumInt {
		out = append(out,
			"func "+scope.fn("VecSumInt")+"(xs []int64) int64 {",
			"\tvar total int64",
			"\tfor _, v := range xs { total = "+scope.fn("Add")+"(total, v) }",
			"\treturn total",
			"}",
			"",
		)
	}
	if needVecSumDec {
		out = append(out,
			"func "+scope.fn("VecSumDec")+"(xs []float64, mult float64) int64 {",
			"\tvar total int64",
			"\tfor _, v := range xs { total = "+scope.fn("Add")+"(total, int64(math.Round(v*mult))) }",
			"\treturn total",
			"}",
			"",
		)
	}
	if needMath {
		out = append(out,
			"func "+scope.fn("ToDecimal")+"(value float64, scale int) (int64, string) {",
			"\tif math.IsNaN(value) || math.IsInf(value, 0) { return 0, \"not_number\" }",
			"\tmult := math.Pow10(scale)",
			"\traw := value * mult",
			"\trounded := math.Round(raw)",
			"\ttol := math.Max(1e-9, math.Abs(raw)*1e-12)",
			"\tif math.IsNaN(raw) || math.IsInf(raw, 0) || math.Abs(raw-rounded) > tol { return 0, \"bad_precision\" }",
			"\tif rounded < -9223372036854775808.0 || rounded >= 9223372036854775808.0 { return 0, \"out_of_range\" }",
			"\treturn int64(rounded), \"\"",
			"}",
			"",
			"func "+scope.fn("FromDecimal")+"(scaled int64, scale int) float64 {",
			"\treturn float64(scaled) / math.Pow10(scale)",
			"}",
			"",
		)
	}
	if needScaleMul {
		out = append(out,
			"func "+scope.fn("ScaleMul")+"(val, num, denom int64, mode string) int64 {",
			"\tif denom <= 0 { panic(\"E_INT64_OVERFLOW\") }",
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
			"\tif !q.IsInt64() { panic(\"E_INT64_OVERFLOW\") }",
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
			"func "+scope.fn("IsValidOpinion")+"(o AlangOpinion) bool {",
			"\tif o.B < 0 || o.B > 1000000 || o.D < 0 || o.D > 1000000 || o.U < 0 || o.U > 1000000 || o.A < 0 || o.A > 1000000 {",
			"\t\treturn false",
			"\t}",
			"\treturn o.B+o.D+o.U == 1000000",
			"}",
			"",
		)
	}
	if needWithDefaultAncestry {
		out = append(out,
			"func "+scope.fn("WithDefaultAncestry")+"(o AlangOpinion, slot *int) AlangOpinion {",
			"\tidx := *slot",
			"\t*slot = idx + 1",
			"\tif o.Ancestry == 0 {",
			"\t\to.Ancestry = uint64(1) << uint(idx%64)",
			"\t}",
			"\treturn o",
			"}",
			"",
		)
	}
	if needOpinionEq {
		out = append(out,
			"func "+scope.fn("OpinionEqual")+"(a, b AlangOpinion) bool {",
			"\treturn a.B == b.B && a.D == b.D && a.U == b.U && a.A == b.A",
			"}",
			"",
		)
	}
	if needMakeOpinion {
		out = append(out,
			"func "+scope.fn("MakeOpinion")+"(b, d, u, a int64) AlangOpinion {",
			"\to := AlangOpinion{B: b, D: d, U: u, A: a}",
			"\tif !"+scope.fn("IsValidOpinion")+"(o) { panic(\"E_OPINION_SIMPLEX\") }",
			"\treturn o",
			"}",
			"",
		)
	}
	if needExpectedProb {
		out = append(out,
			"func "+scope.fn("OpinionExpectedProb")+"(o AlangOpinion) int64 {",
			"\treturn o.B + (o.U*o.A)/1000000",
			"}",
			"",
		)
	}
	if needDecay {
		out = append(out,
			"func "+scope.fn("OpinionDecay")+"(o AlangOpinion, factor int64) AlangOpinion {",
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
			"func "+scope.fn("OpinionConsensus")+"(w1, w2 AlangOpinion) AlangOpinion {",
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
		fm := scope.recordFields[rec.Name]
		out = append(out, "type "+scope.recordGoName(rec.Name)+" struct {")
		for _, f := range rec.Fields {
			out = append(out, fmt.Sprintf("\t%s %s `json:\"%s\"`", fm[f.Name], scope.goType(f.Ty), f.Name))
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
		inFields := goStructFieldMap(resolved)
		out = append(out, "", "// ---------- "+kind+" "+name+" ----------", "type "+P+"Input struct {")
		for _, f := range resolved {
			out = append(out, fmt.Sprintf("\t%s %s `json:\"%s\"`", inFields[f.Name], scope.goType(f.Ty), f.Name))
		}
		out = append(out, "}", "", "func Check"+P+"(in "+P+"Input) RuleResult {", "\tvar errors []string")
		for _, f := range resolved {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "\tvar _dec_"+f.Name+" int64")
			}
		}
		seq := 0
		for _, f := range resolved {
			capVar := ""
			if f.Ty.Kind == TyDecimal {
				capVar = "_dec_" + f.Name
			}
			for _, l := range goTypeChecksDyn("in."+inFields[f.Name], jsonQ(f.Name), f.Name, f.Ty, capVar, scope, &seq) {
				out = append(out, "\t"+l)
			}
		}
		out = append(out, "\tif len(errors) > 0 { return RuleResult{Ok: false, Errors: errors} }")
		baseBound := map[string]string{}
		hasOpInput := false
		for _, f := range resolved {
			if typeHasKind(f.Ty, TyOpinion) {
				if !hasOpInput {
					out = append(out, "\tvar _opSlot int")
					hasOpInput = true
				}
				normVar := "_op_" + f.Name
				out = append(out, "\t"+normVar+" := "+goNormAncestryExpr("in."+inFields[f.Name], f.Ty, scope, &seq))
				out = append(out, "\t_ = "+normVar)
				baseBound[f.Name] = normVar
			}
		}
		for _, req := range clauses {
			exprGo := goExprCtx(req.Expr, baseBound, inFields, scope, &seq)
			if exprCanRuntimeFail(req.Expr) {
				out = append(out, "\t"+scope.fn("EvalClause")+"(func() bool { return "+exprGo+" }, "+jsonQ(req.Code)+", &errors)")
			} else {
				out = append(out, "\tif !("+exprGo+") { errors = append(errors, "+jsonQ(req.Code)+") }")
			}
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
		inFields := goStructFieldMap(tr.ResolvedInputs)
		outFields := goStructFieldMap(tr.ResolvedOutputs)
		emitsCanFail := false
		for _, em := range tr.Emits {
			if exprCanRuntimeFail(em.Expr) {
				emitsCanFail = true
				break
			}
		}
		out = append(out, "", "// ---------- transform "+tr.Name+" ----------", "type "+P+"Input struct {")
		for _, f := range tr.ResolvedInputs {
			out = append(out, fmt.Sprintf("\t%s %s `json:\"%s\"`", inFields[f.Name], scope.goType(f.Ty), f.Name))
		}
		out = append(out, "}", "", "type "+P+"Output struct {")
		for _, f := range tr.ResolvedOutputs {
			out = append(out, fmt.Sprintf("\t%s %s `json:\"%s\"`", outFields[f.Name], scope.goType(f.Ty), f.Name))
		}
		retSig := P + "Result"
		if emitsCanFail {
			retSig = "(res " + P + "Result)"
		}
		out = append(out, "}", "",
			"type "+P+"Result struct {", "\tOk     bool     `json:\"ok\"`", "\tValue  "+P+"Output `json:\"value,omitempty\"`", "\tErrors []string `json:\"errors,omitempty\"`", "}", "",
			"func Transform"+P+"(in "+P+"Input) "+retSig+" {")
		if emitsCanFail {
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
			capVar := ""
			if f.Ty.Kind == TyDecimal {
				capVar = "_dec_" + f.Name
			}
			for _, l := range goTypeChecksDyn("in."+inFields[f.Name], jsonQ(f.Name), f.Name, f.Ty, capVar, scope, &seq) {
				out = append(out, "\t"+l)
			}
		}
		out = append(out, "\tif len(errors) > 0 { return "+P+"Result{Ok: false, Errors: errors} }")
		baseBound := map[string]string{}
		hasOpInput := false
		for _, f := range tr.ResolvedInputs {
			if typeHasKind(f.Ty, TyOpinion) {
				if !hasOpInput {
					out = append(out, "\tvar _opSlot int")
					hasOpInput = true
				}
				normVar := "_op_" + f.Name
				out = append(out, "\t"+normVar+" := "+goNormAncestryExpr("in."+inFields[f.Name], f.Ty, scope, &seq))
				out = append(out, "\t_ = "+normVar)
				baseBound[f.Name] = normVar
			}
		}
		for _, req := range tr.Requires {
			exprGo := goExprCtx(req.Expr, baseBound, inFields, scope, &seq)
			if exprCanRuntimeFail(req.Expr) {
				out = append(out, "\t"+scope.fn("EvalClause")+"(func() bool { return "+exprGo+" }, "+jsonQ(req.Code)+", &errors)")
			} else {
				out = append(out, "\tif !("+exprGo+") { errors = append(errors, "+jsonQ(req.Code)+") }")
			}
		}
		outTypes := map[string]RType{}
		for _, f := range tr.ResolvedOutputs {
			outTypes[f.Name] = f.Ty
		}
		out = append(out, "\tif len(errors) > 0 { return "+P+"Result{Ok: false, Errors: errors} }", "\tval := "+P+"Output{")
		for _, em := range tr.Emits {
			body := goExprCtx(em.Expr, baseBound, inFields, scope, &seq)
			if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
				body = fmt.Sprintf("%s(%s, %d)", scope.fn("FromDecimal"), body, oTy.Scale)
			}
			out = append(out, "\t\t"+outFields[em.Field]+": "+body+",")
		}
		out = append(out, "\t}")
		hasEnsures := len(tr.Ensures) > 0
		if hasEnsures {
			for _, f := range tr.ResolvedOutputs {
				if f.Ty.Kind == TyDecimal {
					out = append(out, "\tvar _out_dec_"+f.Name+" int64")
				}
			}
		}
		for _, f := range tr.ResolvedOutputs {
			outCapVar := ""
			if hasEnsures && f.Ty.Kind == TyDecimal {
				outCapVar = "_out_dec_" + f.Name
			}
			for _, l := range goTypeChecksDyn("val."+outFields[f.Name], jsonQ("output:"+f.Name), "out_"+f.Name, f.Ty, outCapVar, scope, &seq) {
				out = append(out, "\t"+l)
			}
		}
		if hasEnsures {
			out = append(out, "\tif len(errors) > 0 { return "+P+"Result{Ok: false, Errors: errors} }")
			ensBound := make(map[string]string, len(baseBound)+len(tr.ResolvedOutputs))
			for k, v := range baseBound {
				ensBound[k] = v
			}
			for _, f := range tr.ResolvedOutputs {
				if f.Ty.Kind == TyDecimal {
					out = append(out, "\t_ = _out_dec_"+f.Name)
					ensBound[f.Name] = "_out_dec_" + f.Name
				} else {
					ensBound[f.Name] = "val." + outFields[f.Name]
				}
			}
			for _, ens := range tr.Ensures {
				ensGo := goExprCtx(ens.Expr, ensBound, inFields, scope, &seq)
				if exprCanRuntimeFail(ens.Expr) {
					out = append(out, "\t"+scope.fn("EvalClause")+"(func() bool { return "+ensGo+" }, "+jsonQ(ens.Code)+", &errors)")
				} else {
					out = append(out, "\tif !("+ensGo+") { errors = append(errors, "+jsonQ(ens.Code)+") }")
				}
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
		gpKeys := make([]string, 0, len(flow.GatePrincipals))
		for g := range flow.GatePrincipals {
			gpKeys = append(gpKeys, g)
		}
		sort.Strings(gpKeys)
		gpParts := make([]string, 0, len(gpKeys))
		for _, g := range gpKeys {
			gpParts = append(gpParts, fmt.Sprintf("%s: %s", jsonQ(g), jsonQ(flow.GatePrincipals[g])))
		}
		out = append(out, "var alang"+U+"GatePrincipals = map[string]string{"+strings.Join(gpParts, ", ")+"}")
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
				out = append(out, "	"+jsonQ(rn)+": func(v any) (bool, []string) {",
					"		var in "+rt+"Input",
					"		switch tv := v.(type) {",
					"		case "+rt+"Input: in = tv",
					"		case *"+rt+"Input: if tv == nil { return false, []string{\"invalid_rule_input_type\"} }; in = *tv",
					"		default: return false, []string{\"invalid_rule_input_type\"}",
					"		}",
					"		r := Check"+rt+"(in)",
					"		return r.Ok, r.Errors",
					"	},")
			} else if k == "transform" {
				out = append(out, "	"+jsonQ(rn)+": func(v any) (bool, []string) {",
					"		var in "+rt+"Input",
					"		switch tv := v.(type) {",
					"		case "+rt+"Input: in = tv",
					"		case *"+rt+"Input: if tv == nil { return false, []string{\"invalid_rule_input_type\"} }; in = *tv",
					"		default: return false, []string{\"invalid_rule_input_type\"}",
					"		}",
					"		r := Transform"+rt+"(in)",
					"		return r.Ok, r.Errors",
					"	},")
			}
		}
		out = append(out, "}", "",
			"// "+P+"RuleInput 為本 flow 允許之強型別規則輸入密封介面（編譯期阻止傳入無關型別）。",
			"type "+P+"RuleInput interface {",
			"	is"+P+"RuleInput()",
			"}", "")
		for _, rn := range usedRules {
			if rt, ok := ruleType[rn]; ok {
				out = append(out, "func ("+rt+"Input) is"+P+"RuleInput() {}")
			}
		}
		out = append(out, "",
			"// "+P+"RuleInputs 為本 flow 的強型別規則輸入結構，避免 map[string]any 鍵名拼錯與執行期轉型失誤。",
			"type "+P+"RuleInputs struct {")
		for _, rn := range usedRules {
			if rt, ok := ruleType[rn]; ok {
				out = append(out, fmt.Sprintf("	%s *%sInput `json:\"%s,omitempty\"`", rt, rt, rn))
			}
		}
		out = append(out, "}", "",
			"func (ri "+P+"RuleInputs) ToRuleInputMap() map[string]"+P+"RuleInput {",
			"	m := make(map[string]"+P+"RuleInput)")
		for _, rn := range usedRules {
			if rt, ok := ruleType[rn]; ok {
				out = append(out, "	if ri."+rt+" != nil { m["+jsonQ(rn)+"] = *ri."+rt+" }")
			}
		}
		out = append(out, "	return m", "}", "",
			"func Create"+P+"() "+P+"Context {",
			"	return "+P+"Context{State: "+jsonQ(flow.Start)+", LoopCounts: map[string]int{}}",
			"}", "",
			"func Step"+P+"Typed(ctx "+P+"Context, action string, ruleInputs "+P+"RuleInputs) "+P+"StepResult {",
			"	return Step"+P+"TypedWithPrincipal(ctx, action, ruleInputs, \"agent\", nil)",
			"}", "",
			"func Step"+P+"TypedWithPrincipal(ctx "+P+"Context, action string, ruleInputs "+P+"RuleInputs, principal string, authorizeGate func(gate, requiredPrincipal string) bool) "+P+"StepResult {",
			"	return Step"+P+"MapWithPrincipal(ctx, action, ruleInputs.ToRuleInputMap(), principal, authorizeGate)",
			"}", "",
			"func Step"+P+"Map(ctx "+P+"Context, action string, ruleInputs map[string]"+P+"RuleInput) "+P+"StepResult {",
			"	return Step"+P+"MapWithPrincipal(ctx, action, ruleInputs, \"agent\", nil)",
			"}", "",
			"func Step"+P+"MapWithPrincipal(ctx "+P+"Context, action string, ruleInputs map[string]"+P+"RuleInput, principal string, authorizeGate func(gate, requiredPrincipal string) bool) "+P+"StepResult {",
			"	var rawMap map[string]any",
			"	if len(ruleInputs) > 0 {",
			"		rawMap = make(map[string]any, len(ruleInputs))",
			"		for k, v := range ruleInputs {",
			"			rawMap[k] = v",
			"		}",
			"	}",
			"	return Step"+P+"WithPrincipal(ctx, action, rawMap, principal, authorizeGate)",
			"}", "",
			"func Step"+P+"(ctx "+P+"Context, action string, ruleInputs map[string]any) "+P+"StepResult {",
			"	return Step"+P+"WithPrincipal(ctx, action, ruleInputs, \"agent\", nil)",
			"}", "",
			"func Step"+P+"WithPrincipal(ctx "+P+"Context, action string, ruleInputs map[string]any, principal string, authorizeGate func(gate, requiredPrincipal string) bool) "+P+"StepResult {",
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
			"\tcallerPrincipal := strings.ToLower(strings.TrimSpace(principal))",
			"\tif callerPrincipal == \"\" { callerPrincipal = \"agent\" }",
			"\tfor _, gate := range edge.Passes {",
			"\t\treqP := alang"+U+"GatePrincipals[gate]",
			"\t\tif reqP != \"\" && reqP != \"any\" {",
			"\t\t\tallowed := callerPrincipal == reqP",
			"\t\t\tif authorizeGate != nil { allowed = authorizeGate(gate, reqP) }",
			"\t\t\tif !allowed { return "+P+"StepResult{Ok: false, Error: \"principal_forbidden:\" + gate + \":requires_\" + reqP} }",
			"\t\t}",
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
	sort.Strings(parts) // 走訪 map 的順序每次不同
	return "map[string][]string{" + strings.Join(parts, ", ") + "}"
}
