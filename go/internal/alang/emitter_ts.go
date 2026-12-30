package alang

import (
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
)

func sanitizeCodeIdent(name string) string {
	return strings.ReplaceAll(name, ".", "__")
}

func pascal(name string) string {
	var sb strings.Builder
	for _, p := range strings.FieldsFunc(name, func(r rune) bool { return r == '_' || r == '.' }) {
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

// ---------- Recursive AST Type and Operator Scanners (shared by TS / Python / Go) ----------

func typeHasKind(ty RType, kind TypeKind) bool {
	if ty.Kind == kind {
		return true
	}
	if ty.Kind == TyRecord {
		for _, f := range ty.Fields {
			if typeHasKind(f.Ty, kind) {
				return true
			}
		}
	}
	if ty.Kind == TyVec && ty.Elem != nil {
		return typeHasKind(*ty.Elem, kind)
	}
	return false
}

func exprHasKind(e *Expr, kind TypeKind) bool {
	if e == nil {
		return false
	}
	if e.Ty != nil && typeHasKind(*e.Ty, kind) {
		return true
	}
	if kind == TyDecimal && e.Kind == ExprDec {
		return true
	}
	for _, a := range e.Args {
		if exprHasKind(a, kind) {
			return true
		}
	}
	return false
}

func astAnyEmittedExpr(ast ProgramAst, pred func(*Expr) bool) bool {
	for _, r := range ast.Rules {
		for _, req := range r.Requires {
			if pred(req.Expr) {
				return true
			}
		}
	}
	for _, t := range ast.Transforms {
		for _, req := range t.Requires {
			if pred(req.Expr) {
				return true
			}
		}
		for _, em := range t.Emits {
			if pred(em.Expr) {
				return true
			}
		}
		for _, ens := range t.Ensures {
			if pred(ens.Expr) {
				return true
			}
		}
	}
	for _, m := range ast.Memories {
		for _, inv := range m.Invariants {
			if pred(inv.Expr) {
				return true
			}
		}
	}
	return false
}

func astAnyFieldType(ast ProgramAst, kind TypeKind) bool {
	has := func(fields []ResolvedField) bool {
		for _, f := range fields {
			if typeHasKind(f.Ty, kind) {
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
	for _, m := range ast.Memories {
		if has(m.Resolved) {
			return true
		}
	}
	return false
}

func usesDecimalAst(ast ProgramAst) bool {
	if astAnyFieldType(ast, TyDecimal) {
		return true
	}
	return astAnyEmittedExpr(ast, func(e *Expr) bool { return exprHasKind(e, TyDecimal) })
}

func usesOpinionAst(ast ProgramAst) bool {
	if astAnyFieldType(ast, TyOpinion) {
		return true
	}
	opOps := map[string]bool{
		"opinion": true, "belief": true, "disbelief": true,
		"uncertainty": true, "expected_prob": true, "decay": true, "consensus": true,
	}
	return astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, opOps) })
}

func usesCompositeEq(e *Expr) bool {
	if e == nil || e.Kind != ExprCall {
		return false
	}
	if (e.Op == "=" || e.Op == "!=" || e.Op == "in") && len(e.Args) >= 1 && e.Args[0].Ty != nil {
		k := e.Args[0].Ty.Kind
		if k == TyRecord || k == TyOpinion || k == TyVec {
			return true
		}
	}
	for _, a := range e.Args {
		if usesCompositeEq(a) {
			return true
		}
	}
	return false
}

func resolveAstRecordTypes(ast ProgramAst) []RType {
	declMap := make(map[string]TypeDecl, len(ast.Types))
	for _, td := range ast.Types {
		declMap[td.Name] = td
	}
	var resolve func(ref TypeRef, name string, depth int) RType
	resolve = func(ref TypeRef, name string, depth int) RType {
		if depth > 32 {
			return RType{Kind: TyStr}
		}
		if ref.IsNamed {
			if td, ok := declMap[ref.Name]; ok {
				return resolve(td.Ref, td.Name, depth+1)
			}
			return RType{Kind: TyStr, Name: ref.Name}
		}
		s := ref.Spec
		switch s.Kind {
		case TyInt:
			return RType{Kind: TyInt, Min: s.Min, Max: s.Max}
		case TyDecimal:
			return RType{Kind: TyDecimal, Scale: s.Scale}
		case TyStr:
			return RType{Kind: TyStr, Min: s.Min, Max: s.Max}
		case TyBool:
			return RType{Kind: TyBool}
		case TyDate:
			return RType{Kind: TyDate}
		case TyOpinion:
			return RType{Kind: TyOpinion}
		case TyEnum:
			return RType{Kind: TyEnum, Values: s.Values, Name: name}
		case TyVec:
			var elem RType
			if s.Elem != nil {
				elem = resolve(*s.Elem, "", depth+1)
			}
			return RType{Kind: TyVec, Min: s.Min, Max: s.Max, Elem: &elem}
		case TyRecord:
			fields := make([]ResolvedField, len(s.Fields))
			for i, f := range s.Fields {
				fields[i] = ResolvedField{Name: f.Name, Ty: resolve(f.Type, "", depth+1)}
			}
			return RType{Kind: TyRecord, Name: name, Fields: fields}
		}
		return RType{Kind: s.Kind, Name: name}
	}
	seen := map[string]bool{}
	var recs []RType
	for _, td := range ast.Types {
		rt := resolve(td.Ref, td.Name, 0)
		if rt.Kind == TyRecord && rt.Name != "" && !seen[rt.Name] {
			seen[rt.Name] = true
			recs = append(recs, rt)
		}
	}
	return recs
}

func unitUsesConsensus(reqs []RequireClause, emits []EmitClause) bool {
	op := map[string]bool{"consensus": true}
	for _, r := range reqs {
		if usesExprOp(r.Expr, op) {
			return true
		}
	}
	for _, em := range emits {
		if usesExprOp(em.Expr, op) {
			return true
		}
	}
	return false
}

// exprCanRuntimeFail checks whether an expression can throw a safety or numeric error at runtime (overflow, out-of-bounds, opinion simplex, echo chamber, promotion gate).
func exprCanRuntimeFail(e *Expr) bool {
	failOps := map[string]bool{
		"consensus": true, "opinion": true, "promote_quorum": true, "promote_verified": true,
		"at": true, "+": true, "-": true, "abs": true, "scale_mul": true, "mul_bounded": true,
		"vec_sum": true, "vec_map_sum": true,
	}
	return usesExprOp(e, failOps)
}

func clausesOrEmitsCanFail(reqs []RequireClause, emits []EmitClause, ensures []RequireClause) bool {
	for _, r := range reqs {
		if exprCanRuntimeFail(r.Expr) {
			return true
		}
	}
	for _, em := range emits {
		if exprCanRuntimeFail(em.Expr) {
			return true
		}
	}
	for _, ens := range ensures {
		if exprCanRuntimeFail(ens.Expr) {
			return true
		}
	}
	return false
}

// tsMaxSafeInt is JavaScript IEEE-754 Number.MAX_SAFE_INTEGER (2^53 - 1).
const tsMaxSafeInt int64 = 9007199254740991

// tsIntNeedsBigInt checks whether the declared range exceeds ±(2^53 - 1); only out-of-range ints are promoted to TypeScript bigint (keeping normal business ints as number for JSON.stringify compatibility).
func tsIntNeedsBigInt(ty RType) bool {
	return ty.Kind == TyInt && (ty.Min < -tsMaxSafeInt || ty.Max > tsMaxSafeInt)
}

func typeUsesBigInt(ty RType) bool {
	if tsIntNeedsBigInt(ty) {
		return true
	}
	if ty.Kind == TyRecord {
		for _, f := range ty.Fields {
			if typeUsesBigInt(f.Ty) {
				return true
			}
		}
	}
	if ty.Kind == TyVec && ty.Elem != nil {
		return typeUsesBigInt(*ty.Elem)
	}
	return false
}

func exprUsesBigInt(e *Expr) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case ExprInt:
		return e.Int < -tsMaxSafeInt || e.Int > tsMaxSafeInt
	case ExprVar:
		return e.Ty != nil && tsIntNeedsBigInt(*e.Ty)
	case ExprCall:
		switch e.Op {
		case "get", "at":
			return e.Ty != nil && tsIntNeedsBigInt(*e.Ty)
		case "vec_sum":
			if e.Ty != nil && tsIntNeedsBigInt(*e.Ty) {
				return true
			}
			if len(e.Args) > 0 && e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec && e.Args[0].Ty.Elem != nil {
				return tsIntNeedsBigInt(*e.Args[0].Ty.Elem)
			}
			return false
		case "vec_map_sum":
			if e.Ty != nil && tsIntNeedsBigInt(*e.Ty) {
				return true
			}
			if len(e.Args) > 0 && e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec && e.Args[0].Ty.Elem != nil {
				for _, rf := range e.Args[0].Ty.Elem.Fields {
					if rf.Name == e.Name && tsIntNeedsBigInt(rf.Ty) {
						return true
					}
				}
			}
			return false
		case "+", "-", "min", "max", "mul_bounded":
			if e.Ty != nil && tsIntNeedsBigInt(*e.Ty) {
				return true
			}
			for _, a := range e.Args {
				if exprUsesBigInt(a) {
					return true
				}
			}
			return false
		case "let":
			if e.Ty != nil && tsIntNeedsBigInt(*e.Ty) {
				return true
			}
			return len(e.Args) >= 2 && exprUsesBigInt(e.Args[1])
		case "abs":
			if e.Ty != nil && tsIntNeedsBigInt(*e.Ty) {
				return true
			}
			return len(e.Args) >= 1 && exprUsesBigInt(e.Args[0])
		case "scale_mul":
			if e.Ty != nil && tsIntNeedsBigInt(*e.Ty) {
				return true
			}
			for _, a := range e.Args {
				if exprUsesBigInt(a) {
					return true
				}
			}
			return false
		case "if":
			if e.Ty != nil && tsIntNeedsBigInt(*e.Ty) {
				return true
			}
			return (len(e.Args) >= 2 && exprUsesBigInt(e.Args[1])) || (len(e.Args) >= 3 && exprUsesBigInt(e.Args[2]))
		case "promote_quorum", "promote_verified":
			return len(e.Args) >= 1 && exprUsesBigInt(e.Args[0])
		}
	}
	return false
}

func exprTreeHasBigInt(e *Expr) bool {
	if e == nil {
		return false
	}
	if exprUsesBigInt(e) {
		return true
	}
	for _, a := range e.Args {
		if exprTreeHasBigInt(a) {
			return true
		}
	}
	return false
}

func astUsesBigInt(ast ProgramAst) bool {
	checkFields := func(fields []ResolvedField) bool {
		for _, f := range fields {
			if typeUsesBigInt(f.Ty) {
				return true
			}
		}
		return false
	}
	for _, r := range ast.Rules {
		if checkFields(r.Resolved) {
			return true
		}
	}
	for _, m := range ast.Memories {
		if checkFields(m.Resolved) {
			return true
		}
	}
	for _, tr := range ast.Transforms {
		if checkFields(tr.ResolvedInputs) || checkFields(tr.ResolvedOutputs) {
			return true
		}
	}
	return astAnyEmittedExpr(ast, exprTreeHasBigInt)
}

func tsBigIntLit(v int64) string {
	if v < 0 {
		return fmt.Sprintf("(%dn)", v)
	}
	return fmt.Sprintf("%dn", v)
}

func tsExprAsBigInt(e *Expr, typed bool, bound map[string]string, seq *int) string {
	if e != nil && e.Kind == ExprInt {
		return tsBigIntLit(e.Int)
	}
	s := tsJsCtx(e, typed, bound, seq)
	if exprUsesBigInt(e) {
		return s
	}
	return "BigInt(" + s + ")"
}

// tsEqExpr emits type-aware equality comparison: AlangOpinion (including nested in Record/Vec) compares only (b, d, u, a), ignoring ancestry.
func tsEqExpr(lhs, rhs string, ty *RType, typed bool, seq *int) string {
	if ty == nil {
		return "(" + lhs + " === " + rhs + ")"
	}
	switch ty.Kind {
	case TyOpinion:
		return "opinionEqual(" + lhs + ", " + rhs + ")"
	case TyRecord:
		if !typeHasKind(*ty, TyOpinion) {
			return "deepEqual(" + lhs + ", " + rhs + ")"
		}
		*seq++
		va := fmt.Sprintf("_ea%d", *seq)
		vb := fmt.Sprintf("_eb%d", *seq)
		var checks []string
		for _, rf := range ty.Fields {
			fTy := rf.Ty
			checks = append(checks, tsEqExpr(va+"."+rf.Name, vb+"."+rf.Name, &fTy, typed, seq))
		}
		body := "true"
		if len(checks) > 0 {
			body = strings.Join(checks, " && ")
		}
		if typed {
			tStr := tsType(*ty)
			return fmt.Sprintf("(((%s: %s, %s: %s): boolean => (%s))(%s, %s))", va, tStr, vb, tStr, body, lhs, rhs)
		}
		return fmt.Sprintf("(((%s, %s) => (%s))(%s, %s))", va, vb, body, lhs, rhs)
	case TyVec:
		if !typeHasKind(*ty, TyOpinion) || ty.Elem == nil {
			return "deepEqual(" + lhs + ", " + rhs + ")"
		}
		*seq++
		va := fmt.Sprintf("_va%d", *seq)
		vb := fmt.Sprintf("_vb%d", *seq)
		vx := fmt.Sprintf("_vx%d", *seq)
		vi := fmt.Sprintf("_vi%d", *seq)
		elemCmp := tsEqExpr(vx, vb+"["+vi+"]", ty.Elem, typed, seq)
		if typed {
			tStr := tsType(*ty)
			return fmt.Sprintf("(((%s: %s, %s: %s): boolean => %s.length === %s.length && %s.every((%s, %s) => %s))(%s, %s))",
				va, tStr, vb, tStr, va, vb, va, vx, vi, elemCmp, lhs, rhs)
		}
		return fmt.Sprintf("(((%s, %s) => %s.length === %s.length && %s.every((%s, %s) => %s))(%s, %s))",
			va, vb, va, vb, va, vx, vi, elemCmp, lhs, rhs)
	default:
		return "(" + lhs + " === " + rhs + ")"
	}
}

func usesOpinionEqAst(ast ProgramAst) bool {
	var check func(e *Expr) bool
	check = func(e *Expr) bool {
		if e == nil || e.Kind != ExprCall {
			return false
		}
		if (e.Op == "=" || e.Op == "!=" || e.Op == "in") && len(e.Args) >= 1 && e.Args[0].Ty != nil && typeHasKind(*e.Args[0].Ty, TyOpinion) {
			return true
		}
		for _, a := range e.Args {
			if check(a) {
				return true
			}
		}
		return false
	}
	return astAnyEmittedExpr(ast, check)
}

func usesPlainCompositeEq(e *Expr) bool {
	if e == nil || e.Kind != ExprCall {
		return false
	}
	if (e.Op == "=" || e.Op == "!=" || e.Op == "in") && len(e.Args) >= 1 && e.Args[0].Ty != nil {
		k := e.Args[0].Ty.Kind
		if (k == TyRecord || k == TyVec) && !typeHasKind(*e.Args[0].Ty, TyOpinion) {
			return true
		}
	}
	for _, a := range e.Args {
		if usesPlainCompositeEq(a) {
			return true
		}
	}
	return false
}

// tsNormAncestryExpr emits a V8 default ancestry normalization expression without mutating the caller's input (100% synced with Go VM &opIdx).
func tsNormAncestryExpr(valExpr string, ty RType, typed bool, seq *int) string {
	switch ty.Kind {
	case TyOpinion:
		return fmt.Sprintf("withDefaultAncestry(%s, _opSlot++)", valExpr)
	case TyRecord:
		if !typeHasKind(ty, TyOpinion) {
			return valExpr
		}
		*seq++
		rv := fmt.Sprintf("_nr%d", *seq)
		parts := make([]string, len(ty.Fields))
		for i, rf := range ty.Fields {
			parts[i] = rf.Name + ": " + tsNormAncestryExpr(rv+"."+rf.Name, rf.Ty, typed, seq)
		}
		if typed {
			return fmt.Sprintf("(((%s: %s): %s => ({ %s }))(%s))", rv, tsType(ty), tsType(ty), strings.Join(parts, ", "), valExpr)
		}
		return fmt.Sprintf("(((%s) => ({ %s }))(%s))", rv, strings.Join(parts, ", "), valExpr)
	case TyVec:
		if ty.Elem == nil || !typeHasKind(*ty.Elem, TyOpinion) {
			return valExpr
		}
		*seq++
		ev := fmt.Sprintf("_ne%d", *seq)
		body := tsNormAncestryExpr(ev, *ty.Elem, typed, seq)
		if typed {
			return fmt.Sprintf("(%s.map((%s: %s) => %s))", valExpr, ev, tsType(*ty.Elem), body)
		}
		return fmt.Sprintf("(%s.map((%s) => %s))", valExpr, ev, body)
	default:
		return valExpr
	}
}

// ---------- TypeScript / Pure JS ESM Expression and Type Lowering ----------

func tsJs(e *Expr) string {
	seq := 0
	return tsJsCtx(e, false, nil, &seq)
}

func tsJsCtx(e *Expr, typed bool, bound map[string]string, seq *int) string {
	switch e.Kind {
	case ExprInt:
		if e.Int < -tsMaxSafeInt || e.Int > tsMaxSafeInt {
			return tsBigIntLit(e.Int)
		}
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
		if bound != nil {
			if rep, ok := bound[e.Name]; ok {
				return rep
			}
		}
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return "_dec_" + e.Name
		}
		if e.Ty != nil && tsIntNeedsBigInt(*e.Ty) {
			return "_bi_" + e.Name
		}
		return "input." + e.Name
	case ExprCall:
		if e.Op == "let" {
			valJs := tsJsCtx(e.Args[0], typed, bound, seq)
			*seq++
			varName := fmt.Sprintf("_l%d_%s", *seq, e.Name)
			nextBound := make(map[string]string, len(bound)+1)
			for k, v := range bound {
				nextBound[k] = v
			}
			nextBound[e.Name] = varName
			bodyJs := tsJsCtx(e.Args[1], typed, nextBound, seq)
			return fmt.Sprintf("((() => { const %s = %s; return %s; })())", varName, valJs, bodyJs)
		}
		if e.Op == "forall_vec" || e.Op == "exists_vec" {
			vecJs := tsJsCtx(e.Args[0], typed, bound, seq)
			*seq++
			param := fmt.Sprintf("_q%d_%s", *seq, e.Name)
			var elemTy *RType
			if e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				elemTy = e.Args[0].Ty.Elem
			}
			nextBound := make(map[string]string, len(bound)+1)
			for k, v := range bound {
				nextBound[k] = v
			}
			method := "every"
			if e.Op == "exists_vec" {
				method = "some"
			}
			paramDecl := param
			if typed && elemTy != nil {
				paramDecl = param + ": " + tsType(*elemTy)
			}
			if elemTy != nil && elemTy.Kind == TyDecimal {
				scaledVar := param + "_dec"
				nextBound[e.Name] = scaledVar
				bodyJs := tsJsCtx(e.Args[1], typed, nextBound, seq)
				return fmt.Sprintf("(%s.%s((%s) => { const %s = decScaled(%s, %d); return %s; }))",
					vecJs, method, paramDecl, scaledVar, param, elemTy.Scale, bodyJs)
			}
			if elemTy != nil && tsIntNeedsBigInt(*elemTy) {
				biVar := param + "_bi"
				nextBound[e.Name] = biVar
				bodyJs := tsJsCtx(e.Args[1], typed, nextBound, seq)
				return fmt.Sprintf("(%s.%s((%s) => { const %s = asBigInt(%s); return %s; }))",
					vecJs, method, paramDecl, biVar, param, bodyJs)
			}
			nextBound[e.Name] = param
			bodyJs := tsJsCtx(e.Args[1], typed, nextBound, seq)
			return fmt.Sprintf("(%s.%s((%s) => %s))", vecJs, method, paramDecl, bodyJs)
		}

		// When bigint operands are involved, handle mixed-type promotion first (to avoid JS TypeError: Cannot mix BigInt and other types)
		switch e.Op {
		case "=", "!=":
			if len(e.Args) == 2 && (exprUsesBigInt(e.Args[0]) || exprUsesBigInt(e.Args[1])) {
				l := tsExprAsBigInt(e.Args[0], typed, bound, seq)
				r := tsExprAsBigInt(e.Args[1], typed, bound, seq)
				if e.Op == "=" {
					return "(" + l + " === " + r + ")"
				}
				return "(" + l + " !== " + r + ")"
			}
		case "<", "<=", ">", ">=":
			if len(e.Args) == 2 && (exprUsesBigInt(e.Args[0]) || exprUsesBigInt(e.Args[1])) {
				l := tsExprAsBigInt(e.Args[0], typed, bound, seq)
				r := tsExprAsBigInt(e.Args[1], typed, bound, seq)
				return "(" + l + " " + e.Op + " " + r + ")"
			}
		case "+":
			if len(e.Args) >= 2 && exprUsesBigInt(e) {
				acc := tsExprAsBigInt(e.Args[0], typed, bound, seq)
				for i := 1; i < len(e.Args); i++ {
					acc = "alangAddBig(" + acc + ", " + tsExprAsBigInt(e.Args[i], typed, bound, seq) + ")"
				}
				return acc
			}
		case "-":
			if len(e.Args) == 2 && exprUsesBigInt(e) {
				l := tsExprAsBigInt(e.Args[0], typed, bound, seq)
				r := tsExprAsBigInt(e.Args[1], typed, bound, seq)
				return "alangSubBig(" + l + ", " + r + ")"
			}
		case "mul_bounded":
			if len(e.Args) == 2 && exprUsesBigInt(e) {
				l := tsExprAsBigInt(e.Args[0], typed, bound, seq)
				r := tsExprAsBigInt(e.Args[1], typed, bound, seq)
				return "alangMulBig(" + l + ", " + r + ")"
			}
		case "min", "max":
			if len(e.Args) == 2 && exprUsesBigInt(e) {
				l := tsExprAsBigInt(e.Args[0], typed, bound, seq)
				r := tsExprAsBigInt(e.Args[1], typed, bound, seq)
				if e.Op == "min" {
					return "alangMinBig(" + l + ", " + r + ")"
				}
				return "alangMaxBig(" + l + ", " + r + ")"
			}
		case "abs":
			if len(e.Args) == 1 && exprUsesBigInt(e) {
				return "alangAbsBig(" + tsExprAsBigInt(e.Args[0], typed, bound, seq) + ")"
			}
		case "scale_mul":
			if len(e.Args) == 3 && exprUsesBigInt(e) {
				v := tsExprAsBigInt(e.Args[0], typed, bound, seq)
				n := tsExprAsBigInt(e.Args[1], typed, bound, seq)
				d := tsExprAsBigInt(e.Args[2], typed, bound, seq)
				return fmt.Sprintf("scaleMulBig(%s, %s, %s, %s)", v, n, d, jsonQ(e.RoundMode))
			}
		case "if":
			if len(e.Args) == 3 && exprUsesBigInt(e) {
				cond := tsJsCtx(e.Args[0], typed, bound, seq)
				tBr := tsExprAsBigInt(e.Args[1], typed, bound, seq)
				fBr := tsExprAsBigInt(e.Args[2], typed, bound, seq)
				return "(" + cond + " ? " + tBr + " : " + fBr + ")"
			}
		case "in":
			anyBig := false
			for _, arg := range e.Args {
				if exprUsesBigInt(arg) {
					anyBig = true
					break
				}
			}
			if anyBig {
				subj := tsExprAsBigInt(e.Args[0], typed, bound, seq)
				if len(e.Args) == 2 {
					return "(" + subj + " === " + tsExprAsBigInt(e.Args[1], typed, bound, seq) + ")"
				}
				checks := make([]string, len(e.Args)-1)
				for i := 1; i < len(e.Args); i++ {
					checks[i-1] = "(" + subj + " === " + tsExprAsBigInt(e.Args[i], typed, bound, seq) + ")"
				}
				return "(" + strings.Join(checks, " || ") + ")"
			}
		}

		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = tsJsCtx(arg, typed, bound, seq)
		}
		switch e.Op {
		case "=":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil {
				k := e.Args[0].Ty.Kind
				if k == TyRecord || k == TyOpinion || k == TyVec {
					return tsEqExpr(a[0], a[1], e.Args[0].Ty, typed, seq)
				}
			}
			return "(" + a[0] + " === " + a[1] + ")"
		case "!=":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil {
				k := e.Args[0].Ty.Kind
				if k == TyRecord || k == TyOpinion || k == TyVec {
					return "(!" + tsEqExpr(a[0], a[1], e.Args[0].Ty, typed, seq) + ")"
				}
			}
			return "(" + a[0] + " !== " + a[1] + ")"
		case "<", "<=", ">", ">=":
			return "(" + a[0] + " " + e.Op + " " + a[1] + ")"
		case "+":
			acc := a[0]
			for i := 1; i < len(a); i++ {
				acc = "alangAdd(" + acc + ", " + a[i] + ")"
			}
			return acc
		case "-":
			return "alangSub(" + a[0] + ", " + a[1] + ")"
		case "mul_bounded":
			return "alangMul(" + a[0] + ", " + a[1] + ")"
		case "len":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				return "(" + a[0] + ".length)"
			}
			return "codePoints(" + a[0] + ")"
		case "trim":
			return "alangTrim(" + a[0] + ")"
		case "upper":
			return "alangMapCase(" + a[0] + ", _UPPER)"
		case "lower":
			return "alangMapCase(" + a[0] + ", _LOWER)"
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
			var subjTy *RType
			if len(e.Args) >= 1 {
				subjTy = e.Args[0].Ty
			}
			isComp := subjTy != nil && (subjTy.Kind == TyRecord || subjTy.Kind == TyOpinion || subjTy.Kind == TyVec)
			if len(a) == 2 {
				if isComp {
					return tsEqExpr(a[0], a[1], subjTy, typed, seq)
				}
				return "(" + a[0] + " === " + a[1] + ")"
			}
			checks := make([]string, len(a)-1)
			for i := 1; i < len(a); i++ {
				if isComp {
					checks[i-1] = tsEqExpr(a[0], a[i], subjTy, typed, seq)
				} else {
					checks[i-1] = "(" + a[0] + " === " + a[i] + ")"
				}
			}
			return "(" + strings.Join(checks, " || ") + ")"
		case "min":
			return "Math.min(" + a[0] + ", " + a[1] + ")"
		case "max":
			return "Math.max(" + a[0] + ", " + a[1] + ")"
		case "abs":
			return "alangAbs(" + a[0] + ")"
		case "get":
			base := a[0] + "." + e.Name
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("decScaled(%s, %d)", base, e.Ty.Scale)
			}
			if e.Ty != nil && tsIntNeedsBigInt(*e.Ty) {
				return "asBigInt(" + base + ")"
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
				if ft, ok := fieldTypes[fn]; ok {
					if ft.Kind == TyDecimal {
						val = fmt.Sprintf("fromDecimal(%s, %d)", val, ft.Scale)
					} else if tsIntNeedsBigInt(ft) && !exprUsesBigInt(e.Args[i]) {
						val = "BigInt(" + val + ")"
					} else if ft.Kind == TyInt && !tsIntNeedsBigInt(ft) && exprUsesBigInt(e.Args[i]) {
						val = "Number(" + val + ")"
					}
				}
				parts[i] = fn + ": " + val
			}
			return "({ " + strings.Join(parts, ", ") + " })"
		case "vec_lit":
			isDecElem := e.Ty != nil && e.Ty.Kind == TyVec && e.Ty.Elem != nil && e.Ty.Elem.Kind == TyDecimal
			isBigElem := e.Ty != nil && e.Ty.Kind == TyVec && e.Ty.Elem != nil && tsIntNeedsBigInt(*e.Ty.Elem)
			elemScale := 0
			if isDecElem {
				elemScale = e.Ty.Elem.Scale
			}
			parts := make([]string, len(a))
			for i, val := range a {
				if isDecElem {
					parts[i] = fmt.Sprintf("fromDecimal(%s, %d)", val, elemScale)
				} else if isBigElem && !exprUsesBigInt(e.Args[i]) {
					parts[i] = "BigInt(" + val + ")"
				} else {
					parts[i] = val
				}
			}
			if typed && len(parts) == 0 && e.Ty != nil {
				return "([] as " + tsType(*e.Ty) + ")"
			}
			return "[" + strings.Join(parts, ", ") + "]"
		case "at":
			base := fmt.Sprintf("alangAt(%s, %s)", a[0], a[1])
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("decScaled(%s, %d)", base, e.Ty.Scale)
			}
			if e.Ty != nil && tsIntNeedsBigInt(*e.Ty) {
				return "asBigInt(" + base + ")"
			}
			return base
		case "vec_sum":
			*seq++
			acc := fmt.Sprintf("_acc%d", *seq)
			el := fmt.Sprintf("_v%d", *seq)
			isBig := exprUsesBigInt(e)
			if isBig {
				params := acc + ", " + el
				if typed {
					params = acc + ": bigint, " + el + ": bigint | number | string"
				}
				return fmt.Sprintf("(%s.reduce((%s) => alangAddBig(%s, asBigInt(%s)), 0n))", a[0], params, acc, el)
			}
			params := acc + ", " + el
			if typed {
				params = acc + ": number, " + el + ": number"
			}
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("(%s.reduce((%s) => alangAdd(%s, decScaled(%s, %d)), 0))", a[0], params, acc, el, e.Ty.Scale)
			}
			return fmt.Sprintf("(%s.reduce((%s) => alangAdd(%s, %s), 0))", a[0], params, acc, el)
		case "vec_map_sum":
			*seq++
			acc := fmt.Sprintf("_acc%d", *seq)
			el := fmt.Sprintf("_el%d", *seq)
			isBig := exprUsesBigInt(e)
			params := acc + ", " + el
			if typed {
				elTyStr := "Record<string, number>"
				if len(e.Args) > 0 && e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec && e.Args[0].Ty.Elem != nil {
					elTyStr = tsType(*e.Args[0].Ty.Elem)
				}
				accTy := "number"
				if isBig {
					accTy = "bigint"
				}
				params = acc + ": " + accTy + ", " + el + ": " + elTyStr
			}
			if isBig {
				return fmt.Sprintf("(%s.reduce((%s) => alangAddBig(%s, asBigInt(%s.%s)), 0n))", a[0], params, acc, el, e.Name)
			}
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("(%s.reduce((%s) => alangAdd(%s, decScaled(%s.%s, %d)), 0))", a[0], params, acc, el, e.Name, e.Ty.Scale)
			}
			return fmt.Sprintf("(%s.reduce((%s) => alangAdd(%s, %s.%s), 0))", a[0], params, acc, el, e.Name)
		case "scale_mul":
			return fmt.Sprintf("scaleMul(%s, %s, %s, %s)", a[0], a[1], a[2], jsonQ(e.RoundMode))
		case "opinion":
			return fmt.Sprintf("makeOpinion(%s, %s, %s, %s)", a[0], a[1], a[2], a[3])
		case "belief":
			return "(" + a[0] + ".b)"
		case "disbelief":
			return "(" + a[0] + ".d)"
		case "uncertainty":
			return "(" + a[0] + ".u)"
		case "expected_prob":
			return "opinionExpectedProb(" + a[0] + ")"
		case "decay":
			return "opinionDecay(" + a[0] + ", " + a[1] + ")"
		case "consensus":
			return "opinionConsensus(" + a[0] + ", " + a[1] + ")"
		case "promote_quorum":
			return fmt.Sprintf("(alangCheckQuorum(%s, %s, %s), (%s))", a[1], a[2], a[3], a[0])
		case "promote_verified":
			return fmt.Sprintf("(alangCheckVerified(%s), (%s))", a[1], a[0])
		}
	}
	return "false"
}

func tsType(ty RType) string {
	switch ty.Kind {
	case TyInt:
		if tsIntNeedsBigInt(ty) {
			return "bigint"
		}
		return "number"
	case TyDecimal, TyDecLit:
		return "number"
	case TyBool:
		return "boolean"
	case TyEnum:
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = jsonQ(v)
		}
		return strings.Join(parts, " | ")
	case TyRecord:
		if ty.Name != "" {
			return sanitizeCodeIdent(ty.Name)
		}
		parts := make([]string, len(ty.Fields))
		for i, f := range ty.Fields {
			parts[i] = f.Name + ": " + tsType(f.Ty)
		}
		return "{ " + strings.Join(parts, "; ") + " }"
	case TyVec:
		if ty.Elem == nil {
			return "unknown[]"
		}
		et := tsType(*ty.Elem)
		if ty.Elem.Kind == TyEnum {
			return "(" + et + ")[]"
		}
		return et + "[]"
	case TyOpinion:
		return "AlangOpinion"
	default:
		return "string"
	}
}

func tsTypeChecksDyn(v, labelExpr, varID string, ty RType, captureName string, typed bool, seq *int) []string {
	push := func(r string) string {
		if strings.HasPrefix(labelExpr, `"`) && strings.HasSuffix(labelExpr, `"`) {
			// Merge pure string literals into a single string to preserve original output format
			var s string
			_ = json.Unmarshal([]byte(labelExpr), &s)
			return "errors.push(" + jsonQ(s+":"+r) + ");"
		}
		return "errors.push(" + labelExpr + " + " + jsonQ(":"+r) + ");"
	}
	pushDynamic := func(suffixExpr string) string {
		if strings.HasPrefix(labelExpr, `"`) && strings.HasSuffix(labelExpr, `"`) {
			var s string
			_ = json.Unmarshal([]byte(labelExpr), &s)
			return "errors.push(" + jsonQ(s+":") + " + " + suffixExpr + ");"
		}
		return "errors.push(" + labelExpr + " + ':' + " + suffixExpr + ");"
	}
	switch ty.Kind {
	case TyInt:
		if tsIntNeedsBigInt(ty) {
			resVar := "_bi_r_" + varID
			lines := []string{
				fmt.Sprintf("const %s = toBigInt64(%s);", resVar, v),
				fmt.Sprintf("if (!%s.ok) %s", resVar, pushDynamic(resVar+".reason")),
				fmt.Sprintf("else if (%s.val < %s || %s.val > %s) %s", resVar, tsBigIntLit(ty.Min), resVar, tsBigIntLit(ty.Max), push("out_of_range")),
			}
			if captureName != "" {
				lines = append(lines, fmt.Sprintf("else _bi_%s = %s.val;", captureName, resVar))
			}
			return lines
		}
		return []string{
			"if (typeof " + v + " !== 'number' || !Number.isSafeInteger(" + v + ")) " + push("not_integer"),
			fmt.Sprintf("else if (%s < %d || %s > %d) %s", v, ty.Min, v, ty.Max, push("out_of_range")),
		}
	case TyDecimal:
		resVar := "_r_" + varID
		lines := []string{
			fmt.Sprintf("const %s = toDecimal(%s, %d);", resVar, v, ty.Scale),
			fmt.Sprintf("if (!%s.ok) %s", resVar, pushDynamic(resVar+".reason")),
			fmt.Sprintf("else if (%s.scaled < %d || %s.scaled > %d) %s", resVar, ty.Min, resVar, ty.Max, push("out_of_range")),
		}
		if captureName != "" {
			lines = append(lines, fmt.Sprintf("else _dec_%s = %s.scaled;", captureName, resVar))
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
		cast := ""
		if typed {
			cast = " as string"
		}
		return []string{"if (![" + strings.Join(parts, ", ") + "].includes(" + v + cast + ")) " + push("not_in_enum")}
	case TyOpinion:
		return []string{
			"if (typeof " + v + " !== 'object' || " + v + " === null || Array.isArray(" + v + ")) " + push("not_opinion"),
			"else if (!isValidOpinion(" + v + ")) " + push("bad_opinion"),
		}
	case TyRecord:
		lines := []string{
			"if (typeof " + v + " !== 'object' || " + v + " === null || Array.isArray(" + v + ")) " + push("not_record"),
			"else {",
		}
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
			for _, l := range tsTypeChecksDyn(v+"."+rf.Name, subLabel, subID, rf.Ty, "", typed, seq) {
				lines = append(lines, "  "+l)
			}
		}
		lines = append(lines, "}")
		return lines
	case TyVec:
		lines := []string{
			"if (!Array.isArray(" + v + ")) " + push("not_vec"),
			fmt.Sprintf("else if (%s.length < %d || %s.length > %d) %s", v, ty.Min, v, ty.Max, push("bad_length")),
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
				subLabel = fmt.Sprintf("(%s + '[' + %s + ']')", jsonQ(s), idxVar)
			} else {
				subLabel = fmt.Sprintf("(%s + '[' + %s + ']')", labelExpr, idxVar)
			}
			lines = append(lines,
				fmt.Sprintf("else { for (let %s = 0; %s < %s.length; %s++) {", idxVar, idxVar, v, idxVar),
				fmt.Sprintf("  const %s = %s[%s];", elVar, v, idxVar),
			)
			for _, l := range tsTypeChecksDyn(elVar, subLabel, subID, *ty.Elem, "", typed, seq) {
				lines = append(lines, "  "+l)
			}
			lines = append(lines, "} }")
		}
		return lines
	}
	return nil
}

func sanitizeCommentText(s string) string {
	var sb strings.Builder
	sb.Grow(len(s))
	for _, r := range s {
		if r < 0x20 || r == 0x7f || r == '\u2028' || r == '\u2029' {
			sb.WriteByte(' ')
		} else {
			sb.WriteRune(r)
		}
	}
	return sb.String()
}

func emitTSOrJS(ast ProgramAst, sourceName string, typed bool) string {
	var out []string
	modNote := ""
	if ast.Module != "" {
		modNote = " (module " + sanitizeCommentText(ast.Module) + ")"
	}
	out = append(out,
		"// Auto-generated by alang; do not edit manually.",
		"// Source: "+sanitizeCommentText(sourceName)+modNote,
		"// Verified by alang static checks and formal verification; zero external dependencies.",
		"",
	)
	if typed {
		out = append(out,
			"const codePoints = (s: string): number => Array.from(s).length;",
			"",
			"function isIsoDate(value: unknown): value is string {",
			"  if (typeof value !== 'string' || !/^\\d{4}-\\d{2}-\\d{2}$/.test(value) || value.startsWith('0000-')) return false;",
			"  const d = new Date(value + 'T00:00:00Z');",
			"  return !Number.isNaN(d.getTime()) && d.toISOString().slice(0, 10) === value;",
			"}",
			"",
			"function dateDiff(a: string, b: string): number {",
			"  return Math.round((Date.parse(a + 'T00:00:00Z') - Date.parse(b + 'T00:00:00Z')) / 86_400_000);",
			"}",
		)
	} else {
		out = append(out,
			"const codePoints = (s) => Array.from(s).length;",
			"",
			"function isIsoDate(value) {",
			"  if (typeof value !== 'string' || !/^\\d{4}-\\d{2}-\\d{2}$/.test(value) || value.startsWith('0000-')) return false;",
			"  const d = new Date(value + 'T00:00:00Z');",
			"  return !Number.isNaN(d.getTime()) && d.toISOString().slice(0, 10) === value;",
			"}",
			"",
			"function dateDiff(a, b) {",
			"  return Math.round((Date.parse(a + 'T00:00:00Z') - Date.parse(b + 'T00:00:00Z')) / 86_400_000);",
			"}",
		)
	}

	if usesDecimalAst(ast) {
		if typed {
			out = append(out,
				"",
				"const _DEC_STR_RE = /^-?\\d+(?:\\.\\d+)?$/;",
				"function toDecimal(value: unknown, scale: number): { ok: true; scaled: number } | { ok: false; reason: 'not_number' | 'bad_precision' | 'out_of_range' } {",
				"  if (typeof value === 'string') {",
				"    if (!_DEC_STR_RE.test(value)) return { ok: false, reason: 'not_number' };",
				"    const neg = value.startsWith('-');",
				"    const body = neg ? value.slice(1) : value;",
				"    const dot = body.indexOf('.');",
				"    const intPart = dot >= 0 ? body.slice(0, dot) : body;",
				"    const fracPart = dot >= 0 ? body.slice(dot + 1) : '';",
				"    const trimmedFrac = fracPart.replace(/0+$/, '');",
				"    if (trimmedFrac.length > scale) return { ok: false, reason: 'bad_precision' };",
				"    const trimmedInt = intPart.replace(/^0+/, '') || '0';",
				"    if (trimmedInt.length > 30) return { ok: false, reason: 'out_of_range' };",
				"    const digits = trimmedInt + trimmedFrac + '0'.repeat(scale - trimmedFrac.length);",
				"    const bv = BigInt((neg && (trimmedInt !== '0' || trimmedFrac !== '')) ? ('-' + digits) : digits);",
				"    if (bv < -9223372036854775808n || bv > 9223372036854775807n) return { ok: false, reason: 'out_of_range' };",
				"    return { ok: true, scaled: Number(bv) };",
				"  }",
				"  if (typeof value !== 'number' || !Number.isFinite(value)) return { ok: false, reason: 'not_number' };",
				"  const raw = value * 10 ** scale;",
				"  const rounded = Math.round(raw);",
				"  const tol = Math.max(1e-9, Math.abs(raw) * 1e-12);",
				"  if (!Number.isFinite(raw) || Math.abs(raw - rounded) > tol) return { ok: false, reason: 'bad_precision' };",
				"  if (!Number.isSafeInteger(rounded)) return { ok: false, reason: 'out_of_range' };",
				"  return { ok: true, scaled: rounded };",
				"}",
				"",
				"function decScaled(value: unknown, scale: number): number {",
				"  if (typeof value === 'string') {",
				"    const r = toDecimal(value, scale);",
				"    return r.ok ? r.scaled : 0;",
				"  }",
				"  return Math.round((value as number) * 10 ** scale);",
				"}",
				"",
				"const fromDecimal = (scaled: number, scale: number): number => Math.round(scaled) / 10 ** scale;",
			)
		} else {
			out = append(out,
				"",
				"const _DEC_STR_RE = /^-?\\d+(?:\\.\\d+)?$/;",
				"function toDecimal(value, scale) {",
				"  if (typeof value === 'string') {",
				"    if (!_DEC_STR_RE.test(value)) return { ok: false, reason: 'not_number' };",
				"    const neg = value.startsWith('-');",
				"    const body = neg ? value.slice(1) : value;",
				"    const dot = body.indexOf('.');",
				"    const intPart = dot >= 0 ? body.slice(0, dot) : body;",
				"    const fracPart = dot >= 0 ? body.slice(dot + 1) : '';",
				"    const trimmedFrac = fracPart.replace(/0+$/, '');",
				"    if (trimmedFrac.length > scale) return { ok: false, reason: 'bad_precision' };",
				"    const trimmedInt = intPart.replace(/^0+/, '') || '0';",
				"    if (trimmedInt.length > 30) return { ok: false, reason: 'out_of_range' };",
				"    const digits = trimmedInt + trimmedFrac + '0'.repeat(scale - trimmedFrac.length);",
				"    const bv = BigInt((neg && (trimmedInt !== '0' || trimmedFrac !== '')) ? ('-' + digits) : digits);",
				"    if (bv < -9223372036854775808n || bv > 9223372036854775807n) return { ok: false, reason: 'out_of_range' };",
				"    return { ok: true, scaled: Number(bv) };",
				"  }",
				"  if (typeof value !== 'number' || !Number.isFinite(value)) return { ok: false, reason: 'not_number' };",
				"  const raw = value * 10 ** scale;",
				"  const rounded = Math.round(raw);",
				"  const tol = Math.max(1e-9, Math.abs(raw) * 1e-12);",
				"  if (!Number.isFinite(raw) || Math.abs(raw - rounded) > tol) return { ok: false, reason: 'bad_precision' };",
				"  if (!Number.isSafeInteger(rounded)) return { ok: false, reason: 'out_of_range' };",
				"  return { ok: true, scaled: rounded };",
				"}",
				"",
				"function decScaled(value, scale) {",
				"  if (typeof value === 'string') {",
				"    const r = toDecimal(value, scale);",
				"    return r.ok ? r.scaled : 0;",
				"  }",
				"  return Math.round(value * 10 ** scale);",
				"}",
				"",
				"const fromDecimal = (scaled, scale) => Math.round(scaled) / 10 ** scale;",
			)
		}
	}

	needBigInt := astUsesBigInt(ast)
	if needBigInt {
		if typed {
			out = append(out,
				"",
				"const _INT_STR_RE = /^-?\\d+$/;",
				"function toBigInt64(value: unknown): { ok: true; val: bigint } | { ok: false; reason: 'not_integer' } {",
				"  if (typeof value === 'bigint') return { ok: true, val: value };",
				"  if (typeof value === 'number') {",
				"    if (!Number.isSafeInteger(value)) return { ok: false, reason: 'not_integer' };",
				"    return { ok: true, val: BigInt(value) };",
				"  }",
				"  if (typeof value === 'string' && _INT_STR_RE.test(value)) return { ok: true, val: BigInt(value) };",
				"  return { ok: false, reason: 'not_integer' };",
				"}",
				"function asBigInt(v: bigint | number | string): bigint { return typeof v === 'bigint' ? v : BigInt(v); }",
				"function alangAddBig(a: bigint, b: bigint): bigint {",
				"  const r = a + b;",
				"  if (r < -9223372036854775808n || r > 9223372036854775807n) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
				"function alangSubBig(a: bigint, b: bigint): bigint {",
				"  const r = a - b;",
				"  if (r < -9223372036854775808n || r > 9223372036854775807n) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
				"function alangMulBig(a: bigint, b: bigint): bigint {",
				"  const r = a * b;",
				"  if (r < -9223372036854775808n || r > 9223372036854775807n) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
				"function alangAbsBig(v: bigint): bigint {",
				"  if (v === -9223372036854775808n) throw new Error('E_INT64_OVERFLOW');",
				"  return v < 0n ? -v : v;",
				"}",
				"function alangMinBig(a: bigint, b: bigint): bigint { return a < b ? a : b; }",
				"function alangMaxBig(a: bigint, b: bigint): bigint { return a > b ? a : b; }",
			)
		} else {
			out = append(out,
				"",
				"const _INT_STR_RE = /^-?\\d+$/;",
				"function toBigInt64(value) {",
				"  if (typeof value === 'bigint') return { ok: true, val: value };",
				"  if (typeof value === 'number') {",
				"    if (!Number.isSafeInteger(value)) return { ok: false, reason: 'not_integer' };",
				"    return { ok: true, val: BigInt(value) };",
				"  }",
				"  if (typeof value === 'string' && _INT_STR_RE.test(value)) return { ok: true, val: BigInt(value) };",
				"  return { ok: false, reason: 'not_integer' };",
				"}",
				"function asBigInt(v) { return typeof v === 'bigint' ? v : BigInt(v); }",
				"function alangAddBig(a, b) {",
				"  const r = a + b;",
				"  if (r < -9223372036854775808n || r > 9223372036854775807n) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
				"function alangSubBig(a, b) {",
				"  const r = a - b;",
				"  if (r < -9223372036854775808n || r > 9223372036854775807n) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
				"function alangMulBig(a, b) {",
				"  const r = a * b;",
				"  if (r < -9223372036854775808n || r > 9223372036854775807n) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
				"function alangAbsBig(v) {",
				"  if (v === -9223372036854775808n) throw new Error('E_INT64_OVERFLOW');",
				"  return v < 0n ? -v : v;",
				"}",
				"function alangMinBig(a, b) { return a < b ? a : b; }",
				"function alangMaxBig(a, b) { return a > b ? a : b; }",
			)
		}
	}

	out = append(out, tsTextHelpers(ast, typed)...)

	if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"+": true, "vec_sum": true, "vec_map_sum": true}) }) {
		if typed {
			out = append(out,
				"",
				"function alangAdd(a: number, b: number): number {",
				"  const r = a + b;",
				"  if (!Number.isSafeInteger(r)) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
			)
		} else {
			out = append(out,
				"",
				"function alangAdd(a, b) {",
				"  const r = a + b;",
				"  if (!Number.isSafeInteger(r)) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
			)
		}
	}
	if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"-": true}) }) {
		if typed {
			out = append(out,
				"",
				"function alangSub(a: number, b: number): number {",
				"  const r = a - b;",
				"  if (!Number.isSafeInteger(r)) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
			)
		} else {
			out = append(out,
				"",
				"function alangSub(a, b) {",
				"  const r = a - b;",
				"  if (!Number.isSafeInteger(r)) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
			)
		}
	}
	if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"mul_bounded": true}) }) {
		if typed {
			out = append(out,
				"",
				"function alangMul(a: number, b: number): number {",
				"  const r = a * b;",
				"  if (!Number.isSafeInteger(r)) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
			)
		} else {
			out = append(out,
				"",
				"function alangMul(a, b) {",
				"  const r = a * b;",
				"  if (!Number.isSafeInteger(r)) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
			)
		}
	}
	if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"abs": true}) }) {
		if typed {
			out = append(out,
				"",
				"function alangAbs(v: number): number {",
				"  const r = Math.abs(v);",
				"  if (!Number.isSafeInteger(r)) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
			)
		} else {
			out = append(out,
				"",
				"function alangAbs(v) {",
				"  const r = Math.abs(v);",
				"  if (!Number.isSafeInteger(r)) throw new Error('E_INT64_OVERFLOW');",
				"  return r;",
				"}",
			)
		}
	}
	if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"at": true}) }) {
		if typed {
			out = append(out,
				"",
				"function alangAt<T>(xs: T[], idx: number | bigint): T {",
				"  if (typeof idx === 'bigint') {",
				"    if (idx < 0n || idx >= BigInt(xs.length)) throw new Error('E_INDEX_OUT_OF_BOUNDS');",
				"    return xs[Number(idx)];",
				"  }",
				"  if (!Number.isInteger(idx) || idx < 0 || idx >= xs.length) throw new Error('E_INDEX_OUT_OF_BOUNDS');",
				"  return xs[idx];",
				"}",
			)
		} else {
			out = append(out,
				"",
				"function alangAt(xs, idx) {",
				"  if (typeof idx === 'bigint') {",
				"    if (idx < 0n || idx >= BigInt(xs.length)) throw new Error('E_INDEX_OUT_OF_BOUNDS');",
				"    return xs[Number(idx)];",
				"  }",
				"  if (!Number.isInteger(idx) || idx < 0 || idx >= xs.length) throw new Error('E_INDEX_OUT_OF_BOUNDS');",
				"  return xs[idx];",
				"}",
			)
		}
	}
	if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"promote_verified": true}) }) {
		if typed {
			out = append(out,
				"",
				"function alangCheckVerified(guard: boolean): true {",
				"  if (!guard) throw new Error('E_UNPROVEN_PROMOTION_GATE');",
				"  return true;",
				"}",
			)
		} else {
			out = append(out,
				"",
				"function alangCheckVerified(guard) {",
				"  if (!guard) throw new Error('E_UNPROVEN_PROMOTION_GATE');",
				"  return true;",
				"}",
			)
		}
	}
	if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"promote_quorum": true}) }) {
		if typed {
			out = append(out,
				"",
				"function alangCheckQuorum(op: AlangOpinion, minB: number | bigint, maxU: number | bigint): true {",
				"  if (BigInt(op.b) < BigInt(minB) || BigInt(op.u) > BigInt(maxU)) throw new Error('E_UNPROVEN_PROMOTION_GATE');",
				"  return true;",
				"}",
			)
		} else {
			out = append(out,
				"",
				"function alangCheckQuorum(op, minB, maxU) {",
				"  if (BigInt(op.b) < BigInt(minB) || BigInt(op.u) > BigInt(maxU)) throw new Error('E_UNPROVEN_PROMOTION_GATE');",
				"  return true;",
				"}",
			)
		}
	}

	needScaleMul := astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"scale_mul": true}) })
	if needScaleMul {
		sig := "function scaleMul(val: number, num: number, denom: number, mode: string): number {"
		if !typed {
			sig = "function scaleMul(val, num, denom, mode) {"
		}
		out = append(out,
			"",
			sig,
			"  if (denom <= 0) throw new Error('E_INT64_OVERFLOW');",
			"  const p = BigInt(Math.trunc(val)) * BigInt(Math.trunc(num));",
			"  const d = BigInt(Math.trunc(denom));",
			"  const r = ((p % d) + d) % d;",
			"  let q = (p - r) / d;",
			"  if (mode === 'round_ceil') {",
			"    if (r !== 0n) q += 1n;",
			"  } else if (mode === 'round_half_even') {",
			"    const twoR = r * 2n;",
			"    if (twoR > d) q += 1n;",
			"    else if (twoR === d && (q & 1n) !== 0n) q += 1n;",
			"  }",
			"  if (q < -9223372036854775808n || q > 9223372036854775807n) throw new Error('E_INT64_OVERFLOW');",
			"  return Number(q);",
			"}",
		)
		if needBigInt {
			sigBig := "function scaleMulBig(val: bigint, num: bigint, denom: bigint, mode: string): bigint {"
			if !typed {
				sigBig = "function scaleMulBig(val, num, denom, mode) {"
			}
			out = append(out,
				"",
				sigBig,
				"  if (denom <= 0n) throw new Error('E_INT64_OVERFLOW');",
				"  const p = val * num;",
				"  const r = ((p % denom) + denom) % denom;",
				"  let q = (p - r) / denom;",
				"  if (mode === 'round_ceil') {",
				"    if (r !== 0n) q += 1n;",
				"  } else if (mode === 'round_half_even') {",
				"    const twoR = r * 2n;",
				"    if (twoR > denom) q += 1n;",
				"    else if (twoR === denom && (q & 1n) !== 0n) q += 1n;",
				"  }",
				"  if (q < -9223372036854775808n || q > 9223372036854775807n) throw new Error('E_INT64_OVERFLOW');",
				"  return q;",
				"}",
			)
		}
	}

	needOpinion := usesOpinionAst(ast)
	if needOpinion {
		if typed {
			out = append(out,
				"",
				"export interface AlangOpinion {",
				"  b: number;",
				"  d: number;",
				"  u: number;",
				"  a: number;",
				"  ancestry?: number;",
				"}",
				"",
				"function isValidOpinion(v: unknown): v is AlangOpinion {",
				"  if (typeof v !== 'object' || v === null || Array.isArray(v)) return false;",
				"  const o = v as Record<string, unknown>;",
				"  const okInt = (x: unknown): x is number => typeof x === 'number' && Number.isSafeInteger(x) && x >= 0 && x <= 1_000_000;",
				"  if (!okInt(o.b) || !okInt(o.d) || !okInt(o.u) || !okInt(o.a)) return false;",
				"  if (o.ancestry !== undefined && o.ancestry !== null) {",
				"    const a = o.ancestry;",
				"    if (!((typeof a === 'number' && Number.isSafeInteger(a) && a >= 0) || (typeof a === 'bigint' && a >= 0n))) return false;",
				"  }",
				"  return o.b + o.d + o.u === 1_000_000;",
				"}",
				"",
				"function withDefaultAncestry(o: AlangOpinion, slot: number): AlangOpinion {",
				"  const anc = o.ancestry;",
				"  if (anc !== undefined && anc !== null && anc !== 0) return { b: o.b, d: o.d, u: o.u, a: o.a, ancestry: anc };",
				"  return { b: o.b, d: o.d, u: o.u, a: o.a, ancestry: 2 ** (slot % 53) };",
				"}",
				"",
				"function makeOpinion(b: number | bigint, d: number | bigint, u: number | bigint, a: number | bigint): AlangOpinion {",
				"  const nb = Number(b), nd = Number(d), nu = Number(u), na = Number(a);",
				"  const o: AlangOpinion = { b: nb, d: nd, u: nu, a: na };",
				"  if (!isValidOpinion(o)) throw new Error('E_OPINION_SIMPLEX');",
				"  return o;",
				"}",
			)
		} else {
			out = append(out,
				"",
				"function isValidOpinion(v) {",
				"  if (typeof v !== 'object' || v === null || Array.isArray(v)) return false;",
				"  const okInt = (x) => typeof x === 'number' && Number.isSafeInteger(x) && x >= 0 && x <= 1_000_000;",
				"  if (!okInt(v.b) || !okInt(v.d) || !okInt(v.u) || !okInt(v.a)) return false;",
				"  if (v.ancestry !== undefined && v.ancestry !== null) {",
				"    const a = v.ancestry;",
				"    if (!((typeof a === 'number' && Number.isSafeInteger(a) && a >= 0) || (typeof a === 'bigint' && a >= 0n))) return false;",
				"  }",
				"  return v.b + v.d + v.u === 1_000_000;",
				"}",
				"",
				"function withDefaultAncestry(o, slot) {",
				"  const anc = o.ancestry;",
				"  if (anc !== undefined && anc !== null && anc !== 0) return { b: o.b, d: o.d, u: o.u, a: o.a, ancestry: anc };",
				"  return { b: o.b, d: o.d, u: o.u, a: o.a, ancestry: 2 ** (slot % 53) };",
				"}",
				"",
				"function makeOpinion(b, d, u, a) {",
				"  const o = { b: Number(b), d: Number(d), u: Number(u), a: Number(a) };",
				"  if (!isValidOpinion(o)) throw new Error('E_OPINION_SIMPLEX');",
				"  return o;",
				"}",
			)
		}
		if usesOpinionEqAst(ast) {
			if typed {
				out = append(out,
					"",
					"function opinionEqual(a: AlangOpinion, b: AlangOpinion): boolean {",
					"  return a.b === b.b && a.d === b.d && a.u === b.u && a.a === b.a;",
					"}",
				)
			} else {
				out = append(out,
					"",
					"function opinionEqual(a, b) {",
					"  return a.b === b.b && a.d === b.d && a.u === b.u && a.a === b.a;",
					"}",
				)
			}
		}
		if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"expected_prob": true}) }) {
			sig := "function opinionExpectedProb(o: AlangOpinion): number {"
			if !typed {
				sig = "function opinionExpectedProb(o) {"
			}
			out = append(out,
				"",
				sig,
				"  return o.b + Number((BigInt(Math.trunc(o.u)) * BigInt(Math.trunc(o.a))) / 1_000_000n);",
				"}",
			)
		}
		if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"decay": true}) }) {
			sig := "function opinionDecay(o: AlangOpinion, factor: number): AlangOpinion {"
			if !typed {
				sig = "function opinionDecay(o, factor) {"
			}
			out = append(out,
				"",
				sig,
				"  const f = Math.max(0, Math.min(1_000_000, Math.trunc(Number(factor))));",
				"  const nb = Number((BigInt(Math.trunc(o.b)) * BigInt(f)) / 1_000_000n);",
				"  const nd = Number((BigInt(Math.trunc(o.d)) * BigInt(f)) / 1_000_000n);",
				"  const nu = Math.max(0, 1_000_000 - nb - nd);",
				"  return o.ancestry !== undefined ? { b: nb, d: nd, u: nu, a: o.a, ancestry: o.ancestry } : { b: nb, d: nd, u: nu, a: o.a };",
				"}",
			)
		}
		if astAnyEmittedExpr(ast, func(e *Expr) bool { return usesExprOp(e, map[string]bool{"consensus": true}) }) {
			sig := "function opinionConsensus(w1: AlangOpinion, w2: AlangOpinion): AlangOpinion {"
			if !typed {
				sig = "function opinionConsensus(w1, w2) {"
			}
			mkSig := "  const withAnc = (b: number, d: number, u: number, a: number): AlangOpinion => (anc !== 0 ? { b, d, u, a, ancestry: anc } : { b, d, u, a });"
			if !typed {
				mkSig = "  const withAnc = (b, d, u, a) => (anc !== 0 ? { b, d, u, a, ancestry: anc } : { b, d, u, a });"
			}
			out = append(out,
				"",
				sig,
				"  const S = 1_000_000n;",
				"  const a1 = BigInt(w1.ancestry ?? 0);",
				"  const a2 = BigInt(w2.ancestry ?? 0);",
				"  if (a1 !== 0n && a2 !== 0n && (a1 & a2) !== 0n) throw new Error('E_EPISTEMIC_ECHO_CHAMBER');",
				"  const anc = Number(a1 | a2);",
				"  const b1 = BigInt(w1.b), d1 = BigInt(w1.d), u1 = BigInt(w1.u), ba1 = BigInt(w1.a);",
				"  const b2 = BigInt(w2.b), d2 = BigInt(w2.d), u2 = BigInt(w2.u), ba2 = BigInt(w2.a);",
				mkSig,
				"  if (u1 === 0n && u2 === 0n) {",
				"    const b = Number((b1 + b2) / 2n);",
				"    return withAnc(b, 1_000_000 - b, 0, Number((ba1 + ba2) / 2n));",
				"  }",
				"  const k = u1 * S + u2 * S - u1 * u2;",
				"  if (k <= 0n) {",
				"    const b = Number((b1 + b2) / 2n);",
				"    return withAnc(b, 1_000_000 - b, 0, Number((ba1 + ba2) / 2n));",
				"  }",
				"  const nb = Number(((b1 * u2 + b2 * u1) * S) / k);",
				"  let nd = Number(((d1 * u2 + d2 * u1) * S) / k);",
				"  let nu = 1_000_000 - nb - nd;",
				"  if (nu < 0) {",
				"    nu = 0;",
				"    if (nb + nd > 1_000_000) nd = 1_000_000 - nb;",
				"  }",
				"  const na = Number((ba1 + ba2) / 2n);",
				"  return withAnc(nb, nd, nu, na);",
				"}",
			)
		}
	}

	if astAnyEmittedExpr(ast, usesPlainCompositeEq) {
		sig := "function deepEqual(a: unknown, b: unknown): boolean {"
		if !typed {
			sig = "function deepEqual(a, b) {"
		}
		castA, castB := "a as Record<string, unknown>", "b as Record<string, unknown>"
		if !typed {
			castA, castB = "a", "b"
		}
		out = append(out,
			"",
			sig,
			"  if (a === b) return true;",
			"  if (typeof a !== 'object' || typeof b !== 'object' || a === null || b === null) return false;",
			"  if (Array.isArray(a) !== Array.isArray(b)) return false;",
			"  if (Array.isArray(a) && Array.isArray(b)) {",
			"    return a.length === b.length && a.every((v, i) => deepEqual(v, b[i]));",
			"  }",
			"  const oa = "+castA+", ob = "+castB+";",
			"  const ka = Object.keys(oa), kb = Object.keys(ob);",
			"  return ka.length === kb.length && ka.every((k) => Object.prototype.hasOwnProperty.call(ob, k) && deepEqual(oa[k], ob[k]));",
			"}",
		)
	}

	if typed {
		for _, rec := range resolveAstRecordTypes(ast) {
			out = append(out, "", "export interface "+sanitizeCodeIdent(rec.Name)+" {")
			for _, f := range rec.Fields {
				out = append(out, "  "+f.Name+": "+tsType(f.Ty)+";")
			}
			out = append(out, "}")
		}
		out = append(out,
			"",
			"export type RuleResult = { ok: true } | { ok: false; errors: string[] };",
		)
	}

	emitCheckUnit := func(kind, name string, resolved []ResolvedField, clauses []RequireClause) {
		P := pascal(name)
		safeName := sanitizeCodeIdent(name)
		out = append(out, "", "// ---------- "+kind+" "+name+" ----------")
		if typed {
			out = append(out, "export interface "+P+"Input {")
			for _, f := range resolved {
				out = append(out, "  "+f.Name+": "+tsType(f.Ty)+";")
			}
			out = append(out, "}", "", "export function check_"+safeName+"(input: "+P+"Input): RuleResult {", "  const errors: string[] = [];")
		} else {
			out = append(out, "export function check_"+safeName+"(input) {", "  const errors = [];")
		}
		for _, f := range resolved {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "  let _dec_"+f.Name+" = 0;")
			} else if tsIntNeedsBigInt(f.Ty) {
				out = append(out, "  let _bi_"+f.Name+" = 0n;")
			}
		}
		seq := 0
		for _, f := range resolved {
			capName := ""
			if f.Ty.Kind == TyDecimal || tsIntNeedsBigInt(f.Ty) {
				capName = f.Name
			}
			for _, l := range tsTypeChecksDyn("input."+f.Name, jsonQ(f.Name), f.Name, f.Ty, capName, typed, &seq) {
				out = append(out, "  "+l)
			}
		}
		out = append(out, "  if (errors.length > 0) return { ok: false, errors };")
		baseBound := map[string]string{}
		hasOpInput := false
		for _, f := range resolved {
			if typeHasKind(f.Ty, TyOpinion) {
				if !hasOpInput {
					out = append(out, "  let _opSlot = 0;")
					hasOpInput = true
				}
				normVar := "_op_" + f.Name
				normExpr := tsNormAncestryExpr("input."+f.Name, f.Ty, typed, &seq)
				out = append(out, "  const "+normVar+" = "+normExpr+";")
				baseBound[f.Name] = normVar
			}
		}
		for _, req := range clauses {
			exprJS := tsJsCtx(req.Expr, typed, baseBound, &seq)
			if exprCanRuntimeFail(req.Expr) {
				out = append(out,
					"  try {",
					"    if (!"+exprJS+") errors.push("+jsonQ(req.Code)+");",
					"  } catch (_e) {",
					"    errors.push(_e instanceof Error ? _e.message : String(_e));",
					"  }",
				)
			} else {
				out = append(out, "  if (!"+exprJS+") errors.push("+jsonQ(req.Code)+");")
			}
		}
		out = append(out, "  return errors.length === 0 ? { ok: true } : { ok: false, errors };", "}")
	}

	for _, rule := range ast.Rules {
		emitCheckUnit("rule", rule.Name, rule.Resolved, rule.Requires)
	}
	for _, mem := range ast.Memories {
		emitCheckUnit("memory", mem.Name, mem.Resolved, mem.Invariants)
	}

	for _, tr := range ast.Transforms {
		P := pascal(tr.Name)
		out = append(out, "", "// ---------- transform "+tr.Name+" ----------")
		if typed {
			out = append(out, "export interface "+P+"Input {")
			for _, f := range tr.ResolvedInputs {
				out = append(out, "  "+f.Name+": "+tsType(f.Ty)+";")
			}
			out = append(out, "}", "", "export interface "+P+"Output {")
			for _, f := range tr.ResolvedOutputs {
				out = append(out, "  "+f.Name+": "+tsType(f.Ty)+";")
			}
			out = append(out, "}", "",
				"export type "+P+"Result = { ok: true; value: "+P+"Output } | { ok: false; errors: string[] };", "",
				"export function transform_"+sanitizeCodeIdent(tr.Name)+"(input: "+P+"Input): "+P+"Result {", "  const errors: string[] = [];")
		} else {
			out = append(out, "export function transform_"+sanitizeCodeIdent(tr.Name)+"(input) {", "  const errors = [];")
		}
		for _, f := range tr.ResolvedInputs {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "  let _dec_"+f.Name+" = 0;")
			} else if tsIntNeedsBigInt(f.Ty) {
				out = append(out, "  let _bi_"+f.Name+" = 0n;")
			}
		}
		seq := 0
		for _, f := range tr.ResolvedInputs {
			capName := ""
			if f.Ty.Kind == TyDecimal || tsIntNeedsBigInt(f.Ty) {
				capName = f.Name
			}
			for _, l := range tsTypeChecksDyn("input."+f.Name, jsonQ(f.Name), f.Name, f.Ty, capName, typed, &seq) {
				out = append(out, "  "+l)
			}
		}
		out = append(out, "  if (errors.length > 0) return { ok: false, errors };")
		baseBound := map[string]string{}
		hasOpInput := false
		for _, f := range tr.ResolvedInputs {
			if typeHasKind(f.Ty, TyOpinion) {
				if !hasOpInput {
					out = append(out, "  let _opSlot = 0;")
					hasOpInput = true
				}
				normVar := "_op_" + f.Name
				normExpr := tsNormAncestryExpr("input."+f.Name, f.Ty, typed, &seq)
				out = append(out, "  const "+normVar+" = "+normExpr+";")
				baseBound[f.Name] = normVar
			}
		}
		for _, req := range tr.Requires {
			exprJS := tsJsCtx(req.Expr, typed, baseBound, &seq)
			if exprCanRuntimeFail(req.Expr) {
				out = append(out,
					"  try {",
					"    if (!"+exprJS+") errors.push("+jsonQ(req.Code)+");",
					"  } catch (_e) {",
					"    errors.push(_e instanceof Error ? _e.message : String(_e));",
					"  }",
				)
			} else {
				out = append(out, "  if (!"+exprJS+") errors.push("+jsonQ(req.Code)+");")
			}
		}
		out = append(out, "  if (errors.length > 0) return { ok: false, errors };")
		outTypes := map[string]RType{}
		for _, f := range tr.ResolvedOutputs {
			outTypes[f.Name] = f.Ty
		}
		emitsCanFail := false
		for _, em := range tr.Emits {
			if exprCanRuntimeFail(em.Expr) {
				emitsCanFail = true
				break
			}
		}
		ind := "  "
		if emitsCanFail {
			out = append(out, "  try {")
			ind = "    "
		}
		emittedDecFields := map[string]bool{}
		for _, em := range tr.Emits {
			if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
				emittedDecFields[em.Field] = true
				body := tsJsCtx(em.Expr, typed, baseBound, &seq)
				out = append(out, fmt.Sprintf("%sconst _out_dec_%s = %s;", ind, em.Field, body))
			}
		}
		valDecl := "const value: " + P + "Output = {"
		if !typed {
			valDecl = "const value = {"
		}
		out = append(out, ind+valDecl)
		for _, em := range tr.Emits {
			if emittedDecFields[em.Field] {
				oTy := outTypes[em.Field]
				out = append(out, fmt.Sprintf("%s  %s: fromDecimal(_out_dec_%s, %d),", ind, em.Field, em.Field, oTy.Scale))
				continue
			}
			body := tsJsCtx(em.Expr, typed, baseBound, &seq)
			if oTy, ok := outTypes[em.Field]; ok {
				if tsIntNeedsBigInt(oTy) && !exprUsesBigInt(em.Expr) {
					body = "BigInt(" + body + ")"
				} else if oTy.Kind == TyInt && !tsIntNeedsBigInt(oTy) && exprUsesBigInt(em.Expr) {
					body = "Number(" + body + ")"
				}
			}
			out = append(out, ind+"  "+em.Field+": "+body+",")
		}
		out = append(out, ind+"};")
		for _, f := range tr.ResolvedOutputs {
			if emittedDecFields[f.Name] {
				out = append(out, fmt.Sprintf("%sif (_out_dec_%s < %d || _out_dec_%s > %d) errors.push(%s);",
					ind, f.Name, f.Ty.Min, f.Name, f.Ty.Max, jsonQ("output:"+f.Name+":out_of_range")))
				continue
			}
			for _, l := range tsTypeChecksDyn("value."+f.Name, jsonQ("output:"+f.Name), "out_"+f.Name, f.Ty, "", typed, &seq) {
				out = append(out, ind+l)
			}
		}
		if len(tr.Ensures) > 0 {
			out = append(out, ind+"if (errors.length > 0) return { ok: false, errors };")
			ensBound := make(map[string]string, len(baseBound)+len(tr.ResolvedOutputs))
			for k, v := range baseBound {
				ensBound[k] = v
			}
			for _, f := range tr.ResolvedOutputs {
				if emittedDecFields[f.Name] {
					ensBound[f.Name] = "_out_dec_" + f.Name
				} else {
					ensBound[f.Name] = "value." + f.Name
				}
			}
			for _, ens := range tr.Ensures {
				ensJS := tsJsCtx(ens.Expr, typed, ensBound, &seq)
				if exprCanRuntimeFail(ens.Expr) {
					out = append(out,
						ind+"try {",
						ind+"  if (!"+ensJS+") errors.push("+jsonQ(ens.Code)+");",
						ind+"} catch (_e) {",
						ind+"  errors.push(_e instanceof Error ? _e.message : String(_e));",
						ind+"}",
					)
				} else {
					out = append(out, ind+"if (!"+ensJS+") errors.push("+jsonQ(ens.Code)+");")
				}
			}
		}
		out = append(out, ind+"return errors.length === 0 ? { ok: true, value } : { ok: false, errors };")
		if emitsCanFail {
			out = append(out,
				"  } catch (_e) {",
				"    errors.push(_e instanceof Error ? _e.message : String(_e));",
				"    return { ok: false, errors };",
				"  }",
			)
		}
		out = append(out, "}")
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

		out = append(out, "", "// ---------- flow "+flow.Name+" ----------")
		if typed {
			stateUnion := make([]string, len(flow.States))
			for i, s := range flow.States {
				stateUnion[i] = jsonQ(s)
			}
			out = append(out,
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
		} else {
			out = append(out, "const "+U+"_EDGES = [")
		}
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
		gatePrincipals := map[string]string{}
		for _, g := range flow.Gates {
			p := strings.ToLower(strings.TrimSpace(flow.GatePrincipals[g]))
			if p == "" {
				p = "any"
			}
			gatePrincipals[g] = p
		}
		if typed {
			out = append(out, "];", "",
				"const "+U+"_BUDGETS: Record<string, number> = "+jsonQ(budgetLimits)+";",
				"const "+U+"_GATE_PRINCIPALS: Record<string, string> = "+jsonQ(gatePrincipals)+";",
				"const "+U+"_EFFECT_GATES: Record<string, string[]> = "+jsonQ(gatesByEff)+";",
				"const "+U+"_EFFECT_RULES: Record<string, string[]> = "+jsonQ(rulesByEff)+";",
				"const "+U+"_RULE_CHECKERS: Record<string, (input: never) => { ok: boolean; errors?: string[] }> = {")
			for _, rn := range usedRules {
				if fn, ok := fnByRule[rn]; ok {
					out = append(out, "  "+jsonQ(rn)+": "+fn+" as (input: never) => { ok: boolean; errors?: string[] },")
				}
			}
			out = append(out, "};", "",
				"export interface "+P+"StepOptions {",
				"  principal?: string;",
				"  authorizeGate?: (gate: string, requiredPrincipal: string) => boolean;",
				"}", "",
				"export type "+P+"Step = { ok: true; ctx: "+P+"Context; effects: string[] } | { ok: false; error: string; ruleErrors?: string[] };", "",
				"export function create_"+safeFlow+"(): "+P+"Context {",
				"  return { state: "+jsonQ(flow.Start)+", passedGates: [], passedRules: [], loopCounts: {}, history: [] };",
				"}", "",
				"export function step_"+safeFlow+"(ctx: "+P+"Context, action: string, ruleInputs?: Record<string, unknown>, opts?: "+P+"StepOptions): "+P+"Step {")
		} else {
			out = append(out, "];", "",
				"const "+U+"_BUDGETS = "+jsonQ(budgetLimits)+";",
				"const "+U+"_GATE_PRINCIPALS = "+jsonQ(gatePrincipals)+";",
				"const "+U+"_EFFECT_GATES = "+jsonQ(gatesByEff)+";",
				"const "+U+"_EFFECT_RULES = "+jsonQ(rulesByEff)+";",
				"const "+U+"_RULE_CHECKERS = {")
			for _, rn := range usedRules {
				if fn, ok := fnByRule[rn]; ok {
					out = append(out, "  "+jsonQ(rn)+": "+fn+",")
				}
			}
			out = append(out, "};", "",
				"export function create_"+safeFlow+"() {",
				"  return { state: "+jsonQ(flow.Start)+", passedGates: [], passedRules: [], loopCounts: {}, history: [] };",
				"}", "",
				"export function step_"+safeFlow+"(ctx, action, ruleInputs, opts) {")
		}
		rawCall := "fn(raw as never)"
		nextLoopsDecl := "  const nextLoops: Record<string, number> = { ...ctx.loopCounts, [key]: used + 1 };"
		if !typed {
			rawCall = "fn(raw)"
			nextLoopsDecl = "  const nextLoops = { ...ctx.loopCounts, [key]: used + 1 };"
		}
		out = append(out,
			"  const edge = "+U+"_EDGES.find((e) => e.from === ctx.state && e.action === action);",
			"  if (!edge) return { ok: false, error: 'illegal_transition' };",
			"  const key = edge.from + '->' + edge.to + ':' + edge.action;",
			"  const used = ctx.loopCounts[key] ?? 0;",
			"  if (edge.maxLoops !== null && used >= edge.maxLoops) return { ok: false, error: 'loop_limit_exceeded' };",
			"  for (const b of edge.usesBudgets) {",
			"    if ((ctx.loopCounts['budget:' + b] ?? 0) >= ("+U+"_BUDGETS[b] ?? 0)) return { ok: false, error: 'loop_limit_exceeded' };",
			"  }",
			"  const callerPrincipal = (opts?.principal ?? 'agent').trim().toLowerCase() || 'agent';",
			"  for (const gate of edge.passes) {",
			"    const reqP = "+U+"_GATE_PRINCIPALS[gate] ?? 'any';",
			"    if (reqP !== '' && reqP !== 'any') {",
			"      const allowed = opts?.authorizeGate ? Boolean(opts.authorizeGate(gate, reqP)) : (callerPrincipal === reqP);",
			"      if (!allowed) return { ok: false, error: 'principal_forbidden:' + gate + ':requires_' + reqP };",
			"    }",
			"  }",
			"  for (const rn of edge.requiresRules) {",
			"    const fn = "+U+"_RULE_CHECKERS[rn];",
			"    const raw = ruleInputs?.[rn];",
			"    if (!fn || raw === null || typeof raw !== 'object') return { ok: false, error: 'rule_failed:' + rn, ruleErrors: ['missing_rule_input'] };",
			"    const res = "+rawCall+";",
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
			nextLoopsDecl,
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

func EmitTypeScript(ast ProgramAst, sourceName string) string {
	return emitTSOrJS(ast, sourceName, true)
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
