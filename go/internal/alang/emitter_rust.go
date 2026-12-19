package alang

import (
	"fmt"
	"math"
	"sort"
	"strconv"
	"strings"
)

// rustKeywords 列出 Rust 2021 保留字（不含不可 r# 跳脫的 self / Self / super / crate）。
var rustKeywords = map[string]bool{
	"as": true, "async": true, "await": true, "break": true, "const": true,
	"continue": true, "dyn": true, "else": true, "enum": true, "extern": true,
	"false": true, "fn": true, "for": true, "if": true, "impl": true,
	"in": true, "let": true, "loop": true, "match": true, "mod": true,
	"move": true, "mut": true, "pub": true, "ref": true, "return": true,
	"static": true, "struct": true, "trait": true, "true": true, "type": true,
	"unsafe": true, "use": true, "where": true, "while": true,
	// 預留關鍵字
	"abstract": true, "become": true, "box": true, "do": true, "final": true,
	"macro": true, "override": true, "priv": true, "try": true, "typeof": true,
	"unsized": true, "virtual": true, "yield": true, "gen": true,
}

func rustIdent(name string) string {
	switch name {
	case "self", "Self", "super", "crate":
		return name + "_"
	case "_":
		return "_field"
	}
	if rustKeywords[name] {
		return "r#" + name
	}
	return name
}

func rustTypeIdent(name string) string {
	p := pascal(name)
	if p == "Self" {
		return "SelfType"
	}
	if p == "" {
		return "AlangType"
	}
	return p
}

// rustStrLit 產生 100% 合法的 Rust 字串字面量（避免 Go json.Marshal 輸出 Rust 不支援的 \u003c 語法）。
func rustStrLit(s string) string {
	var sb strings.Builder
	sb.WriteByte('"')
	for _, r := range s {
		switch r {
		case '\\':
			sb.WriteString(`\\`)
		case '"':
			sb.WriteString(`\"`)
		case '\n':
			sb.WriteString(`\n`)
		case '\r':
			sb.WriteString(`\r`)
		case '\t':
			sb.WriteString(`\t`)
		case '\x00':
			sb.WriteString(`\0`)
		default:
			if r < 0x20 || r == 0x7f || r == '\u2028' || r == '\u2029' {
				sb.WriteString(fmt.Sprintf(`\u{%x}`, r))
			} else {
				sb.WriteRune(r)
			}
		}
	}
	sb.WriteByte('"')
	return sb.String()
}

func rustI64Lit(v int64) string {
	if v == math.MinInt64 {
		return "i64::MIN"
	}
	if v < 0 {
		return fmt.Sprintf("(%di64)", v)
	}
	return fmt.Sprintf("%di64", v)
}

func rustPow10Float(scale int) string {
	return fmt.Sprintf("%d.0_f64", pow10(scale))
}

func rustTypeIsCopy(ty *RType) bool {
	if ty == nil {
		return false
	}
	switch ty.Kind {
	case TyInt, TyDecimal, TyDecLit, TyBool, TyOpinion:
		return true
	default:
		return false
	}
}

func rustRecordSig(ty RType) string {
	var parts []string
	for _, f := range ty.Fields {
		parts = append(parts, f.Name+":"+rustTypeSig(f.Ty))
	}
	return "record{" + strings.Join(parts, ";") + "}"
}

func rustTypeSig(ty RType) string {
	switch ty.Kind {
	case TyRecord:
		if ty.Name != "" {
			return "named:" + ty.Name
		}
		return rustRecordSig(ty)
	case TyVec:
		if ty.Elem == nil {
			return "vec[]"
		}
		return "vec[" + rustTypeSig(*ty.Elem) + "]"
	default:
		return string(ty.Kind)
	}
}

type rustAnonRegistry struct {
	bySig map[string]string
	order []RType
}

func newRustAnonRegistry() *rustAnonRegistry {
	return &rustAnonRegistry{bySig: map[string]string{}}
}

func (reg *rustAnonRegistry) collectType(ty RType) {
	switch ty.Kind {
	case TyVec:
		if ty.Elem != nil {
			reg.collectType(*ty.Elem)
		}
	case TyRecord:
		for _, f := range ty.Fields {
			reg.collectType(f.Ty)
		}
		if ty.Name == "" {
			sig := rustRecordSig(ty)
			if _, exists := reg.bySig[sig]; !exists {
				name := fmt.Sprintf("AlangAnonRecord%d", len(reg.order)+1)
				reg.bySig[sig] = name
				named := ty
				named.Name = name
				reg.order = append(reg.order, named)
			}
		}
	}
}

func (reg *rustAnonRegistry) collectExpr(e *Expr) {
	if e == nil {
		return
	}
	if e.Ty != nil {
		reg.collectType(*e.Ty)
	}
	for _, a := range e.Args {
		reg.collectExpr(a)
	}
}

func (reg *rustAnonRegistry) rustType(ty RType) string {
	switch ty.Kind {
	case TyInt:
		return "i64"
	case TyDecimal, TyDecLit:
		return "f64"
	case TyBool:
		return "bool"
	case TyRecord:
		if ty.Name != "" {
			return rustTypeIdent(ty.Name)
		}
		if name, ok := reg.bySig[rustRecordSig(ty)]; ok {
			return name
		}
		return "AlangAnonRecord"
	case TyVec:
		if ty.Elem == nil {
			return "Vec<String>"
		}
		return "Vec<" + reg.rustType(*ty.Elem) + ">"
	case TyOpinion:
		return "AlangOpinion"
	default:
		return "String"
	}
}

func isRustStrLike(ty *RType) bool {
	if ty == nil {
		return false
	}
	return ty.Kind == TyStr || ty.Kind == TyEnum || ty.Kind == TyDate
}

func rustExprCtx(e *Expr, bound map[string]string, seq *int, inTry bool, reg *rustAnonRegistry) string {
	return rustExprModeCtx(e, bound, nil, seq, inTry, reg, false)
}

func rustStrRefCtx(e *Expr, bound, boundRef map[string]string, seq *int, inTry bool, reg *rustAnonRegistry) string {
	if e != nil && e.Kind == ExprStr {
		return rustStrLit(e.Str)
	}
	if e != nil && e.Kind == ExprCall && e.Op == "date" && len(e.Args) == 1 && e.Args[0].Kind == ExprStr {
		return rustStrLit(e.Args[0].Str)
	}
	return "(" + rustExprModeCtx(e, bound, boundRef, seq, inTry, reg, true) + ").as_str()"
}

func rustExprModeCtx(e *Expr, bound, boundRef map[string]string, seq *int, inTry bool, reg *rustAnonRegistry, borrow bool) string {
	switch e.Kind {
	case ExprInt:
		return rustI64Lit(e.Int)
	case ExprDec:
		v := int64(0)
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			v = e.Ty.Min
		}
		return rustI64Lit(v)
	case ExprStr:
		return rustStrLit(e.Str) + ".to_string()"
	case ExprBool:
		if e.Bool {
			return "true"
		}
		return "false"
	case ExprVar:
		if borrow && boundRef != nil {
			if rep, ok := boundRef[e.Name]; ok {
				return rep
			}
		}
		if bound != nil {
			if rep, ok := bound[e.Name]; ok {
				return rep
			}
		}
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return "_dec_" + e.Name
		}
		field := "input." + rustIdent(e.Name)
		if borrow || rustTypeIsCopy(e.Ty) {
			return field
		}
		return field + ".clone()"
	case ExprCall:
		if e.Op == "forall_vec" || e.Op == "exists_vec" {
			vecRs := rustExprModeCtx(e.Args[0], bound, boundRef, seq, inTry, reg, true)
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
			nextBoundRef := make(map[string]string, len(boundRef)+1)
			for k, v := range boundRef {
				nextBoundRef[k] = v
			}
			used := exprUsesVar(e.Args[1], e.Name)
			param := "_"
			prefix := ""
			if !used {
				nextBound[e.Name] = iterVar
			} else if elemTy != nil && elemTy.Kind == TyDecimal {
				param = iterVar
				scaledVar := iterVar + "_dec"
				nextBound[e.Name] = scaledVar
				delete(nextBoundRef, e.Name)
				prefix = fmt.Sprintf("let %s: i64 = ((*%s) * %s).round() as i64; ", scaledVar, iterVar, rustPow10Float(elemTy.Scale))
			} else if rustTypeIsCopy(elemTy) {
				param = iterVar
				nextBound[e.Name] = "(*" + iterVar + ")"
				delete(nextBoundRef, e.Name)
			} else {
				param = iterVar
				nextBound[e.Name] = iterVar + ".clone()"
				nextBoundRef[e.Name] = iterVar
			}
			bodyRs := rustExprModeCtx(e.Args[1], nextBound, nextBoundRef, seq, inTry, reg, false)
			if inTry {
				if e.Op == "forall_vec" {
					return fmt.Sprintf("(%s).iter().try_fold(true, |_acc, %s| -> Result<bool, &'static str> { if !_acc { Ok(false) } else { %sOk(%s) } })?", vecRs, param, prefix, bodyRs)
				}
				return fmt.Sprintf("(%s).iter().try_fold(false, |_acc, %s| -> Result<bool, &'static str> { if _acc { Ok(true) } else { %sOk(%s) } })?", vecRs, param, prefix, bodyRs)
			}
			if e.Op == "forall_vec" {
				return fmt.Sprintf("(%s).iter().all(|%s| { %s%s })", vecRs, param, prefix, bodyRs)
			}
			return fmt.Sprintf("(%s).iter().any(|%s| { %s%s })", vecRs, param, prefix, bodyRs)
		}

		// 借用優先的零配置快路徑（避免對 String / Vec / Record 進行多餘 .clone()）
		switch e.Op {
		case "=", "!=", "<", "<=", ">", ">=":
			if len(e.Args) == 2 && isRustStrLike(e.Args[0].Ty) {
				lhs := rustStrRefCtx(e.Args[0], bound, boundRef, seq, inTry, reg)
				rhs := rustStrRefCtx(e.Args[1], bound, boundRef, seq, inTry, reg)
				return "(" + lhs + " " + e.Op + " " + rhs + ")"
			}
		case "len":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				return "((" + rustExprModeCtx(e.Args[0], bound, boundRef, seq, inTry, reg, true) + ").len() as i64)"
			}
			return "((" + rustStrRefCtx(e.Args[0], bound, boundRef, seq, inTry, reg) + ").chars().count() as i64)"
		case "trim":
			return "((" + rustStrRefCtx(e.Args[0], bound, boundRef, seq, inTry, reg) + ").trim().to_string())"
		case "upper":
			return "((" + rustStrRefCtx(e.Args[0], bound, boundRef, seq, inTry, reg) + ").to_uppercase())"
		case "lower":
			return "((" + rustStrRefCtx(e.Args[0], bound, boundRef, seq, inTry, reg) + ").to_lowercase())"
		case "date_diff":
			return "date_diff(" + rustStrRefCtx(e.Args[0], bound, boundRef, seq, inTry, reg) + ", " + rustStrRefCtx(e.Args[1], bound, boundRef, seq, inTry, reg) + ")"
		case "in":
			if len(e.Args) >= 2 && isRustStrLike(e.Args[0].Ty) {
				subj := rustStrRefCtx(e.Args[0], bound, boundRef, seq, inTry, reg)
				if len(e.Args) == 2 {
					rhs := rustStrRefCtx(e.Args[1], bound, boundRef, seq, inTry, reg)
					return "(" + subj + " == " + rhs + ")"
				}
				allStrLit := true
				lits := make([]string, len(e.Args)-1)
				for i := 1; i < len(e.Args); i++ {
					if e.Args[i].Kind == ExprStr {
						lits[i-1] = rustStrLit(e.Args[i].Str)
					} else if e.Args[i].Kind == ExprCall && e.Args[i].Op == "date" && len(e.Args[i].Args) == 1 && e.Args[i].Args[0].Kind == ExprStr {
						lits[i-1] = rustStrLit(e.Args[i].Args[0].Str)
					} else {
						allStrLit = false
						break
					}
				}
				if allStrLit {
					return "matches!(" + subj + ", " + strings.Join(lits, " | ") + ")"
				}
				*seq++
				vName := fmt.Sprintf("_in%d", *seq)
				checks := make([]string, len(e.Args)-1)
				for i := 1; i < len(e.Args); i++ {
					checks[i-1] = "(" + vName + " == " + rustStrRefCtx(e.Args[i], bound, boundRef, seq, inTry, reg) + ")"
				}
				return fmt.Sprintf("(match %s { %s => %s })", subj, vName, strings.Join(checks, " || "))
			}
		case "get":
			recRs := rustExprModeCtx(e.Args[0], bound, boundRef, seq, inTry, reg, true)
			base := "(" + recRs + ")." + rustIdent(e.Name)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("(((%s) * %s).round() as i64)", base, rustPow10Float(e.Ty.Scale))
			}
			if borrow || rustTypeIsCopy(e.Ty) {
				return "(" + base + ")"
			}
			return "((" + base + ").clone())"
		case "at":
			vecRs := rustExprModeCtx(e.Args[0], bound, boundRef, seq, inTry, reg, true)
			idxRs := rustExprModeCtx(e.Args[1], bound, boundRef, seq, inTry, reg, false)
			idx := "(" + idxRs + ") as usize"
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("((((%s)[%s]) * %s).round() as i64)", vecRs, idx, rustPow10Float(e.Ty.Scale))
			}
			if borrow {
				return fmt.Sprintf("(&(%s)[%s])", vecRs, idx)
			}
			if rustTypeIsCopy(e.Ty) {
				return fmt.Sprintf("((%s)[%s])", vecRs, idx)
			}
			return fmt.Sprintf("((%s)[%s].clone())", vecRs, idx)
		case "vec_sum":
			vecRs := rustExprModeCtx(e.Args[0], bound, boundRef, seq, inTry, reg, true)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("alang_vec_sum_dec((%s).as_slice(), %s)", vecRs, rustPow10Float(e.Ty.Scale))
			}
			return "alang_vec_sum_int((" + vecRs + ").as_slice())"
		case "vec_map_sum":
			vecRs := rustExprModeCtx(e.Args[0], bound, boundRef, seq, inTry, reg, true)
			*seq++
			elVar := fmt.Sprintf("_el%d", *seq)
			fld := rustIdent(e.Name)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("((%s).iter().map(|%s| ((%s.%s) * %s).round() as i64).sum::<i64>())",
					vecRs, elVar, elVar, fld, rustPow10Float(e.Ty.Scale))
			}
			return fmt.Sprintf("((%s).iter().map(|%s| %s.%s).sum::<i64>())",
				vecRs, elVar, elVar, fld)
		}

		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = rustExprModeCtx(arg, bound, boundRef, seq, inTry, reg, false)
		}
		switch e.Op {
		case "=":
			return "(" + a[0] + " == " + a[1] + ")"
		case "!=":
			return "(" + a[0] + " != " + a[1] + ")"
		case "<", "<=", ">", ">=", "+", "-":
			return "(" + a[0] + " " + e.Op + " " + a[1] + ")"
		case "if":
			return fmt.Sprintf("(if %s { %s } else { %s })", a[0], a[1], a[2])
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
		case "in":
			if len(a) == 2 {
				return "(" + a[0] + " == " + a[1] + ")"
			}
			*seq++
			vName := fmt.Sprintf("_in%d", *seq)
			checks := make([]string, len(a)-1)
			for i := 1; i < len(a); i++ {
				checks[i-1] = "(" + vName + " == " + a[i] + ")"
			}
			return fmt.Sprintf("({ let %s = %s; %s })", vName, a[0], strings.Join(checks, " || "))
		case "min":
			return "((" + a[0] + ").min(" + a[1] + "))"
		case "max":
			return "((" + a[0] + ").max(" + a[1] + "))"
		case "abs":
			return "alang_abs(" + a[0] + ")"
		case "record_lit":
			fieldTypes := map[string]RType{}
			if e.Ty != nil {
				for _, rf := range e.Ty.Fields {
					fieldTypes[rf.Name] = rf.Ty
				}
			}
			recType := rustTypeIdent(e.Name)
			if e.Name == "" && e.Ty != nil {
				recType = reg.rustType(*e.Ty)
			}
			parts := make([]string, len(e.FieldNames))
			for i, fn := range e.FieldNames {
				val := a[i]
				if ft, ok := fieldTypes[fn]; ok && ft.Kind == TyDecimal {
					val = fmt.Sprintf("from_decimal(%s, %d)", val, ft.Scale)
				}
				parts[i] = rustIdent(fn) + ": " + val
			}
			return recType + " { " + strings.Join(parts, ", ") + " }"
		case "vec_lit":
			isDecElem := e.Ty != nil && e.Ty.Kind == TyVec && e.Ty.Elem != nil && e.Ty.Elem.Kind == TyDecimal
			elemScale := 0
			if isDecElem {
				elemScale = e.Ty.Elem.Scale
			}
			if len(a) == 0 {
				elemType := "String"
				if e.Ty != nil && e.Ty.Kind == TyVec && e.Ty.Elem != nil {
					elemType = reg.rustType(*e.Ty.Elem)
				}
				return "Vec::<" + elemType + ">::new()"
			}
			parts := make([]string, len(a))
			for i, val := range a {
				if isDecElem {
					parts[i] = fmt.Sprintf("from_decimal(%s, %d)", val, elemScale)
				} else {
					parts[i] = val
				}
			}
			return "vec![" + strings.Join(parts, ", ") + "]"
		case "scale_mul":
			return fmt.Sprintf("alang_scale_mul(%s, %s, %s, %s)", a[0], a[1], a[2], rustStrLit(e.RoundMode))
		case "opinion":
			return fmt.Sprintf("AlangOpinion { b: %s, d: %s, u: %s, a: %s, ancestry: 0 }", a[0], a[1], a[2], a[3])
		case "belief":
			return "(" + a[0] + ".b)"
		case "disbelief":
			return "(" + a[0] + ".d)"
		case "uncertainty":
			return "(" + a[0] + ".u)"
		case "expected_prob":
			return "alang_opinion_expected_prob(" + a[0] + ")"
		case "decay":
			return "alang_opinion_decay(" + a[0] + ", " + a[1] + ")"
		case "consensus":
			if inTry {
				return "alang_opinion_consensus(" + a[0] + ", " + a[1] + ")?"
			}
			return "alang_opinion_consensus(" + a[0] + ", " + a[1] + ").unwrap()"
		case "promote_quorum", "promote_verified":
			return a[0]
		}
	}
	return "false"
}

// rustTypeChecksDyn 針對指向待驗證值的參考 varRef（型別 &T）產生零借用衝突的邊界檢核程式碼。
func rustTypeChecksDyn(varRef, label string, labelIsDyn bool, varID string, ty RType, captureName string, seq *int) []string {
	push := func(r string) string {
		if !labelIsDyn {
			return "errors.push(" + rustStrLit(label+":"+r) + ".to_string());"
		}
		return fmt.Sprintf("errors.push(format!(\"{}:{}\", %s, %s));", label, rustStrLit(r))
	}
	pushDyn := func(suffixVar string) string {
		if !labelIsDyn {
			return fmt.Sprintf("errors.push(format!(\"{}:{}\", %s, %s));", rustStrLit(label), suffixVar)
		}
		return fmt.Sprintf("errors.push(format!(\"{}:{}\", %s, %s));", label, suffixVar)
	}
	switch ty.Kind {
	case TyInt:
		return []string{fmt.Sprintf("if *%s < %s || *%s > %s { %s }", varRef, rustI64Lit(ty.Min), varRef, rustI64Lit(ty.Max), push("out_of_range"))}
	case TyDecimal:
		scVar, errVar := "_sc_"+varID, "_sc_err_"+varID
		lines := []string{
			fmt.Sprintf("match to_decimal(*%s, %d) {", varRef, ty.Scale),
			fmt.Sprintf("    Err(%s) => { %s }", errVar, pushDyn(errVar)),
			fmt.Sprintf("    Ok(%s) if %s < %s || %s > %s => { %s }", scVar, scVar, rustI64Lit(ty.Min), scVar, rustI64Lit(ty.Max), push("out_of_range")),
		}
		if captureName != "" {
			lines = append(lines, fmt.Sprintf("    Ok(%s) => { _dec_%s = %s; }", scVar, captureName, scVar))
		} else {
			lines = append(lines, "    Ok(_) => {}")
		}
		lines = append(lines, "}")
		return lines
	case TyStr:
		return []string{fmt.Sprintf("let _rlen_%s = (%s).chars().count() as i64; if _rlen_%s < %s || _rlen_%s > %s { %s }",
			varID, varRef, varID, rustI64Lit(ty.Min), varID, rustI64Lit(ty.Max), push("bad_length"))}
	case TyDate:
		return []string{"if !is_iso_date((" + varRef + ").as_str()) { " + push("bad_date") + " }"}
	case TyEnum:
		if len(ty.Values) == 0 {
			return []string{push("not_in_enum")}
		}
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = rustStrLit(v)
		}
		return []string{"if !matches!((" + varRef + ").as_str(), " + strings.Join(parts, " | ") + ") { " + push("not_in_enum") + " }"}
	case TyOpinion:
		return []string{"if !is_valid_opinion(*" + varRef + ") { " + push("bad_opinion") + " }"}
	case TyRecord:
		var lines []string
		for _, rf := range ty.Fields {
			*seq++
			subID := fmt.Sprintf("f%d_%s", *seq, rf.Name)
			subLabel := label + "." + rf.Name
			subDyn := false
			if labelIsDyn {
				subLabel = fmt.Sprintf("format!(\"{}.{}\", %s, %s)", label, rustStrLit(rf.Name))
				subDyn = true
			}
			subRef := fmt.Sprintf("(&(%s).%s)", varRef, rustIdent(rf.Name))
			lines = append(lines, rustTypeChecksDyn(subRef, subLabel, subDyn, subID, rf.Ty, "", seq)...)
		}
		return lines
	case TyVec:
		vLenVar := fmt.Sprintf("_vlen_%s", varID)
		head := fmt.Sprintf("let %s = (%s).len() as i64;", vLenVar, varRef)
		if ty.Elem != nil && tyNeedsGoCheck(*ty.Elem) {
			*seq++
			idxVar := fmt.Sprintf("_i%d", *seq)
			elVar := fmt.Sprintf("_el%d", *seq)
			subID := fmt.Sprintf("e%d", *seq)
			lblVar := fmt.Sprintf("_lbl_%s", subID)
			var lblInit string
			if !labelIsDyn {
				lblInit = fmt.Sprintf("let %s = format!(\"%s[{}]\", %s);", lblVar, escapeRustFormatLiteral(label), idxVar)
			} else {
				lblInit = fmt.Sprintf("let %s = format!(\"{}[{}]\", %s, %s);", lblVar, label, idxVar)
			}
			elemLines := rustTypeChecksDyn(elVar, lblVar, true, subID, *ty.Elem, "", seq)
			if len(elemLines) > 0 {
				lines := []string{
					head,
					fmt.Sprintf("if %s < %s || %s > %s {", vLenVar, rustI64Lit(ty.Min), vLenVar, rustI64Lit(ty.Max)),
					"    " + push("bad_length"),
					fmt.Sprintf("} else { for (%s, %s) in (%s).iter().enumerate() {", idxVar, elVar, varRef),
					"    " + lblInit,
				}
				for _, l := range elemLines {
					lines = append(lines, "    "+l)
				}
				lines = append(lines, "} }")
				return lines
			}
		}
		return []string{
			head,
			fmt.Sprintf("if %s < %s || %s > %s { %s }", vLenVar, rustI64Lit(ty.Min), vLenVar, rustI64Lit(ty.Max), push("bad_length")),
		}
	}
	return nil
}

func escapeRustFormatLiteral(s string) string {
	var sb strings.Builder
	for _, r := range s {
		switch r {
		case '{':
			sb.WriteString("{{")
		case '}':
			sb.WriteString("}}")
		case '\\':
			sb.WriteString(`\\`)
		case '"':
			sb.WriteString(`\"`)
		case '\n':
			sb.WriteString(`\n`)
		case '\r':
			sb.WriteString(`\r`)
		case '\t':
			sb.WriteString(`\t`)
		default:
			if r < 0x20 || r == 0x7f || r == '\u2028' || r == '\u2029' {
				sb.WriteString(fmt.Sprintf(`\u{%x}`, r))
			} else {
				sb.WriteRune(r)
			}
		}
	}
	return sb.String()
}

func rustStaticStrSlice(items []string) string {
	if len(items) == 0 {
		return "&[]"
	}
	parts := make([]string, len(items))
	for i, s := range items {
		parts[i] = rustStrLit(s)
	}
	return "&[" + strings.Join(parts, ", ") + "]"
}

// EmitRust 將通過檢查的 A-Lang AST 編譯為零外部依賴（純 std、Rust 2021）的 .rs 檔案。
func EmitRust(ast ProgramAst, sourceName string) string {
	needDate := false
	needDateDiff := false
	needAbs := false
	needDecimal := false
	needVecSumInt := false
	needVecSumDec := false
	needScaleMul := false
	needExpectedProb := false
	needDecay := false
	needConsensus := false
	needOpinion := usesOpinionAst(ast)

	reg := newRustAnonRegistry()
	namedRecs := resolveAstRecordTypes(ast)
	for _, rec := range namedRecs {
		for _, f := range rec.Fields {
			reg.collectType(f.Ty)
		}
	}

	scanField := func(f ResolvedField) {
		reg.collectType(f.Ty)
		if typeHasKind(f.Ty, TyDate) {
			needDate = true
		}
		if typeHasKind(f.Ty, TyDecimal) {
			needDecimal = true
		}
	}
	scanExpr := func(e *Expr) {
		reg.collectExpr(e)
		if usesExprOp(e, map[string]bool{"date_diff": true}) {
			needDate = true
			needDateDiff = true
		}
		if usesExprOp(e, map[string]bool{"abs": true}) {
			needAbs = true
		}
		if usesVecSumKind(e, false) {
			needVecSumInt = true
		}
		if usesVecSumKind(e, true) {
			needVecSumDec = true
		}
		if usesExprOp(e, map[string]bool{"scale_mul": true}) {
			needScaleMul = true
		}
		if usesExprOp(e, map[string]bool{"expected_prob": true}) {
			needExpectedProb = true
		}
		if usesExprOp(e, map[string]bool{"decay": true}) {
			needDecay = true
		}
		if usesExprOp(e, map[string]bool{"consensus": true}) {
			needConsensus = true
		}
		if exprHasKind(e, TyDecimal) {
			needDecimal = true
		}
	}

	for _, r := range ast.Rules {
		for _, f := range r.Resolved {
			scanField(f)
		}
		for _, req := range r.Requires {
			scanExpr(req.Expr)
		}
	}
	for _, m := range ast.Memories {
		for _, f := range m.Resolved {
			scanField(f)
		}
		for _, req := range m.Invariants {
			scanExpr(req.Expr)
		}
	}
	for _, tr := range ast.Transforms {
		for _, f := range tr.ResolvedInputs {
			scanField(f)
		}
		for _, f := range tr.ResolvedOutputs {
			scanField(f)
		}
		for _, req := range tr.Requires {
			scanExpr(req.Expr)
		}
		for _, em := range tr.Emits {
			scanExpr(em.Expr)
		}
	}

	modNote := ""
	if ast.Module != "" {
		modNote = "（module " + sanitizeCommentText(ast.Module) + "）"
	}
	out := []string{
		"// Code generated by alang. DO NOT EDIT.",
		"// 來源：" + sanitizeCommentText(sourceName) + modNote,
		"#![allow(unused_parens, dead_code, unused_variables, unreachable_code)]",
		"",
	}
	if len(ast.Flows) > 0 {
		out = append(out, "use std::collections::BTreeMap;", "")
	}

	if needDate {
		out = append(out,
			"fn parse_iso_date_days(v: &str) -> Option<i64> {",
			"    let b = v.as_bytes();",
			"    if b.len() != 10 || b[4] != b'-' || b[7] != b'-' {",
			"        return None;",
			"    }",
			"    let parse_digits = |slice: &[u8]| -> Option<i64> {",
			"        let mut n: i64 = 0;",
			"        for &ch in slice {",
			"            if !ch.is_ascii_digit() {",
			"                return None;",
			"            }",
			"            n = n * 10 + (ch - b'0') as i64;",
			"        }",
			"        Some(n)",
			"    };",
			"    let y = parse_digits(&b[0..4])?;",
			"    let m = parse_digits(&b[5..7])?;",
			"    let d = parse_digits(&b[8..10])?;",
			"    if y < 1 || !(1..=12).contains(&m) {",
			"        return None;",
			"    }",
			"    let is_leap = (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0);",
			"    let max_d = match m {",
			"        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,",
			"        4 | 6 | 9 | 11 => 30,",
			"        2 => if is_leap { 29 } else { 28 },",
			"        _ => return None,",
			"    };",
			"    if d < 1 || d > max_d {",
			"        return None;",
			"    }",
			"    let y_adj = if m <= 2 { y - 1 } else { y };",
			"    let era = if y_adj >= 0 { y_adj } else { y_adj - 399 } / 400;",
			"    let yoe = y_adj - era * 400;",
			"    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;",
			"    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;",
			"    Some(era * 146097 + doe - 719468)",
			"}",
			"",
			"fn is_iso_date(v: &str) -> bool {",
			"    parse_iso_date_days(v).is_some()",
			"}",
			"",
		)
	}
	if needDateDiff {
		out = append(out,
			"fn date_diff(a: &str, b: &str) -> i64 {",
			"    match (parse_iso_date_days(a), parse_iso_date_days(b)) {",
			"        (Some(da), Some(db)) => da - db,",
			"        _ => 0,",
			"    }",
			"}",
			"",
		)
	}
	if needAbs {
		out = append(out,
			"fn alang_abs(v: i64) -> i64 {",
			"    if v < 0 { -v } else { v }",
			"}",
			"",
		)
	}
	if needVecSumInt {
		out = append(out,
			"fn alang_vec_sum_int(xs: &[i64]) -> i64 {",
			"    xs.iter().copied().sum()",
			"}",
			"",
		)
	}
	if needVecSumDec {
		out = append(out,
			"fn alang_vec_sum_dec(xs: &[f64], mult: f64) -> i64 {",
			"    xs.iter().map(|&v| (v * mult).round() as i64).sum()",
			"}",
			"",
		)
	}
	if needDecimal {
		out = append(out,
			"fn to_decimal(value: f64, scale: u32) -> Result<i64, &'static str> {",
			"    if !value.is_finite() {",
			"        return Err(\"not_number\");",
			"    }",
			"    let mult = 10_f64.powi(scale as i32);",
			"    let raw = value * mult;",
			"    let rounded = raw.round();",
			"    if !raw.is_finite() || (raw - rounded).abs() > 1e-4 {",
			"        return Err(\"bad_precision\");",
			"    }",
			"    Ok(rounded as i64)",
			"}",
			"",
			"fn from_decimal(scaled: i64, scale: u32) -> f64 {",
			"    (scaled as f64) / 10_f64.powi(scale as i32)",
			"}",
			"",
		)
	}
	if needScaleMul {
		out = append(out,
			"fn alang_scale_mul(val: i64, num: i64, denom: i64, mode: &str) -> i64 {",
			"    if denom <= 0 {",
			"        return 0;",
			"    }",
			"    let p: i128 = (val as i128) * (num as i128);",
			"    let d: i128 = denom as i128;",
			"    let mut q: i128 = p.div_euclid(d);",
			"    let r: i128 = p.rem_euclid(d);",
			"    match mode {",
			"        \"round_ceil\" => {",
			"            if r != 0 {",
			"                q += 1;",
			"            }",
			"        }",
			"        \"round_half_even\" => {",
			"            let two_r = r * 2;",
			"            if two_r > d || (two_r == d && (q & 1) != 0) {",
			"                q += 1;",
			"            }",
			"        }",
			"        _ => {}",
			"    }",
			"    q as i64",
			"}",
			"",
		)
	}
	if needOpinion {
		out = append(out,
			"#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]",
			"pub struct AlangOpinion {",
			"    pub b: i64,",
			"    pub d: i64,",
			"    pub u: i64,",
			"    pub a: i64,",
			"    pub ancestry: u64,",
			"}",
			"",
			"fn is_valid_opinion(o: AlangOpinion) -> bool {",
			"    if o.b < 0 || o.b > 1_000_000 || o.d < 0 || o.d > 1_000_000 || o.u < 0 || o.u > 1_000_000 || o.a < 0 || o.a > 1_000_000 {",
			"        return false;",
			"    }",
			"    o.b + o.d + o.u == 1_000_000",
			"}",
			"",
		)
	}
	if needExpectedProb {
		out = append(out,
			"fn alang_opinion_expected_prob(o: AlangOpinion) -> i64 {",
			"    o.b + (((o.u as i128) * (o.a as i128)) / 1_000_000) as i64",
			"}",
			"",
		)
	}
	if needDecay {
		out = append(out,
			"fn alang_opinion_decay(o: AlangOpinion, factor: i64) -> AlangOpinion {",
			"    let f = factor.clamp(0, 1_000_000) as i128;",
			"    let nb = (((o.b as i128) * f) / 1_000_000) as i64;",
			"    let nd = (((o.d as i128) * f) / 1_000_000) as i64;",
			"    let nu = (1_000_000 - nb - nd).max(0);",
			"    AlangOpinion { b: nb, d: nd, u: nu, a: o.a, ancestry: o.ancestry }",
			"}",
			"",
		)
	}
	if needConsensus {
		out = append(out,
			"fn alang_opinion_consensus(w1: AlangOpinion, w2: AlangOpinion) -> Result<AlangOpinion, &'static str> {",
			"    if w1.ancestry != 0 && w2.ancestry != 0 && (w1.ancestry & w2.ancestry) != 0 {",
			"        return Err(\"E_EPISTEMIC_ECHO_CHAMBER\");",
			"    }",
			"    let anc = w1.ancestry | w2.ancestry;",
			"    if w1.u == 0 && w2.u == 0 {",
			"        let b = (w1.b + w2.b) / 2;",
			"        return Ok(AlangOpinion { b, d: 1_000_000 - b, u: 0, a: (w1.a + w2.a) / 2, ancestry: anc });",
			"    }",
			"    let s: i128 = 1_000_000;",
			"    let (u1, u2) = (w1.u as i128, w2.u as i128);",
			"    let (b1, b2) = (w1.b as i128, w2.b as i128);",
			"    let (d1, d2) = (w1.d as i128, w2.d as i128);",
			"    let k = u1 * s + u2 * s - u1 * u2;",
			"    if k <= 0 {",
			"        let b = (w1.b + w2.b) / 2;",
			"        return Ok(AlangOpinion { b, d: 1_000_000 - b, u: 0, a: (w1.a + w2.a) / 2, ancestry: anc });",
			"    }",
			"    let nb = (((b1 * u2 + b2 * u1) * s) / k) as i64;",
			"    let mut nd = (((d1 * u2 + d2 * u1) * s) / k) as i64;",
			"    let mut nu = 1_000_000 - nb - nd;",
			"    if nu < 0 {",
			"        nu = 0;",
			"        if nb + nd > 1_000_000 {",
			"            nd = 1_000_000 - nb;",
			"        }",
			"    }",
			"    Ok(AlangOpinion { b: nb, d: nd, u: nu, a: (w1.a + w2.a) / 2, ancestry: anc })",
			"}",
			"",
		)
	}

	// 匿名內嵌 record（依出現順序先宣告）
	for _, rec := range reg.order {
		out = append(out, "#[derive(Debug, Clone, PartialEq)]", "pub struct "+rec.Name+" {")
		for _, f := range rec.Fields {
			out = append(out, fmt.Sprintf("    pub %s: %s,", rustIdent(f.Name), reg.rustType(f.Ty)))
		}
		out = append(out, "}", "")
	}
	// 具名 record
	for _, rec := range namedRecs {
		out = append(out, "#[derive(Debug, Clone, PartialEq)]", "pub struct "+rustTypeIdent(rec.Name)+" {")
		for _, f := range rec.Fields {
			out = append(out, fmt.Sprintf("    pub %s: %s,", rustIdent(f.Name), reg.rustType(f.Ty)))
		}
		out = append(out, "}", "")
	}

	if len(ast.Rules) > 0 || len(ast.Memories) > 0 {
		out = append(out,
			"#[derive(Debug, Clone, PartialEq, Eq)]",
			"pub struct RuleResult {",
			"    pub ok: bool,",
			"    pub errors: Vec<String>,",
			"}",
		)
	}

	emitRustCheckUnit := func(kind, name string, resolved []ResolvedField, clauses []RequireClause) {
		P := rustTypeIdent(name)
		hasCons := unitUsesConsensus(clauses, nil)
		out = append(out, "", "// ---------- "+kind+" "+sanitizeCommentText(name)+" ----------",
			"#[derive(Debug, Clone, PartialEq)]",
			"pub struct "+P+"Input {")
		for _, f := range resolved {
			out = append(out, fmt.Sprintf("    pub %s: %s,", rustIdent(f.Name), reg.rustType(f.Ty)))
		}
		out = append(out, "}", "",
			"pub fn check_"+name+"(input: &"+P+"Input) -> RuleResult {",
			"    let mut errors: Vec<String> = Vec::new();")
		for _, f := range resolved {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "    let mut _dec_"+f.Name+": i64 = 0;")
			}
		}
		seq := 0
		for _, f := range resolved {
			capName := ""
			if f.Ty.Kind == TyDecimal {
				capName = f.Name
			}
			for _, l := range rustTypeChecksDyn("(&input."+rustIdent(f.Name)+")", f.Name, false, f.Name, f.Ty, capName, &seq) {
				out = append(out, "    "+l)
			}
		}
		out = append(out, "    if !errors.is_empty() { return RuleResult { ok: false, errors }; }")
		if hasCons {
			out = append(out, "    let _eval_res: Result<(), &'static str> = (|| {")
			for _, req := range clauses {
				out = append(out, "        if !("+rustExprCtx(req.Expr, nil, &seq, true, reg)+") { errors.push("+rustStrLit(req.Code)+".to_string()); }")
			}
			out = append(out,
				"        Ok(())",
				"    })();",
				"    if let Err(_ec) = _eval_res { return RuleResult { ok: false, errors: vec![_ec.to_string()] }; }",
			)
		} else {
			for _, req := range clauses {
				out = append(out, "    if !("+rustExprCtx(req.Expr, nil, &seq, false, reg)+") { errors.push("+rustStrLit(req.Code)+".to_string()); }")
			}
		}
		out = append(out,
			"    if !errors.is_empty() { return RuleResult { ok: false, errors }; }",
			"    RuleResult { ok: true, errors: Vec::new() }",
			"}",
		)
	}

	for _, rule := range ast.Rules {
		emitRustCheckUnit("rule", rule.Name, rule.Resolved, rule.Requires)
	}
	for _, mem := range ast.Memories {
		emitRustCheckUnit("memory", mem.Name, mem.Resolved, mem.Invariants)
	}

	for _, tr := range ast.Transforms {
		P := rustTypeIdent(tr.Name)
		hasCons := unitUsesConsensus(tr.Requires, tr.Emits)
		out = append(out, "", "// ---------- transform "+sanitizeCommentText(tr.Name)+" ----------",
			"#[derive(Debug, Clone, PartialEq)]",
			"pub struct "+P+"Input {")
		for _, f := range tr.ResolvedInputs {
			out = append(out, fmt.Sprintf("    pub %s: %s,", rustIdent(f.Name), reg.rustType(f.Ty)))
		}
		out = append(out, "}", "",
			"#[derive(Debug, Clone, PartialEq)]",
			"pub struct "+P+"Output {")
		for _, f := range tr.ResolvedOutputs {
			out = append(out, fmt.Sprintf("    pub %s: %s,", rustIdent(f.Name), reg.rustType(f.Ty)))
		}
		out = append(out, "}", "",
			"#[derive(Debug, Clone, PartialEq)]",
			"pub struct "+P+"Result {",
			"    pub ok: bool,",
			"    pub value: Option<"+P+"Output>,",
			"    pub errors: Vec<String>,",
			"}", "",
			"pub fn transform_"+tr.Name+"(input: &"+P+"Input) -> "+P+"Result {",
			"    let mut errors: Vec<String> = Vec::new();")
		for _, f := range tr.ResolvedInputs {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "    let mut _dec_"+f.Name+": i64 = 0;")
			}
		}
		seq := 0
		for _, f := range tr.ResolvedInputs {
			capName := ""
			if f.Ty.Kind == TyDecimal {
				capName = f.Name
			}
			for _, l := range rustTypeChecksDyn("(&input."+rustIdent(f.Name)+")", f.Name, false, f.Name, f.Ty, capName, &seq) {
				out = append(out, "    "+l)
			}
		}
		out = append(out, "    if !errors.is_empty() { return "+P+"Result { ok: false, value: None, errors }; }")

		outTypes := map[string]RType{}
		for _, f := range tr.ResolvedOutputs {
			outTypes[f.Name] = f.Ty
		}
		emittedDecFields := map[string]bool{}
		if hasCons {
			out = append(out, "    let _eval_res: Result<Option<"+P+"Output>, &'static str> = (|| {")
			for _, req := range tr.Requires {
				out = append(out, "        if !("+rustExprCtx(req.Expr, nil, &seq, true, reg)+") { errors.push("+rustStrLit(req.Code)+".to_string()); }")
			}
			out = append(out, "        if !errors.is_empty() { return Ok(None); }")
			for _, em := range tr.Emits {
				if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
					emittedDecFields[em.Field] = true
					body := rustExprCtx(em.Expr, nil, &seq, true, reg)
					out = append(out,
						fmt.Sprintf("        let _out_dec_%s: i64 = %s;", em.Field, body),
						fmt.Sprintf("        if _out_dec_%s < %s || _out_dec_%s > %s { errors.push(%s.to_string()); }",
							em.Field, rustI64Lit(oTy.Min), em.Field, rustI64Lit(oTy.Max), rustStrLit("output:"+em.Field+":out_of_range")),
					)
				}
			}
			out = append(out, "        let val = "+P+"Output {")
			for _, em := range tr.Emits {
				if emittedDecFields[em.Field] {
					oTy := outTypes[em.Field]
					out = append(out, fmt.Sprintf("            %s: from_decimal(_out_dec_%s, %d),", rustIdent(em.Field), em.Field, oTy.Scale))
					continue
				}
				body := rustExprCtx(em.Expr, nil, &seq, true, reg)
				out = append(out, "            "+rustIdent(em.Field)+": "+body+",")
			}
			out = append(out,
				"        };",
				"        Ok(Some(val))",
				"    })();",
				"    let val = match _eval_res {",
				"        Err(_ec) => return "+P+"Result { ok: false, value: None, errors: vec![_ec.to_string()] },",
				"        Ok(None) => return "+P+"Result { ok: false, value: None, errors },",
				"        Ok(Some(v)) => v,",
				"    };",
			)
		} else {
			for _, req := range tr.Requires {
				out = append(out, "    if !("+rustExprCtx(req.Expr, nil, &seq, false, reg)+") { errors.push("+rustStrLit(req.Code)+".to_string()); }")
			}
			out = append(out, "    if !errors.is_empty() { return "+P+"Result { ok: false, value: None, errors }; }")
			for _, em := range tr.Emits {
				if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
					emittedDecFields[em.Field] = true
					body := rustExprCtx(em.Expr, nil, &seq, false, reg)
					out = append(out,
						fmt.Sprintf("    let _out_dec_%s: i64 = %s;", em.Field, body),
						fmt.Sprintf("    if _out_dec_%s < %s || _out_dec_%s > %s { errors.push(%s.to_string()); }",
							em.Field, rustI64Lit(oTy.Min), em.Field, rustI64Lit(oTy.Max), rustStrLit("output:"+em.Field+":out_of_range")),
					)
				}
			}
			out = append(out, "    let val = "+P+"Output {")
			for _, em := range tr.Emits {
				if emittedDecFields[em.Field] {
					oTy := outTypes[em.Field]
					out = append(out, fmt.Sprintf("        %s: from_decimal(_out_dec_%s, %d),", rustIdent(em.Field), em.Field, oTy.Scale))
					continue
				}
				body := rustExprCtx(em.Expr, nil, &seq, false, reg)
				out = append(out, "        "+rustIdent(em.Field)+": "+body+",")
			}
			out = append(out, "    };")
		}
		for _, f := range tr.ResolvedOutputs {
			if emittedDecFields[f.Name] {
				continue
			}
			for _, l := range rustTypeChecksDyn("(&val."+rustIdent(f.Name)+")", "output:"+f.Name, false, "out_"+f.Name, f.Ty, "", &seq) {
				out = append(out, "    "+l)
			}
		}
		out = append(out,
			"    if !errors.is_empty() { return "+P+"Result { ok: false, value: None, errors }; }",
			"    "+P+"Result { ok: true, value: Some(val), errors: Vec::new() }",
			"}",
		)
	}

	ruleKind := map[string]string{}
	ruleType := map[string]string{}
	for _, r := range ast.Rules {
		ruleKind[r.Name] = "rule"
		ruleType[r.Name] = rustTypeIdent(r.Name)
	}
	for _, m := range ast.Memories {
		ruleKind[m.Name] = "memory"
		ruleType[m.Name] = rustTypeIdent(m.Name)
	}
	for _, t := range ast.Transforms {
		ruleKind[t.Name] = "transform"
		ruleType[t.Name] = rustTypeIdent(t.Name)
	}

	for _, flow := range ast.Flows {
		P := rustTypeIdent(flow.Name)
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

		out = append(out, "", "// ---------- flow "+sanitizeCommentText(flow.Name)+" ----------",
			"#[derive(Debug, Clone, PartialEq, Eq)]",
			"pub struct "+P+"HistoryItem {",
			"    pub from: String,",
			"    pub to: String,",
			"    pub action: String,",
			"    pub effects: Vec<String>,",
			"}", "",
			"#[derive(Debug, Clone, PartialEq, Eq)]",
			"pub struct "+P+"Context {",
			"    pub state: String,",
			"    pub passed_gates: Vec<String>,",
			"    pub passed_rules: Vec<String>,",
			"    pub loop_counts: BTreeMap<String, i64>,",
			"    pub history: Vec<"+P+"HistoryItem>,",
			"}", "",
			"#[derive(Debug, Clone, PartialEq, Eq)]",
			"pub struct "+P+"StepResult {",
			"    pub ok: bool,",
			"    pub ctx: Option<"+P+"Context>,",
			"    pub effects: Vec<String>,",
			"    pub error: Option<String>,",
			"    pub rule_errors: Vec<String>,",
			"}", "",
			"#[derive(Debug, Clone, PartialEq)]",
			"pub enum "+P+"RuleInput {")
		for _, rn := range usedRules {
			if rt, ok := ruleType[rn]; ok {
				out = append(out, fmt.Sprintf("    %s(%sInput),", rt, rt))
			}
		}
		out = append(out, "}", "",
			"struct "+P+"Edge {",
			"    from: &'static str,",
			"    to: &'static str,",
			"    action: &'static str,",
			"    passes: &'static [&'static str],",
			"    clears_gates: &'static [&'static str],",
			"    clears_rules: &'static [&'static str],",
			"    effects: &'static [&'static str],",
			"    requires_rules: &'static [&'static str],",
			"    uses_budgets: &'static [&'static str],",
			"    max_loops: Option<i64>,",
			"}", "",
			"const ALANG_"+U+"_EDGES: &["+P+"Edge] = &[")
		for _, e := range flow.Edges {
			maxOpt := "None"
			if e.MaxLoops != nil {
				maxOpt = "Some(" + strconv.FormatInt(*e.MaxLoops, 10) + ")"
			}
			out = append(out, fmt.Sprintf("    %sEdge { from: %s, to: %s, action: %s, passes: %s, clears_gates: %s, clears_rules: %s, effects: %s, requires_rules: %s, uses_budgets: %s, max_loops: %s },",
				P, rustStrLit(e.From), rustStrLit(e.To), rustStrLit(e.Action),
				rustStaticStrSlice(e.Passes), rustStaticStrSlice(e.ClearsGates), rustStaticStrSlice(e.ClearsRules),
				rustStaticStrSlice(e.Effects), rustStaticStrSlice(e.RequiresRules), rustStaticStrSlice(e.UsesBudgets), maxOpt))
		}
		out = append(out, "];", "")

		// Budgets helper
		if len(flow.Budgets) == 0 {
			out = append(out,
				"fn alang_"+flow.Name+"_budget(_name: &str) -> Option<i64> {",
				"    None",
				"}", "",
			)
		} else {
			out = append(out,
				"fn alang_"+flow.Name+"_budget(name: &str) -> Option<i64> {",
				"    match name {")
			for _, b := range flow.Budgets {
				out = append(out, fmt.Sprintf("        %s => Some(%d),", rustStrLit(b.Name), b.Limit))
			}
			out = append(out, "        _ => None,", "    }", "}", "")
		}

		// Effect gates helper（鍵排序以確保輸出完全決定性）
		gatesByEff := map[string][]string{}
		for _, rg := range flow.RequireGates {
			gatesByEff[rg.Effect] = append(gatesByEff[rg.Effect], rg.Gate)
		}
		if len(gatesByEff) == 0 {
			out = append(out,
				"fn alang_"+flow.Name+"_effect_gates(_eff: &str) -> &'static [&'static str] {",
				"    &[]",
				"}", "",
			)
		} else {
			effKeys := make([]string, 0, len(gatesByEff))
			for k := range gatesByEff {
				effKeys = append(effKeys, k)
			}
			sort.Strings(effKeys)
			out = append(out,
				"fn alang_"+flow.Name+"_effect_gates(eff: &str) -> &'static [&'static str] {",
				"    match eff {")
			for _, k := range effKeys {
				out = append(out, fmt.Sprintf("        %s => %s,", rustStrLit(k), rustStaticStrSlice(gatesByEff[k])))
			}
			out = append(out, "        _ => &[],", "    }", "}", "")
		}

		// Effect rules helper（鍵排序以確保輸出完全決定性）
		rulesByEff := map[string][]string{}
		for _, rr := range flow.RequireRules {
			rulesByEff[rr.Effect] = append(rulesByEff[rr.Effect], rr.Rule)
		}
		if len(rulesByEff) == 0 {
			out = append(out,
				"fn alang_"+flow.Name+"_effect_rules(_eff: &str) -> &'static [&'static str] {",
				"    &[]",
				"}", "",
			)
		} else {
			effKeys := make([]string, 0, len(rulesByEff))
			for k := range rulesByEff {
				effKeys = append(effKeys, k)
			}
			sort.Strings(effKeys)
			out = append(out,
				"fn alang_"+flow.Name+"_effect_rules(eff: &str) -> &'static [&'static str] {",
				"    match eff {")
			for _, k := range effKeys {
				out = append(out, fmt.Sprintf("        %s => %s,", rustStrLit(k), rustStaticStrSlice(rulesByEff[k])))
			}
			out = append(out, "        _ => &[],", "    }", "}", "")
		}

		// Rule dispatcher helper
		if len(usedRules) == 0 {
			out = append(out,
				"fn alang_"+flow.Name+"_check_rule(_rn: &str, _raw: &"+P+"RuleInput) -> (bool, Vec<String>) {",
				"    (false, vec![\"missing_rule_input\".to_string()])",
				"}", "",
			)
		} else {
			out = append(out,
				"fn alang_"+flow.Name+"_check_rule(rn: &str, raw: &"+P+"RuleInput) -> (bool, Vec<String>) {",
				"    match (rn, raw) {")
			for _, rn := range usedRules {
				k := ruleKind[rn]
				rt := ruleType[rn]
				if k == "rule" || k == "memory" {
					out = append(out,
						fmt.Sprintf("        (%s, %sRuleInput::%s(inp)) => {", rustStrLit(rn), P, rt),
						"            let r = check_"+rn+"(inp);",
						"            (r.ok, r.errors)",
						"        }",
					)
				} else if k == "transform" {
					out = append(out,
						fmt.Sprintf("        (%s, %sRuleInput::%s(inp)) => {", rustStrLit(rn), P, rt),
						"            let r = transform_"+rn+"(inp);",
						"            (r.ok, r.errors)",
						"        }",
					)
				}
			}
			out = append(out,
				"        _ => (false, vec![\"invalid_rule_input_type\".to_string()]),",
				"    }",
				"}", "",
			)
		}

		// Create & Step functions
		out = append(out,
			"pub fn create_"+flow.Name+"() -> "+P+"Context {",
			"    "+P+"Context {",
			"        state: "+rustStrLit(flow.Start)+".to_string(),",
			"        passed_gates: Vec::new(),",
			"        passed_rules: Vec::new(),",
			"        loop_counts: BTreeMap::new(),",
			"        history: Vec::new(),",
			"    }",
			"}", "",
			"pub fn step_"+flow.Name+"(ctx: &"+P+"Context, action: &str, rule_inputs: &BTreeMap<String, "+P+"RuleInput>) -> "+P+"StepResult {",
			"    let edge = match ALANG_"+U+"_EDGES.iter().find(|e| e.from == ctx.state.as_str() && e.action == action) {",
			"        Some(e) => e,",
			"        None => return "+P+"StepResult { ok: false, ctx: None, effects: Vec::new(), error: Some(\"illegal_transition\".to_string()), rule_errors: Vec::new() },",
			"    };",
			"    let key = format!(\"{}->{}:{}\", edge.from, edge.to, edge.action);",
			"    let used = *ctx.loop_counts.get(&key).unwrap_or(&0);",
			"    if let Some(max_loops) = edge.max_loops {",
			"        if used >= max_loops {",
			"            return "+P+"StepResult { ok: false, ctx: None, effects: Vec::new(), error: Some(\"loop_limit_exceeded\".to_string()), rule_errors: Vec::new() };",
			"        }",
			"    }",
			"    for &b in edge.uses_budgets {",
			"        let b_key = format!(\"budget:{}\", b);",
			"        let b_used = *ctx.loop_counts.get(&b_key).unwrap_or(&0);",
			"        if b_used >= alang_"+flow.Name+"_budget(b).unwrap_or(0) {",
			"            return "+P+"StepResult { ok: false, ctx: None, effects: Vec::new(), error: Some(\"loop_limit_exceeded\".to_string()), rule_errors: Vec::new() };",
			"        }",
			"    }",
			"    for &rn in edge.requires_rules {",
			"        match rule_inputs.get(rn) {",
			"            None => return "+P+"StepResult { ok: false, ctx: None, effects: Vec::new(), error: Some(format!(\"rule_failed:{}\", rn)), rule_errors: vec![\"missing_rule_input\".to_string()] },",
			"            Some(raw) => {",
			"                let (r_ok, r_errs) = alang_"+flow.Name+"_check_rule(rn, raw);",
			"                if !r_ok {",
			"                    return "+P+"StepResult { ok: false, ctx: None, effects: Vec::new(), error: Some(format!(\"rule_failed:{}\", rn)), rule_errors: r_errs };",
			"                }",
			"            }",
			"        }",
			"    }",
			"    let mut gates: Vec<String> = ctx.passed_gates.iter().filter(|g| !edge.clears_gates.iter().any(|&c| c == g.as_str())).cloned().collect();",
			"    for &g in edge.passes {",
			"        if !gates.iter().any(|x| x.as_str() == g) {",
			"            gates.push(g.to_string());",
			"        }",
			"    }",
			"    let mut rules: Vec<String> = ctx.passed_rules.iter().filter(|rn| !edge.clears_rules.iter().any(|&c| c == rn.as_str())).cloned().collect();",
			"    for &rn in edge.requires_rules {",
			"        if !rules.iter().any(|x| x.as_str() == rn) {",
			"            rules.push(rn.to_string());",
			"        }",
			"    }",
			"    for &eff in edge.effects {",
			"        for &g in alang_"+flow.Name+"_effect_gates(eff) {",
			"            if !gates.iter().any(|x| x.as_str() == g) {",
			"                return "+P+"StepResult { ok: false, ctx: None, effects: Vec::new(), error: Some(format!(\"gate_missing:{}\", g)), rule_errors: Vec::new() };",
			"            }",
			"        }",
			"        for &rn in alang_"+flow.Name+"_effect_rules(eff) {",
			"            if !rules.iter().any(|x| x.as_str() == rn) {",
			"                return "+P+"StepResult { ok: false, ctx: None, effects: Vec::new(), error: Some(format!(\"rule_missing:{}\", rn)), rule_errors: Vec::new() };",
			"            }",
			"        }",
			"    }",
			"    let mut next_loops = ctx.loop_counts.clone();",
			"    next_loops.insert(key, used + 1);",
			"    for &b in edge.uses_budgets {",
			"        let b_key = format!(\"budget:{}\", b);",
			"        let b_used = *ctx.loop_counts.get(&b_key).unwrap_or(&0);",
			"        next_loops.insert(b_key, b_used + 1);",
			"    }",
			"    let mut hist = ctx.history.clone();",
			"    hist.push("+P+"HistoryItem {",
			"        from: edge.from.to_string(),",
			"        to: edge.to.to_string(),",
			"        action: edge.action.to_string(),",
			"        effects: edge.effects.iter().map(|s| (*s).to_string()).collect(),",
			"    });",
			"    let effects_out: Vec<String> = edge.effects.iter().map(|s| (*s).to_string()).collect();",
			"    "+P+"StepResult {",
			"        ok: true,",
			"        ctx: Some("+P+"Context { state: edge.to.to_string(), passed_gates: gates, passed_rules: rules, loop_counts: next_loops, history: hist }),",
			"        effects: effects_out,",
			"        error: None,",
			"        rule_errors: Vec::new(),",
			"    }",
			"}",
		)
	}

	out = append(out, "")
	return strings.Join(out, "\n")
}
