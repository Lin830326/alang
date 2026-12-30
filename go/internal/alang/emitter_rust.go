package alang

import (
	"fmt"
	"math"
	"sort"
	"strconv"
	"strings"
)

// rustKeywords lists Rust 2021 keywords (excluding self / Self / super / crate which cannot be raw-escaped with r#).
var rustKeywords = map[string]bool{
	"as": true, "async": true, "await": true, "break": true, "const": true,
	"continue": true, "dyn": true, "else": true, "enum": true, "extern": true,
	"false": true, "fn": true, "for": true, "if": true, "impl": true,
	"in": true, "let": true, "loop": true, "match": true, "mod": true,
	"move": true, "mut": true, "pub": true, "ref": true, "return": true,
	"static": true, "struct": true, "trait": true, "true": true, "type": true,
	"unsafe": true, "use": true, "where": true, "while": true,
	// Reserved keywords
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

// rustStrLit produces a 100% valid Rust string literal (avoiding Go json.Marshal \u003c escapes unsupported by Rust).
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

// rustFieldIdentMap assigns collision-free identifiers for Rust struct fields (resolving collisions such as self and self_ coexisting).
func rustFieldIdentMap(fields []ResolvedField) map[string]string {
	used := make(map[string]bool, len(fields))
	res := make(map[string]string, len(fields))
	for _, f := range fields {
		base := rustIdent(f.Name)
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

type rustAnonRegistry struct {
	bySig        map[string]string
	order        []RType
	usedTypes    map[string]bool
	recordNames  map[string]string
	recordFields map[string]map[string]string
	anonFields   map[string]map[string]string
}

func newRustAnonRegistry() *rustAnonRegistry {
	return &rustAnonRegistry{
		bySig:        map[string]string{},
		usedTypes:    map[string]bool{},
		recordNames:  map[string]string{},
		recordFields: map[string]map[string]string{},
		anonFields:   map[string]map[string]string{},
	}
}

func (reg *rustAnonRegistry) allocUniqueType(base, suffix string) string {
	if base == "" {
		base = "AlangType"
	}
	cand := base
	if reg.usedTypes[cand] {
		cand = base + suffix
		if reg.usedTypes[cand] {
			for i := 2; ; i++ {
				cand = fmt.Sprintf("%s%s%d", base, suffix, i)
				if !reg.usedTypes[cand] {
					break
				}
			}
		}
	}
	reg.usedTypes[cand] = true
	return cand
}

func (reg *rustAnonRegistry) registerNamedRecord(rec RType) {
	if rec.Name == "" {
		return
	}
	if _, ok := reg.recordNames[rec.Name]; ok {
		return
	}
	name := reg.allocUniqueType(rustTypeIdent(rec.Name), "Record")
	reg.recordNames[rec.Name] = name
	reg.recordFields[rec.Name] = rustFieldIdentMap(rec.Fields)
}

func (reg *rustAnonRegistry) recordRustName(rawName string) string {
	if reg != nil {
		if n, ok := reg.recordNames[rawName]; ok {
			return n
		}
	}
	return rustTypeIdent(rawName)
}

func (reg *rustAnonRegistry) fieldRustIdent(recTy *RType, fieldName string) string {
	if recTy != nil && recTy.Kind == TyRecord {
		if reg != nil {
			if recTy.Name != "" {
				if fm, ok := reg.recordFields[recTy.Name]; ok {
					if rn, ok2 := fm[fieldName]; ok2 {
						return rn
					}
				}
			} else if name, ok := reg.bySig[rustRecordSig(*recTy)]; ok {
				if fm, ok2 := reg.anonFields[name]; ok2 {
					if rn, ok3 := fm[fieldName]; ok3 {
						return rn
					}
				}
			}
		}
		fm := rustFieldIdentMap(recTy.Fields)
		if rn, ok := fm[fieldName]; ok {
			return rn
		}
	}
	return rustIdent(fieldName)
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
				name := reg.allocUniqueType(fmt.Sprintf("AlangAnonRecord%d", len(reg.order)+1), "Type")
				reg.bySig[sig] = name
				named := ty
				named.Name = name
				reg.order = append(reg.order, named)
				reg.anonFields[name] = rustFieldIdentMap(ty.Fields)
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
			return reg.recordRustName(ty.Name)
		}
		if name, ok := reg.bySig[rustRecordSig(ty)]; ok {
			return name
		}
		return "AlangAnonRecord"
	case TyVec:
		if ty.Elem == nil {
			return "::std::vec::Vec<::std::string::String>"
		}
		return "::std::vec::Vec<" + reg.rustType(*ty.Elem) + ">"
	case TyOpinion:
		return "AlangOpinion"
	default:
		return "::std::string::String"
	}
}

func isRustStrLike(ty *RType) bool {
	if ty == nil {
		return false
	}
	return ty.Kind == TyStr || ty.Kind == TyEnum || ty.Kind == TyDate
}

// rustNormAncestryExpr recursively fills in V8 default ancestry bitmasks for AlangOpinion values in input (non-destructive copy, matching VM).
func rustNormAncestryExpr(valRef string, ty RType, reg *rustAnonRegistry, seq *int) string {
	if !typeHasKind(ty, TyOpinion) {
		if rustTypeIsCopy(&ty) {
			return "(*" + valRef + ")"
		}
		return "(" + valRef + ").clone()"
	}
	switch ty.Kind {
	case TyOpinion:
		return "alang_with_default_ancestry(*" + valRef + ", &mut _op_slot)"
	case TyRecord:
		*seq++
		rVar := fmt.Sprintf("_nr%d", *seq)
		var stmts []string
		for _, f := range ty.Fields {
			if typeHasKind(f.Ty, TyOpinion) {
				fn := reg.fieldRustIdent(&ty, f.Name)
				stmts = append(stmts, fmt.Sprintf("%s.%s = %s;", rVar, fn, rustNormAncestryExpr("(&"+rVar+"."+fn+")", f.Ty, reg, seq)))
			}
		}
		return fmt.Sprintf("{ let mut %s = (%s).clone(); %s %s }", rVar, valRef, strings.Join(stmts, " "), rVar)
	case TyVec:
		if ty.Elem == nil {
			return "(" + valRef + ").clone()"
		}
		*seq++
		elVar := fmt.Sprintf("_nv%d", *seq)
		elNorm := rustNormAncestryExpr(elVar, *ty.Elem, reg, seq)
		return fmt.Sprintf("(%s).iter().map(|%s| %s).collect::<::std::vec::Vec<_>>()", valRef, elVar, elNorm)
	default:
		return "(" + valRef + ").clone()"
	}
}

func rustExprCtx(e *Expr, bound map[string]string, seq *int, inTry bool, reg *rustAnonRegistry) string {
	return rustExprModeCtx(e, bound, nil, nil, seq, inTry, reg, false)
}

func rustStrRefCtx(e *Expr, bound, boundRef, inFields map[string]string, seq *int, inTry bool, reg *rustAnonRegistry) string {
	if e != nil && e.Kind == ExprStr {
		return rustStrLit(e.Str)
	}
	if e != nil && e.Kind == ExprCall && e.Op == "date" && len(e.Args) == 1 && e.Args[0].Kind == ExprStr {
		return rustStrLit(e.Args[0].Str)
	}
	return "(" + rustExprModeCtx(e, bound, boundRef, inFields, seq, inTry, reg, true) + ").as_str()"
}

func rustExprModeCtx(e *Expr, bound, boundRef, inFields map[string]string, seq *int, inTry bool, reg *rustAnonRegistry, borrow bool) string {
	trySuffix := ".unwrap()"
	if inTry {
		trySuffix = "?"
	}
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
		return "::std::string::String::from(" + rustStrLit(e.Str) + ")"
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
		fld := rustIdent(e.Name)
		if inFields != nil {
			if mapped, ok := inFields[e.Name]; ok {
				fld = mapped
			}
		}
		field := "input." + fld
		if borrow || rustTypeIsCopy(e.Ty) {
			return field
		}
		return field + ".clone()"
	case ExprCall:
		if e.Op == "let" {
			valRs := rustExprModeCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg, false)
			*seq++
			varName := fmt.Sprintf("_l%d_%s", *seq, e.Name)
			nextBound := make(map[string]string, len(bound)+1)
			for k, v := range bound {
				nextBound[k] = v
			}
			nextBoundRef := make(map[string]string, len(boundRef)+1)
			for k, v := range boundRef {
				nextBoundRef[k] = v
			}
			if rustTypeIsCopy(e.Args[0].Ty) {
				nextBound[e.Name] = varName
				delete(nextBoundRef, e.Name)
			} else {
				nextBound[e.Name] = varName + ".clone()"
				nextBoundRef[e.Name] = "(&" + varName + ")"
			}
			bodyRs := rustExprModeCtx(e.Args[1], nextBound, nextBoundRef, inFields, seq, inTry, reg, false)
			if borrow {
				return fmt.Sprintf("(&({ let %s = %s; %s }))", varName, valRs, bodyRs)
			}
			return fmt.Sprintf("({ let %s = %s; %s })", varName, valRs, bodyRs)
		}
		if e.Op == "forall_vec" || e.Op == "exists_vec" {
			vecRs := rustExprModeCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg, true)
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
			bodyRs := rustExprModeCtx(e.Args[1], nextBound, nextBoundRef, inFields, seq, inTry, reg, false)
			if inTry {
				if e.Op == "forall_vec" {
					return fmt.Sprintf("(%s).iter().try_fold(true, |_acc, %s| -> ::std::result::Result<bool, &'static str> { if !_acc { ::std::result::Result::Ok(false) } else { %s::std::result::Result::Ok(%s) } })?", vecRs, param, prefix, bodyRs)
				}
				return fmt.Sprintf("(%s).iter().try_fold(false, |_acc, %s| -> ::std::result::Result<bool, &'static str> { if _acc { ::std::result::Result::Ok(true) } else { %s::std::result::Result::Ok(%s) } })?", vecRs, param, prefix, bodyRs)
			}
			if e.Op == "forall_vec" {
				return fmt.Sprintf("(%s).iter().all(|%s| { %s%s })", vecRs, param, prefix, bodyRs)
			}
			return fmt.Sprintf("(%s).iter().any(|%s| { %s%s })", vecRs, param, prefix, bodyRs)
		}

		// Borrow-first zero-allocation fast path (avoids unnecessary .clone() on String / Vec / Record)
		switch e.Op {
		case "=", "!=", "<", "<=", ">", ">=":
			if len(e.Args) == 2 && isRustStrLike(e.Args[0].Ty) {
				lhs := rustStrRefCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg)
				rhs := rustStrRefCtx(e.Args[1], bound, boundRef, inFields, seq, inTry, reg)
				op := e.Op
				if op == "=" {
					op = "=="
				}
				return "(" + lhs + " " + op + " " + rhs + ")"
			}
		case "len":
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				return "((" + rustExprModeCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg, true) + ").len() as i64)"
			}
			return "((" + rustStrRefCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg) + ").chars().count() as i64)"
		case "trim":
			return "(::std::string::String::from((" + rustStrRefCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg) + ").trim()))"
		case "upper":
			return "alang_map_case(" + rustStrRefCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg) + ", ALANG_UPPER)"
		case "lower":
			return "alang_map_case(" + rustStrRefCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg) + ", ALANG_LOWER)"
		case "date_diff":
			return "date_diff(" + rustStrRefCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg) + ", " + rustStrRefCtx(e.Args[1], bound, boundRef, inFields, seq, inTry, reg) + ")"
		case "in":
			if len(e.Args) >= 2 && isRustStrLike(e.Args[0].Ty) {
				subj := rustStrRefCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg)
				if len(e.Args) == 2 {
					rhs := rustStrRefCtx(e.Args[1], bound, boundRef, inFields, seq, inTry, reg)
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
					checks[i-1] = "(" + vName + " == " + rustStrRefCtx(e.Args[i], bound, boundRef, inFields, seq, inTry, reg) + ")"
				}
				return fmt.Sprintf("(match %s { %s => %s })", subj, vName, strings.Join(checks, " || "))
			}
		case "get":
			recRs := rustExprModeCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg, true)
			var recTy *RType
			if len(e.Args) >= 1 {
				recTy = e.Args[0].Ty
			}
			base := "(" + recRs + ")." + reg.fieldRustIdent(recTy, e.Name)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("(((%s) * %s).round() as i64)", base, rustPow10Float(e.Ty.Scale))
			}
			if borrow || rustTypeIsCopy(e.Ty) {
				return "(" + base + ")"
			}
			return "((" + base + ").clone())"
		case "at":
			vecRs := rustExprModeCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg, true)
			idxRs := rustExprModeCtx(e.Args[1], bound, boundRef, inFields, seq, inTry, reg, false)
			atCall := fmt.Sprintf("alang_at((%s).as_slice(), %s)%s", vecRs, idxRs, trySuffix)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("(((*(%s)) * %s).round() as i64)", atCall, rustPow10Float(e.Ty.Scale))
			}
			if borrow {
				return "(" + atCall + ")"
			}
			if rustTypeIsCopy(e.Ty) {
				return "(*(" + atCall + "))"
			}
			return "((" + atCall + ").clone())"
		case "vec_sum":
			vecRs := rustExprModeCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg, true)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("alang_vec_sum_dec((%s).as_slice(), %s)%s", vecRs, rustPow10Float(e.Ty.Scale), trySuffix)
			}
			return "alang_vec_sum_int((" + vecRs + ").as_slice())" + trySuffix
		case "vec_map_sum":
			vecRs := rustExprModeCtx(e.Args[0], bound, boundRef, inFields, seq, inTry, reg, true)
			*seq++
			elVar := fmt.Sprintf("_el%d", *seq)
			var elemTy *RType
			if len(e.Args) >= 1 && e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				elemTy = e.Args[0].Ty.Elem
			}
			fld := reg.fieldRustIdent(elemTy, e.Name)
			if e.Ty != nil && e.Ty.Kind == TyDecimal {
				return fmt.Sprintf("((%s).iter().try_fold(0i64, |_acc, %s| -> ::std::result::Result<i64, &'static str> { _acc.checked_add(((%s.%s) * %s).round() as i64).ok_or(\"E_INT64_OVERFLOW\") })%s)",
					vecRs, elVar, elVar, fld, rustPow10Float(e.Ty.Scale), trySuffix)
			}
			return fmt.Sprintf("((%s).iter().try_fold(0i64, |_acc, %s| -> ::std::result::Result<i64, &'static str> { _acc.checked_add(%s.%s).ok_or(\"E_INT64_OVERFLOW\") })%s)",
				vecRs, elVar, elVar, fld, trySuffix)
		}

		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = rustExprModeCtx(arg, bound, boundRef, inFields, seq, inTry, reg, false)
		}
		switch e.Op {
		case "=":
			return "(" + a[0] + " == " + a[1] + ")"
		case "!=":
			return "(" + a[0] + " != " + a[1] + ")"
		case "<", "<=", ">", ">=":
			return "(" + a[0] + " " + e.Op + " " + a[1] + ")"
		case "+":
			acc := a[0]
			for i := 1; i < len(a); i++ {
				acc = "alang_add(" + acc + ", " + a[i] + ")" + trySuffix
			}
			return acc
		case "-":
			return "alang_sub(" + a[0] + ", " + a[1] + ")" + trySuffix
		case "mul_bounded":
			return "alang_mul(" + a[0] + ", " + a[1] + ")" + trySuffix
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
			return "alang_abs(" + a[0] + ")" + trySuffix
		case "record_lit":
			fieldTypes := map[string]RType{}
			if e.Ty != nil {
				for _, rf := range e.Ty.Fields {
					fieldTypes[rf.Name] = rf.Ty
				}
			}
			recType := reg.recordRustName(e.Name)
			if e.Name == "" && e.Ty != nil {
				recType = reg.rustType(*e.Ty)
			}
			parts := make([]string, len(e.FieldNames))
			for i, fn := range e.FieldNames {
				val := a[i]
				if ft, ok := fieldTypes[fn]; ok && ft.Kind == TyDecimal {
					val = fmt.Sprintf("from_decimal(%s, %d)", val, ft.Scale)
				}
				parts[i] = reg.fieldRustIdent(e.Ty, fn) + ": " + val
			}
			return recType + " { " + strings.Join(parts, ", ") + " }"
		case "vec_lit":
			isDecElem := e.Ty != nil && e.Ty.Kind == TyVec && e.Ty.Elem != nil && e.Ty.Elem.Kind == TyDecimal
			elemScale := 0
			if isDecElem {
				elemScale = e.Ty.Elem.Scale
			}
			if len(a) == 0 {
				elemType := "::std::string::String"
				if e.Ty != nil && e.Ty.Kind == TyVec && e.Ty.Elem != nil {
					elemType = reg.rustType(*e.Ty.Elem)
				}
				return "::std::vec::Vec::<" + elemType + ">::new()"
			}
			parts := make([]string, len(a))
			for i, val := range a {
				if isDecElem {
					parts[i] = fmt.Sprintf("from_decimal(%s, %d)", val, elemScale)
				} else {
					parts[i] = val
				}
			}
			return "::std::vec![" + strings.Join(parts, ", ") + "]"
		case "scale_mul":
			return fmt.Sprintf("alang_scale_mul(%s, %s, %s, %s)%s", a[0], a[1], a[2], rustStrLit(e.RoundMode), trySuffix)
		case "opinion":
			return fmt.Sprintf("alang_make_opinion(%s, %s, %s, %s)%s", a[0], a[1], a[2], a[3], trySuffix)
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
			return "alang_opinion_consensus(" + a[0] + ", " + a[1] + ")" + trySuffix
		case "promote_quorum":
			return fmt.Sprintf("({ alang_check_quorum(%s, %s, %s)%s; %s })", a[1], a[2], a[3], trySuffix, a[0])
		case "promote_verified":
			return fmt.Sprintf("({ alang_check_verified(%s)%s; %s })", a[1], trySuffix, a[0])
		}
	}
	return "false"
}

// rustTypeChecksDyn generates borrow-conflict-free bounds checking code for a reference varRef (type &T) to the value being validated.
func rustTypeChecksDyn(varRef, label string, labelIsDyn bool, varID string, ty RType, captureVar string, reg *rustAnonRegistry, seq *int) []string {
	push := func(r string) string {
		if !labelIsDyn {
			return "errors.push(::std::string::String::from(" + rustStrLit(label+":"+r) + "));"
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
			fmt.Sprintf("    ::std::result::Result::Err(%s) => { %s }", errVar, pushDyn(errVar)),
			fmt.Sprintf("    ::std::result::Result::Ok(%s) if %s < %s || %s > %s => { %s }", scVar, scVar, rustI64Lit(ty.Min), scVar, rustI64Lit(ty.Max), push("out_of_range")),
		}
		if captureVar != "" {
			lines = append(lines, fmt.Sprintf("    ::std::result::Result::Ok(%s) => { %s = %s; }", scVar, captureVar, scVar))
		} else {
			lines = append(lines, "    ::std::result::Result::Ok(_) => {}")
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
			subRef := fmt.Sprintf("(&(%s).%s)", varRef, reg.fieldRustIdent(&ty, rf.Name))
			lines = append(lines, rustTypeChecksDyn(subRef, subLabel, subDyn, subID, rf.Ty, "", reg, seq)...)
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
			elemLines := rustTypeChecksDyn(elVar, lblVar, true, subID, *ty.Elem, "", reg, seq)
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

// RustEmitOptions controls Rust target code generation options (Phase C3).
type RustEmitOptions struct {
	// When Serde is true, attach #[derive(::serde::Serialize, ::serde::Deserialize)] and field rename attributes to all public structs and enums.
	Serde bool
}

// EmitRust compiles a checked A-Lang AST into a zero-dependency (std-only, Rust 2021) .rs file.
func EmitRust(ast ProgramAst, sourceName string) string {
	return EmitRustWithOptions(ast, sourceName, RustEmitOptions{})
}

// EmitRustWithOptions compiles a Rust 2021 module with extended options such as --rust-serde.
func EmitRustWithOptions(ast ProgramAst, sourceName string, opts RustEmitOptions) string {
	serdeDerive := func(base string) string {
		if !opts.Serde {
			return base
		}
		return base[:len(base)-2] + ", ::serde::Serialize, ::serde::Deserialize)]"
	}
	rustFieldLine := func(origName, fieldIdent, rustTy string) string {
		if opts.Serde && fieldIdent != origName {
			return fmt.Sprintf("    #[serde(rename = %s)]\n    pub %s: %s,", rustStrLit(origName), fieldIdent, rustTy)
		}
		return fmt.Sprintf("    pub %s: %s,", fieldIdent, rustTy)
	}
	needDate := false
	needDateDiff := false
	needAdd := false
	needSub := false
	needMul := false
	needAbs := false
	needAt := false
	needDecimal := false
	needVecSumInt := false
	needVecSumDec := false
	needScaleMul := false
	needExpectedProb := false
	needDecay := false
	needConsensus := false
	needMakeOpinion := false
	needPromoteVerified := false
	needPromoteQuorum := false
	needWithDefaultAncestry := false
	needOpinion := usesOpinionAst(ast)

	reg := newRustAnonRegistry()
	if needOpinion {
		reg.usedTypes["AlangOpinion"] = true
	}
	if len(ast.Rules) > 0 || len(ast.Memories) > 0 {
		reg.usedTypes["RuleResult"] = true
	}

	// Reserve collision-free type prefixes for all units first (standard specs keep pure PascalCase)
	unitPrefix := map[string]string{}
	allocUnitPrefix := func(name string, suffixes []string) string {
		base := rustTypeIdent(name)
		cand := base
		conflict := func(p string) bool {
			for _, sf := range suffixes {
				if reg.usedTypes[p+sf] {
					return true
				}
			}
			return false
		}
		if conflict(cand) {
			for i := 2; ; i++ {
				cand = fmt.Sprintf("%s_%d", base, i)
				if !conflict(cand) {
					break
				}
			}
		}
		for _, sf := range suffixes {
			reg.usedTypes[cand+sf] = true
		}
		unitPrefix[name] = cand
		return cand
	}
	for _, r := range ast.Rules {
		allocUnitPrefix(r.Name, []string{"Input"})
	}
	for _, m := range ast.Memories {
		allocUnitPrefix(m.Name, []string{"Input"})
	}
	for _, tr := range ast.Transforms {
		allocUnitPrefix(tr.Name, []string{"Input", "Output", "Result"})
	}
	for _, fl := range ast.Flows {
		allocUnitPrefix(fl.Name, []string{"HistoryItem", "Context", "StepResult", "RuleInput", "Edge"})
	}

	namedRecs := resolveAstRecordTypes(ast)
	for _, rec := range namedRecs {
		reg.registerNamedRecord(rec)
	}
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
		if usesExprOp(e, map[string]bool{"+": true}) {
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
		if usesExprOp(e, map[string]bool{"opinion": true}) {
			needMakeOpinion = true
		}
		if usesExprOp(e, map[string]bool{"promote_verified": true}) {
			needPromoteVerified = true
		}
		if usesExprOp(e, map[string]bool{"promote_quorum": true}) {
			needPromoteQuorum = true
		}
		if exprHasKind(e, TyDecimal) {
			needDecimal = true
		}
	}

	for _, r := range ast.Rules {
		for _, f := range r.Resolved {
			scanField(f)
			if typeHasKind(f.Ty, TyOpinion) {
				needWithDefaultAncestry = true
			}
		}
		for _, req := range r.Requires {
			scanExpr(req.Expr)
		}
	}
	for _, m := range ast.Memories {
		for _, f := range m.Resolved {
			scanField(f)
			if typeHasKind(f.Ty, TyOpinion) {
				needWithDefaultAncestry = true
			}
		}
		for _, req := range m.Invariants {
			scanExpr(req.Expr)
		}
	}
	for _, tr := range ast.Transforms {
		for _, f := range tr.ResolvedInputs {
			scanField(f)
			if typeHasKind(f.Ty, TyOpinion) {
				needWithDefaultAncestry = true
			}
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
		for _, ens := range tr.Ensures {
			scanExpr(ens.Expr)
		}
	}

	modNote := ""
	if ast.Module != "" {
		modNote = " (module " + sanitizeCommentText(ast.Module) + ")"
	}
	out := []string{
		"// Code generated by alang. DO NOT EDIT.",
		"// Source: " + sanitizeCommentText(sourceName) + modNote,
		"#![allow(unused_parens, dead_code, unused_variables, unreachable_code)]",
		"",
	}

	if needDate {
		out = append(out,
			"fn parse_iso_date_days(v: &str) -> ::std::option::Option<i64> {",
			"    let b = v.as_bytes();",
			"    if b.len() != 10 || b[4] != b'-' || b[7] != b'-' {",
			"        return ::std::option::Option::None;",
			"    }",
			"    let parse_digits = |slice: &[u8]| -> ::std::option::Option<i64> {",
			"        let mut n: i64 = 0;",
			"        for &ch in slice {",
			"            if !ch.is_ascii_digit() {",
			"                return ::std::option::Option::None;",
			"            }",
			"            n = n * 10 + (ch - b'0') as i64;",
			"        }",
			"        ::std::option::Option::Some(n)",
			"    };",
			"    let y = parse_digits(&b[0..4])?;",
			"    let m = parse_digits(&b[5..7])?;",
			"    let d = parse_digits(&b[8..10])?;",
			"    if y < 1 || !(1..=12).contains(&m) {",
			"        return ::std::option::Option::None;",
			"    }",
			"    let is_leap = (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0);",
			"    let max_d = match m {",
			"        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,",
			"        4 | 6 | 9 | 11 => 30,",
			"        2 => if is_leap { 29 } else { 28 },",
			"        _ => return ::std::option::Option::None,",
			"    };",
			"    if d < 1 || d > max_d {",
			"        return ::std::option::Option::None;",
			"    }",
			"    let y_adj = if m <= 2 { y - 1 } else { y };",
			"    let era = if y_adj >= 0 { y_adj } else { y_adj - 399 } / 400;",
			"    let yoe = y_adj - era * 400;",
			"    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;",
			"    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;",
			"    ::std::option::Option::Some(era * 146097 + doe - 719468)",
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
			"        (::std::option::Option::Some(da), ::std::option::Option::Some(db)) => da - db,",
			"        _ => 0,",
			"    }",
			"}",
			"",
		)
	}
	if needAdd {
		out = append(out,
			"fn alang_add(a: i64, b: i64) -> ::std::result::Result<i64, &'static str> {",
			"    a.checked_add(b).ok_or(\"E_INT64_OVERFLOW\")",
			"}",
			"",
		)
	}
	out = append(out, rustTextHelpers(ast)...)
	if needSub {
		out = append(out,
			"fn alang_sub(a: i64, b: i64) -> ::std::result::Result<i64, &'static str> {",
			"    a.checked_sub(b).ok_or(\"E_INT64_OVERFLOW\")",
			"}",
			"",
		)
	}
	if needMul {
		out = append(out,
			"fn alang_mul(a: i64, b: i64) -> ::std::result::Result<i64, &'static str> {",
			"    a.checked_mul(b).ok_or(\"E_INT64_OVERFLOW\")",
			"}",
			"",
		)
	}
	if needAbs {
		out = append(out,
			"fn alang_abs(v: i64) -> ::std::result::Result<i64, &'static str> {",
			"    v.checked_abs().ok_or(\"E_INT64_OVERFLOW\")",
			"}",
			"",
		)
	}
	if needAt {
		out = append(out,
			"fn alang_at<T>(xs: &[T], idx: i64) -> ::std::result::Result<&T, &'static str> {",
			"    if idx < 0 {",
			"        return ::std::result::Result::Err(\"E_INDEX_OUT_OF_BOUNDS\");",
			"    }",
			"    match ::std::convert::TryInto::<usize>::try_into(idx) {",
			"        ::std::result::Result::Ok(u) if u < xs.len() => ::std::result::Result::Ok(&xs[u]),",
			"        _ => ::std::result::Result::Err(\"E_INDEX_OUT_OF_BOUNDS\"),",
			"    }",
			"}",
			"",
		)
	}
	if needVecSumInt {
		out = append(out,
			"fn alang_vec_sum_int(xs: &[i64]) -> ::std::result::Result<i64, &'static str> {",
			"    let mut acc: i64 = 0;",
			"    for &v in xs {",
			"        acc = acc.checked_add(v).ok_or(\"E_INT64_OVERFLOW\")?;",
			"    }",
			"    ::std::result::Result::Ok(acc)",
			"}",
			"",
		)
	}
	if needVecSumDec {
		out = append(out,
			"fn alang_vec_sum_dec(xs: &[f64], mult: f64) -> ::std::result::Result<i64, &'static str> {",
			"    let mut acc: i64 = 0;",
			"    for &v in xs {",
			"        let item = (v * mult).round() as i64;",
			"        acc = acc.checked_add(item).ok_or(\"E_INT64_OVERFLOW\")?;",
			"    }",
			"    ::std::result::Result::Ok(acc)",
			"}",
			"",
		)
	}
	if needDecimal {
		out = append(out,
			"fn to_decimal(value: f64, scale: u32) -> ::std::result::Result<i64, &'static str> {",
			"    if !value.is_finite() {",
			"        return ::std::result::Result::Err(\"not_number\");",
			"    }",
			"    let mult = 10_f64.powi(scale as i32);",
			"    let raw = value * mult;",
			"    let rounded = raw.round();",
			"    let tol = (raw.abs() * 1e-12_f64).max(1e-9_f64);",
			"    if !raw.is_finite() || (raw - rounded).abs() > tol {",
			"        return ::std::result::Result::Err(\"bad_precision\");",
			"    }",
			"    if rounded < -9223372036854775808.0_f64 || rounded >= 9223372036854775808.0_f64 {",
			"        return ::std::result::Result::Err(\"out_of_range\");",
			"    }",
			"    ::std::result::Result::Ok(rounded as i64)",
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
			"fn alang_scale_mul(val: i64, num: i64, denom: i64, mode: &str) -> ::std::result::Result<i64, &'static str> {",
			"    if denom <= 0 {",
			"        return ::std::result::Result::Err(\"E_INT64_OVERFLOW\");",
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
			"    if q < (i64::MIN as i128) || q > (i64::MAX as i128) {",
			"        return ::std::result::Result::Err(\"E_INT64_OVERFLOW\");",
			"    }",
			"    ::std::result::Result::Ok(q as i64)",
			"}",
			"",
		)
	}
	if needPromoteVerified {
		out = append(out,
			"fn alang_check_verified(guard: bool) -> ::std::result::Result<(), &'static str> {",
			"    if !guard {",
			"        return ::std::result::Result::Err(\"E_UNPROVEN_PROMOTION_GATE\");",
			"    }",
			"    ::std::result::Result::Ok(())",
			"}",
			"",
		)
	}
	if needPromoteQuorum {
		out = append(out,
			"fn alang_check_quorum(op: AlangOpinion, min_b: i64, max_u: i64) -> ::std::result::Result<(), &'static str> {",
			"    if op.b < min_b || op.u > max_u {",
			"        return ::std::result::Result::Err(\"E_UNPROVEN_PROMOTION_GATE\");",
			"    }",
			"    ::std::result::Result::Ok(())",
			"}",
			"",
		)
	}
	if needOpinion {
		ancLine := "    pub ancestry: u64,"
		if opts.Serde {
			ancLine = "    #[serde(default)]\n    pub ancestry: u64,"
		}
		out = append(out,
			serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::marker::Copy, ::std::cmp::Eq, ::std::default::Default)]"),
			"pub struct AlangOpinion {",
			"    pub b: i64,",
			"    pub d: i64,",
			"    pub u: i64,",
			"    pub a: i64,",
			ancLine,
			"}",
			"",
			"impl ::std::cmp::PartialEq for AlangOpinion {",
			"    fn eq(&self, other: &Self) -> bool {",
			"        self.b == other.b && self.d == other.d && self.u == other.u && self.a == other.a",
			"    }",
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
	if needWithDefaultAncestry {
		out = append(out,
			"fn alang_with_default_ancestry(mut o: AlangOpinion, slot: &mut usize) -> AlangOpinion {",
			"    let idx = *slot;",
			"    *slot = idx + 1;",
			"    if o.ancestry == 0 {",
			"        o.ancestry = 1u64 << (idx % 64);",
			"    }",
			"    o",
			"}",
			"",
		)
	}
	if needMakeOpinion {
		out = append(out,
			"fn alang_make_opinion(b: i64, d: i64, u: i64, a: i64) -> ::std::result::Result<AlangOpinion, &'static str> {",
			"    let o = AlangOpinion { b, d, u, a, ancestry: 0 };",
			"    if !is_valid_opinion(o) {",
			"        return ::std::result::Result::Err(\"E_OPINION_SIMPLEX\");",
			"    }",
			"    ::std::result::Result::Ok(o)",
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
			"fn alang_opinion_consensus(w1: AlangOpinion, w2: AlangOpinion) -> ::std::result::Result<AlangOpinion, &'static str> {",
			"    if w1.ancestry != 0 && w2.ancestry != 0 && (w1.ancestry & w2.ancestry) != 0 {",
			"        return ::std::result::Result::Err(\"E_EPISTEMIC_ECHO_CHAMBER\");",
			"    }",
			"    let anc = w1.ancestry | w2.ancestry;",
			"    if w1.u == 0 && w2.u == 0 {",
			"        let b = (w1.b + w2.b) / 2;",
			"        return ::std::result::Result::Ok(AlangOpinion { b, d: 1_000_000 - b, u: 0, a: (w1.a + w2.a) / 2, ancestry: anc });",
			"    }",
			"    let s: i128 = 1_000_000;",
			"    let (u1, u2) = (w1.u as i128, w2.u as i128);",
			"    let (b1, b2) = (w1.b as i128, w2.b as i128);",
			"    let (d1, d2) = (w1.d as i128, w2.d as i128);",
			"    let k = u1 * s + u2 * s - u1 * u2;",
			"    if k <= 0 {",
			"        let b = (w1.b + w2.b) / 2;",
			"        return ::std::result::Result::Ok(AlangOpinion { b, d: 1_000_000 - b, u: 0, a: (w1.a + w2.a) / 2, ancestry: anc });",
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
			"    ::std::result::Result::Ok(AlangOpinion { b: nb, d: nd, u: nu, a: (w1.a + w2.a) / 2, ancestry: anc })",
			"}",
			"",
		)
	}

	// Anonymous inline records (declared first in order of appearance)
	for _, rec := range reg.order {
		fm := reg.anonFields[rec.Name]
		out = append(out, serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq)]"), "pub struct "+rec.Name+" {")
		for _, f := range rec.Fields {
			out = append(out, rustFieldLine(f.Name, fm[f.Name], reg.rustType(f.Ty)))
		}
		out = append(out, "}", "")
	}
	// Named records
	for _, rec := range namedRecs {
		fm := reg.recordFields[rec.Name]
		out = append(out, serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq)]"), "pub struct "+reg.recordRustName(rec.Name)+" {")
		for _, f := range rec.Fields {
			out = append(out, rustFieldLine(f.Name, fm[f.Name], reg.rustType(f.Ty)))
		}
		out = append(out, "}", "")
	}

	if len(ast.Rules) > 0 || len(ast.Memories) > 0 {
		out = append(out,
			serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq, ::std::cmp::Eq)]"),
			"pub struct RuleResult {",
			"    pub ok: bool,",
			"    pub errors: ::std::vec::Vec<::std::string::String>,",
			"}", "",
			"impl RuleResult {",
			"    pub fn into_result(self) -> ::std::result::Result<(), ::std::vec::Vec<::std::string::String>> {",
			"        if self.ok {",
			"            ::std::result::Result::Ok(())",
			"        } else {",
			"            ::std::result::Result::Err(self.errors)",
			"        }",
			"    }",
			"}",
		)
	}

	emitRustClause := func(indent string, clause RequireClause, bound, boundRef, inFields map[string]string, seq *int) {
		if exprCanRuntimeFail(clause.Expr) {
			exprRs := rustExprModeCtx(clause.Expr, bound, boundRef, inFields, seq, true, reg, false)
			out = append(out,
				indent+"match (|| -> ::std::result::Result<bool, &'static str> { ::std::result::Result::Ok("+exprRs+") })() {",
				indent+"    ::std::result::Result::Ok(true) => {}",
				indent+"    ::std::result::Result::Ok(false) => { errors.push(::std::string::String::from("+rustStrLit(clause.Code)+")); }",
				indent+"    ::std::result::Result::Err(_ec) => { errors.push(::std::string::String::from(_ec)); }",
				indent+"}",
			)
		} else {
			exprRs := rustExprModeCtx(clause.Expr, bound, boundRef, inFields, seq, false, reg, false)
			out = append(out, indent+"if !("+exprRs+") { errors.push(::std::string::String::from("+rustStrLit(clause.Code)+")); }")
		}
	}

	emitRustCheckUnit := func(kind, name string, resolved []ResolvedField, clauses []RequireClause) {
		P := unitPrefix[name]
		inFields := rustFieldIdentMap(resolved)
		out = append(out, "", "// ---------- "+kind+" "+sanitizeCommentText(name)+" ----------",
			serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq)]"),
			"pub struct "+P+"Input {")
		for _, f := range resolved {
			out = append(out, rustFieldLine(f.Name, inFields[f.Name], reg.rustType(f.Ty)))
		}
		out = append(out, "}", "",
			"pub fn check_"+sanitizeCodeIdent(name)+"(input: &"+P+"Input) -> RuleResult {",
			"    let mut errors: ::std::vec::Vec<::std::string::String> = ::std::vec::Vec::new();")
		for _, f := range resolved {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "    let mut _dec_"+f.Name+": i64 = 0;")
			}
		}
		seq := 0
		for _, f := range resolved {
			capVar := ""
			if f.Ty.Kind == TyDecimal {
				capVar = "_dec_" + f.Name
			}
			for _, l := range rustTypeChecksDyn("(&input."+inFields[f.Name]+")", f.Name, false, f.Name, f.Ty, capVar, reg, &seq) {
				out = append(out, "    "+l)
			}
		}
		out = append(out, "    if !errors.is_empty() { return RuleResult { ok: false, errors }; }")
		baseBound := map[string]string{}
		baseBoundRef := map[string]string{}
		hasOpInput := false
		for _, f := range resolved {
			if typeHasKind(f.Ty, TyOpinion) {
				if !hasOpInput {
					out = append(out, "    let mut _op_slot: usize = 0;")
					hasOpInput = true
				}
				normVar := "_op_" + f.Name
				out = append(out, "    let "+normVar+" = "+rustNormAncestryExpr("(&input."+inFields[f.Name]+")", f.Ty, reg, &seq)+";")
				if rustTypeIsCopy(&f.Ty) {
					baseBound[f.Name] = normVar
					baseBoundRef[f.Name] = normVar
				} else {
					baseBound[f.Name] = normVar + ".clone()"
					baseBoundRef[f.Name] = "(&" + normVar + ")"
				}
			}
		}
		for _, req := range clauses {
			emitRustClause("    ", req, baseBound, baseBoundRef, inFields, &seq)
		}
		out = append(out,
			"    if !errors.is_empty() { return RuleResult { ok: false, errors }; }",
			"    RuleResult { ok: true, errors: ::std::vec::Vec::new() }",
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
		P := unitPrefix[tr.Name]
		inFields := rustFieldIdentMap(tr.ResolvedInputs)
		outFields := rustFieldIdentMap(tr.ResolvedOutputs)
		emitsCanFail := false
		for _, em := range tr.Emits {
			if exprCanRuntimeFail(em.Expr) {
				emitsCanFail = true
				break
			}
		}
		out = append(out, "", "// ---------- transform "+sanitizeCommentText(tr.Name)+" ----------",
			serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq)]"),
			"pub struct "+P+"Input {")
		for _, f := range tr.ResolvedInputs {
			out = append(out, rustFieldLine(f.Name, inFields[f.Name], reg.rustType(f.Ty)))
		}
		out = append(out, "}", "",
			serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq)]"),
			"pub struct "+P+"Output {")
		for _, f := range tr.ResolvedOutputs {
			out = append(out, rustFieldLine(f.Name, outFields[f.Name], reg.rustType(f.Ty)))
		}
		out = append(out, "}", "",
			serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq)]"),
			"pub struct "+P+"Result {",
			"    pub ok: bool,",
			"    pub value: ::std::option::Option<"+P+"Output>,",
			"    pub errors: ::std::vec::Vec<::std::string::String>,",
			"}", "",
			"impl "+P+"Result {",
			"    pub fn into_result(self) -> ::std::result::Result<"+P+"Output, ::std::vec::Vec<::std::string::String>> {",
			"        if self.ok {",
			"            match self.value {",
			"                ::std::option::Option::Some(v) => ::std::result::Result::Ok(v),",
			"                ::std::option::Option::None => ::std::result::Result::Err(self.errors),",
			"            }",
			"        } else {",
			"            ::std::result::Result::Err(self.errors)",
			"        }",
			"    }",
			"}", "",
			"pub fn transform_"+sanitizeCodeIdent(tr.Name)+"(input: &"+P+"Input) -> "+P+"Result {",
			"    let mut errors: ::std::vec::Vec<::std::string::String> = ::std::vec::Vec::new();")
		for _, f := range tr.ResolvedInputs {
			if f.Ty.Kind == TyDecimal {
				out = append(out, "    let mut _dec_"+f.Name+": i64 = 0;")
			}
		}
		seq := 0
		for _, f := range tr.ResolvedInputs {
			capVar := ""
			if f.Ty.Kind == TyDecimal {
				capVar = "_dec_" + f.Name
			}
			for _, l := range rustTypeChecksDyn("(&input."+inFields[f.Name]+")", f.Name, false, f.Name, f.Ty, capVar, reg, &seq) {
				out = append(out, "    "+l)
			}
		}
		out = append(out, "    if !errors.is_empty() { return "+P+"Result { ok: false, value: ::std::option::Option::None, errors }; }")

		baseBound := map[string]string{}
		baseBoundRef := map[string]string{}
		hasOpInput := false
		for _, f := range tr.ResolvedInputs {
			if typeHasKind(f.Ty, TyOpinion) {
				if !hasOpInput {
					out = append(out, "    let mut _op_slot: usize = 0;")
					hasOpInput = true
				}
				normVar := "_op_" + f.Name
				out = append(out, "    let "+normVar+" = "+rustNormAncestryExpr("(&input."+inFields[f.Name]+")", f.Ty, reg, &seq)+";")
				if rustTypeIsCopy(&f.Ty) {
					baseBound[f.Name] = normVar
					baseBoundRef[f.Name] = normVar
				} else {
					baseBound[f.Name] = normVar + ".clone()"
					baseBoundRef[f.Name] = "(&" + normVar + ")"
				}
			}
		}
		for _, req := range tr.Requires {
			emitRustClause("    ", req, baseBound, baseBoundRef, inFields, &seq)
		}
		out = append(out, "    if !errors.is_empty() { return "+P+"Result { ok: false, value: ::std::option::Option::None, errors }; }")

		outTypes := map[string]RType{}
		for _, f := range tr.ResolvedOutputs {
			outTypes[f.Name] = f.Ty
		}
		hasEnsures := len(tr.Ensures) > 0
		emittedDecFields := map[string]bool{}
		if emitsCanFail {
			if hasEnsures {
				for _, f := range tr.ResolvedOutputs {
					if f.Ty.Kind == TyDecimal {
						out = append(out, "    let mut _ens_dec_"+f.Name+": i64 = 0;")
					}
				}
			}
			out = append(out, "    let _emit_res: ::std::result::Result<"+P+"Output, &'static str> = (|| {")
			for _, em := range tr.Emits {
				if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
					emittedDecFields[em.Field] = true
					body := rustExprModeCtx(em.Expr, baseBound, baseBoundRef, inFields, &seq, true, reg, false)
					out = append(out,
						fmt.Sprintf("        let _out_dec_%s: i64 = %s;", em.Field, body),
						fmt.Sprintf("        if _out_dec_%s < %s || _out_dec_%s > %s { errors.push(::std::string::String::from(%s)); }",
							em.Field, rustI64Lit(oTy.Min), em.Field, rustI64Lit(oTy.Max), rustStrLit("output:"+em.Field+":out_of_range")),
					)
					if hasEnsures {
						out = append(out, fmt.Sprintf("        _ens_dec_%s = _out_dec_%s;", em.Field, em.Field))
					}
				}
			}
			out = append(out, "        let val = "+P+"Output {")
			for _, em := range tr.Emits {
				if emittedDecFields[em.Field] {
					oTy := outTypes[em.Field]
					out = append(out, fmt.Sprintf("            %s: from_decimal(_out_dec_%s, %d),", outFields[em.Field], em.Field, oTy.Scale))
					continue
				}
				body := rustExprModeCtx(em.Expr, baseBound, baseBoundRef, inFields, &seq, true, reg, false)
				out = append(out, "            "+outFields[em.Field]+": "+body+",")
			}
			out = append(out,
				"        };",
				"        ::std::result::Result::Ok(val)",
				"    })();",
				"    let val = match _emit_res {",
				"        ::std::result::Result::Err(_ec) => return "+P+"Result { ok: false, value: ::std::option::Option::None, errors: ::std::vec![::std::string::String::from(_ec)] },",
				"        ::std::result::Result::Ok(v) => v,",
				"    };",
			)
		} else {
			for _, em := range tr.Emits {
				if oTy, ok := outTypes[em.Field]; ok && oTy.Kind == TyDecimal {
					emittedDecFields[em.Field] = true
					body := rustExprModeCtx(em.Expr, baseBound, baseBoundRef, inFields, &seq, false, reg, false)
					out = append(out,
						fmt.Sprintf("    let _out_dec_%s: i64 = %s;", em.Field, body),
						fmt.Sprintf("    if _out_dec_%s < %s || _out_dec_%s > %s { errors.push(::std::string::String::from(%s)); }",
							em.Field, rustI64Lit(oTy.Min), em.Field, rustI64Lit(oTy.Max), rustStrLit("output:"+em.Field+":out_of_range")),
					)
				}
			}
			out = append(out, "    let val = "+P+"Output {")
			for _, em := range tr.Emits {
				if emittedDecFields[em.Field] {
					oTy := outTypes[em.Field]
					out = append(out, fmt.Sprintf("        %s: from_decimal(_out_dec_%s, %d),", outFields[em.Field], em.Field, oTy.Scale))
					continue
				}
				body := rustExprModeCtx(em.Expr, baseBound, baseBoundRef, inFields, &seq, false, reg, false)
				out = append(out, "        "+outFields[em.Field]+": "+body+",")
			}
			out = append(out, "    };")
		}
		for _, f := range tr.ResolvedOutputs {
			if emittedDecFields[f.Name] {
				continue
			}
			outCapVar := ""
			if hasEnsures && f.Ty.Kind == TyDecimal {
				if emitsCanFail {
					outCapVar = "_ens_dec_" + f.Name
				} else {
					out = append(out, "    let mut _out_dec_"+f.Name+": i64 = 0;")
					outCapVar = "_out_dec_" + f.Name
				}
			}
			for _, l := range rustTypeChecksDyn("(&val."+outFields[f.Name]+")", "output:"+f.Name, false, "out_"+f.Name, f.Ty, outCapVar, reg, &seq) {
				out = append(out, "    "+l)
			}
		}
		if hasEnsures {
			out = append(out, "    if !errors.is_empty() { return "+P+"Result { ok: false, value: ::std::option::Option::None, errors }; }")
			ensBound := make(map[string]string, len(baseBound)+len(tr.ResolvedOutputs))
			ensBoundRef := make(map[string]string, len(baseBoundRef)+len(tr.ResolvedOutputs))
			for k, v := range baseBound {
				ensBound[k] = v
			}
			for k, v := range baseBoundRef {
				ensBoundRef[k] = v
			}
			for _, f := range tr.ResolvedOutputs {
				if f.Ty.Kind == TyDecimal {
					if emitsCanFail {
						ensBound[f.Name] = "_ens_dec_" + f.Name
					} else {
						ensBound[f.Name] = "_out_dec_" + f.Name
					}
					delete(ensBoundRef, f.Name)
				} else if rustTypeIsCopy(&f.Ty) {
					ensBound[f.Name] = "val." + outFields[f.Name]
					ensBoundRef[f.Name] = "val." + outFields[f.Name]
				} else {
					ensBound[f.Name] = "val." + outFields[f.Name] + ".clone()"
					ensBoundRef[f.Name] = "(&val." + outFields[f.Name] + ")"
				}
			}
			for _, ens := range tr.Ensures {
				emitRustClause("    ", ens, ensBound, ensBoundRef, inFields, &seq)
			}
		}
		out = append(out,
			"    if !errors.is_empty() { return "+P+"Result { ok: false, value: ::std::option::Option::None, errors }; }",
			"    "+P+"Result { ok: true, value: ::std::option::Option::Some(val), errors: ::std::vec::Vec::new() }",
			"}",
		)
	}

	ruleKind := map[string]string{}
	ruleType := map[string]string{}
	for _, r := range ast.Rules {
		ruleKind[r.Name] = "rule"
		ruleType[r.Name] = unitPrefix[r.Name]
	}
	for _, m := range ast.Memories {
		ruleKind[m.Name] = "memory"
		ruleType[m.Name] = unitPrefix[m.Name]
	}
	for _, t := range ast.Transforms {
		ruleKind[t.Name] = "transform"
		ruleType[t.Name] = unitPrefix[t.Name]
	}

	for _, flow := range ast.Flows {
		P := unitPrefix[flow.Name]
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

		out = append(out, "", "// ---------- flow "+sanitizeCommentText(flow.Name)+" ----------",
			serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq, ::std::cmp::Eq)]"),
			"pub struct "+P+"HistoryItem {",
			"    pub from: ::std::string::String,",
			"    pub to: ::std::string::String,",
			"    pub action: ::std::string::String,",
			"    pub effects: ::std::vec::Vec<::std::string::String>,",
			"}", "",
			serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq, ::std::cmp::Eq)]"),
			"pub struct "+P+"Context {",
			"    pub state: ::std::string::String,",
			"    pub passed_gates: ::std::vec::Vec<::std::string::String>,",
			"    pub passed_rules: ::std::vec::Vec<::std::string::String>,",
			"    pub loop_counts: ::std::collections::BTreeMap<::std::string::String, i64>,",
			"    pub history: ::std::vec::Vec<"+P+"HistoryItem>,",
			"}", "",
			serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq, ::std::cmp::Eq)]"),
			"pub struct "+P+"StepResult {",
			"    pub ok: bool,",
			"    pub ctx: ::std::option::Option<"+P+"Context>,",
			"    pub effects: ::std::vec::Vec<::std::string::String>,",
			"    pub error: ::std::option::Option<::std::string::String>,",
			"    pub rule_errors: ::std::vec::Vec<::std::string::String>,",
			"}", "",
			"impl "+P+"StepResult {",
			"    pub fn into_result(self) -> ::std::result::Result<("+P+"Context, ::std::vec::Vec<::std::string::String>), (::std::string::String, ::std::vec::Vec<::std::string::String>)> {",
			"        if self.ok {",
			"            match self.ctx {",
			"                ::std::option::Option::Some(c) => ::std::result::Result::Ok((c, self.effects)),",
			"                ::std::option::Option::None => ::std::result::Result::Err((self.error.unwrap_or_else(|| ::std::string::String::from(\"missing_context\")), self.rule_errors)),",
			"            }",
			"        } else {",
			"            ::std::result::Result::Err((self.error.unwrap_or_else(|| ::std::string::String::from(\"step_failed\")), self.rule_errors))",
			"        }",
			"    }",
			"}", "",
			serdeDerive("#[derive(::std::fmt::Debug, ::std::clone::Clone, ::std::cmp::PartialEq)]"),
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
			"    max_loops: ::std::option::Option<i64>,",
			"}", "",
			"const ALANG_"+U+"_EDGES: &["+P+"Edge] = &[")
		for _, e := range flow.Edges {
			maxOpt := "::std::option::Option::None"
			if e.MaxLoops != nil {
				maxOpt = "::std::option::Option::Some(" + strconv.FormatInt(*e.MaxLoops, 10) + ")"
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
				"fn alang_"+safeFlow+"_budget(_name: &str) -> ::std::option::Option<i64> {",
				"    ::std::option::Option::None",
				"}", "",
			)
		} else {
			out = append(out,
				"fn alang_"+safeFlow+"_budget(name: &str) -> ::std::option::Option<i64> {",
				"    match name {")
			for _, b := range flow.Budgets {
				out = append(out, fmt.Sprintf("        %s => ::std::option::Option::Some(%d),", rustStrLit(b.Name), b.Limit))
			}
			out = append(out, "        _ => ::std::option::Option::None,", "    }", "}", "")
		}

		// Gate principals helper (sorted keys for deterministic output)
		if len(flow.GatePrincipals) == 0 {
			out = append(out,
				"fn alang_"+safeFlow+"_gate_principal(_gate: &str) -> &'static str {",
				"    \"any\"",
				"}", "",
			)
		} else {
			gpKeys := make([]string, 0, len(flow.GatePrincipals))
			for g := range flow.GatePrincipals {
				gpKeys = append(gpKeys, g)
			}
			sort.Strings(gpKeys)
			out = append(out,
				"fn alang_"+safeFlow+"_gate_principal(gate: &str) -> &'static str {",
				"    match gate {")
			for _, g := range gpKeys {
				out = append(out, fmt.Sprintf("        %s => %s,", rustStrLit(g), rustStrLit(flow.GatePrincipals[g])))
			}
			out = append(out, "        _ => \"any\",", "    }", "}", "")
		}

		// Effect gates helper (sorted keys for deterministic output)
		gatesByEff := map[string][]string{}
		for _, rg := range flow.RequireGates {
			gatesByEff[rg.Effect] = append(gatesByEff[rg.Effect], rg.Gate)
		}
		if len(gatesByEff) == 0 {
			out = append(out,
				"fn alang_"+safeFlow+"_effect_gates(_eff: &str) -> &'static [&'static str] {",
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
				"fn alang_"+safeFlow+"_effect_gates(eff: &str) -> &'static [&'static str] {",
				"    match eff {")
			for _, k := range effKeys {
				out = append(out, fmt.Sprintf("        %s => %s,", rustStrLit(k), rustStaticStrSlice(gatesByEff[k])))
			}
			out = append(out, "        _ => &[],", "    }", "}", "")
		}

		// Effect rules helper (sorted keys for deterministic output)
		rulesByEff := map[string][]string{}
		for _, rr := range flow.RequireRules {
			rulesByEff[rr.Effect] = append(rulesByEff[rr.Effect], rr.Rule)
		}
		if len(rulesByEff) == 0 {
			out = append(out,
				"fn alang_"+safeFlow+"_effect_rules(_eff: &str) -> &'static [&'static str] {",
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
				"fn alang_"+safeFlow+"_effect_rules(eff: &str) -> &'static [&'static str] {",
				"    match eff {")
			for _, k := range effKeys {
				out = append(out, fmt.Sprintf("        %s => %s,", rustStrLit(k), rustStaticStrSlice(rulesByEff[k])))
			}
			out = append(out, "        _ => &[],", "    }", "}", "")
		}

		// Rule dispatcher helper
		if len(usedRules) == 0 {
			out = append(out,
				"fn alang_"+safeFlow+"_check_rule(_rn: &str, _raw: &"+P+"RuleInput) -> (bool, ::std::vec::Vec<::std::string::String>) {",
				"    (false, ::std::vec![::std::string::String::from(\"missing_rule_input\")])",
				"}", "",
			)
		} else {
			out = append(out,
				"fn alang_"+safeFlow+"_check_rule(rn: &str, raw: &"+P+"RuleInput) -> (bool, ::std::vec::Vec<::std::string::String>) {",
				"    match (rn, raw) {")
			for _, rn := range usedRules {
				k := ruleKind[rn]
				rt := ruleType[rn]
				safeRn := sanitizeCodeIdent(rn)
				if k == "rule" || k == "memory" {
					out = append(out,
						fmt.Sprintf("        (%s, %sRuleInput::%s(inp)) => {", rustStrLit(rn), P, rt),
						"            let r = check_"+safeRn+"(inp);",
						"            (r.ok, r.errors)",
						"        }",
					)
				} else if k == "transform" {
					out = append(out,
						fmt.Sprintf("        (%s, %sRuleInput::%s(inp)) => {", rustStrLit(rn), P, rt),
						"            let r = transform_"+safeRn+"(inp);",
						"            (r.ok, r.errors)",
						"        }",
					)
				}
			}
			out = append(out,
				"        _ => (false, ::std::vec![::std::string::String::from(\"invalid_rule_input_type\")]),",
				"    }",
				"}", "",
			)
		}

		// Create & Step functions
		out = append(out,
			"pub fn create_"+safeFlow+"() -> "+P+"Context {",
			"    "+P+"Context {",
			"        state: ::std::string::String::from("+rustStrLit(flow.Start)+"),",
			"        passed_gates: ::std::vec::Vec::new(),",
			"        passed_rules: ::std::vec::Vec::new(),",
			"        loop_counts: ::std::collections::BTreeMap::new(),",
			"        history: ::std::vec::Vec::new(),",
			"    }",
			"}", "",
			"pub fn step_"+safeFlow+"(ctx: &"+P+"Context, action: &str, rule_inputs: &::std::collections::BTreeMap<::std::string::String, "+P+"RuleInput>) -> "+P+"StepResult {",
			"    step_"+safeFlow+"_with_principal(ctx, action, rule_inputs, \"agent\", ::std::option::Option::None)",
			"}", "",
			"pub fn step_"+safeFlow+"_with_principal(",
			"    ctx: &"+P+"Context,",
			"    action: &str,",
			"    rule_inputs: &::std::collections::BTreeMap<::std::string::String, "+P+"RuleInput>,",
			"    principal: &str,",
			"    authorize_gate: ::std::option::Option<&dyn ::std::ops::Fn(&str, &str) -> bool>,",
			") -> "+P+"StepResult {",
			"    let edge = match ALANG_"+U+"_EDGES.iter().find(|e| e.from == ctx.state.as_str() && e.action == action) {",
			"        ::std::option::Option::Some(e) => e,",
			"        ::std::option::Option::None => return "+P+"StepResult { ok: false, ctx: ::std::option::Option::None, effects: ::std::vec::Vec::new(), error: ::std::option::Option::Some(::std::string::String::from(\"illegal_transition\")), rule_errors: ::std::vec::Vec::new() },",
			"    };",
			"    let key = format!(\"{}->{}:{}\", edge.from, edge.to, edge.action);",
			"    let used = *ctx.loop_counts.get(&key).unwrap_or(&0);",
			"    if let ::std::option::Option::Some(max_loops) = edge.max_loops {",
			"        if used >= max_loops {",
			"            return "+P+"StepResult { ok: false, ctx: ::std::option::Option::None, effects: ::std::vec::Vec::new(), error: ::std::option::Option::Some(::std::string::String::from(\"loop_limit_exceeded\")), rule_errors: ::std::vec::Vec::new() };",
			"        }",
			"    }",
			"    for &b in edge.uses_budgets {",
			"        let b_key = format!(\"budget:{}\", b);",
			"        let b_used = *ctx.loop_counts.get(&b_key).unwrap_or(&0);",
			"        if b_used >= alang_"+safeFlow+"_budget(b).unwrap_or(0) {",
			"            return "+P+"StepResult { ok: false, ctx: ::std::option::Option::None, effects: ::std::vec::Vec::new(), error: ::std::option::Option::Some(::std::string::String::from(\"loop_limit_exceeded\")), rule_errors: ::std::vec::Vec::new() };",
			"        }",
			"    }",
			"    let caller_principal_raw = principal.trim().to_ascii_lowercase();",
			"    let caller_principal = if caller_principal_raw.is_empty() { \"agent\" } else { caller_principal_raw.as_str() };",
			"    for &gate in edge.passes {",
			"        let req_p = alang_"+safeFlow+"_gate_principal(gate);",
			"        if !req_p.is_empty() && req_p != \"any\" {",
			"            let allowed = match authorize_gate {",
			"                ::std::option::Option::Some(f) => f(gate, req_p),",
			"                ::std::option::Option::None => caller_principal == req_p,",
			"            };",
			"            if !allowed {",
			"                return "+P+"StepResult { ok: false, ctx: ::std::option::Option::None, effects: ::std::vec::Vec::new(), error: ::std::option::Option::Some(format!(\"principal_forbidden:{}:requires_{}\", gate, req_p)), rule_errors: ::std::vec::Vec::new() };",
			"            }",
			"        }",
			"    }",
			"    for &rn in edge.requires_rules {",
			"        match rule_inputs.get(rn) {",
			"            ::std::option::Option::None => return "+P+"StepResult { ok: false, ctx: ::std::option::Option::None, effects: ::std::vec::Vec::new(), error: ::std::option::Option::Some(format!(\"rule_failed:{}\", rn)), rule_errors: ::std::vec![::std::string::String::from(\"missing_rule_input\")] },",
			"            ::std::option::Option::Some(raw) => {",
			"                let (r_ok, r_errs) = alang_"+safeFlow+"_check_rule(rn, raw);",
			"                if !r_ok {",
			"                    return "+P+"StepResult { ok: false, ctx: ::std::option::Option::None, effects: ::std::vec::Vec::new(), error: ::std::option::Option::Some(format!(\"rule_failed:{}\", rn)), rule_errors: r_errs };",
			"                }",
			"            }",
			"        }",
			"    }",
			"    let mut gates: ::std::vec::Vec<::std::string::String> = ctx.passed_gates.iter().filter(|g| !edge.clears_gates.iter().any(|&c| c == g.as_str())).cloned().collect();",
			"    for &g in edge.passes {",
			"        if !gates.iter().any(|x| x.as_str() == g) {",
			"            gates.push(::std::string::String::from(g));",
			"        }",
			"    }",
			"    let mut rules: ::std::vec::Vec<::std::string::String> = ctx.passed_rules.iter().filter(|rn| !edge.clears_rules.iter().any(|&c| c == rn.as_str())).cloned().collect();",
			"    for &rn in edge.requires_rules {",
			"        if !rules.iter().any(|x| x.as_str() == rn) {",
			"            rules.push(::std::string::String::from(rn));",
			"        }",
			"    }",
			"    for &eff in edge.effects {",
			"        for &g in alang_"+safeFlow+"_effect_gates(eff) {",
			"            if !gates.iter().any(|x| x.as_str() == g) {",
			"                return "+P+"StepResult { ok: false, ctx: ::std::option::Option::None, effects: ::std::vec::Vec::new(), error: ::std::option::Option::Some(format!(\"gate_missing:{}\", g)), rule_errors: ::std::vec::Vec::new() };",
			"            }",
			"        }",
			"        for &rn in alang_"+safeFlow+"_effect_rules(eff) {",
			"            if !rules.iter().any(|x| x.as_str() == rn) {",
			"                return "+P+"StepResult { ok: false, ctx: ::std::option::Option::None, effects: ::std::vec::Vec::new(), error: ::std::option::Option::Some(format!(\"rule_missing:{}\", rn)), rule_errors: ::std::vec::Vec::new() };",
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
			"        from: ::std::string::String::from(edge.from),",
			"        to: ::std::string::String::from(edge.to),",
			"        action: ::std::string::String::from(edge.action),",
			"        effects: edge.effects.iter().map(|s| ::std::string::String::from(*s)).collect(),",
			"    });",
			"    let effects_out: ::std::vec::Vec<::std::string::String> = edge.effects.iter().map(|s| ::std::string::String::from(*s)).collect();",
			"    "+P+"StepResult {",
			"        ok: true,",
			"        ctx: ::std::option::Option::Some("+P+"Context { state: ::std::string::String::from(edge.to), passed_gates: gates, passed_rules: rules, loop_counts: next_loops, history: hist }),",
			"        effects: effects_out,",
			"        error: ::std::option::Option::None,",
			"        rule_errors: ::std::vec::Vec::new(),",
			"    }",
			"}",
		)
	}

	out = append(out, "")
	return strings.Join(out, "\n")
}
