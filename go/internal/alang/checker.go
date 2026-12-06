package alang

import (
	"fmt"
	"math"
	"math/big"
	"regexp"
	"slices"
	"strings"
	"unicode/utf8"
)

var (
	reIdent    = regexp.MustCompile(`^[a-z][a-z0-9_]*$`)
	reTypeName = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)
)

var reservedTypes = map[string]bool{"int": true, "decimal": true, "str": true, "bool": true, "date": true, "enum": true}
var reservedWords = map[string]bool{
	"true": true, "false": true, "and": true, "or": true, "not": true, "implies": true,
	"len": true, "date": true, "date_diff": true, "in": true, "min": true, "max": true, "abs": true,
	"trim": true, "upper": true, "lower": true, "if": true,
	"int": true, "str": true, "bool": true, "enum": true, "let": true, "ite": true,
	"distinct": true, "assert": true,
}

type typeCtx struct {
	decls    map[string]TypeDecl
	cache    map[string]*RType
	visiting map[string]bool
	diags    *[]Diagnostic
}

type checkEnv struct {
	types map[string]RType
	bad   map[string]bool
}

func typeLabel(t RType) string {
	switch t.Kind {
	case TyDecimal:
		return fmt.Sprintf("decimal(scale=%d)", t.Scale)
	case TyEnum:
		if t.Name != "" {
			return "enum " + t.Name
		}
		return "enum"
	case TyStrLit:
		return `字串字面量 "` + t.Lit + `"`
	case TyDecLit:
		return "小數字面量 " + t.Lit
	default:
		return string(t.Kind)
	}
}

var maxDecimalScaled = big.NewInt(10_000_000_000)
var minDecimalScaled = big.NewInt(-10_000_000_000)

func fracLength(raw string) int {
	dot := strings.IndexByte(raw, '.')
	if dot < 0 {
		return 0
	}
	return len(raw) - dot - 1
}

func scaleDecimalRaw(raw string, scale int) (int64, string) {
	neg := strings.HasPrefix(raw, "-")
	body := raw
	if neg {
		body = raw[1:]
	}
	intPart, fracPart, _ := strings.Cut(body, ".")
	if intPart == "" {
		intPart = "0"
	}
	if len(fracPart) > scale {
		return 0, "precision"
	}
	digits := intPart + fracPart + strings.Repeat("0", scale-len(fracPart))
	if neg {
		digits = "-" + digits
	}
	v, ok := new(big.Int).SetString(digits, 10)
	if !ok || v.Cmp(minDecimalScaled) < 0 || v.Cmp(maxDecimalScaled) > 0 {
		return 0, "range"
	}
	return v.Int64(), ""
}

func resolveSpec(spec TypeSpec, name string, span Span, unit string, diags *[]Diagnostic) *RType {
	switch spec.Kind {
	case TyInt:
		if spec.Min > spec.Max {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(int %d %d) 最小值大於最大值", spec.Min, spec.Max), "", "error", nil))
			return nil
		}
		return &RType{Kind: TyInt, Min: spec.Min, Max: spec.Max}
	case TyDecimal:
		if spec.Scale < 1 || spec.Scale > 6 {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, "(decimal ...) 小數位數 scale 必須是 1 到 6 的整數", "", "error", nil))
			return nil
		}
		minVal, minErr := scaleDecimalRaw(spec.MinRaw, spec.Scale)
		maxVal, maxErr := scaleDecimalRaw(spec.MaxRaw, spec.Scale)
		if minErr != "" || maxErr != "" {
			badPrec := minErr == "precision" || maxErr == "precision"
			code := "E_TYPE_RANGE"
			msg := "(decimal ...) 上下界換算後超出安全範圍（±10^10）"
			if badPrec {
				code = "E_DECIMAL_PRECISION"
				msg = fmt.Sprintf("(decimal ...) 上下界的小數位數超過 scale %d", spec.Scale)
			}
			*diags = append(*diags, makeDiag(code, unit, span, msg, "", "error", nil))
			return nil
		}
		if minVal > maxVal {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(decimal %s %s %d) 最小值大於最大值", spec.MinRaw, spec.MaxRaw, spec.Scale), "", "error", nil))
			return nil
		}
		return &RType{Kind: TyDecimal, Min: minVal, Max: maxVal, Scale: spec.Scale}
	case TyStr:
		if spec.Min < 0 || spec.Min > spec.Max {
			*diags = append(*diags, makeDiag("E_TYPE_RANGE", unit, span, fmt.Sprintf("(str %d %d) 長度範圍不合法（需 0 <= 最小 <= 最大）", spec.Min, spec.Max), "", "error", nil))
			return nil
		}
		return &RType{Kind: TyStr, Min: spec.Min, Max: spec.Max}
	case TyBool:
		return &RType{Kind: TyBool}
	case TyDate:
		return &RType{Kind: TyDate}
	case TyEnum:
		if len(spec.Values) == 0 {
			*diags = append(*diags, makeDiag("E_TYPE_ENUM", unit, span, "enum 不能是空的", "", "error", nil))
			return nil
		}
		seen := map[string]bool{}
		for _, v := range spec.Values {
			if seen[v] {
				*diags = append(*diags, makeDiag("E_TYPE_ENUM", unit, span, "enum 成員不可重複", "", "error", nil))
				return nil
			}
			seen[v] = true
		}
		return &RType{Kind: TyEnum, Values: spec.Values, Name: name}
	}
	return nil
}

func resolveNamed(name string, span Span, unit string, ctx *typeCtx) *RType {
	if cached, ok := ctx.cache[name]; ok {
		return cached
	}
	decl, ok := ctx.decls[name]
	if !ok {
		*ctx.diags = append(*ctx.diags, makeDiag("E_UNKNOWN_TYPE", unit, span, "未宣告的型別 "+name, "先用 (type "+name+" ...) 宣告，或直接寫內嵌型別", "error", nil))
		return nil
	}
	if ctx.visiting[name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_TYPE_CYCLE", unit, decl.Span, "型別 "+name+" 循環引用", "", "error", nil))
		return nil
	}
	ctx.visiting[name] = true
	res := resolveRef(decl.Ref, name, decl.Name, ctx)
	delete(ctx.visiting, name)
	ctx.cache[name] = res
	return res
}

func resolveRef(ref TypeRef, enumName, unit string, ctx *typeCtx) *RType {
	if ref.IsNamed {
		return resolveNamed(ref.Name, ref.Span, unit, ctx)
	}
	return resolveSpec(ref.Spec, enumName, ref.Span, unit, ctx.diags)
}

func sameEnum(a, b RType) bool {
	if a.Kind != TyEnum || b.Kind != TyEnum || len(a.Values) != len(b.Values) {
		return false
	}
	sa := slices.Clone(a.Values)
	sb := slices.Clone(b.Values)
	slices.Sort(sa)
	slices.Sort(sb)
	return slices.Equal(sa, sb)
}

func comparable(a, b RType) string {
	if a.Kind == TyStrLit && b.Kind == TyStrLit {
		return "ok"
	}
	if a.Kind == TyStrLit || b.Kind == TyStrLit {
		lit := a
		other := b
		if b.Kind == TyStrLit {
			lit = b
			other = a
		}
		if other.Kind == TyStr {
			return "ok"
		}
		if other.Kind == TyEnum {
			if slices.Contains(other.Values, lit.Lit) {
				return "ok"
			}
			return "not_member"
		}
		return "bad"
	}
	if a.Kind != b.Kind {
		return "bad"
	}
	if a.Kind == TyEnum && !sameEnum(a, b) {
		return "bad"
	}
	return "ok"
}

var wideInt = RType{Kind: TyInt, Min: math.MinInt64 / 2, Max: math.MaxInt64 / 2}

func stampDecLit(expr *Expr, scale int, unit string, diags *[]Diagnostic) *RType {
	if expr.Kind != ExprDec {
		if expr.Ty != nil && expr.Ty.Kind == TyDecimal {
			return expr.Ty
		}
		return nil
	}
	val, reason := scaleDecimalRaw(expr.Str, scale)
	if reason != "" {
		code := "E_TYPE_RANGE"
		msg := "小數字面量 " + expr.Str + " 超出安全範圍"
		hint := ""
		if reason == "precision" {
			code = "E_DECIMAL_PRECISION"
			msg = fmt.Sprintf("小數字面量 %s 超過目標 decimal 的小數位數 %d", expr.Str, scale)
			hint = "減少小數位數或調大 decimal 的 scale"
		}
		*diags = append(*diags, makeDiag(code, unit, expr.Span, msg, hint, "error", nil))
		return nil
	}
	ty := &RType{Kind: TyDecimal, Min: val, Max: val, Scale: scale}
	expr.Ty = ty
	return ty
}

func isDecKind(t RType) bool {
	return t.Kind == TyDecimal || t.Kind == TyDecLit
}

func unifyDecimalPair(e0 *Expr, t0 RType, e1 *Expr, t1 RType, unit string, span Span, diags *[]Diagnostic) (*RType, *RType, bool) {
	if !isDecKind(t0) || !isDecKind(t1) {
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span,
			"無法混用 "+typeLabel(t0)+" 與 "+typeLabel(t1)+"（禁止隱式轉換）",
			"兩邊必須同為 int 或同為相同 scale 的 decimal", "error", nil))
		return nil, nil, false
	}
	if t0.Kind == TyDecimal && t1.Kind == TyDecimal {
		if t0.Scale != t1.Scale {
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span,
				fmt.Sprintf("兩個 decimal 的小數位數不同（scale %d vs %d，禁止隱式轉換）", t0.Scale, t1.Scale),
				"讓兩邊使用相同的 decimal scale", "error", nil))
			return nil, nil, false
		}
		return &t0, &t1, true
	}
	scale := 1
	if t0.Kind == TyDecimal {
		scale = t0.Scale
	} else if t1.Kind == TyDecimal {
		scale = t1.Scale
	} else {
		scale = max(fracLength(t0.Lit), fracLength(t1.Lit), 1)
	}
	r0 := &t0
	if t0.Kind != TyDecimal {
		r0 = stampDecLit(e0, scale, unit, diags)
	}
	r1 := &t1
	if t1.Kind != TyDecimal {
		r1 = stampDecLit(e1, scale, unit, diags)
	}
	if r0 == nil || r1 == nil {
		return nil, nil, false
	}
	return r0, r1, true
}

func infer(e *Expr, env *checkEnv, unit string, diags *[]Diagnostic) *RType {
	set := func(t *RType) *RType {
		if t != nil {
			e.Ty = t
		}
		return t
	}
	switch e.Kind {
	case ExprInt:
		return set(&RType{Kind: TyInt, Min: e.Int, Max: e.Int})
	case ExprDec:
		return set(&RType{Kind: TyDecLit, Lit: e.Str})
	case ExprStr:
		return set(&RType{Kind: TyStrLit, Lit: e.Str})
	case ExprBool:
		return set(&RType{Kind: TyBool})
	case ExprVar:
		if t, ok := env.types[e.Name]; ok {
			cp := t
			return set(&cp)
		}
		if !env.bad[e.Name] {
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, e.Span,
				"變數 "+e.Name+" 不在此 rule 的 (inputs ...) 內；rule 只能存取自己宣告的輸入",
				"在 (inputs ...) 加上 ("+e.Name+" <型別>)，不要依賴外部變數", "error", nil))
		}
		return nil
	case ExprCall:
		return set(inferCall(e, env, unit, diags))
	}
	return nil
}

func inferCall(e *Expr, env *checkEnv, unit string, diags *[]Diagnostic) *RType {
	tys := make([]*RType, len(e.Args))
	for i, arg := range e.Args {
		t := infer(arg, env, unit, diags)
		if t == nil {
			return nil
		}
		tys[i] = t
	}
	castErr := func(msg, hint string) *RType {
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, e.Span, msg, hint, "error", nil))
		return nil
	}
	a := *tys[0]
	var b RType
	if len(tys) > 1 {
		b = *tys[1]
	}
	switch e.Op {
	case "=", "!=":
		if isDecKind(a) || isDecKind(b) {
			if _, _, ok := unifyDecimalPair(e.Args[0], a, e.Args[1], b, unit, e.Span, diags); ok {
				return &RType{Kind: TyBool}
			}
			return nil
		}
		r := comparable(a, b)
		if r == "ok" {
			return &RType{Kind: TyBool}
		}
		if r == "not_member" {
			*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, e.Span, "字串字面量不是該 enum 的成員", "只能和 enum 宣告過的成員比較", "error", nil))
			return nil
		}
		return castErr("無法比較 "+typeLabel(a)+" 與 "+typeLabel(b)+"：本語言禁止隱式轉換", "兩邊必須是同一型別；需要不同型別請在輸入端宣告正確的型別")
	case "<", "<=", ">", ">=":
		if (a.Kind == TyInt && b.Kind == TyInt) || (a.Kind == TyDate && b.Kind == TyDate) {
			return &RType{Kind: TyBool}
		}
		if isDecKind(a) || isDecKind(b) {
			if _, _, ok := unifyDecimalPair(e.Args[0], a, e.Args[1], b, unit, e.Span, diags); ok {
				return &RType{Kind: TyBool}
			}
			return nil
		}
		return castErr(e.Op+" 只能比較 (int, int)、(decimal, decimal) 或 (date, date)，但這是 ("+typeLabel(a)+", "+typeLabel(b)+")", "兩邊改成同為 int、同 scale 的 decimal 或同為 date")
	case "+", "-":
		if a.Kind == TyInt && b.Kind == TyInt {
			cp := wideInt
			return &cp
		}
		if isDecKind(a) || isDecKind(b) {
			r0, _, ok := unifyDecimalPair(e.Args[0], a, e.Args[1], b, unit, e.Span, diags)
			if !ok {
				return nil
			}
			return &RType{Kind: TyDecimal, Min: -10_000_000_000, Max: 10_000_000_000, Scale: r0.Scale}
		}
		return castErr(e.Op+" 只能用在 (int, int) 或 (decimal, decimal)，但這是 ("+typeLabel(a)+", "+typeLabel(b)+")", "兩邊都改成 int 或相同 scale 的 decimal")
	case "len":
		if a.Kind == TyStr || a.Kind == TyStrLit {
			return &RType{Kind: TyInt, Min: 0, Max: math.MaxInt64 / 2}
		}
		return castErr("len 只能用在 str，但這是 "+typeLabel(a), "len 的參數必須是 str 型別的輸入")
	case "and", "or", "not", "implies":
		for _, t := range tys {
			if t.Kind != TyBool {
				return castErr(e.Op+" 的每個參數都必須是 bool，但出現 "+typeLabel(*t), "把非 bool 的值先寫成明確的比較式，例如 (> x 0)")
			}
		}
		return &RType{Kind: TyBool}
	case "date":
		return &RType{Kind: TyDate}
	case "date_diff":
		if a.Kind == TyDate && b.Kind == TyDate {
			return &RType{Kind: TyInt, Min: -36524, Max: 36524}
		}
		return castErr("date_diff 只能用在 (date, date)，但這是 ("+typeLabel(a)+", "+typeLabel(b)+")", "兩個參數都必須是 date 型別或 (date \"YYYY-MM-DD\")")
	case "in":
		if isDecKind(a) {
			scale := 0
			if a.Kind == TyDecimal {
				scale = a.Scale
			} else {
				scale = fracLength(a.Lit)
				for i := 1; i < len(tys); i++ {
					it := *tys[i]
					if it.Kind == TyDecimal {
						scale = it.Scale
						break
					}
					if it.Kind == TyDecLit {
						scale = max(scale, fracLength(it.Lit))
					}
				}
				scale = max(scale, 1)
				if stampDecLit(e.Args[0], scale, unit, diags) == nil {
					return nil
				}
			}
			for i := 1; i < len(tys); i++ {
				item := *tys[i]
				if !isDecKind(item) {
					return castErr("in 無法比較 "+typeLabel(a)+" 與 "+typeLabel(item)+"：本語言禁止隱式轉換", "in 的所有候選值都必須與第一個參數同型別")
				}
				if item.Kind == TyDecimal && item.Scale != scale {
					return castErr("in 無法比較不同小數位數的 decimal", "所有候選值必須同 scale")
				}
				if item.Kind == TyDecLit && stampDecLit(e.Args[i], scale, unit, diags) == nil {
					return nil
				}
			}
			return &RType{Kind: TyBool}
		}
		for i := 1; i < len(tys); i++ {
			item := *tys[i]
			r := comparable(a, item)
			if r == "not_member" {
				valid := ""
				if a.Kind == TyEnum {
					valid = "（合法成員：" + strings.Join(a.Values, ", ") + "）"
				}
				*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, e.Args[i].Span, "字串字面量不是該 enum 的成員"+valid, "只能使用 enum 宣告過的成員", "error", nil))
				return nil
			}
			if r == "bad" {
				return castErr("in 無法比較 "+typeLabel(a)+" 與 "+typeLabel(item)+"：本語言禁止隱式轉換", "in 的所有候選值都必須與第一個參數同型別")
			}
		}
		return &RType{Kind: TyBool}
	case "min", "max":
		if a.Kind == TyInt && b.Kind == TyInt {
			return &RType{Kind: TyInt, Min: min(a.Min, b.Min), Max: max(a.Max, b.Max)}
		}
		if isDecKind(a) || isDecKind(b) {
			r0, r1, ok := unifyDecimalPair(e.Args[0], a, e.Args[1], b, unit, e.Span, diags)
			if !ok {
				return nil
			}
			return &RType{Kind: TyDecimal, Min: min(r0.Min, r1.Min), Max: max(r0.Max, r1.Max), Scale: r0.Scale}
		}
		return castErr(e.Op+" 只能用在 (int, int) 或 (decimal, decimal)，但這是 ("+typeLabel(a)+", "+typeLabel(b)+")", "兩邊都改成 int 或相同 scale 的 decimal")
	case "abs":
		absVal := func(v int64) int64 {
			if v == math.MinInt64 {
				return math.MaxInt64
			}
			if v < 0 {
				return -v
			}
			return v
		}
		if a.Kind == TyInt {
			aMin, aMax := absVal(a.Min), absVal(a.Max)
			minAbs := min(aMin, aMax)
			if a.Min <= 0 && a.Max >= 0 {
				minAbs = 0
			}
			return &RType{Kind: TyInt, Min: minAbs, Max: max(aMin, aMax)}
		}
		if a.Kind == TyDecimal {
			aMin, aMax := absVal(a.Min), absVal(a.Max)
			minAbs := min(aMin, aMax)
			if a.Min <= 0 && a.Max >= 0 {
				minAbs = 0
			}
			return &RType{Kind: TyDecimal, Min: minAbs, Max: max(aMin, aMax), Scale: a.Scale}
		}
		if a.Kind == TyDecLit {
			scale := max(fracLength(a.Lit), 1)
			stamped := stampDecLit(e.Args[0], scale, unit, diags)
			if stamped == nil {
				return nil
			}
			v := absVal(stamped.Min)
			return &RType{Kind: TyDecimal, Min: v, Max: v, Scale: scale}
		}
		return castErr("abs 只能用在 int 或 decimal，但這是 "+typeLabel(a), "abs 的參數必須是 int 或 decimal")
	case "trim", "upper", "lower":
		if a.Kind == TyStr {
			min := a.Min
			if e.Op == "trim" {
				min = 0
			}
			return &RType{Kind: TyStr, Min: min, Max: a.Max}
		}
		if a.Kind == TyStrLit {
			l := int64(utf8.RuneCountInString(a.Lit))
			min := l
			if e.Op == "trim" {
				min = 0
			}
			return &RType{Kind: TyStr, Min: min, Max: l}
		}
		return castErr(e.Op+" 只能用在 str，但這是 "+typeLabel(a), e.Op+" 的參數必須是 str")
	case "if":
		th := *tys[1]
		el := *tys[2]
		if a.Kind != TyBool {
			return castErr("if 的第 1 個條件參數必須是 bool，但這是 "+typeLabel(a), "寫成明確的比較式")
		}
		if th.Kind == TyStrLit && el.Kind == TyStrLit {
			l1 := int64(utf8.RuneCountInString(th.Lit))
			l2 := int64(utf8.RuneCountInString(el.Lit))
			return &RType{Kind: TyStr, Min: min(l1, l2), Max: max(l1, l2)}
		}
		if (th.Kind == TyStrLit && el.Kind == TyStr) || (el.Kind == TyStrLit && th.Kind == TyStr) {
			lit, st := th, el
			if el.Kind == TyStrLit {
				lit, st = el, th
			}
			l := int64(utf8.RuneCountInString(lit.Lit))
			return &RType{Kind: TyStr, Min: min(l, st.Min), Max: max(l, st.Max)}
		}
		if (th.Kind == TyStrLit && el.Kind == TyEnum) || (el.Kind == TyStrLit && th.Kind == TyEnum) {
			lit, en := th, el
			if el.Kind == TyStrLit {
				lit, en = el, th
			}
			if !slices.Contains(en.Values, lit.Lit) {
				*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, e.Span, `字串 "`+lit.Lit+`" 不是 enum `+en.Name+" 的成員", "", "error", nil))
				return nil
			}
			cp := en
			return &cp
		}
		if isDecKind(th) || isDecKind(el) {
			r0, r1, ok := unifyDecimalPair(e.Args[1], th, e.Args[2], el, unit, e.Span, diags)
			if !ok {
				return nil
			}
			return &RType{Kind: TyDecimal, Min: min(r0.Min, r1.Min), Max: max(r0.Max, r1.Max), Scale: r0.Scale}
		}
		if th.Kind != el.Kind {
			return castErr("if 的兩個分支型別不同："+typeLabel(th)+" 與 "+typeLabel(el)+"（禁止隱式轉換）", "兩個分支必須回傳相同型別")
		}
		if th.Kind == TyInt {
			return &RType{Kind: TyInt, Min: min(th.Min, el.Min), Max: max(th.Max, el.Max)}
		}
		if th.Kind == TyStr {
			return &RType{Kind: TyStr, Min: min(th.Min, el.Min), Max: max(th.Max, el.Max)}
		}
		if th.Kind == TyEnum {
			if !sameEnum(th, el) {
				return castErr("if 兩個分支的 enum 型別不同", "改用同一個 enum 型別")
			}
		}
		cp := th
		return &cp
	}
	return nil
}

func checkFieldList(fields []InputDecl, what, unit string, ctx *typeCtx, env *checkEnv) []ResolvedField {
	seen := map[string]bool{}
	var resolved []ResolvedField
	for _, f := range fields {
		if !reIdent.MatchString(f.Name) || reservedWords[f.Name] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, f.Span, what+"名稱 "+f.Name+" 不合法（小寫英數底線、不可是保留字）", "", "error", nil))
		}
		if seen[f.Name] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, f.Span, "重複的"+what+"名稱 "+f.Name, "", "error", nil))
			continue
		}
		seen[f.Name] = true
		ty := resolveRef(f.Type, "", unit, ctx)
		if ty != nil {
			if env != nil {
				env.types[f.Name] = *ty
			}
			resolved = append(resolved, ResolvedField{Name: f.Name, Ty: *ty})
		} else if env != nil {
			env.bad[f.Name] = true
		}
	}
	return resolved
}

func checkRequiresList(requires []RequireClause, unit string, env *checkEnv, diags *[]Diagnostic) {
	codes := map[string]bool{}
	for _, req := range requires {
		if strings.TrimSpace(req.Code) == "" {
			*diags = append(*diags, makeDiag("E_EMPTY_ERROR_CODE", unit, req.Span, "require 的錯誤碼不可為空", "", "error", nil))
		} else if codes[req.Code] {
			*diags = append(*diags, makeDiag("E_DUPLICATE", unit, req.Span, "同一個區塊內錯誤碼重複："+req.Code, "每條 require 要有獨一無二的錯誤碼", "error", nil))
		}
		codes[req.Code] = true
		ty := infer(req.Expr, env, unit, diags)
		if ty != nil && ty.Kind != TyBool {
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, req.Span, "require 的條件必須是 bool，但這是 "+typeLabel(*ty), "寫成明確的比較式，例如 (> x 0)", "error", nil))
		}
	}
}

func checkEnumEmitExpr(expr *Expr, targetEnum RType, env *checkEnv, field, unit string, diags *[]Diagnostic) bool {
	if expr.Kind == ExprStr {
		if !slices.Contains(targetEnum.Values, expr.Str) {
			name := targetEnum.Name
			if name == "" {
				name = field
			}
			*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, expr.Span,
				"emit "+field+` 的值 "`+expr.Str+`" 不是 enum `+name+" 的成員",
				"合法成員："+strings.Join(targetEnum.Values, ", "), "error", nil))
			return false
		}
		cp := targetEnum
		expr.Ty = &cp
		return true
	}
	if expr.Kind == ExprCall && expr.Op == "if" {
		cond, th, el := expr.Args[0], expr.Args[1], expr.Args[2]
		condTy := infer(cond, env, unit, diags)
		ok := true
		if condTy != nil && condTy.Kind != TyBool {
			*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, cond.Span, "if 的第 1 個條件參數必須是 bool，但這是 "+typeLabel(*condTy), "寫成明確的比較式", "error", nil))
			ok = false
		} else if condTy == nil {
			ok = false
		}
		okTh := checkEnumEmitExpr(th, targetEnum, env, field, unit, diags)
		okEl := checkEnumEmitExpr(el, targetEnum, env, field, unit, diags)
		if ok && okTh && okEl {
			cp := targetEnum
			expr.Ty = &cp
			return true
		}
		return false
	}
	actual := infer(expr, env, unit, diags)
	if actual == nil {
		return false
	}
	if actual.Kind == TyEnum && sameEnum(*actual, targetEnum) {
		return true
	}
	*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, expr.Span,
		"emit "+field+" 型別不符：需要 "+typeLabel(targetEnum)+"，但算出 "+typeLabel(*actual)+"（禁止隱式轉換）", "", "error", nil))
	return false
}

func checkEmitExpr(expr *Expr, actual, target RType, span Span, field, unit string, diags *[]Diagnostic) {
	if actual.Kind == TyStrLit {
		if target.Kind == TyStr {
			return
		}
		if target.Kind == TyEnum {
			if !slices.Contains(target.Values, actual.Lit) {
				*diags = append(*diags, makeDiag("E_ENUM_MEMBER", unit, span, "emit "+field+` 的值 "`+actual.Lit+`" 不是該 enum 的成員`, "", "error", nil))
			}
			return
		}
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" 需要 "+typeLabel(target)+"，不能給字串字面量（禁止隱式轉換）", "", "error", nil))
		return
	}
	if actual.Kind == TyDecLit {
		if target.Kind == TyDecimal {
			stampDecLit(expr, target.Scale, unit, diags)
			return
		}
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" 需要 "+typeLabel(target)+"，不能給小數字面量（禁止隱式轉換）", "", "error", nil))
		return
	}
	if actual.Kind != target.Kind || (actual.Kind == TyEnum && target.Kind == TyEnum && !sameEnum(actual, target)) || (actual.Kind == TyDecimal && target.Kind == TyDecimal && actual.Scale != target.Scale) {
		*diags = append(*diags, makeDiag("E_IMPLICIT_CAST_FORBIDDEN", unit, span, "emit "+field+" 型別不符：需要 "+typeLabel(target)+"，但算出 "+typeLabel(actual)+"（禁止隱式轉換）", "", "error", nil))
	}
}

func checkRule(rule *RuleDecl, ctx *typeCtx, seen map[string]bool) {
	unit := rule.Name
	if !reIdent.MatchString(rule.Name) {
		*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, rule.Span, "rule 名稱必須是小寫英數底線（以字母開頭）", "", "error", nil))
	}
	if seen[rule.Name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, rule.Span, "重複的 rule / transform 名稱 "+rule.Name, "", "error", nil))
	}
	seen[rule.Name] = true
	env := &checkEnv{types: map[string]RType{}, bad: map[string]bool{}}
	rule.Resolved = checkFieldList(rule.Inputs, "輸入", unit, ctx, env)
	checkRequiresList(rule.Requires, unit, env, ctx.diags)
}

func checkTransform(tr *TransformDecl, ctx *typeCtx, seen map[string]bool) {
	unit := tr.Name
	if !reIdent.MatchString(tr.Name) {
		*ctx.diags = append(*ctx.diags, makeDiag("E_BAD_IDENTIFIER", unit, tr.Span, "transform 名稱必須是小寫英數底線（以字母開頭）", "", "error", nil))
	}
	if seen[tr.Name] {
		*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, tr.Span, "重複的 rule / transform 名稱 "+tr.Name, "", "error", nil))
	}
	seen[tr.Name] = true
	env := &checkEnv{types: map[string]RType{}, bad: map[string]bool{}}
	tr.ResolvedInputs = checkFieldList(tr.Inputs, "輸入", unit, ctx, env)
	tr.ResolvedOutputs = checkFieldList(tr.Outputs, "輸出", unit, ctx, nil)
	checkRequiresList(tr.Requires, unit, env, ctx.diags)

	outMap := map[string]RType{}
	for _, o := range tr.ResolvedOutputs {
		outMap[o.Name] = o.Ty
	}
	declaredOut := map[string]bool{}
	for _, o := range tr.Outputs {
		declaredOut[o.Name] = true
	}
	emitted := map[string]bool{}
	for _, em := range tr.Emits {
		target, ok := outMap[em.Field]
		if !ok {
			if !declaredOut[em.Field] {
				*ctx.diags = append(*ctx.diags, makeDiag("E_ISOLATION_VIOLATION", unit, em.Span, "emit 的欄位 "+em.Field+" 不在此 transform 的 (outputs ...) 內", "", "error", nil))
			}
			continue
		}
		if emitted[em.Field] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_DUPLICATE", unit, em.Span, "輸出欄位 "+em.Field+" 被 emit 超過一次", "", "error", nil))
			continue
		}
		emitted[em.Field] = true
		if target.Kind == TyEnum {
			checkEnumEmitExpr(em.Expr, target, env, em.Field, unit, ctx.diags)
		} else if actual := infer(em.Expr, env, unit, ctx.diags); actual != nil {
			checkEmitExpr(em.Expr, *actual, target, em.Span, em.Field, unit, ctx.diags)
		}
	}
	for _, o := range tr.Outputs {
		if !emitted[o.Name] {
			*ctx.diags = append(*ctx.diags, makeDiag("E_MISSING_OUTPUT", unit, tr.Span, "輸出欄位 "+o.Name+" 沒有對應的 (emit "+o.Name+" ...)", "補上 (emit "+o.Name+" <運算式>)", "error", nil))
		}
	}
}

func checkFlow(flow FlowDecl, seen, knownRules map[string]bool, diags *[]Diagnostic) {
	unit := flow.Name
	if !reIdent.MatchString(flow.Name) {
		*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, flow.Span, "flow 名稱必須是小寫英數底線（以字母開頭）", "", "error", nil))
	}
	if seen[flow.Name] {
		*diags = append(*diags, makeDiag("E_DUPLICATE", unit, flow.Span, "重複的 flow 名稱 "+flow.Name, "", "error", nil))
	}
	seen[flow.Name] = true

	dupCheck := func(names []string, what string) map[string]bool {
		set := map[string]bool{}
		for _, n := range names {
			if !reIdent.MatchString(n) {
				*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, flow.Span, what+" 名稱 "+n+" 不合法（小寫英數底線）", "", "error", nil))
			}
			if set[n] {
				sp, ok := flow.StateSpans[n]
				if !ok {
					sp = flow.Span
				}
				*diags = append(*diags, makeDiag("E_DUPLICATE", unit, sp, "重複的"+what+" "+n, "", "error", nil))
			}
			set[n] = true
		}
		return set
	}

	states := dupCheck(flow.States, "狀態")
	effects := dupCheck(flow.Effects, "副作用")
	gates := dupCheck(flow.Gates, "閘門")
	budgets := map[string]int64{}
	for _, b := range flow.Budgets {
		if !reIdent.MatchString(b.Name) {
			*diags = append(*diags, makeDiag("E_BAD_IDENTIFIER", unit, b.Span, "budget 名稱 "+b.Name+" 不合法（小寫英數底線）", "", "error", nil))
		}
		if _, dup := budgets[b.Name]; dup {
			*diags = append(*diags, makeDiag("E_DUPLICATE", unit, b.Span, "重複的 budget "+b.Name, "", "error", nil))
		}
		if b.Limit < 1 {
			*diags = append(*diags, makeDiag("E_BAD_MAX_LOOPS", unit, b.Span, "budget "+b.Name+" 的上限必須是 >= 1 的整數", "", "error", nil))
		}
		budgets[b.Name] = b.Limit
	}
	if len(flow.States) == 0 {
		*diags = append(*diags, makeDiag("E_SYNTAX", unit, flow.Span, "states 不可為空", "", "error", nil))
	}
	if flow.Start != "" && !states[flow.Start] {
		*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, flow.Span, "start 狀態 "+flow.Start+" 不在 states 內", "", "error", nil))
	}
	for _, e := range flow.Ends {
		if !states[e] {
			*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, flow.Span, "ends 狀態 "+e+" 不在 states 內", "", "error", nil))
		}
	}
	for _, rg := range flow.RequireGates {
		if !effects[rg.Effect] {
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, rg.Span, "require_gate 的副作用 "+rg.Effect+" 沒有在本 flow 的 (effects ...) 宣告", "在 flow 加上 (effects ... "+rg.Effect+")", "error", nil))
		}
		if !gates[rg.Gate] {
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, rg.Span, "require_gate 的閘門 "+rg.Gate+" 沒有在本 flow 的 (gates ...) 宣告", "在 flow 加上 (gates ... "+rg.Gate+")", "error", nil))
		}
	}
	for _, rr := range flow.RequireRules {
		if !effects[rr.Effect] {
			*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, rr.Span, "require_rule 的副作用 "+rr.Effect+" 沒有在本 flow 的 (effects ...) 宣告", "在 flow 加上 (effects ... "+rr.Effect+")", "error", nil))
		}
		if !knownRules[rr.Rule] {
			*diags = append(*diags, makeDiag("E_UNKNOWN_RULE", unit, rr.Span, "require_rule 指定的規則 "+rr.Rule+" 不存在於此檔案", "先在同檔案宣告 (rule "+rr.Rule+" ...) 或 (transform "+rr.Rule+" ...)", "error", nil))
		}
	}
	keys := map[string]bool{}
	for _, edge := range flow.Edges {
		if !states[edge.From] {
			*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, edge.Span, "edge 來源狀態 "+edge.From+" 不在 states 內", "", "error", nil))
		}
		if !states[edge.To] {
			*diags = append(*diags, makeDiag("E_UNKNOWN_STATE", unit, edge.Span, "edge 目標狀態 "+edge.To+" 不在 states 內", "", "error", nil))
		}
		for _, g := range edge.Passes {
			if !gates[g] {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "passes 的閘門 "+g+" 沒有在本 flow 的 (gates ...) 宣告", "在 flow 加上 (gates ... "+g+")", "error", nil))
			}
		}
		for _, g := range edge.ClearsGates {
			if !gates[g] {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "clears_gates 的閘門 "+g+" 沒有在本 flow 的 (gates ...) 宣告", "在 flow 加上 (gates ... "+g+")", "error", nil))
			}
		}
		for _, rn := range edge.ClearsRules {
			if !knownRules[rn] {
				*diags = append(*diags, makeDiag("E_UNKNOWN_RULE", unit, edge.Span, "clears_rules 指定的規則 "+rn+" 不存在於此檔案", "先在同檔案宣告 (rule "+rn+" ...) 或 (transform "+rn+" ...)", "error", nil))
			}
		}
		for _, ef := range edge.Effects {
			if !effects[ef] {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "effects 的副作用 "+ef+" 沒有在本 flow 的 (effects ...) 宣告", "在 flow 加上 (effects ... "+ef+")", "error", nil))
			}
		}
		for _, rn := range edge.RequiresRules {
			if !knownRules[rn] {
				*diags = append(*diags, makeDiag("E_UNKNOWN_RULE", unit, edge.Span, "requires_rule 指定的規則 "+rn+" 不存在於此檔案", "先在同檔案宣告 (rule "+rn+" ...) 或 (transform "+rn+" ...)", "error", nil))
			}
		}
		for _, b := range edge.UsesBudgets {
			if _, ok := budgets[b]; !ok {
				*diags = append(*diags, makeDiag("E_ISOLATION_VIOLATION", unit, edge.Span, "uses_budget 的預算 "+b+" 沒有在本 flow 的 (budget "+b+" N) 宣告", "在 flow 加上 (budget "+b+" <次數>)", "error", nil))
			}
		}
		if edge.MaxLoops != nil && *edge.MaxLoops < 1 {
			*diags = append(*diags, makeDiag("E_BAD_MAX_LOOPS", unit, edge.Span, "max_loops 必須是 >= 1 的整數", "", "error", nil))
		}
		if edge.Action != "" {
			key := edge.From + "\x00" + edge.Action
			if keys[key] {
				*diags = append(*diags, makeDiag("E_NONDETERMINISTIC_EDGE", unit, edge.Span, `狀態 `+edge.From+` 已經有 action "`+edge.Action+`"，同一個動作不可有兩條出邊`, "改用不同的 action 名稱", "error", nil))
			}
			keys[key] = true
		}
	}
}

func CheckProgram(ast *ProgramAst) []Diagnostic {
	var diags []Diagnostic
	ctx := &typeCtx{decls: map[string]TypeDecl{}, cache: map[string]*RType{}, visiting: map[string]bool{}, diags: &diags}

	for _, decl := range ast.Types {
		if !reTypeName.MatchString(decl.Name) || reservedTypes[decl.Name] {
			diags = append(diags, makeDiag("E_BAD_IDENTIFIER", decl.Name, decl.Span, "型別名稱 "+decl.Name+" 不合法（英數底線、不可是 int/str/bool/date/enum）", "", "error", nil))
		}
		if _, dup := ctx.decls[decl.Name]; dup {
			diags = append(diags, makeDiag("E_DUPLICATE", decl.Name, decl.Span, "重複的型別名稱 "+decl.Name, "", "error", nil))
			continue
		}
		ctx.decls[decl.Name] = decl
	}
	for _, decl := range ast.Types {
		if _, ok := ctx.decls[decl.Name]; ok {
			resolveNamed(decl.Name, decl.Span, decl.Name, ctx)
		}
	}

	ruleNames := map[string]bool{}
	for i := range ast.Rules {
		checkRule(&ast.Rules[i], ctx, ruleNames)
	}
	for i := range ast.Transforms {
		checkTransform(&ast.Transforms[i], ctx, ruleNames)
	}
	flowNames := map[string]bool{}
	for _, flow := range ast.Flows {
		checkFlow(flow, flowNames, ruleNames, &diags)
	}
	return diags
}
