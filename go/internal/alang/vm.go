package alang

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"math"
	"math/big"
	"reflect"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode/utf8"
)

// VMEvalResult is the result of evaluating a rule or crystallized memory in the interpreter VM.
type VMEvalResult struct {
	Ok     bool     `json:"ok"`
	Errors []string `json:"errors,omitempty"`
}

// VMTransformResult is the result of evaluating a transform in the interpreter VM.
type VMTransformResult struct {
	Ok     bool           `json:"ok"`
	Value  map[string]any `json:"value,omitempty"`
	Errors []string       `json:"errors,omitempty"`
}

// FlowRuntimeCtx is an immutable runtime context snapshot for flow execution in the VM.
type FlowRuntimeCtx struct {
	State       string           `json:"state"`
	PassedGates []string         `json:"passedGates"`
	PassedRules []string         `json:"passedRules"`
	LoopCounts  map[string]int64 `json:"loopCounts"`
	LastFencing uint64           `json:"lastFencing,omitempty"`
}

// VMFlowStepResult is the result of a single flow transition step (StepFlowVM).
type VMFlowStepResult struct {
	Ok         bool           `json:"ok"`
	Ctx        FlowRuntimeCtx `json:"ctx,omitempty"`
	Effects    []string       `json:"effects,omitempty"`
	Error      string         `json:"error,omitempty"`
	RuleErrors []string       `json:"ruleErrors,omitempty"`
}

// ---------- Strict Input/Output Type and Range Validation ----------

func isIsoDateVM(v string) bool {
	if len(v) != 10 || v[4] != '-' || v[7] != '-' || v[:5] == "0000-" {
		return false
	}
	for i := 0; i < 10; i++ {
		if i == 4 || i == 7 {
			continue
		}
		if v[i] < '0' || v[i] > '9' {
			return false
		}
	}
	t, err := time.Parse("2006-01-02", v)
	if err != nil {
		return false
	}
	return t.Format("2006-01-02") == v
}

// plainJSONNumber rewrites a JSON number without exponent or trailing fractional zeros, preserving its value: 1.250e1 -> 12.5, 5.0 -> 5.
// Never convert to float first: 0.99999999999999999999 would round to 1. Non-numbers are returned unchanged.
func plainJSONNumber(raw string) string {
	mantissa, exp := raw, int64(0)
	if i := strings.IndexAny(raw, "eE"); i >= 0 {
		var err error
		exp, err = strconv.ParseInt(raw[i+1:], 10, 32) // Clamped to 32-bit bounds on overflow
		if err != nil && !errors.Is(err, strconv.ErrRange) {
			return raw
		}
		mantissa = raw[:i]
	}
	if _, reason := parseExactDecimalStringVM(mantissa, 0); reason == "not_number" {
		return raw
	}
	body, negative := strings.CutPrefix(mantissa, "-")
	whole, frac, _ := strings.Cut(body, ".")
	digits := strings.TrimLeft(whole+frac, "0")
	point := int64(len(digits)-len(frac)) + exp // Decimal point position after this many digits
	digits = strings.TrimRight(digits, "0")
	const far = 64 // Padding this many zeros already exceeds any type's range or scale without expanding huge exponents
	switch n := int64(len(digits)); {
	case n == 0:
		return "0"
	case point <= 0:
		digits = "0." + strings.Repeat("0", int(min(-point, far))) + digits
	case point < n:
		digits = digits[:point] + "." + digits[point:]
	default:
		digits += strings.Repeat("0", int(min(point-n, far)))
	}
	if negative {
		return "-" + digits
	}
	return digits
}

func toInt64Strict(raw any) (int64, bool) {
	switch v := raw.(type) {
	case int:
		return int64(v), true
	case int8:
		return int64(v), true
	case int16:
		return int64(v), true
	case int32:
		return int64(v), true
	case int64:
		return v, true
	case uint:
		if uint64(v) > math.MaxInt64 {
			return 0, false
		}
		return int64(v), true
	case uint8:
		return int64(v), true
	case uint16:
		return int64(v), true
	case uint32:
		return int64(v), true
	case uint64:
		if v > math.MaxInt64 {
			return 0, false
		}
		return int64(v), true
	case float64:
		if math.IsNaN(v) || math.IsInf(v, 0) || math.Trunc(v) != v {
			return 0, false
		}
		if v < float64(math.MinInt64) || v >= float64(math.MaxInt64) {
			return 0, false
		}
		return int64(v), true
	case float32:
		fv := float64(v)
		if math.IsNaN(fv) || math.IsInf(fv, 0) || math.Trunc(fv) != fv {
			return 0, false
		}
		if fv < float64(math.MinInt64) || fv >= float64(math.MaxInt64) {
			return 0, false
		}
		return int64(fv), true
	case json.Number:
		n, err := strconv.ParseInt(plainJSONNumber(v.String()), 10, 64)
		return n, err == nil
	default:
		return 0, false
	}
}

func toUint64Strict(raw any) (uint64, bool) {
	switch v := raw.(type) {
	case uint64:
		return v, true
	case uint:
		return uint64(v), true
	case uint32:
		return uint64(v), true
	case uint16:
		return uint64(v), true
	case uint8:
		return uint64(v), true
	case int:
		if v < 0 {
			return 0, false
		}
		return uint64(v), true
	case int64:
		if v < 0 {
			return 0, false
		}
		return uint64(v), true
	case int32:
		if v < 0 {
			return 0, false
		}
		return uint64(v), true
	case float64:
		if math.IsNaN(v) || math.IsInf(v, 0) || v < 0 || math.Trunc(v) != v {
			return 0, false
		}
		return uint64(v), true
	case json.Number:
		u, err := strconv.ParseUint(plainJSONNumber(v.String()), 10, 64)
		return u, err == nil
	default:
		return 0, false
	}
}

func toFloat64Strict(raw any) (float64, bool) {
	switch v := raw.(type) {
	case float64:
		if math.IsNaN(v) || math.IsInf(v, 0) {
			return 0, false
		}
		return v, true
	case float32:
		fv := float64(v)
		if math.IsNaN(fv) || math.IsInf(fv, 0) {
			return 0, false
		}
		return fv, true
	case int:
		return float64(v), true
	case int8:
		return float64(v), true
	case int16:
		return float64(v), true
	case int32:
		return float64(v), true
	case int64:
		return float64(v), true
	case uint:
		return float64(v), true
	case uint8:
		return float64(v), true
	case uint16:
		return float64(v), true
	case uint32:
		return float64(v), true
	case uint64:
		return float64(v), true
	case json.Number:
		fv, err := v.Float64()
		if err != nil || math.IsNaN(fv) || math.IsInf(fv, 0) {
			return 0, false
		}
		return fv, true
	default:
		return 0, false
	}
}

func parseExactDecimalStringVM(raw string, scale int) (int64, string) {
	if len(raw) == 0 {
		return 0, "not_number"
	}
	neg := false
	body := raw
	if body[0] == '-' {
		neg = true
		body = body[1:]
		if len(body) == 0 {
			return 0, "not_number"
		}
	}
	intPart, fracPart, hasDot := strings.Cut(body, ".")
	if len(intPart) == 0 {
		return 0, "not_number"
	}
	for i := 0; i < len(intPart); i++ {
		if intPart[i] < '0' || intPart[i] > '9' {
			return 0, "not_number"
		}
	}
	if hasDot {
		if len(fracPart) == 0 {
			return 0, "not_number"
		}
		for i := 0; i < len(fracPart); i++ {
			if fracPart[i] < '0' || fracPart[i] > '9' {
				return 0, "not_number"
			}
		}
	}
	trimmedFrac := strings.TrimRight(fracPart, "0")
	if len(trimmedFrac) > scale {
		return 0, "bad_precision"
	}
	trimmedInt := strings.TrimLeft(intPart, "0")
	if len(trimmedInt) > 30 {
		return 0, "out_of_range"
	}
	if trimmedInt == "" {
		trimmedInt = "0"
	}
	digits := trimmedInt + trimmedFrac + strings.Repeat("0", scale-len(trimmedFrac))
	if neg && (trimmedInt != "0" || trimmedFrac != "") {
		digits = "-" + digits
	}
	v, ok := new(big.Int).SetString(digits, 10)
	if !ok || !v.IsInt64() {
		return 0, "out_of_range"
	}
	return v.Int64(), ""
}

func toDecimalVM(raw any, scale int) (int64, string) {
	switch v := raw.(type) {
	case string:
		return parseExactDecimalStringVM(v, scale)
	case json.Number:
		return parseExactDecimalStringVM(plainJSONNumber(v.String()), scale)
	case int:
		return scaleInt64ExactVM(int64(v), scale)
	case int8:
		return scaleInt64ExactVM(int64(v), scale)
	case int16:
		return scaleInt64ExactVM(int64(v), scale)
	case int32:
		return scaleInt64ExactVM(int64(v), scale)
	case int64:
		return scaleInt64ExactVM(v, scale)
	case uint:
		if uint64(v) > math.MaxInt64 {
			return 0, "out_of_range"
		}
		return scaleInt64ExactVM(int64(v), scale)
	case uint8:
		return scaleInt64ExactVM(int64(v), scale)
	case uint16:
		return scaleInt64ExactVM(int64(v), scale)
	case uint32:
		return scaleInt64ExactVM(int64(v), scale)
	case uint64:
		if v > math.MaxInt64 {
			return 0, "out_of_range"
		}
		return scaleInt64ExactVM(int64(v), scale)
	}
	fv, ok := toFloat64Strict(raw)
	if !ok {
		return 0, "not_number"
	}
	mult := float64(pow10(scale))
	scaledRaw := fv * mult
	rounded := math.Round(scaledRaw)
	tol := math.Max(1e-9, math.Abs(scaledRaw)*1e-12)
	if math.IsNaN(scaledRaw) || math.IsInf(scaledRaw, 0) || math.Abs(scaledRaw-rounded) > tol {
		return 0, "bad_precision"
	}
	if rounded < float64(math.MinInt64) || rounded >= float64(math.MaxInt64) {
		return 0, "out_of_range"
	}
	return int64(rounded), ""
}

func scaleInt64ExactVM(v int64, scale int) (int64, string) {
	p := new(big.Int).Mul(big.NewInt(v), big.NewInt(pow10(scale)))
	if !p.IsInt64() {
		return 0, "out_of_range"
	}
	return p.Int64(), ""
}

func checkedAddInt64(a, b int64) (int64, error) {
	s := a + b
	if ((a ^ s) & (b ^ s)) < 0 {
		return 0, fmt.Errorf("E_INT64_OVERFLOW")
	}
	return s, nil
}

func checkedSubInt64(a, b int64) (int64, error) {
	d := a - b
	if ((a ^ b) & (a ^ d)) < 0 {
		return 0, fmt.Errorf("E_INT64_OVERFLOW")
	}
	return d, nil
}

func checkedAbsInt64(v int64) (int64, error) {
	if v == math.MinInt64 {
		return 0, fmt.Errorf("E_INT64_OVERFLOW")
	}
	if v < 0 {
		return -v, nil
	}
	return v, nil
}

func checkedMulInt64(a, b int64) (int64, error) {
	if a == 0 || b == 0 {
		return 0, nil
	}
	if (a == math.MinInt64 && b == -1) || (b == math.MinInt64 && a == -1) {
		return 0, fmt.Errorf("E_INT64_OVERFLOW")
	}
	p := a * b
	if p/b != a {
		return 0, fmt.Errorf("E_INT64_OVERFLOW")
	}
	return p, nil
}

func scaleMulChecked(val, num, denom int64, mode string) (int64, error) {
	if denom <= 0 {
		return 0, fmt.Errorf("scale_mul denominator must be positive, got %d", denom)
	}
	p := new(big.Int).Mul(big.NewInt(val), big.NewInt(num))
	d := big.NewInt(denom)
	q, r := new(big.Int), new(big.Int)
	q.DivMod(p, d, r)
	switch mode {
	case "round_ceil":
		if r.Sign() != 0 {
			q.Add(q, big.NewInt(1))
		}
	case "round_half_even":
		twoR := new(big.Int).Lsh(r, 1)
		cmp := twoR.Cmp(d)
		if cmp > 0 || (cmp == 0 && q.Bit(0) == 1) {
			q.Add(q, big.NewInt(1))
		}
	}
	if !q.IsInt64() {
		return 0, fmt.Errorf("E_INT64_OVERFLOW")
	}
	return q.Int64(), nil
}

func defaultZeroForType(ty RType) any {
	switch ty.Kind {
	case TyInt, TyDecimal:
		return ty.Min
	case TyStr:
		return ""
	case TyBool:
		return false
	case TyDate:
		return "2000-01-01"
	case TyEnum:
		if len(ty.Values) > 0 {
			return ty.Values[0]
		}
		return ""
	case TyOpinion:
		return OpinionVal{B: 0, D: 0, U: OpinionScale, A: OpinionScale / 2}
	case TyRecord:
		m := make(map[string]any, len(ty.Fields))
		for _, f := range ty.Fields {
			m[f.Name] = defaultZeroForType(f.Ty)
		}
		return m
	case TyVec:
		return []any{}
	default:
		return nil
	}
}

func validateVMValue(raw any, fieldPath string, ty RType, errs *[]string) any {
	push := func(reason string) {
		*errs = append(*errs, fieldPath+":"+reason)
	}
	switch ty.Kind {
	case TyInt:
		v, ok := toInt64Strict(raw)
		if !ok {
			push("not_integer")
			return int64(0)
		}
		if v < ty.Min || v > ty.Max {
			push("out_of_range")
			return v
		}
		return v

	case TyDecimal:
		sc, reason := toDecimalVM(raw, ty.Scale)
		if reason != "" {
			push(reason)
			return int64(0)
		}
		if sc < ty.Min || sc > ty.Max {
			push("out_of_range")
			return sc
		}
		return sc

	case TyStr:
		s, ok := raw.(string)
		if !ok {
			push("not_string")
			return ""
		}
		rLen := int64(utf8.RuneCountInString(s))
		if rLen < ty.Min || rLen > ty.Max {
			push("bad_length")
		}
		return s

	case TyBool:
		b, ok := raw.(bool)
		if !ok {
			push("not_boolean")
			return false
		}
		return b

	case TyDate:
		s, ok := raw.(string)
		if !ok || !isIsoDateVM(s) {
			push("bad_date")
			return ""
		}
		return s

	case TyEnum:
		s, ok := raw.(string)
		if !ok || !slices.Contains(ty.Values, s) {
			push("not_in_enum")
			return ""
		}
		return s

	case TyOpinion:
		var ov OpinionVal
		switch v := raw.(type) {
		case OpinionVal:
			ov = v
		case *OpinionVal:
			if v == nil {
				push("not_opinion")
				return OpinionVal{}
			}
			ov = *v
		case map[string]any:
			bVal, okB := toInt64Strict(v["b"])
			dVal, okD := toInt64Strict(v["d"])
			uVal, okU := toInt64Strict(v["u"])
			aVal, okA := toInt64Strict(v["a"])
			if !okB || !okD || !okU || !okA {
				push("bad_opinion")
				return OpinionVal{}
			}
			var anc uint64
			if rawAnc, hasAnc := v["ancestry"]; hasAnc && rawAnc != nil {
				uAnc, okAnc := toUint64Strict(rawAnc)
				if !okAnc {
					push("bad_opinion")
					return OpinionVal{}
				}
				anc = uAnc
			}
			ov = OpinionVal{B: bVal, D: dVal, U: uVal, A: aVal, Ancestry: anc}
		default:
			push("not_opinion")
			return OpinionVal{}
		}
		if !ov.Valid() {
			push("bad_opinion")
			return ov
		}
		return ov

	case TyRecord:
		m, ok := raw.(map[string]any)
		if !ok || m == nil {
			push("not_record")
			return map[string]any{}
		}
		res := make(map[string]any, len(ty.Fields))
		for _, f := range ty.Fields {
			res[f.Name] = validateVMValue(m[f.Name], fieldPath+"."+f.Name, f.Ty, errs)
		}
		return res

	case TyVec:
		if raw == nil {
			push("not_vec")
			return []any{}
		}
		rv := reflect.ValueOf(raw)
		if rv.Kind() != reflect.Slice {
			push("not_vec")
			return []any{}
		}
		n := rv.Len()
		if int64(n) < ty.Min || int64(n) > ty.Max {
			push("bad_length") // Skip inspecting elements, matching generated code so huge lists do not consume excessive memory
			return []any{}
		}
		elems := make([]any, n)
		for i := 0; i < n; i++ {
			el := rv.Index(i).Interface()
			if ty.Elem != nil {
				elems[i] = validateVMValue(el, fmt.Sprintf("%s[%d]", fieldPath, i), *ty.Elem, errs)
			} else {
				elems[i] = el
			}
		}
		return elems

	default:
		return raw
	}
}

func validateInputsVM(fields []ResolvedField, input map[string]any) (map[string]any, []string) {
	var errs []string
	env := make(map[string]any, len(fields))
	opIdx := 0
	for _, f := range fields {
		var raw any
		if input != nil {
			raw = input[f.Name]
		}
		val := validateVMValue(raw, f.Name, f.Ty, &errs)
		env[f.Name] = assignDefaultOpinionAncestryRec(val, f.Ty, &opIdx)
	}
	return env, errs
}

func vmToExternal(val any, ty RType) any {
	switch ty.Kind {
	case TyDecimal:
		if sc, ok := val.(int64); ok {
			return float64(sc) / float64(pow10(ty.Scale))
		}
		return val
	case TyRecord:
		m, ok := val.(map[string]any)
		if !ok {
			return val
		}
		out := make(map[string]any, len(ty.Fields))
		for _, f := range ty.Fields {
			out[f.Name] = vmToExternal(m[f.Name], f.Ty)
		}
		return out
	case TyVec:
		if ty.Elem == nil {
			return val
		}
		if s, ok := val.([]any); ok {
			out := make([]any, len(s))
			for i, el := range s {
				out[i] = vmToExternal(el, *ty.Elem)
			}
			return out
		}
		return val
	default:
		return val
	}
}

func validateInternalOutputVM(internalVal, externalVal any, fieldPath string, ty RType, errs *[]string) {
	switch ty.Kind {
	case TyDecimal:
		sc, ok := internalVal.(int64)
		if !ok {
			validateVMValue(externalVal, fieldPath, ty, errs)
			return
		}
		if sc < ty.Min || sc > ty.Max {
			*errs = append(*errs, fieldPath+":out_of_range")
		}
	case TyRecord:
		im, okI := internalVal.(map[string]any)
		em, okE := externalVal.(map[string]any)
		if !okI || !okE {
			*errs = append(*errs, fieldPath+":not_record")
			return
		}
		for _, f := range ty.Fields {
			validateInternalOutputVM(im[f.Name], em[f.Name], fieldPath+"."+f.Name, f.Ty, errs)
		}
	case TyVec:
		is, okI := internalVal.([]any)
		es, okE := externalVal.([]any)
		if !okI || !okE {
			validateVMValue(externalVal, fieldPath, ty, errs)
			return
		}
		if int64(len(is)) < ty.Min || int64(len(is)) > ty.Max {
			*errs = append(*errs, fieldPath+":bad_length")
		}
		if ty.Elem != nil {
			for i := 0; i < len(is) && i < len(es); i++ {
				validateInternalOutputVM(is[i], es[i], fmt.Sprintf("%s[%d]", fieldPath, i), *ty.Elem, errs)
			}
		}
	default:
		validateVMValue(externalVal, fieldPath, ty, errs)
	}
}

// ---------- AST Expression Interpreter Engine ----------

func vmEqual(a, b any) bool {
	switch va := a.(type) {
	case int64:
		vb, ok := b.(int64)
		return ok && va == vb
	case string:
		vb, ok := b.(string)
		return ok && va == vb
	case bool:
		vb, ok := b.(bool)
		return ok && va == vb
	case OpinionVal:
		vb, ok := b.(OpinionVal)
		return ok && va.B == vb.B && va.D == vb.D && va.U == vb.U && va.A == vb.A
	case map[string]any:
		vb, ok := b.(map[string]any)
		if !ok || len(va) != len(vb) {
			return false
		}
		for k, v := range va {
			ov, exists := vb[k]
			if !exists || !vmEqual(v, ov) {
				return false
			}
		}
		return true
	case []any:
		vb, ok := b.([]any)
		if !ok || len(va) != len(vb) {
			return false
		}
		for i := range va {
			if !vmEqual(va[i], vb[i]) {
				return false
			}
		}
		return true
	default:
		return reflect.DeepEqual(a, b)
	}
}

func vmCompare(a, b any) (int, error) {
	switch va := a.(type) {
	case int64:
		vb, ok := b.(int64)
		if !ok {
			return 0, fmt.Errorf("type mismatch in comparison: int64 vs %T", b)
		}
		if va < vb {
			return -1, nil
		}
		if va > vb {
			return 1, nil
		}
		return 0, nil
	case string:
		vb, ok := b.(string)
		if !ok {
			return 0, fmt.Errorf("type mismatch in comparison: string vs %T", b)
		}
		return strings.Compare(va, vb), nil
	default:
		return 0, fmt.Errorf("unsupported comparison type %T", a)
	}
}

func evalExprVM(e *Expr, env map[string]any) (any, error) {
	if e == nil {
		return nil, fmt.Errorf("nil expression")
	}
	switch e.Kind {
	case ExprInt:
		return e.Int, nil
	case ExprDec:
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return e.Ty.Min, nil
		}
		scale := max(fracLength(e.Str), 1)
		v, reason := scaleDecimalRaw(e.Str, scale)
		if reason != "" {
			return nil, fmt.Errorf("invalid decimal literal %q: %s", e.Str, reason)
		}
		return v, nil
	case ExprStr:
		return e.Str, nil
	case ExprBool:
		return e.Bool, nil
	case ExprVar:
		v, ok := env[e.Name]
		if !ok {
			return nil, fmt.Errorf("undefined variable %q", e.Name)
		}
		return v, nil
	case ExprCall:
		return evalCallVM(e, env)
	default:
		return nil, fmt.Errorf("unsupported expr kind %q", e.Kind)
	}
}

func evalIntVM(e *Expr, env map[string]any) (int64, error) {
	v, err := evalExprVM(e, env)
	if err != nil {
		return 0, err
	}
	n, ok := v.(int64)
	if !ok {
		return 0, fmt.Errorf("expected int64, got %T", v)
	}
	return n, nil
}

func evalStrVM(e *Expr, env map[string]any) (string, error) {
	v, err := evalExprVM(e, env)
	if err != nil {
		return "", err
	}
	s, ok := v.(string)
	if !ok {
		return "", fmt.Errorf("expected string, got %T", v)
	}
	return s, nil
}

func evalBoolVM(e *Expr, env map[string]any) (bool, error) {
	v, err := evalExprVM(e, env)
	if err != nil {
		return false, err
	}
	b, ok := v.(bool)
	if !ok {
		return false, fmt.Errorf("expected bool, got %T", v)
	}
	return b, nil
}

func evalOpinionVM(e *Expr, env map[string]any) (OpinionVal, error) {
	v, err := evalExprVM(e, env)
	if err != nil {
		return OpinionVal{}, err
	}
	ov, ok := v.(OpinionVal)
	if !ok {
		return OpinionVal{}, fmt.Errorf("expected opinion, got %T", v)
	}
	return ov, nil
}

func evalVecVM(e *Expr, env map[string]any) ([]any, error) {
	v, err := evalExprVM(e, env)
	if err != nil {
		return nil, err
	}
	if s, ok := v.([]any); ok {
		return s, nil
	}
	rv := reflect.ValueOf(v)
	if rv.IsValid() && rv.Kind() == reflect.Slice {
		out := make([]any, rv.Len())
		for i := 0; i < rv.Len(); i++ {
			out[i] = rv.Index(i).Interface()
		}
		return out, nil
	}
	return nil, fmt.Errorf("expected vec, got %T", v)
}

func evalExprVMWithScale(e *Expr, env map[string]any, targetScale int) (any, error) {
	if e != nil && targetScale > 0 && (e.Ty == nil || e.Ty.Kind == TyDecLit) {
		if e.Kind == ExprDec {
			v, reason := scaleDecimalRaw(e.Str, targetScale)
			if reason != "" {
				return nil, fmt.Errorf("invalid decimal literal %q: %s", e.Str, reason)
			}
			return v, nil
		}
		if e.Kind == ExprCall {
			switch e.Op {
			case "let":
				val, err := evalExprVM(e.Args[0], env)
				if err != nil {
					return nil, err
				}
				subEnv := maps.Clone(env)
				if subEnv == nil {
					subEnv = map[string]any{}
				}
				subEnv[e.Name] = val
				return evalExprVMWithScale(e.Args[1], subEnv, targetScale)
			case "promote_verified":
				guard, err := evalBoolVM(e.Args[1], env)
				if err != nil {
					return nil, err
				}
				if !guard {
					return nil, fmt.Errorf("E_UNPROVEN_PROMOTION_GATE: promote_verified guard evaluated to false")
				}
				return evalExprVMWithScale(e.Args[0], env, targetScale)
			case "promote_quorum":
				op, err := evalOpinionVM(e.Args[1], env)
				if err != nil {
					return nil, err
				}
				minB, err := evalIntVM(e.Args[2], env)
				if err != nil {
					return nil, err
				}
				maxU, err := evalIntVM(e.Args[3], env)
				if err != nil {
					return nil, err
				}
				if op.B < minB || op.U > maxU {
					return nil, fmt.Errorf("E_UNPROVEN_PROMOTION_GATE: promote_quorum threshold not met (belief=%d<%d or uncertainty=%d>%d)", op.B, minB, op.U, maxU)
				}
				return evalExprVMWithScale(e.Args[0], env, targetScale)
			}
		}
	}
	return evalExprVM(e, env)
}

func evalBinaryPairVM(e0, e1 *Expr, env map[string]any) (any, any, error) {
	sc0, sc1 := 0, 0
	if e0 != nil && e0.Ty != nil && e0.Ty.Kind == TyDecimal {
		sc1 = e0.Ty.Scale
	}
	if e1 != nil && e1.Ty != nil && e1.Ty.Kind == TyDecimal {
		sc0 = e1.Ty.Scale
	}
	l, err := evalExprVMWithScale(e0, env, sc0)
	if err != nil {
		return nil, nil, err
	}
	r, err := evalExprVMWithScale(e1, env, sc1)
	if err != nil {
		return nil, nil, err
	}
	return l, r, nil
}

func evalCallVM(e *Expr, env map[string]any) (any, error) {
	switch e.Op {
	// Short-circuit logic and conditional branches
	case "if":
		if len(e.Args) != 3 {
			return nil, fmt.Errorf("if expects 3 args")
		}
		cond, err := evalBoolVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		if cond {
			return evalExprVM(e.Args[1], env)
		}
		return evalExprVM(e.Args[2], env)

	case "and":
		for _, a := range e.Args {
			b, err := evalBoolVM(a, env)
			if err != nil {
				return nil, err
			}
			if !b {
				return false, nil
			}
		}
		return true, nil

	case "or":
		for _, a := range e.Args {
			b, err := evalBoolVM(a, env)
			if err != nil {
				return nil, err
			}
			if b {
				return true, nil
			}
		}
		return false, nil

	case "not":
		b, err := evalBoolVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		return !b, nil

	case "implies":
		lhs, err := evalBoolVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		if !lhs {
			return true, nil
		}
		return evalBoolVM(e.Args[1], env)

	// Comparisons and membership tests
	case "=":
		l, r, err := evalBinaryPairVM(e.Args[0], e.Args[1], env)
		if err != nil {
			return nil, err
		}
		return vmEqual(l, r), nil

	case "!=":
		l, r, err := evalBinaryPairVM(e.Args[0], e.Args[1], env)
		if err != nil {
			return nil, err
		}
		return !vmEqual(l, r), nil

	case "<", "<=", ">", ">=":
		l, r, err := evalBinaryPairVM(e.Args[0], e.Args[1], env)
		if err != nil {
			return nil, err
		}
		cmp, err := vmCompare(l, r)
		if err != nil {
			return nil, err
		}
		switch e.Op {
		case "<":
			return cmp < 0, nil
		case "<=":
			return cmp <= 0, nil
		case ">":
			return cmp > 0, nil
		default:
			return cmp >= 0, nil
		}

	case "in":
		target, err := evalExprVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		for i := 1; i < len(e.Args); i++ {
			cand, err := evalExprVM(e.Args[i], env)
			if err != nil {
				return nil, err
			}
			if vmEqual(target, cand) {
				return true, nil
			}
		}
		return false, nil

	// Integer / fixed-point decimal arithmetic (with signed 64-bit overflow protection)
	case "let":
		val, err := evalExprVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		subEnv := maps.Clone(env)
		if subEnv == nil {
			subEnv = map[string]any{}
		}
		subEnv[e.Name] = val
		return evalExprVM(e.Args[1], subEnv)

	case "+":
		targetScale := 0
		for _, a := range e.Args {
			if a != nil && a.Ty != nil && a.Ty.Kind == TyDecimal {
				targetScale = a.Ty.Scale
				break
			}
		}
		evalAddArg := func(arg *Expr) (int64, error) {
			var v any
			var err error
			if targetScale > 0 {
				v, err = evalExprVMWithScale(arg, env, targetScale)
			} else {
				v, err = evalExprVM(arg, env)
			}
			if err != nil {
				return 0, err
			}
			n, ok := v.(int64)
			if !ok {
				return 0, fmt.Errorf("expected int64, got %T", v)
			}
			return n, nil
		}
		acc, err := evalAddArg(e.Args[0])
		if err != nil {
			return nil, err
		}
		for i := 1; i < len(e.Args); i++ {
			rhs, err := evalAddArg(e.Args[i])
			if err != nil {
				return nil, err
			}
			acc, err = checkedAddInt64(acc, rhs)
			if err != nil {
				return nil, err
			}
		}
		return acc, nil

	case "-":
		l, err := evalIntVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		r, err := evalIntVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		return checkedSubInt64(l, r)

	case "mul_bounded":
		l, err := evalIntVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		r, err := evalIntVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		return checkedMulInt64(l, r)

	case "min":
		l, err := evalIntVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		r, err := evalIntVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		return min(l, r), nil

	case "max":
		l, err := evalIntVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		r, err := evalIntVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		return max(l, r), nil

	case "abs":
		v, err := evalIntVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		return checkedAbsInt64(v)

	case "scale_mul":
		val, err := evalIntVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		num, err := evalIntVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		denom, err := evalIntVM(e.Args[2], env)
		if err != nil {
			return nil, err
		}
		return scaleMulChecked(val, num, denom, e.RoundMode)

	// String and vector operations
	case "len":
		v, err := evalExprVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		switch x := v.(type) {
		case string:
			return int64(utf8.RuneCountInString(x)), nil
		case []any:
			return int64(len(x)), nil
		default:
			rv := reflect.ValueOf(v)
			if rv.IsValid() && rv.Kind() == reflect.Slice {
				return int64(rv.Len()), nil
			}
			return nil, fmt.Errorf("len expects str or vec, got %T", v)
		}

	case "trim":
		s, err := evalStrVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		return strings.TrimSpace(s), nil

	case "upper":
		s, err := evalStrVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		return strings.ToUpper(s), nil

	case "lower":
		s, err := evalStrVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		return strings.ToLower(s), nil

	// Date operations
	case "date":
		s, err := evalStrVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		if !isIsoDateVM(s) {
			return nil, fmt.Errorf("invalid date literal %q", s)
		}
		return s, nil

	case "date_diff":
		a, err := evalStrVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		b, err := evalStrVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		return IsoToDay(a) - IsoToDay(b), nil

	// Composite record operations
	case "get":
		v, err := evalExprVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		m, ok := v.(map[string]any)
		if !ok {
			return nil, fmt.Errorf("get expects record, got %T", v)
		}
		fv, exists := m[e.Name]
		if !exists {
			return nil, fmt.Errorf("record missing field %q", e.Name)
		}
		return fv, nil

	case "record_lit":
		rec := make(map[string]any, len(e.FieldNames))
		for i, fn := range e.FieldNames {
			v, err := evalExprVM(e.Args[i], env)
			if err != nil {
				return nil, err
			}
			rec[fn] = v
		}
		return rec, nil

	// Vector algebra and bounded quantifiers
	case "vec_lit":
		elems := make([]any, len(e.Args))
		for i, a := range e.Args {
			v, err := evalExprVM(a, env)
			if err != nil {
				return nil, err
			}
			elems[i] = v
		}
		return elems, nil

	case "at":
		vec, err := evalVecVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		idx, err := evalIntVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		if idx < 0 || idx >= int64(len(vec)) {
			return nil, fmt.Errorf("E_INDEX_OUT_OF_BOUNDS: index %d out of bounds for vec length %d", idx, len(vec))
		}
		return vec[idx], nil

	case "vec_sum":
		vec, err := evalVecVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		var sum int64
		for _, el := range vec {
			n, ok := el.(int64)
			if !ok {
				n, ok = toInt64Strict(el)
				if !ok {
					return nil, fmt.Errorf("vec_sum expects int64/decimal elements, got %T", el)
				}
			}
			sum, err = checkedAddInt64(sum, n)
			if err != nil {
				return nil, err
			}
		}
		return sum, nil

	case "vec_map_sum":
		vec, err := evalVecVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		var sum int64
		for _, el := range vec {
			m, ok := el.(map[string]any)
			if !ok || m == nil {
				return nil, fmt.Errorf("vec_map_sum expects record elements, got %T", el)
			}
			fv, exists := m[e.Name]
			if !exists {
				return nil, fmt.Errorf("record missing field %q", e.Name)
			}
			n, ok := fv.(int64)
			if !ok {
				n, ok = toInt64Strict(fv)
				if !ok {
					return nil, fmt.Errorf("vec_map_sum field %q expects int64/decimal, got %T", e.Name, fv)
				}
			}
			sum, err = checkedAddInt64(sum, n)
			if err != nil {
				return nil, err
			}
		}
		return sum, nil

	case "forall_vec":
		vec, err := evalVecVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		if len(vec) == 0 {
			return true, nil
		}
		subEnv := maps.Clone(env)
		if subEnv == nil {
			subEnv = map[string]any{}
		}
		for _, el := range vec {
			subEnv[e.Name] = el
			ok, err := evalBoolVM(e.Args[1], subEnv)
			if err != nil {
				return nil, err
			}
			if !ok {
				return false, nil
			}
		}
		return true, nil

	case "exists_vec":
		vec, err := evalVecVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		if len(vec) == 0 {
			return false, nil
		}
		subEnv := maps.Clone(env)
		if subEnv == nil {
			subEnv = map[string]any{}
		}
		for _, el := range vec {
			subEnv[e.Name] = el
			ok, err := evalBoolVM(e.Args[1], subEnv)
			if err != nil {
				return nil, err
			}
			if ok {
				return true, nil
			}
		}
		return false, nil

	// Subjective logic and cognitive promotion operators
	case "opinion":
		bVal, err := evalIntVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		dVal, err := evalIntVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		uVal, err := evalIntVM(e.Args[2], env)
		if err != nil {
			return nil, err
		}
		aVal, err := evalIntVM(e.Args[3], env)
		if err != nil {
			return nil, err
		}
		ov := OpinionVal{B: bVal, D: dVal, U: uVal, A: aVal}
		if !ov.Valid() {
			return nil, fmt.Errorf("E_OPINION_SIMPLEX: invalid opinion (%d, %d, %d, %d)", bVal, dVal, uVal, aVal)
		}
		return ov, nil

	case "belief":
		ov, err := evalOpinionVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		return ov.B, nil

	case "disbelief":
		ov, err := evalOpinionVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		return ov.D, nil

	case "uncertainty":
		ov, err := evalOpinionVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		return ov.U, nil

	case "expected_prob":
		ov, err := evalOpinionVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		return ov.ExpectedProb(), nil

	case "consensus":
		w1, err := evalOpinionVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		w2, err := evalOpinionVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		return OpinionConsensus(w1, w2)

	case "decay":
		w, err := evalOpinionVM(e.Args[0], env)
		if err != nil {
			return nil, err
		}
		factor, err := evalIntVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		return OpinionDecay(w, factor), nil

	case "promote_quorum":
		op, err := evalOpinionVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		minB, err := evalIntVM(e.Args[2], env)
		if err != nil {
			return nil, err
		}
		maxU, err := evalIntVM(e.Args[3], env)
		if err != nil {
			return nil, err
		}
		if op.B < minB || op.U > maxU {
			return nil, fmt.Errorf("E_UNPROVEN_PROMOTION_GATE: promote_quorum threshold not met (belief=%d<%d or uncertainty=%d>%d)", op.B, minB, op.U, maxU)
		}
		if e.Args[0].Kind == ExprDec && e.Ty != nil && e.Ty.Kind == TyDecimal {
			v, reason := scaleDecimalRaw(e.Args[0].Str, e.Ty.Scale)
			if reason != "" {
				return nil, fmt.Errorf("invalid decimal literal %q: %s", e.Args[0].Str, reason)
			}
			return v, nil
		}
		return evalExprVM(e.Args[0], env)

	case "promote_verified":
		guard, err := evalBoolVM(e.Args[1], env)
		if err != nil {
			return nil, err
		}
		if !guard {
			return nil, fmt.Errorf("E_UNPROVEN_PROMOTION_GATE: promote_verified guard evaluated to false")
		}
		if e.Args[0].Kind == ExprDec && e.Ty != nil && e.Ty.Kind == TyDecimal {
			v, reason := scaleDecimalRaw(e.Args[0].Str, e.Ty.Scale)
			if reason != "" {
				return nil, fmt.Errorf("invalid decimal literal %q: %s", e.Args[0].Str, reason)
			}
			return v, nil
		}
		return evalExprVM(e.Args[0], env)

	default:
		return nil, fmt.Errorf("unsupported operator %q", e.Op)
	}
}

// ---------- Rule, Memory, and Transform Evaluation Entry Points ----------

// failedClause represents a clause that evaluated to false; non-nil err indicates a runtime evaluation error.
type failedClause struct {
	*RequireClause
	err error
}

func failedClausesVM(clauses []RequireClause, env map[string]any) []failedClause {
	var failed []failedClause
	for i := range clauses {
		if ok, err := evalBoolVM(clauses[i].Expr, env); err != nil || !ok {
			failed = append(failed, failedClause{&clauses[i], err})
		}
	}
	return failed
}

func evalClausesVM(clauses []RequireClause, env map[string]any) []string {
	var errs []string
	for _, f := range failedClausesVM(clauses, env) {
		if f.err != nil {
			errs = append(errs, f.err.Error())
		} else {
			errs = append(errs, f.Code)
		}
	}
	return errs
}

// EvalRuleVM evaluates type validation and all require conditions for the given rule in the interpreter VM.
func EvalRuleVM(ast ProgramAst, unit string, input map[string]any) VMEvalResult {
	var rule *RuleDecl
	for i := range ast.Rules {
		if ast.Rules[i].Name == unit {
			rule = &ast.Rules[i]
			break
		}
	}
	if rule == nil {
		return VMEvalResult{Ok: false, Errors: []string{"unknown_rule:" + unit}}
	}
	env, errs := validateInputsVM(rule.Resolved, input)
	if len(errs) > 0 {
		return VMEvalResult{Ok: false, Errors: errs}
	}
	if reqErrs := evalClausesVM(rule.Requires, env); len(reqErrs) > 0 {
		return VMEvalResult{Ok: false, Errors: reqErrs}
	}
	return VMEvalResult{Ok: true}
}

// EvalMemoryVM evaluates type validation and all invariant conditions for the given crystallized memory in the interpreter VM.
func EvalMemoryVM(ast ProgramAst, unit string, input map[string]any) VMEvalResult {
	var mem *MemoryDecl
	for i := range ast.Memories {
		if ast.Memories[i].Name == unit {
			mem = &ast.Memories[i]
			break
		}
	}
	if mem == nil {
		return VMEvalResult{Ok: false, Errors: []string{"unknown_memory:" + unit}}
	}
	env, errs := validateInputsVM(mem.Resolved, input)
	if len(errs) > 0 {
		return VMEvalResult{Ok: false, Errors: errs}
	}
	if invErrs := evalClausesVM(mem.Invariants, env); len(invErrs) > 0 {
		return VMEvalResult{Ok: false, Errors: invErrs}
	}
	return VMEvalResult{Ok: true}
}

// EvalTransformVM evaluates input validation, require checks, emit computation, output bounds checks, and ensures checks for the given transform in the interpreter VM.
func EvalTransformVM(ast ProgramAst, unit string, input map[string]any) VMTransformResult {
	var tr *TransformDecl
	for i := range ast.Transforms {
		if ast.Transforms[i].Name == unit {
			tr = &ast.Transforms[i]
			break
		}
	}
	if tr == nil {
		return VMTransformResult{Ok: false, Errors: []string{"unknown_transform:" + unit}}
	}
	env, errs := validateInputsVM(tr.ResolvedInputs, input)
	if len(errs) > 0 {
		return VMTransformResult{Ok: false, Errors: errs}
	}
	if reqErrs := evalClausesVM(tr.Requires, env); len(reqErrs) > 0 {
		return VMTransformResult{Ok: false, Errors: reqErrs}
	}

	outTypes := make(map[string]RType, len(tr.ResolvedOutputs))
	for _, f := range tr.ResolvedOutputs {
		outTypes[f.Name] = f.Ty
	}

	internalOut := make(map[string]any, len(tr.Emits))
	externalOut := make(map[string]any, len(tr.Emits))
	var emitErrs []string
	for _, em := range tr.Emits {
		val, err := evalExprVM(em.Expr, env)
		if err != nil {
			emitErrs = append(emitErrs, err.Error())
			continue
		}
		internalOut[em.Field] = val
		if oTy, ok := outTypes[em.Field]; ok {
			externalOut[em.Field] = vmToExternal(val, oTy)
		} else {
			externalOut[em.Field] = val
		}
	}
	if len(emitErrs) > 0 {
		return VMTransformResult{Ok: false, Errors: emitErrs}
	}

	var outErrs []string
	for _, f := range tr.ResolvedOutputs {
		validateInternalOutputVM(internalOut[f.Name], externalOut[f.Name], "output:"+f.Name, f.Ty, &outErrs)
	}
	if len(outErrs) > 0 {
		return VMTransformResult{Ok: false, Errors: outErrs}
	}

	if len(tr.Ensures) > 0 {
		ensEnv := maps.Clone(env)
		for k, v := range internalOut {
			ensEnv[k] = v
		}
		if ensErrs := evalClausesVM(tr.Ensures, ensEnv); len(ensErrs) > 0 {
			return VMTransformResult{Ok: false, Errors: ensErrs}
		}
	}

	return VMTransformResult{Ok: true, Value: externalOut}
}

// ---------- Flow Execution and Principal-Bound Gates ----------

// CreateFlowCtxVM creates the initial runtime context for the given flow.
func CreateFlowCtxVM(ast ProgramAst, flowName string) (FlowRuntimeCtx, error) {
	for i := range ast.Flows {
		if ast.Flows[i].Name == flowName {
			return FlowRuntimeCtx{
				State:       ast.Flows[i].Start,
				PassedGates: []string{},
				PassedRules: []string{},
				LoopCounts:  map[string]int64{},
			}, nil
		}
	}
	return FlowRuntimeCtx{}, fmt.Errorf("unknown_flow:%s", flowName)
}

func isPrincipalBoundKind(p string) bool {
	return p == "human" || p == "verifier" || p == "agent"
}

func evalFlowRequiredUnitVM(ast ProgramAst, unit string, input map[string]any) (bool, []string) {
	for i := range ast.Rules {
		if ast.Rules[i].Name == unit {
			r := EvalRuleVM(ast, unit, input)
			return r.Ok, r.Errors
		}
	}
	for i := range ast.Memories {
		if ast.Memories[i].Name == unit {
			r := EvalMemoryVM(ast, unit, input)
			return r.Ok, r.Errors
		}
	}
	for i := range ast.Transforms {
		if ast.Transforms[i].Name == unit {
			r := EvalTransformVM(ast, unit, input)
			return r.Ok, r.Errors
		}
	}
	return false, []string{"unknown_rule:" + unit}
}

// StepFlowVM advances a flow by one transition in the VM, enforcing loop limits, shared budgets, rule/memory/transform checks, principal-bound capability tokens, and monotonic FencingToken.
func StepFlowVM(ast ProgramAst, flowName string, ctx FlowRuntimeCtx, action string, ruleInputs map[string]map[string]any, capToken *CapabilityToken, fencing *FencingTracker) VMFlowStepResult {
	var flow *FlowDecl
	for i := range ast.Flows {
		if ast.Flows[i].Name == flowName {
			flow = &ast.Flows[i]
			break
		}
	}
	if flow == nil {
		return VMFlowStepResult{Ok: false, Error: "unknown_flow:" + flowName}
	}

	var edge *EdgeDecl
	for i := range flow.Edges {
		if flow.Edges[i].From == ctx.State && flow.Edges[i].Action == action {
			edge = &flow.Edges[i]
			break
		}
	}
	if edge == nil {
		return VMFlowStepResult{Ok: false, Error: "illegal_transition"}
	}

	loopKey := edge.From + "->" + edge.To + ":" + edge.Action
	used := ctx.LoopCounts[loopKey]
	if edge.MaxLoops != nil && used >= *edge.MaxLoops {
		return VMFlowStepResult{Ok: false, Error: "loop_limit_exceeded"}
	}

	budgetLimits := make(map[string]int64, len(flow.Budgets))
	for _, b := range flow.Budgets {
		budgetLimits[b.Name] = b.Limit
	}
	for _, b := range edge.UsesBudgets {
		if ctx.LoopCounts["budget:"+b] >= budgetLimits[b] {
			return VMFlowStepResult{Ok: false, Error: "loop_limit_exceeded"}
		}
	}

	// 1. Verify principal-bound gate capability tokens (stateless signature and authorization check)
	needsPrincipalCap := false
	for _, g := range edge.Passes {
		principal := flow.GatePrincipals[g]
		if !isPrincipalBoundKind(principal) {
			continue
		}
		needsPrincipalCap = true
		if capToken == nil {
			return VMFlowStepResult{
				Ok:    false,
				Error: fmt.Sprintf("E_PRINCIPAL_UNAUTHORIZED: gate %q requires principal %q capability token", g, principal),
			}
		}
		if err := VerifyCapabilityToken(*capToken, principal, g, ""); err != nil {
			return VMFlowStepResult{Ok: false, Error: err.Error()}
		}
	}
	if needsPrincipalCap && capToken != nil && fencing != nil {
		if err := fencing.checkStale(flowName, capToken.FencingToken); err != nil {
			return VMFlowStepResult{Ok: false, Error: err.Error()}
		}
	}

	// 2. Evaluate edge requires_rule checks (supporting Rule, Memory, and Transform)
	for _, rn := range edge.RequiresRules {
		var inp map[string]any
		var hasInput bool
		if ruleInputs != nil {
			inp, hasInput = ruleInputs[rn]
		}
		if !hasInput || inp == nil {
			return VMFlowStepResult{
				Ok:         false,
				Error:      "rule_failed:" + rn,
				RuleErrors: []string{"missing_rule_input"},
			}
		}
		if ok, rErrs := evalFlowRequiredUnitVM(ast, rn, inp); !ok {
			return VMFlowStepResult{
				Ok:         false,
				Error:      "rule_failed:" + rn,
				RuleErrors: rErrs,
			}
		}
	}

	// 3. Strict transition semantics: clear old credentials first -> add newly passed credentials on this edge
	gates := make([]string, 0, len(ctx.PassedGates)+len(edge.Passes))
	for _, g := range ctx.PassedGates {
		if !slices.Contains(edge.ClearsGates, g) {
			gates = append(gates, g)
		}
	}
	for _, g := range edge.Passes {
		if !slices.Contains(gates, g) {
			gates = append(gates, g)
		}
	}

	rules := make([]string, 0, len(ctx.PassedRules)+len(edge.RequiresRules))
	for _, rn := range ctx.PassedRules {
		if !slices.Contains(edge.ClearsRules, rn) {
			rules = append(rules, rn)
		}
	}
	for _, rn := range edge.RequiresRules {
		if !slices.Contains(rules, rn) {
			rules = append(rules, rn)
		}
	}

	// 4. Verify required gate and rule credentials for all triggered effects
	for _, eff := range edge.Effects {
		for _, rg := range flow.RequireGates {
			if rg.Effect == eff && !slices.Contains(gates, rg.Gate) {
				return VMFlowStepResult{Ok: false, Error: "gate_missing:" + rg.Gate}
			}
		}
		for _, rr := range flow.RequireRules {
			if rr.Effect == eff && !slices.Contains(rules, rr.Rule) {
				return VMFlowStepResult{Ok: false, Error: "rule_missing:" + rr.Rule}
			}
		}
	}

	// 5. After all checks pass, advance monotonic FencingToken to prevent replay attacks
	nextFencing := ctx.LastFencing
	if needsPrincipalCap && capToken != nil {
		if fencing != nil {
			if err := fencing.ValidateAndAdvance(flowName, capToken.FencingToken); err != nil {
				return VMFlowStepResult{Ok: false, Error: err.Error()}
			}
		}
		if capToken.FencingToken > nextFencing {
			nextFencing = capToken.FencingToken
		}
	}

	nextLoops := make(map[string]int64, len(ctx.LoopCounts)+1+len(edge.UsesBudgets))
	for k, v := range ctx.LoopCounts {
		nextLoops[k] = v
	}
	nextLoops[loopKey] = used + 1
	for _, b := range edge.UsesBudgets {
		nextLoops["budget:"+b] = ctx.LoopCounts["budget:"+b] + 1
	}

	return VMFlowStepResult{
		Ok: true,
		Ctx: FlowRuntimeCtx{
			State:       edge.To,
			PassedGates: gates,
			PassedRules: rules,
			LoopCounts:  nextLoops,
			LastFencing: nextFencing,
		},
		Effects: slices.Clone(edge.Effects),
	}
}

// ---------- Parallel Batch Rule/Memory Evaluation ----------

// EvalBatchParallelVM evaluates a batch of inputs concurrently using a bounded worker pool, preserving input order without data races.
func EvalBatchParallelVM(ast ProgramAst, unit string, inputs []map[string]any) []VMEvalResult {
	n := len(inputs)
	if n == 0 {
		return []VMEvalResult{}
	}

	isMemory := false
	isRule := false
	for i := range ast.Rules {
		if ast.Rules[i].Name == unit {
			isRule = true
			break
		}
	}
	if !isRule {
		for i := range ast.Memories {
			if ast.Memories[i].Name == unit {
				isMemory = true
				break
			}
		}
	}

	evalOne := func(in map[string]any) VMEvalResult {
		if isMemory {
			return EvalMemoryVM(ast, unit, in)
		}
		return EvalRuleVM(ast, unit, in)
	}

	results := make([]VMEvalResult, n)
	if n == 1 {
		results[0] = evalOne(inputs[0])
		return results
	}

	workers := runtime.GOMAXPROCS(0)
	if workers < 1 {
		workers = 1
	}
	if workers > n {
		workers = n
	}

	jobs := make(chan int, n)
	for i := 0; i < n; i++ {
		jobs <- i
	}
	close(jobs)

	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for idx := range jobs {
				results[idx] = evalOne(inputs[idx])
			}
		}()
	}
	wg.Wait()
	return results
}
