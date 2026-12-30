package alang

import (
	"fmt"
	"math"
	"math/big"
	"strings"
)

// When the interpreter errors mid-evaluation (integer overflow, out-of-bounds index, invalid opinion components, failed promotion guard), it rejects the input.
// Z3 arithmetic has no runtime "error"; encoding only the condition's value would treat such inputs as accepted, making relaxations appear equivalent.
// This file encodes "definedness" as conditions as well. Always-defined expressions add nothing, which covers most rules.

const smtTrue = "true"

// meAllOf joins conditions with and, skipping trivially true ones.
func meAllOf(parts ...string) string {
	kept := make([]string, 0, len(parts))
	for _, p := range parts {
		if p != smtTrue {
			kept = append(kept, p)
		}
	}
	return meAndExpr(kept)
}

// meOnlyIf encodes "then is required only when cond holds".
func meOnlyIf(cond, then string) string {
	if then == smtTrue {
		return smtTrue
	}
	return "(=> " + cond + " " + then + ")"
}

// meSmtAccepts encodes "the interpreter evaluates e without error and the result is true".
func meSmtAccepts(e *Expr, env *meSmtEnv, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	if e != nil && e.Kind == ExprCall {
		switch e.Op {
		case "and":
			parts := make([]string, len(e.Args))
			for i, arg := range e.Args {
				parts[i] = meSmtAccepts(arg, env, depth+1)
			}
			return "(and " + strings.Join(parts, " ") + ")"
		case "implies":
			return meAllOf(
				meSmtDefined(e.Args[0], env, depth+1),
				"(=> "+meSmtExprD(e.Args[0], env, depth+1)+" "+meSmtAccepts(e.Args[1], env, depth+1)+")",
			)
		case "if":
			return meAllOf(
				meSmtDefined(e.Args[0], env, depth+1),
				"(ite "+meSmtExprD(e.Args[0], env, depth+1)+" "+meSmtAccepts(e.Args[1], env, depth+1)+" "+meSmtAccepts(e.Args[2], env, depth+1)+")",
			)
		case "let":
			return meAllOf(
				meSmtDefined(e.Args[0], env, depth+1),
				meSmtAccepts(e.Args[1], env.withBoundExpr(e.Name, e.Args[0]), depth+1),
			)
		case "forall_vec":
			return meAllOf(
				meSmtDefined(e.Args[0], env, depth+1),
				meSmtVecQuant(true, e.Name, e.Args[0], env, e.Args[1], env, depth+1, meSmtAccepts),
			)
		}
	}
	return meAllOf(meSmtDefined(e, env, depth), meSmtExprD(e, env, depth))
}

// meSmtDefined encodes "the interpreter evaluates e without error". Evaluation order and short-circuiting must match evalCallVM.
func meSmtDefined(e *Expr, env *meSmtEnv, depth int) string {
	if e == nil {
		return smtNoExactForm()
	}
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	if e.Kind != ExprCall {
		return smtTrue
	}
	defined := func(arg *Expr) string { return meSmtDefined(arg, env, depth+1) }

	switch e.Op {
	case "and", "or":
		rest := smtTrue
		for i := len(e.Args) - 1; i >= 0; i-- {
			if rest != smtTrue {
				goesOn := meSmtExprD(e.Args[i], env, depth+1)
				if e.Op == "or" {
					goesOn = "(not " + goesOn + ")"
				}
				rest = meOnlyIf(goesOn, rest)
			}
			rest = meAllOf(defined(e.Args[i]), rest)
		}
		return rest
	case "in":
		rest := smtTrue
		for i := len(e.Args) - 1; i >= 1; i-- {
			if rest != smtTrue {
				rest = meOnlyIf("(not "+meSmtEq(e.Args[0], e.Args[i], env, env, depth+1)+")", rest)
			}
			rest = meAllOf(defined(e.Args[i]), rest)
		}
		return meAllOf(defined(e.Args[0]), rest)
	case "implies":
		rest := defined(e.Args[1])
		if rest != smtTrue {
			rest = meOnlyIf(meSmtExprD(e.Args[0], env, depth+1), rest)
		}
		return meAllOf(defined(e.Args[0]), rest)
	case "if":
		return meAllOf(defined(e.Args[0]), meEitherBranch(e.Args[0], env, depth, defined(e.Args[1]), defined(e.Args[2])))
	case "let":
		return meAllOf(defined(e.Args[0]), meSmtDefined(e.Args[1], env.withBoundExpr(e.Name, e.Args[0]), depth+1))
	case "forall_vec", "exists_vec":
		return meAllOf(defined(e.Args[0]), meSmtVecQuantDefined(e.Op == "forall_vec", e.Name, e.Args[0], env, e.Args[1], env, depth+1))
	case "promote_verified":
		return meAllOf(meSmtAccepts(e.Args[1], env, depth+1), defined(e.Args[0]))
	}

	parts := make([]string, 0, len(e.Args)+1)
	for _, arg := range e.Args {
		parts = append(parts, defined(arg))
	}
	switch e.Op {
	case "at":
		parts = append(parts, meSmtIndexInRange(e.Args[0], e.Args[1], env, depth+1))
	case "+":
		parts = append(parts, meSmtSumFits(e, env, depth+1))
	case "-", "mul_bounded", "scale_mul", "abs":
		lo, hi := meIntBoundsUnclamped(e, env, depth+1)
		if !lo.IsInt64() || !hi.IsInt64() {
			own, at := meOwnAndComparisonScale(e, env, depth+1)
			parts = append(parts, meSmtFitsInt64(meEmitNumericAtScale(e, at, env, depth+1), at-own))
		}
	case "vec_sum", "vec_map_sum":
		parts = append(parts, meSmtVecSumFits(e, e.Args[0], env, depth+1))
	case "opinion":
		parts = append(parts, meSmtOpinionIsValid(e, env, depth+1))
	case "promote_quorum":
		parts = append(parts,
			fmt.Sprintf("(>= %s %s)", meSmtOpinionComp(e.Args[1], "b", env, depth+1), smtInt(e.Args[2].Int)),
			fmt.Sprintf("(<= %s %s)", meSmtOpinionComp(e.Args[1], "u", env, depth+1), smtInt(e.Args[3].Int)),
		)
	}
	return meAllOf(parts...)
}

func meEitherBranch(cond *Expr, env *meSmtEnv, depth int, yes, no string) string {
	if yes == smtTrue && no == smtTrue {
		return smtTrue
	}
	return "(ite " + meSmtExprD(cond, env, depth+1) + " " + yes + " " + no + ")"
}

// meSmtVecQuantDefined: quantifiers evaluate elements sequentially from the first and stop once determined, so every element up to the stopping point must be defined.
func meSmtVecQuantDefined(isForall bool, varName string, vecExpr *Expr, vecEnv *meSmtEnv, bodyExpr *Expr, bodyEnv *meSmtEnv, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	v, venv := meResolveVecExpr(vecExpr, vecEnv, depth)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprCall && v.Op == "if" {
		return meEitherBranch(v.Args[0], venv, depth,
			meSmtVecQuantDefined(isForall, varName, v.Args[1], venv, bodyExpr, bodyEnv, depth+1),
			meSmtVecQuantDefined(isForall, varName, v.Args[2], venv, bodyExpr, bodyEnv, depth+1))
	}
	goesOn := func(env *meSmtEnv) string {
		value := meSmtExprD(bodyExpr, env, depth+1)
		if isForall {
			return value
		}
		return "(not " + value + ")"
	}

	elems, anySym := meQuantElems("me_def", varName, v, venv, bodyEnv, depth)
	if anySym != "" {
		ok := meSmtDefined(bodyExpr, elems[0].env, depth+1)
		if ok == smtTrue {
			return smtTrue
		}
		earlier, earlierSym := meQuantElems("me_stop", varName, v, venv, bodyEnv, depth)
		stopped := meAllOf(
			fmt.Sprintf("(and (>= %s 0) (< %s %s))", earlierSym, earlierSym, anySym),
			meSmtDefined(bodyExpr, earlier[0].env, depth+1),
			"(not "+goesOn(earlier[0].env)+")",
		)
		return fmt.Sprintf("(forall ((%s Int)) (=> %s (or %s (exists ((%s Int)) %s))))", anySym, elems[0].present, ok, earlierSym, stopped)
	}
	rest := smtTrue
	for i := len(elems) - 1; i >= 0; i-- {
		if rest != smtTrue {
			rest = meOnlyIf(goesOn(elems[i].env), rest)
		}
		rest = meAllOf(meSmtDefined(bodyExpr, elems[i].env, depth+1), rest)
		if elems[i].present != "" {
			rest = meOnlyIf(elems[i].present, rest)
		}
	}
	return rest
}

func meSmtIndexInRange(vecExpr, idxExpr *Expr, env *meSmtEnv, depth int) string {
	v, _ := meResolveVecExpr(vecExpr, env, depth)
	shortest := int64(0)
	if v != nil && v.Kind == ExprCall && v.Op == "vec_lit" {
		shortest = int64(len(v.Args))
	} else if meReadsInput(vecExpr, env, depth) && v.Ty != nil {
		shortest = v.Ty.Min
	}
	lo, hi := meIntBounds(idxExpr, env, depth)
	if lo.Sign() >= 0 && hi.Cmp(big.NewInt(shortest)) < 0 {
		return smtTrue
	}
	idx := meSmtIntValue(idxExpr, env, depth)
	return fmt.Sprintf("(and (>= %s 0) (< %s %s))", idx, idx, meSmtVecLen(vecExpr, env, depth))
}

func meSmtOpinionIsValid(e *Expr, env *meSmtEnv, depth int) string {
	allLiteral := true
	comps := make([]string, 4)
	for i, arg := range e.Args {
		allLiteral = allLiteral && arg.Kind == ExprInt
		comps[i] = meSmtIntValue(arg, env, depth)
	}
	if allLiteral {
		return smtTrue // Already checked at compile time
	}
	parts := make([]string, 0, 5)
	for _, c := range comps {
		parts = append(parts, fmt.Sprintf("(and (>= %s 0) (<= %s %d))", c, c, OpinionScale))
	}
	return meAllOf(append(parts, fmt.Sprintf("(= (+ %s %s %s) %d)", comps[0], comps[1], comps[2], OpinionScale))...)
}

// ---------- int64 bounds ----------

// Results such as string length, date diff, and opinion components are far below this bound
var meSmallResult = big.NewInt(1 << 40)

// meOwnAndComparisonScale returns the expression's own decimal scale and the scale needed for lossless encoding.
func meOwnAndComparisonScale(e *Expr, env *meSmtEnv, depth int) (own, at int) {
	if e.Ty != nil {
		own = meTypeScale(*e.Ty)
	}
	return own, max(own, meMaxScaleInExpr(e, env, depth))
}

// meSmtFitsInt64: value is already multiplied by 10^extraScale, so the bounds must be scaled too.
func meSmtFitsInt64(value string, extraScale int) string {
	return fmt.Sprintf("(and (>= %s %s) (<= %s %s))",
		value, meSmtBigInt(meMulPow10(math.MinInt64, extraScale)),
		value, meSmtBigInt(meMulPow10(math.MaxInt64, extraScale)))
}

// meSmtRunningSumsFit: the interpreter accumulates left to right, and every intermediate sum must fit in range.
func meSmtRunningSumsFit(terms []string, extraScale int) string {
	parts := make([]string, 0, len(terms))
	for i := 2; i <= len(terms); i++ {
		parts = append(parts, meSmtFitsInt64("(+ "+strings.Join(terms[:i], " ")+")", extraScale))
	}
	return meAllOf(parts...)
}

func meSmtSumFits(e *Expr, env *meSmtEnv, depth int) string {
	total := newMeSumBounds()
	for _, arg := range e.Args {
		total.add(meIntBounds(arg, env, depth))
	}
	if total.fits() {
		return smtTrue
	}
	own, at := meOwnAndComparisonScale(e, env, depth)
	terms := make([]string, len(e.Args))
	for i, arg := range e.Args {
		terms[i] = meEmitNumericAtScale(arg, at, env, depth)
	}
	return meSmtRunningSumsFit(terms, at-own)
}

func meSmtVecSumFits(sum, vecExpr *Expr, env *meSmtEnv, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	v, venv := meResolveVecExpr(vecExpr, env, depth)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprCall && v.Op == "if" {
		return meEitherBranch(v.Args[0], venv, depth, meSmtVecSumFits(sum, v.Args[1], venv, depth+1), meSmtVecSumFits(sum, v.Args[2], venv, depth+1))
	}
	if meVecSumBounds(v, venv, sum.Name, depth).fits() {
		return smtTrue
	}
	own, at := meOwnAndComparisonScale(sum, env, depth)
	return meSmtRunningSumsFit(meVecSumTerms(v, venv, sum.Name, at, depth), at-own)
}

// meSumBounds returns the minimum and maximum possible values at any step during accumulation.
type meSumBounds struct{ lo, hi *big.Int }

func newMeSumBounds() *meSumBounds { return &meSumBounds{new(big.Int), new(big.Int)} }

func (s *meSumBounds) add(lo, hi *big.Int) {
	if lo.Sign() < 0 {
		s.lo.Add(s.lo, lo)
	}
	if hi.Sign() > 0 {
		s.hi.Add(s.hi, hi)
	}
}

func (s *meSumBounds) fits() bool { return s.lo.IsInt64() && s.hi.IsInt64() }

// meVecSumBounds: v is already resolved and is neither let nor if.
func meVecSumBounds(v *Expr, venv *meSmtEnv, field string, depth int) *meSumBounds {
	total := newMeSumBounds()
	if v.Kind == ExprCall && v.Op == "vec_lit" {
		for _, elem := range v.Args {
			total.add(meIntBounds(meElemField(elem, field), venv, depth))
		}
		return total
	}
	lo, hi := big.NewInt(math.MinInt64), big.NewInt(math.MaxInt64)
	count := big.NewInt(1024)
	if v.Ty != nil && v.Ty.Kind == TyVec {
		count = big.NewInt(v.Ty.Max)
		elem := v.Ty.Elem
		if field != "" {
			elem = meFieldType(elem, field)
		}
		if elem != nil && meReadsInput(v, venv, depth) {
			lo, hi = big.NewInt(elem.Min), big.NewInt(elem.Max)
		}
	}
	total.add(new(big.Int).Mul(lo, count), new(big.Int).Mul(hi, count))
	return total
}

// meElemField accesses a field of a list element; an empty field refers to the element itself.
func meElemField(elem *Expr, field string) *Expr {
	if field == "" {
		return elem
	}
	return &Expr{Kind: ExprCall, Op: "get", Name: field, Args: []*Expr{elem}, Ty: meFieldType(elem.Ty, field)}
}

func meFieldType(ty *RType, field string) *RType {
	if ty != nil {
		for i := range ty.Fields {
			if ty.Fields[i].Name == field {
				return &ty.Fields[i].Ty
			}
		}
	}
	return nil
}

// meReadsInput checks whether e directly reads an input. Inputs are range-checked on entry so their declared types can be trusted;
// records and vecs constructed inside rules are not range-checked.
func meReadsInput(e *Expr, env *meSmtEnv, depth int) bool {
	for ; e != nil && depth < maxSmtDepth; depth++ {
		if e.Kind == ExprVar {
			be, bound := env.lookupExpr(e.Name)
			if !bound {
				return true
			}
			e, env = be.e, be.env
			continue
		}
		if e.Kind != ExprCall {
			return false
		}
		switch e.Op {
		case "get", "at", "promote_quorum", "promote_verified":
			e = e.Args[0]
		default:
			return false
		}
	}
	return false
}

// meIntBounds returns the value range of e when statically determinable, in e's own decimal scale.
// When uncertain it returns the full int64 range: callers only add extra checks, never drop required ones.
func meIntBounds(e *Expr, env *meSmtEnv, depth int) (lo, hi *big.Int) {
	lo, hi = meIntBoundsUnclamped(e, env, depth)
	return big.NewInt(clampBigInt64(lo)), big.NewInt(clampBigInt64(hi))
}

func meIntBoundsUnclamped(e *Expr, env *meSmtEnv, depth int) (lo, hi *big.Int) {
	anyInt := func() (*big.Int, *big.Int) { return big.NewInt(math.MinInt64), big.NewInt(math.MaxInt64) }
	declared := func() (*big.Int, *big.Int) {
		if e.Ty == nil || !meIsNumericKind(e.Ty.Kind) {
			return anyInt()
		}
		return big.NewInt(e.Ty.Min), big.NewInt(e.Ty.Max)
	}
	if e == nil || depth >= maxSmtDepth {
		return anyInt()
	}
	arg := func(i int) (*big.Int, *big.Int) { return meIntBounds(e.Args[i], env, depth+1) }

	switch e.Kind {
	case ExprInt:
		return big.NewInt(e.Int), big.NewInt(e.Int)
	case ExprDec:
		return minDecimalScaled, maxDecimalScaled
	case ExprVar:
		if be, ok := env.lookupExpr(e.Name); ok {
			return be.intBounds(depth + 1)
		}
		return declared()
	case ExprCall:
		switch e.Op {
		case "get", "at":
			if meReadsInput(e, env, depth) {
				return declared()
			}
		case "len", "date_diff", "belief", "disbelief", "uncertainty", "expected_prob":
			return new(big.Int).Neg(meSmallResult), meSmallResult
		case "promote_quorum", "promote_verified":
			return arg(0)
		case "let":
			return meIntBounds(e.Args[1], env.withBoundExpr(e.Name, e.Args[0]), depth+1)
		case "if", "min", "max":
			first := len(e.Args) - 2
			aLo, aHi := arg(first)
			bLo, bHi := arg(first + 1)
			return minBig(aLo, bLo), maxBig(aHi, bHi)
		case "+":
			lo, hi = new(big.Int), new(big.Int)
			for i := range e.Args {
				aLo, aHi := arg(i)
				lo.Add(lo, aLo)
				hi.Add(hi, aHi)
			}
			return lo, hi
		case "-":
			aLo, aHi := arg(0)
			bLo, bHi := arg(1)
			return new(big.Int).Sub(aLo, bHi), new(big.Int).Sub(aHi, bLo)
		case "abs":
			aLo, aHi := arg(0)
			return new(big.Int), maxBig(new(big.Int).Abs(aLo), new(big.Int).Abs(aHi))
		case "mul_bounded", "scale_mul":
			aLo, aHi := arg(0)
			bLo, bHi := arg(1)
			lo, hi = productBounds(aLo, aHi, bLo, bHi)
			if e.Op == "scale_mul" && e.Args[2].Int > 0 {
				d := big.NewInt(e.Args[2].Int)
				one := big.NewInt(1)
				lo.Sub(lo.Div(lo, d), one)
				hi.Add(hi.Div(hi, d), one)
			}
			return lo, hi
		case "vec_sum", "vec_map_sum":
			v, venv := meResolveVecExpr(e.Args[0], env, depth)
			if v != nil && (v.Kind != ExprCall || v.Op != "if") {
				total := meVecSumBounds(v, venv, e.Name, depth+1)
				return total.lo, total.hi
			}
		}
	}
	return anyInt()
}

func productBounds(aLo, aHi, bLo, bHi *big.Int) (lo, hi *big.Int) {
	lo = new(big.Int).Mul(aLo, bLo)
	hi = new(big.Int).Set(lo)
	for _, c := range []*big.Int{new(big.Int).Mul(aLo, bHi), new(big.Int).Mul(aHi, bLo), new(big.Int).Mul(aHi, bHi)} {
		lo, hi = minBig(lo, c), maxBig(hi, c)
	}
	return new(big.Int).Set(lo), new(big.Int).Set(hi)
}

func minBig(a, b *big.Int) *big.Int {
	if a.Cmp(b) <= 0 {
		return a
	}
	return b
}

func maxBig(a, b *big.Int) *big.Int {
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}
