package alang

import (
	"fmt"
	"math/rand"
	"slices"
	"strings"
	"testing"
)

// claimGen generates small random transforms where outputs often shadow inputs and let/loop variables reuse names,
// targeting the places where checkers most easily misresolve variables.
type claimGen struct{ r *rand.Rand }

func (g *claimGen) pick(choices ...string) string { return choices[g.r.Intn(len(choices))] }

func (g *claimGen) integer(depth int, names []string) string {
	sub := func() string { return g.integer(depth-1, names) }
	if depth <= 0 || g.r.Intn(4) == 0 {
		return g.pick(append([]string{fmt.Sprint(g.r.Intn(24) - 6), fmt.Sprint(g.r.Intn(4)), "(len s)", "(len v)", "(get p x)", "(get p y)"}, names...)...)
	}
	switch g.r.Intn(18) {
	case 0, 1:
		return "(+ " + sub() + " " + sub() + ")"
	case 2:
		return "(- " + sub() + " " + sub() + ")"
	case 3:
		return "(min " + sub() + " " + sub() + ")"
	case 4:
		return "(max " + sub() + " " + sub() + ")"
	case 5:
		return "(abs " + sub() + ")"
	case 6, 7:
		return fmt.Sprintf("(scale_mul %s %d %d %s)", sub(), g.r.Intn(7)-2, g.r.Intn(4)+1, g.pick("round_floor", "round_ceil", "round_half_even"))
	case 8, 9:
		return "(if " + g.condition(depth-1, names) + " " + sub() + " " + sub() + ")"
	case 10:
		return "(let ((" + g.pick("k", "a", "b") + " " + sub() + ")) " + g.integer(depth-1, append([]string{"a", "b"}, names...)) + ")"
	case 11:
		if g.r.Intn(4) == 0 {
			return "(at v " + sub() + ")"
		}
		i := sub()
		return g.pick("(if (and (>= "+i+" 0) (< "+i+" (len v))) (at v "+i+") 0)", "(if (or (< "+i+" 0) (>= "+i+" (len v))) 0 (at v "+i+"))")
	case 12:
		return g.pick("(vec_sum v)", "(vec_map_sum q x)", "(vec_map_sum q y)")
	case 13, 14:
		return "(mul_bounded " + sub() + " " + sub() + ")"
	case 15: // Often overflows int64
		return fmt.Sprintf("(min (mul_bounded %s %d) 9)", g.pick(sub(), "(max 0 (min 4 "+sub()+"))"), int64(400_000_000_000_000_000)*int64(1+g.r.Intn(9)))
	case 16: // Same name as input, but a different value
		return g.pick("(let ((v (vec_lit (int -40 40) "+sub()+" 9))) (vec_sum v))", "(let ((p (record_lit W (x "+sub()+") (y 9)))) (get p x))")
	default:
		return "(promote_verified " + sub() + " " + g.condition(g.r.Intn(2), names) + ")"
	}
}

func (g *claimGen) condition(depth int, names []string) string {
	sub := func() string { return g.condition(depth-1, names) }
	num := func() string { return g.integer(depth, names) }
	if depth <= 0 || g.r.Intn(3) == 0 {
		return g.pick("f", "(not f)", "(>= a 0)", "(<= a 5)", "(< a (len v))", "(<= b 9)", "(>= (get p x) 5)", "(= (len v) 2)", `(= s "ab")`, "(>= (belief o) 600000)", "(<= (uncertainty o) 200000)")
	}
	switch g.r.Intn(12) {
	case 0:
		return "(and " + sub() + " " + sub() + ")"
	case 1:
		return "(or " + sub() + " " + sub() + ")"
	case 2:
		return "(not " + sub() + ")"
	case 3:
		return "(implies " + sub() + " " + sub() + ")"
	case 4:
		return "(if " + sub() + " " + sub() + " " + sub() + ")"
	case 5:
		return "(let ((" + g.pick("k", "a", "b") + " " + num() + ")) " + g.condition(depth-1, append([]string{"a", "b"}, names...)) + ")"
	case 6:
		return "(" + g.pick("forall_vec", "exists_vec") + " " + g.pick("k", "a") + " v " + sub() + ")"
	case 7, 8: // Both sides are close, often barely true or barely false
		n := num()
		return fmt.Sprintf("(%s %s (+ %s %d))", g.pick("<=", "<", ">=", ">", "=", "!="), n, n, g.r.Intn(4)-1)
	case 9: // Compare against a large constant, almost always true
		return fmt.Sprintf("(%s %s %d)", g.pick("<=", ">="), num(), g.r.Intn(200)-100)
	default:
		return "(" + g.pick("<=", "<", ">=", ">", "=", "!=") + " " + num() + " " + num() + ")"
	}
}

func (g *claimGen) spec() string {
	var sb strings.Builder
	sb.WriteString(`(module "m") (type P (record (x (int 0 9)) (y (int -9 9)))) (type W (record (x (int -30 30)) (y (int -30 30))))
(transform t
  (inputs (a (int -3 9)) (b (int 0 20)) (f bool) (s (str 0 4)) (v (vec (int -3 6) 0 3)) (p P) (q (vec P 0 2)) (o opinion))
`)
	in := []string{"a", "b"}
	type output struct{ name, ty, emit string }
	var outs []output
	add := func(name, ty, emit string) { outs = append(outs, output{name, ty, emit}) }
	bounds := func() string { return "(int " + g.pick("-60", "-12", "0") + " " + g.pick("9", "25", "60") + ")" }
	add("x", bounds(), g.integer(2, in))
	names := []string{"a", "b", "x"}
	if g.r.Intn(2) == 0 {
		add("a", bounds(), g.integer(2, in))
	}
	if g.r.Intn(3) == 0 {
		add("b", bounds(), g.pick("b", "(+ b 1)", "(if f 0 b)"))
	}
	if g.r.Intn(3) == 0 {
		add("f", "bool", g.condition(1, in))
	}
	if g.r.Intn(3) == 0 {
		add("s", "(str "+g.pick("0", "1")+" 4)", g.pick("s", "(trim s)", `(if f s "ab")`))
	}
	if g.r.Intn(3) == 0 {
		add("v", "(vec (int -3 "+g.pick("6", "3")+") 0 3)", g.pick("v", "(vec_lit (int -3 6) 1 a)", "(if f v (vec_lit (int -3 6) 2))"))
	}
	if g.r.Intn(3) == 0 {
		if g.r.Intn(3) == 0 {
			add("p", "P", g.pick("p", "(if f p (record_lit P (x 1) (y 2)))"))
		} else {
			add("p", "W", "(record_lit W (x "+g.integer(1, in)+") (y "+g.integer(1, in)+"))")
		}
	}
	if g.r.Intn(3) == 0 {
		add("o", "opinion", g.pick("o", "(decay o 500000)", "(if f o (decay o 900000))"))
	}
	sb.WriteString("  (outputs")
	for _, o := range outs {
		fmt.Fprintf(&sb, " (%s %s)", o.name, o.ty)
	}
	sb.WriteString(")\n")
	for i := range g.r.Intn(5) {
		fmt.Fprintf(&sb, "  (require %s \"R%d\")\n", g.condition(max(g.r.Intn(4)-1, 0), in), i)
	}
	for _, o := range outs {
		fmt.Fprintf(&sb, "  (emit %s %s)\n", o.name, o.emit)
	}
	for i := range 1 + g.r.Intn(3) {
		fmt.Fprintf(&sb, "  (ensures %s \"E%d\")\n", g.condition(2, names), i)
	}
	return sb.String() + ")"
}

// brokenClaims evaluates one input in the interpreter and returns the properties refuted by it.
func brokenClaims(tr TransformDecl, input map[string]any) map[string]bool {
	broken := map[string]bool{}
	env, errs := validateInputsVM(tr.ResolvedInputs, input)
	if len(errs) > 0 {
		return broken
	}
	rejected := false // When output is out of range, evaluation stops before checking postconditions.
	blame := func(err error) {
		switch msg := err.Error(); {
		case strings.HasPrefix(msg, "E_INDEX_OUT_OF_BOUNDS"):
			broken["index_in_bounds"] = true
		case strings.Contains(msg, "promote_verified guard"):
			broken["epistemic_promotion_proven:verified"] = true
		case msg == "E_INT64_OVERFLOW" && !rejected:
			broken["no_int64_overflow"] = true
		}
	}
	for _, req := range tr.Requires {
		ok, err := evalBoolVM(req.Expr, env)
		if err != nil && !strings.Contains(err.Error(), "promote_verified guard") {
			blame(err) // Earlier requires hold, so this must evaluate; promotions may rely on later requires.
		}
		if err != nil || !ok {
			return broken
		}
	}
	post := map[string]any{}
	for k, val := range env {
		post[k] = val
	}
	for _, em := range tr.Emits {
		val, err := evalExprVM(em.Expr, env)
		if err != nil {
			blame(err)
			return broken
		}
		post[em.Field] = val
	}
	for _, o := range tr.ResolvedOutputs {
		var bad []string
		validateInternalOutputVM(post[o.Name], vmToExternal(post[o.Name], o.Ty), o.Name, o.Ty, &bad)
		for _, b := range bad {
			broken["output_within_bounds:"+b[:strings.LastIndexByte(b, ':')]] = true
			rejected = true
		}
	}
	for _, ens := range tr.Ensures {
		if ok, err := evalBoolVM(ens.Expr, post); err != nil {
			blame(err)
		} else if !ok {
			broken["postcondition_proven:"+ens.Code] = true
		}
	}
	for _, p := range tr.Promotions {
		scope := env
		if p.Scope == "ensures" {
			scope = post
		}
		// Guards referencing loop variables have no single value and cannot be evaluated directly.
		if ok, err := evalBoolVM(p.GuardExpr, scope); err == nil && !ok {
			broken["epistemic_promotion_proven:verified"] = true
		}
	}
	return broken
}

// Properties claimed proven must have no interpreter counterexample; refuted properties must be listed as unproven obligations.
func TestReprovenClaimsHoldInTheInterpreter(t *testing.T) {
	compareClaimsWithInterpreter(t, 20261229, 400)
}

func compareClaimsWithInterpreter(t *testing.T, seed int64, wantSpecs int) {
	g := &claimGen{r: rand.New(rand.NewSource(seed))}
	proven, refuted := map[string]int{}, map[string]int{}
	specs, tried := 0, 0
	for ; specs < wantSpecs; tried++ {
		if tried > 20*wantSpecs {
			t.Fatalf("only %d of %d random specs compile", specs, tried)
		}
		src := g.spec()
		res := Compile(src, CompileOptions{})
		if !res.Ok {
			continue
		}
		claims := reproveUnit(res.Ast, "t")
		if slices.Equal(claims.names, []string{"all_requires_satisfiable"}) {
			continue // Contradictory preconditions cannot obtain a certificate.
		}
		specs++
		tr := res.Ast.Transforms[0]
		inputs := newParityGen(fmt.Sprint(specs), src)
		broken := map[string]bool{}
		for range 60 {
			input := inputs.input(tr.ResolvedInputs)
			for claim := range brokenClaims(tr, input) {
				if ok, listed := claims.proven[claim]; ok || !listed {
					t.Fatalf("%q (proven %v, listed %v) is broken by this input: %v\n%s", claim, ok, listed, input, src)
				}
				broken[claim] = true
			}
		}
		kind := func(claim string) string { return strings.SplitN(claim, ":", 2)[0] }
		for claim := range broken {
			refuted[kind(claim)]++
		}
		for _, claim := range claims.names {
			if claims.proven[claim] {
				proven[kind(claim)]++
			}
		}
	}
	t.Logf("%d specs from %d attempts; proven %v; refuted %v", specs, tried, proven, refuted)
	for _, kind := range []string{"output_within_bounds", "postcondition_proven", "epistemic_promotion_proven", "index_in_bounds", "no_int64_overflow"} {
		if proven[kind] < 5 || refuted[kind] < 5 {
			t.Errorf("%s: proven %d, refuted %d; the random specs no longer exercise it", kind, proven[kind], refuted[kind])
		}
	}
}
