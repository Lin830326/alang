package alang

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func compileForCert(t *testing.T, src, baseDir string, z3 bool) CompileResult {
	t.Helper()
	res := Compile(src, CompileOptions{Z3: z3, Strict: z3, BaseDir: baseDir})
	if !res.Ok {
		t.Fatalf("compile failed: %+v", res.Diagnostics)
	}
	return res
}

// Every compilable spec in the repository must verify after certificate issuance.
func TestIssuedCertificatesVerifyForShippedSpecs(t *testing.T) {
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available")
	}
	root := filepath.Join("..", "..", "..")
	var files []string
	for _, pat := range []string{"examples/*.alang", "docs/benchmarks/specs/*.alang"} {
		m, err := filepath.Glob(filepath.Join(root, filepath.FromSlash(pat)))
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, m...)
	}
	// Properties provable by Z3 but not by certificates (outputs computed piecewise with if).
	wantNotCertified := map[string][]string{
		"a2a_live_arena.alang": {"postcondition_proven:net_total_positive", "postcondition_proven:net_total_within_cap"},
	}
	checked := 0
	for _, f := range files {
		name := filepath.Base(f)
		if strings.HasPrefix(name, "bad_") {
			continue
		}
		t.Run(name, func(t *testing.T) {
			src, err := os.ReadFile(f)
			if err != nil {
				t.Fatal(err)
			}
			res := compileForCert(t, string(src), filepath.Dir(f), true)
			certs, notCertified, err := IssueCheckedProofCertificates(res.Ast, res.Proofs, "")
			if err != nil {
				t.Fatal(err)
			}
			for _, c := range certs {
				if err := VerifyProofCertificate(c, res.Ast); err != nil {
					t.Errorf("%s: %v", c.Unit, err)
				}
			}
			var got []string
			for _, n := range notCertified {
				got = append(got, n.Property)
				for _, c := range certs {
					if c.Unit == n.Unit && slices.Contains(c.ProvenProperties, n.Property) {
						t.Errorf("%s is listed as not certified but still claimed", n.Property)
					}
				}
			}
			if !slices.Equal(got, wantNotCertified[name]) {
				t.Errorf("not certified = %v, want %v", got, wantNotCertified[name])
			}
			checked += len(certs)
		})
	}
	if checked < 20 {
		t.Fatalf("only %d certificates were checked", checked)
	}
}

const sameTermSpec = `(module "m")
(transform pay
  (inputs (gross (int 100 100000)) (fee (int 0 1000)))
  (outputs (net (int 0 200000)) (kept (int 0 200000)) (total (int 0 200000)))
  (emit net (scale_mul gross 9250 10000 round_half_even))
  (emit kept (scale_mul (scale_mul gross 9250 10000 round_half_even) 500 10000 round_half_even))
  (emit total (+ (scale_mul (scale_mul gross 9250 10000 round_half_even) 500 10000 round_half_even) (scale_mul gross 9250 10000 round_half_even) fee))
  (ensures (>= total (+ net kept)) "E_TOTAL"))`

func TestSameScaleMulExpressionIsOneValue(t *testing.T) {
	res := compileForCert(t, sameTermSpec, "", false)
	claims := reproveUnit(res.Ast, "pay")
	if unproven := claims.unproven(); len(unproven) != 0 {
		t.Fatalf("unproven: %v", unproven)
	}
	for _, fp := range claims.farkas {
		if err := VerifyFarkasProof(fp); err != nil {
			t.Fatalf("%s: %v", fp.Theorem, err)
		}
		if err := ValidateFarkasProofAgainstAst(res.Ast, "pay", fp); err != nil {
			t.Fatalf("%s: %v", fp.Theorem, err)
		}
		usesSameTerm := slices.ContainsFunc(fp.Constraints, func(c LinearConstraint) bool { return strings.HasPrefix(c.Label, "same_term:") })
		// Already-provable items must not change, otherwise previously issued certificates would fail verification.
		if want := fp.Theorem == "postcondition_proven:E_TOTAL"; usesSameTerm != want {
			t.Errorf("%s: uses same_term = %v, want %v", fp.Theorem, usesSameTerm, want)
		}
	}
}

// Similar-looking but distinct expressions must not be treated as the same value: all postconditions below are false and must remain unproven.
func TestDifferentScaleMulExpressionsStayDifferent(t *testing.T) {
	const unit = `(module "m")
(transform f
  (inputs (x (int 0 1000)) (y (int 0 1000)) (flag bool))
  (outputs (a (int 0 3000)) (b (int 0 3000)) (c (int 0 3000)))
  (emit a A)
  (emit b B)
  (emit c C)
  (ensures (>= b a) "E_FALSE"))`
	const first = "(scale_mul x 5000 10000 round_floor)"
	cases := map[string][3]string{
		"different_numerator":   {first, "(scale_mul x 4999 10000 round_floor)", "0"},
		"different_denominator": {first, "(scale_mul x 5000 10001 round_floor)", "0"},
		"different_input":       {first, "(scale_mul y 5000 10000 round_floor)", "0"},
		"different_constant":    {"(scale_mul (+ x 1) 5000 10000 round_floor)", first, "0"},
		"different_rounding":    {"(scale_mul x 5000 10000 round_ceil)", first, "0"},
		"different_inner": {
			"(scale_mul (scale_mul x 9000 10000 round_floor) 5000 10000 round_floor)",
			"(scale_mul (scale_mul y 9000 10000 round_floor) 5000 10000 round_floor)", "0"},
	}
	run := func(name, src string) {
		t.Run(name, func(t *testing.T) {
			res := compileForCert(t, src, "", false)
			if claims := reproveUnit(res.Ast, "f"); !slices.Contains(claims.unproven(), "postcondition_proven:E_FALSE") {
				t.Fatalf("false postcondition was not reported as unproven: %+v", claims)
			}
			forged, err := IssueProofCertificates(res.Ast, []RuleProof{{
				Unit: "f", Kind: "transform", ProvenProperties: []string{"postcondition_proven:E_FALSE"},
				Witness: map[string]any{"x": int64(0), "y": int64(0), "flag": false},
			}}, "")
			if err != nil {
				t.Fatal(err)
			}
			if err := VerifyProofCertificate(forged[0], res.Ast); err == nil {
				t.Fatal("a certificate with a false claim was accepted")
			}
		})
	}
	for name, c := range cases {
		run(name, strings.NewReplacer(" A)", " "+c[0]+")", " B)", " "+c[1]+")", " C)", " "+c[2]+")").Replace(unit))
	}
	// When the first output bails out midway, aux variable IDs are reused and must not inherit the old expression.
	run("reused_aux_id", strings.NewReplacer(
		" A)", " (+ "+first+" (if flag 1 0)))",
		" B)", " (scale_mul y 5000 10000 round_floor))",
		" C)", " "+first+")",
		"(>= b a)", "(>= b c)").Replace(unit))
}
