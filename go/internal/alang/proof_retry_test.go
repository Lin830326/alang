package alang

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
)

func readHardProof(t *testing.T, name string) string {
	t.Helper()
	b, err := os.ReadFile(filepath.Join("testdata", "hard_proofs", name))
	if err != nil {
		t.Fatal(err)
	}
	return strings.ReplaceAll(string(b), "\r\n", "\n")
}

// Valid computations that fail in a batched query should pass when queried individually.
func TestHardArithmeticIsProvenOneQuestionAtATime(t *testing.T) {
	requireZ3ForTest(t)
	for _, name := range []string{"order_quote", "payslip_v2"} {
		t.Run(name, func(t *testing.T) {
			res := Compile(readHardProof(t, name+".alang"), CompileOptions{Z3: true, Strict: true})
			if !res.Ok || res.Summary.Z3 != "ok" || len(res.Proofs) != 1 {
				t.Fatalf("want a full proof, got z3=%s diags=%+v", res.Summary.Z3, res.Diagnostics)
			}
			// The witness attached to the proof must actually pass evaluation.
			if got := EvalTransformVM(res.Ast, res.Proofs[0].Unit, res.Proofs[0].Witness); !got.Ok {
				t.Fatalf("witness %v does not pass: %+v", res.Proofs[0].Witness, got)
			}
			for code, in := range res.Proofs[0].RequireCounterexamples {
				if got := EvalTransformVM(res.Ast, res.Proofs[0].Unit, in); got.Ok || !slices.Contains(got.Errors, code) {
					t.Fatalf("counterexample for %s does not trigger it: %+v", code, got)
				}
			}
		})
	}
}

// Invalid computations must not be accepted just because they are retried individually.
func TestHardArithmeticStillRejectsWrongPrograms(t *testing.T) {
	requireZ3ForTest(t)
	replace := func(src, from, to string) string {
		if strings.Count(src, from) != 1 {
			t.Fatalf("%q must appear once", from)
		}
		return strings.Replace(src, from, to, 1)
	}

	quote := readHardProof(t, "order_quote.alang")
	conflict := replace(quote, "  (emit qty_off", `  (require (>= qty 500) "E_BIG")
  (require (or rush (<= qty 499)) "E_SMALL")
  (require (= region "island") "E_ISLAND")
  (emit qty_off`)
	res := Compile(conflict, CompileOptions{Z3: true, Strict: true})
	if res.Ok || !phaseBHasDiagSeverity(res.Diagnostics, "E_RULE_CONTRADICTION", "error") {
		t.Fatalf("conflicting rules were accepted: %+v", res.Diagnostics)
	}
	for _, d := range res.Diagnostics {
		if d.Code != "E_RULE_CONTRADICTION" {
			continue
		}
		core := d.Counterexample.(map[string]any)["unsat_core"].([]string)
		slices.Sort(core)
		if want := []string{"E_BIG", "E_ISLAND", "E_RUSH", "E_SMALL"}; !slices.Equal(core, want) {
			t.Fatalf("want conflict %v, got %v", want, core)
		}
	}

	tight := replace(readHardProof(t, "payslip_v2.alang"), "(gross (decimal 0.00 1000000.00 2))", "(gross (decimal 0.00 800000.00 2))")
	res = Compile(tight, CompileOptions{Z3: true, Strict: true})
	if res.Ok || !phaseBHasDiagSeverity(res.Diagnostics, "E_OUTPUT_OUT_OF_RANGE", "error") {
		t.Fatalf("out-of-range output was accepted: %+v", res.Diagnostics)
	}
}

var reAnyAnswer = regexp.MustCompile(`(?m)^(sat|unsat)\r?$`)

// Batched and individual queries must reach the same verdict: force batched queries to return unknown/timeout and compare results across all specs.
func TestAskingAloneAgreesWithAskingTogether(t *testing.T) {
	requireZ3ForTest(t)
	orig := ruleZ3Query
	t.Cleanup(func() { ruleZ3Query = orig })
	summary := func(res CompileResult) string {
		out := []string{fmt.Sprint(res.Ok, " ", res.Summary.Z3)}
		for _, d := range res.Diagnostics {
			line := d.Unit + " " + d.Code
			if m, ok := d.Counterexample.(map[string]any); ok && d.Code == "E_RULE_CONTRADICTION" {
				core := slices.Clone(m["unsat_core"].([]string))
				slices.Sort(core)
				line += fmt.Sprint(" ", core)
			}
			out = append(out, line)
		}
		for _, p := range res.Proofs {
			b, _ := json.Marshal(p.ProvenProperties)
			out = append(out, p.Unit+" "+string(b))
		}
		return strings.Join(out, "\n")
	}

	sources := map[string]string{
		"contradiction": `(module "m") (rule r (inputs (x (int 0 9)) (y (int 0 9))) (require (> x 5) "E_A") (require (< y 8) "E_B") (require (< x 3) "E_C"))`,
		"dead rule":     `(module "m") (rule r (inputs (x (int 0 9))) (require (> x 5) "E_A") (require (> x 3) "E_B"))`,
		"tautology":     `(module "m") (rule r (inputs (x (int 0 9))) (require (>= x 0) "E_A"))`,
		"out of range":  `(module "m") (transform t (inputs (x (int 0 9))) (outputs (y (int 0 9))) (emit y (+ x 1)))`,
		"bad ensures":   `(module "m") (transform t (inputs (x (int 0 9))) (outputs (y (int 0 20))) (emit y (+ x x)) (ensures (> y x) "E_UP"))`,
	}
	for _, f := range repoSpecFiles(t) {
		b, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		if f != filepath.Join("testdata", "hard_proofs", "payslip_v2.alang") && f != filepath.Join("testdata", "hard_proofs", "order_quote.alang") {
			sources[f] = string(b)
		}
	}
	var alone atomic.Int64
	for name, src := range sources {
		opts := CompileOptions{Z3: true, Strict: true, BaseDir: filepath.Dir(name)}
		ruleZ3Query = orig
		want := summary(Compile(src, opts))
		for _, mode := range []string{"unknown", "timeout"} {
			ruleZ3Query = func(script string) (string, bool, error) {
				if strings.Count(script, `(echo "__Q_`) == 1 {
					alone.Add(1)
					return orig(script)
				}
				if mode == "timeout" {
					return "", false, errZ3Timeout
				}
				out, hit, err := orig(script)
				return reAnyAnswer.ReplaceAllString(out, "unknown"), hit, err
			}
			if got := summary(Compile(src, opts)); got != want {
				t.Errorf("%s (batch %s)\n--- together\n%s\n--- alone\n%s", name, mode, want, got)
			}
		}
	}
	if alone.Load() < 50 {
		t.Fatalf("only %d questions were asked alone", alone.Load())
	}
}

// When individual retry also yields no answer, stay rejected without waiting for every query to time out.
func TestNoAnswerStaysRejected(t *testing.T) {
	origAvail, origQuery := ruleZ3Available, ruleZ3Query
	t.Cleanup(func() { ruleZ3Available, ruleZ3Query = origAvail, origQuery })
	ruleZ3Available = func() bool { return true }
	calls := 0
	ruleZ3Query = func(string) (string, bool, error) { calls++; return "", false, errZ3Timeout }
	res := Compile(readHardProof(t, "payslip_v2.alang"), CompileOptions{Z3: true})
	if res.Ok || !phaseBHasDiagSeverity(res.Diagnostics, "E_Z3_UNKNOWN", "error") {
		t.Fatalf("unanswered proof was accepted: %+v", res.Diagnostics)
	}
	if calls != 2 {
		t.Fatalf("want the batch and one single question, got %d calls", calls)
	}
}
