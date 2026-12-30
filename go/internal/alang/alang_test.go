package alang

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func repoRoot(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	return filepath.Clean(filepath.Join(wd, "..", "..", ".."))
}

func readRel(t *testing.T, rel string) string {
	t.Helper()
	b, err := os.ReadFile(filepath.Join(repoRoot(t), rel))
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

func diagCodes(r CompileResult) []string {
	var codes []string
	for _, d := range r.Diagnostics {
		if !slices.Contains(codes, d.Code) {
			codes = append(codes, d.Code)
		}
	}
	return codes
}

func TestGoodExamplesAndBench(t *testing.T) {
	for _, rel := range []string{
		"examples/outsourcing_rules.alang",
		"examples/defects_ai_flow.alang",
		"examples/outsourcing_etl.alang",
		"examples/quote_dual_approval.alang",
		"bench/shopfloor_alert.alang",
		"bench/quote_escalation.alang",
		"bench/erp_writeback.alang",
	} {
		t.Run(rel, func(t *testing.T) {
			r := Compile(readRel(t, rel), CompileOptions{Z3: true, Strict: true, SourceName: filepath.Base(rel)})
			if !r.Ok || r.Summary.Errors != 0 || r.Summary.Warnings != 0 || r.Summary.Z3 != "ok" {
				t.Fatalf("expected ok with z3, got ok=%v summary=%+v diags=%+v", r.Ok, r.Summary, r.Diagnostics)
			}
		})
	}
}

func TestBadExamples(t *testing.T) {
	t.Run("bad_implicit_cast", func(t *testing.T) {
		r := Compile(readRel(t, "examples/bad_implicit_cast.alang"), CompileOptions{})
		if r.Ok {
			t.Fatal("expected failure")
		}
		codes := diagCodes(r)
		for _, want := range []string{"E_MACRO_FORBIDDEN", "E_GLOBAL_STATE_FORBIDDEN", "E_IMPLICIT_CAST_FORBIDDEN", "E_ISOLATION_VIOLATION"} {
			if !slices.Contains(codes, want) {
				t.Fatalf("missing %s in %v", want, codes)
			}
		}
	})

	t.Run("bad_contradiction", func(t *testing.T) {
		r := Compile(readRel(t, "examples/bad_contradiction.alang"), CompileOptions{Z3: true})
		if r.Ok || !slices.Contains(diagCodes(r), "E_RULE_CONTRADICTION") {
			t.Fatalf("expected E_RULE_CONTRADICTION, got %+v", r.Diagnostics)
		}
	})

	t.Run("or_contradiction_z3_unsat_core", func(t *testing.T) {
		src := `(rule or_conflict
  (inputs (x (int 0 10)) (y (int 0 100)))
  (require (or (= x 1) (= x 2))        "x_is_1_or_2")
  (require (implies (= x 1) (= y 10))  "x1_means_y10")
  (require (implies (= x 2) (= y 10))  "x2_means_y10")
  (require (!= y 10)                   "y_not_10"))`
		noZ3 := Compile(src, CompileOptions{})
		if !noZ3.Ok {
			t.Fatalf("expected builtin ok, got %+v", noZ3.Diagnostics)
		}
		withZ3 := Compile(src, CompileOptions{Z3: true})
		if withZ3.Ok {
			t.Fatal("expected z3 failure")
		}
		var core []string
		for _, d := range withZ3.Diagnostics {
			if d.Code == "E_RULE_CONTRADICTION" {
				if m, ok := d.Counterexample.(map[string]any); ok {
					if arr, ok := m["unsat_core"].([]string); ok {
						core = arr
					}
				}
			}
		}
		slices.Sort(core)
		if !slices.Equal(core, []string{"x1_means_y10", "x2_means_y10", "x_is_1_or_2", "y_not_10"}) {
			t.Fatalf("unexpected unsat_core: %v", core)
		}
	})

	t.Run("bad_flow_bypass", func(t *testing.T) {
		r := Compile(readRel(t, "examples/bad_flow_bypass.alang"), CompileOptions{})
		codes := diagCodes(r)
		for _, want := range []string{"E_GATE_BYPASS", "E_UNBOUNDED_LOOP", "E_UNREACHABLE_STATE"} {
			if !slices.Contains(codes, want) {
				t.Fatalf("missing %s in %v", want, codes)
			}
		}
	})

	t.Run("bad_output_overflow", func(t *testing.T) {
		r := Compile(readRel(t, "examples/bad_output_overflow.alang"), CompileOptions{Z3: true})
		if r.Ok || !slices.Contains(diagCodes(r), "E_OUTPUT_OUT_OF_RANGE") {
			t.Fatalf("expected E_OUTPUT_OUT_OF_RANGE, got %+v", r.Diagnostics)
		}
	})

	t.Run("bad_dead_require_and_strict", func(t *testing.T) {
		src := readRel(t, "examples/bad_dead_require.alang")
		nonStrict := Compile(src, CompileOptions{Z3: true})
		if !nonStrict.Ok || !slices.Contains(diagCodes(nonStrict), "W_DEAD_REQUIRE") {
			t.Fatalf("expected ok + W_DEAD_REQUIRE, got %+v", nonStrict.Diagnostics)
		}
		strict := Compile(src, CompileOptions{Z3: true, Strict: true})
		if strict.Ok {
			t.Fatal("expected strict mode to fail on warning")
		}
	})

	t.Run("rule_bypass", func(t *testing.T) {
		src := `(rule r (inputs (x (int 0 10))) (require (> x 0) "pos"))
(flow f (states a b c) (start a) (ends c) (effects fire) (require_rule fire r)
  (edge a b (action "check") (requires_rule r))
  (edge a c (action "bypass") (effects fire))
  (edge b c (action "go") (effects fire)))`
		r := Compile(src, CompileOptions{})
		if r.Ok || !slices.Contains(diagCodes(r), "E_RULE_BYPASS") {
			t.Fatalf("expected E_RULE_BYPASS, got %+v", r.Diagnostics)
		}
	})
}

func TestThreeTargetsEndToEnd(t *testing.T) {
	tmp := t.TempDir()

	// 1. Emit TS + generated tests and run via node --test.
	for _, rel := range []string{"examples/outsourcing_etl.alang", "examples/quote_dual_approval.alang"} {
		base := strings.TrimSuffix(filepath.Base(rel), ".alang")
		tsPath := filepath.Join(tmp, base+".ts")
		testPath := filepath.Join(tmp, base+".test.ts")
		res := Compile(readRel(t, rel), CompileOptions{
			Z3: true, Strict: true, Emit: true, Target: TargetTS,
			EmitTests: true, TestImportPath: "./" + base + ".ts", SourceName: filepath.Base(rel),
		})
		if !res.Ok || res.Code == "" || res.TestsTs == "" {
			t.Fatalf("ts compile failed for %s: %+v", rel, res.Diagnostics)
		}
		if err := os.WriteFile(tsPath, []byte(res.Code), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(testPath, []byte(res.TestsTs), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := exec.Command("node", "--test", testPath).CombinedOutput()
		if err != nil {
			t.Fatalf("node --test failed for %s:\n%s\nerr=%v", rel, out, err)
		}
	}

	// 2. Emit Python 3.12 and verify syntax with py_compile.
	for _, rel := range []string{"examples/outsourcing_etl.alang", "examples/quote_dual_approval.alang"} {
		base := strings.TrimSuffix(filepath.Base(rel), ".alang")
		pyPath := filepath.Join(tmp, base+".py")
		res := Compile(readRel(t, rel), CompileOptions{Z3: true, Strict: true, Emit: true, Target: TargetPy, SourceName: filepath.Base(rel)})
		if !res.Ok || res.Code == "" {
			t.Fatalf("py compile failed: %+v", res.Diagnostics)
		}
		if err := os.WriteFile(pyPath, []byte(res.Code), 0o644); err != nil {
			t.Fatal(err)
		}
		if out, err := exec.Command("python", "-m", "py_compile", pyPath).CombinedOutput(); err != nil {
			t.Fatalf("py_compile failed:\n%s\nerr=%v", out, err)
		}
	}

	// 3. Emit Go and run tests in a temporary Go module.
	goDir := filepath.Join(tmp, "goverify")
	if err := os.MkdirAll(goDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(goDir, "go.mod"), []byte("module goverify\n\ngo 1.27\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, rel := range []string{"examples/outsourcing_etl.alang", "examples/quote_dual_approval.alang"} {
		base := strings.TrimSuffix(filepath.Base(rel), ".alang")
		res := Compile(readRel(t, rel), CompileOptions{Z3: true, Strict: true, Emit: true, Target: TargetGo, SourceName: filepath.Base(rel), GoPackage: "goverify"})
		if !res.Ok || res.Code == "" {
			t.Fatalf("go emit failed for %s: %+v", rel, res.Diagnostics)
		}
		if err := os.WriteFile(filepath.Join(goDir, base+".go"), []byte(res.Code), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	driver := `package goverify

import (
	"slices"
	"testing"
)

func TestGeneratedGoSpecs(t *testing.T) {
	ok := TransformNormalizeOutsourcingRow(NormalizeOutsourcingRowInput{
		WorkDate: "2026-11-20", Today: "2026-12-05", Output: 100, Inspected: 80, Defect: 5, Reason: "  scratch  ",
	})
	if !ok.Ok || ok.Value.GoodQty != 95 || !ok.Value.HasDefect || ok.Value.CleanReason != "scratch" {
		t.Fatalf("unexpected transform result: %+v", ok)
	}
	bad := TransformNormalizeOutsourcingRow(NormalizeOutsourcingRowInput{
		WorkDate: "2027-01-01", Today: "2026-12-05", Output: 100, Inspected: 80, Defect: 5, Reason: "",
	})
	if bad.Ok || !slices.Contains(bad.Errors, "future") || !slices.Contains(bad.Errors, "reason") {
		t.Fatalf("unexpected error result: %+v", bad)
	}

	ctx := CreateQuoteApproval()
	s1 := StepQuoteApproval(ctx, "submit", map[string]any{"quote_math": QuoteMathInput{Cost: 500, Price: 800, DiscountPct: 10}})
	if !s1.Ok { t.Fatalf("submit failed: %+v", s1) }
	s2 := StepQuoteApproval(s1.Ctx, "sales_ok", nil)
	if !s2.Ok { t.Fatalf("sales_ok failed: %+v", s2) }
	s3 := StepQuoteApproval(s2.Ctx, "prod_ok", nil)
	if !s3.Ok { t.Fatalf("prod_ok failed: %+v", s3) }
	s4 := StepQuoteApproval(s3.Ctx, "send", nil)
	if !s4.Ok || s4.Ctx.State != "sent" || !slices.Equal(s4.Effects, []string{"send_quote"}) {
		t.Fatalf("send failed: %+v", s4)
	}

	forged := QuoteApprovalContext{State: "approved", PassedGates: []string{"sales_approve"}, PassedRules: []string{"quote_math"}, LoopCounts: map[string]int{}}
	blocked := StepQuoteApproval(forged, "send", nil)
	if blocked.Ok || blocked.Error != "gate_missing:prod_approve" {
		t.Fatalf("expected gate_missing:prod_approve, got %+v", blocked)
	}
}
`
	if err := os.WriteFile(filepath.Join(goDir, "generated_test.go"), []byte(driver), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "test", "-v", "./...")
	cmd.Dir = goDir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("generated go test failed:\n%s\nerr=%v", out, err)
	}
}

func TestDiagnosticJSONShapeMatchesTS(t *testing.T) {
	r := Compile(readRel(t, "examples/bad_output_overflow.alang"), CompileOptions{Z3: true})
	b, err := json.Marshal(r)
	if err != nil {
		t.Fatal(err)
	}
	var m map[string]any
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if m["ok"] != false {
		t.Fatalf("expected ok=false, got %v", m["ok"])
	}
}

func TestV05EnumOutputsBuiltinsAndExplain(t *testing.T) {
	spec := `(module "ops_v05")
		(type Severity (enum "low" "medium" "high" "critical"))
		(transform sla_eval
			(inputs (due date) (today date) (severity Severity) (a (int -50 100)) (b (int -50 100)))
			(outputs (days_left (int 0 365)) (tier Severity) (low_bound (int -50 100)) (high_bound (int -50 100)) (spread (int 0 150)))
			(require (>= (date_diff due today) 0) "past_due")
			(require (<= (date_diff due today) 365) "too_far")
			(require (in severity "medium" "high" "critical") "ignore_low")
			(emit days_left (date_diff due today))
			(emit tier (if (>= (date_diff due today) 14) "low" (if (>= (date_diff due today) 3) "medium" "critical")))
			(emit low_bound (min a b))
			(emit high_bound (max a b))
			(emit spread (abs (- a b))))`

	// 1. Go compile + Z3 proof + Explain
	rZ3 := Compile(spec, CompileOptions{Z3: true, Strict: true, Emit: true, Target: TargetGo, SourceName: "ops_v05.alang", GoPackage: "v05verify"})
	if !rZ3.Ok || rZ3.Code == "" || rZ3.Summary.Z3 != "ok" {
		t.Fatalf("compile failed: %+v", rZ3.Diagnostics)
	}
	md := EmitExplain(rZ3, "ops_v05.alang")
	for _, want := range []string{"ops_v05", "Z3", "✅", "❌", "`past_due`", "(due, today)", "(a, b)", "(a - b)"} {
		if !strings.Contains(md, want) {
			t.Fatalf("explain missing %q\n---\n%s", want, md)
		}
	}

	// 2. Invalid enum member reports E_ENUM_MEMBER; unconstrained date_diff reports E_OUTPUT_OUT_OF_RANGE.
	badEnum := Compile(`(type S (enum "a" "b")) (transform t (inputs (x (int 0 5))) (outputs (s S)) (emit s (if (> x 2) "bad" "a")))`, CompileOptions{})
	if badEnum.Ok || !slices.Contains(diagCodes(badEnum), "E_ENUM_MEMBER") {
		t.Fatalf("expected E_ENUM_MEMBER, got %+v", badEnum.Diagnostics)
	}
	badIn := Compile(`(type S (enum "a" "b")) (rule r (inputs (s S)) (require (in s "a" "z") "ok"))`, CompileOptions{})
	if badIn.Ok || !slices.Contains(diagCodes(badIn), "E_ENUM_MEMBER") {
		t.Fatalf("expected E_ENUM_MEMBER on in, got %+v", badIn.Diagnostics)
	}
	badDateOob := Compile(`(transform d (inputs (a date) (b date)) (outputs (diff (int 0 30))) (require (>= (date_diff a b) 0) "ok") (emit diff (date_diff a b)))`, CompileOptions{Z3: true})
	if badDateOob.Ok || !slices.Contains(diagCodes(badDateOob), "E_OUTPUT_OUT_OF_RANGE") {
		t.Fatalf("expected E_OUTPUT_OUT_OF_RANGE, got %+v", badDateOob.Diagnostics)
	}

	// 3. Verify generated Go code compiles and runs cleanly (no unused imports).
	tmp := t.TempDir()
	goDir := filepath.Join(tmp, "v05verify")
	if err := os.MkdirAll(goDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(goDir, "go.mod"), []byte("module v05verify\n\ngo 1.27\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(goDir, "ops_v05.go"), []byte(rZ3.Code), 0o644); err != nil {
		t.Fatal(err)
	}
	driver := `package v05verify

import (
	"slices"
	"testing"
)

func TestV05GeneratedGo(t *testing.T) {
	ok := TransformSlaEval(SlaEvalInput{
		Due: "2024-03-01", Today: "2024-02-28", Severity: "high", A: -12, B: 25,
	})
	if !ok.Ok || ok.Value.DaysLeft != 2 || ok.Value.Tier != "critical" || ok.Value.LowBound != -12 || ok.Value.HighBound != 25 || ok.Value.Spread != 37 {
		t.Fatalf("unexpected v05 output: %+v", ok)
	}
	bad := TransformSlaEval(SlaEvalInput{
		Due: "2026-01-01", Today: "2026-01-02", Severity: "low", A: 0, B: 0,
	})
	if bad.Ok || !slices.Contains(bad.Errors, "past_due") || !slices.Contains(bad.Errors, "ignore_low") {
		t.Fatalf("expected past_due + ignore_low, got %+v", bad)
	}
}
`
	if err := os.WriteFile(filepath.Join(goDir, "generated_test.go"), []byte(driver), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "test", "-v", "./...")
	cmd.Dir = goDir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("v05 generated go test failed:\n%s\nerr=%v", out, err)
	}
}

func TestV06ClearsBudgetAndDecimal(t *testing.T) {
	// 1. Missing re-check after clears_gates -> E_GATE_BYPASS; bad decimal precision -> E_DECIMAL_PRECISION.
	bypass := Compile(`(flow f
		(states a b done) (start a) (ends done)
		(effects ship) (gates qa) (require_gate ship qa)
		(edge a b (action "check") (passes qa))
		(edge b a (action "reset") (clears_gates qa) (max_loops 2))
		(edge a done (action "shortcut") (effects ship))
		(edge b done (action "ok") (effects ship)))`, CompileOptions{})
	if bypass.Ok || !slices.Contains(diagCodes(bypass), "E_GATE_BYPASS") {
		t.Fatalf("expected E_GATE_BYPASS, got %+v", bypass.Diagnostics)
	}
	badPrec := Compile(`(rule r (inputs (x (decimal 0.0 10.0 2))) (require (> x 1.234) "ok"))`, CompileOptions{})
	if badPrec.Ok || !slices.Contains(diagCodes(badPrec), "E_DECIMAL_PRECISION") {
		t.Fatalf("expected E_DECIMAL_PRECISION, got %+v", badPrec.Diagnostics)
	}
	decOob := Compile(`(transform t (inputs (a (decimal 0.00 10.00 2)) (b (decimal 0.00 10.00 2))) (outputs (s (decimal 0.00 15.00 2))) (emit s (+ a b)))`, CompileOptions{Z3: true})
	if decOob.Ok || !slices.Contains(diagCodes(decOob), "E_OUTPUT_OUT_OF_RANGE") {
		t.Fatalf("expected E_OUTPUT_OUT_OF_RANGE on decimal, got %+v", decOob.Diagnostics)
	}

	// 2. Compile and run full v0.6.0 spec (decimal + budget + clears_gates/clears_rules) in Go.
	spec := `(module "v06_spec")
		(type Money (decimal -1000.00 1000.00 2))
		(rule exact_sum (inputs (a Money) (b Money)) (require (= (+ a b) 0.30) "sum_eq_030"))
		(transform calc_total
			(inputs (price Money) (tax (decimal 0.00 100.00 2)))
			(outputs (total (decimal 0.00 1100.00 2)))
			(require (>= price 0.00) "non_neg")
			(emit total (+ price tax)))
		(flow intake
			(states pending checked accepted archived)
			(start pending)
			(ends archived)
			(effects accept archive)
			(gates qa_ok)
			(budget returns 2)
			(require_gate accept qa_ok)
			(require_rule accept exact_sum)
			(edge pending checked (action "qa") (passes qa_ok) (requires_rule exact_sum))
			(edge checked accepted (action "ok") (effects accept))
			(edge checked pending (action "return_a") (clears_gates qa_ok) (clears_rules exact_sum) (uses_budget returns))
			(edge accepted pending (action "return_b") (clears_gates qa_ok) (clears_rules exact_sum) (uses_budget returns))
			(edge accepted archived (action "done") (effects archive)))`

	rGo := Compile(spec, CompileOptions{Z3: true, Strict: true, Emit: true, Target: TargetGo, SourceName: "v06_spec.alang", GoPackage: "v06verify"})
	if !rGo.Ok || rGo.Code == "" {
		t.Fatalf("v06 Go compile failed: %+v", rGo.Diagnostics)
	}
	md := EmitExplain(rGo, "v06_spec.alang")
	if !strings.Contains(md, "Money") || !strings.Contains(md, "returns") || !strings.Contains(md, "qa_ok") {
		t.Fatalf("explain missing v06 info:\n%s", md)
	}

	tmp := t.TempDir()
	goDir := filepath.Join(tmp, "v06verify")
	if err := os.MkdirAll(goDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(goDir, "go.mod"), []byte("module v06verify\n\ngo 1.27\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(goDir, "v06_spec.go"), []byte(rGo.Code), 0o644); err != nil {
		t.Fatal(err)
	}
	driver := `package v06verify

import (
	"slices"
	"testing"
)

func TestV06Runtime(t *testing.T) {
	if r := CheckExactSum(ExactSumInput{A: 0.1, B: 0.2}); !r.Ok {
		t.Fatalf("0.1 + 0.2 should equal 0.30, got %+v", r)
	}
	if r := CheckExactSum(ExactSumInput{A: 1.234, B: 0.2}); r.Ok || !slices.Contains(r.Errors, "a:bad_precision") {
		t.Fatalf("expected a:bad_precision, got %+v", r)
	}
	if tr := TransformCalcTotal(CalcTotalInput{Price: 0.1, Tax: 0.2}); !tr.Ok || tr.Value.Total != 0.3 {
		t.Fatalf("expected 0.3, got %+v", tr)
	}

	c := CreateIntake()
	s1 := StepIntake(c, "qa", map[string]any{"exact_sum": ExactSumInput{A: 0.1, B: 0.2}})
	if !s1.Ok || len(s1.Ctx.PassedGates) != 1 || len(s1.Ctx.PassedRules) != 1 {
		t.Fatalf("s1 failed: %+v", s1)
	}
	r1 := StepIntake(s1.Ctx, "return_a", nil)
	if !r1.Ok || len(r1.Ctx.PassedGates) != 0 || len(r1.Ctx.PassedRules) != 0 || r1.Ctx.LoopCounts["budget:returns"] != 1 {
		t.Fatalf("r1 should clear gates+rules and use budget 1: %+v", r1)
	}
	s2 := StepIntake(r1.Ctx, "qa", map[string]any{"exact_sum": ExactSumInput{A: 0.1, B: 0.2}})
	a1 := StepIntake(s2.Ctx, "ok", nil)
	r2 := StepIntake(a1.Ctx, "return_b", nil)
	if !r2.Ok || r2.Ctx.LoopCounts["budget:returns"] != 2 {
		t.Fatalf("r2 failed: %+v", r2)
	}
	s3 := StepIntake(r2.Ctx, "qa", map[string]any{"exact_sum": ExactSumInput{A: 0.1, B: 0.2}})
	r3 := StepIntake(s3.Ctx, "return_a", nil)
	if r3.Ok || r3.Error != "loop_limit_exceeded" {
		t.Fatalf("expected loop_limit_exceeded on 3rd combined return, got %+v", r3)
	}
}
`
	if err := os.WriteFile(filepath.Join(goDir, "generated_test.go"), []byte(driver), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "test", "-v", "./...")
	cmd.Dir = goDir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("v06 generated go test failed:\n%s\nerr=%v", out, err)
	}
}
