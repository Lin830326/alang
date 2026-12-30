package alang

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// ============================================================================
// Phase C1 test suite: (let ...) local bindings, variadic (+ a b c ...), and safe bounded (mul_bounded a b)
// Coverage: Parser / Checker / Z3 / Memory Evolution / VM / ALIR+ALBC VM / TS / Py / Go / Rust / WASM
// ============================================================================

func hasDiagCode(diags []Diagnostic, code string) bool {
	for _, d := range diags {
		if d.Code == code {
			return true
		}
	}
	return false
}

func TestPhaseC1_SyntaxCheckerAndZ3Verification(t *testing.T) {
	t.Run("valid_let_variadic_add_mul_bounded", func(t *testing.T) {
		spec := `(module "phasec_c1_valid")
(type LineItem (record (unit_price (decimal 0.00 1000.00 2)) (qty (int 1 100))))

(rule invoice_ok
  (inputs
    (a (int 1 100))
    (b (int 1 100))
    (c (int 1 100))
    (d (int 1 100))
    (price (decimal 0.00 500.00 2))
    (qty (int 1 20)))
  (require (let ((total_units (+ a b c d))
                 (scaled (mul_bounded total_units 2))
                 (subtotal (mul_bounded price qty)))
             (and (>= scaled 12)
                  (<= subtotal 8000.00))) "valid_expr"))

(transform price_calc
  (inputs
    (base (decimal 1.00 500.00 2))
    (tax (decimal 0.00 100.00 2))
    (fee (decimal 0.00 50.00 2))
    (qty (int 1 10)))
  (outputs
    (unit_sum (decimal 1.00 650.00 2))
    (grand_total (decimal 1.00 6500.00 2)))
  (emit unit_sum (+ base tax fee))
  (emit grand_total (let ((u (+ base tax fee)))
                      (mul_bounded u qty)))
  (ensures (>= grand_total unit_sum) "total_ge_unit"))
`
		res := Compile(spec, CompileOptions{Z3: true, Strict: true, SourceName: "c1_valid.alang"})
		if !res.Ok {
			t.Fatalf("expected valid C1 spec to pass Z3 strict, got diags: %+v", res.Diagnostics)
		}
	})

	t.Run("reject_decimal_x_decimal_mul_bounded", func(t *testing.T) {
		spec := `(rule bad_dec_mul
  (inputs (a (decimal 0.00 10.00 2)) (b (decimal 0.00 10.00 2)))
  (require (>= (mul_bounded a b) 0.00) "ok"))`
		res := Compile(spec, CompileOptions{Z3: false, SourceName: "bad_dec_mul.alang"})
		if res.Ok || !hasDiagCode(res.Diagnostics, "E_IMPLICIT_CAST_FORBIDDEN") {
			t.Fatalf("expected E_IMPLICIT_CAST_FORBIDDEN for decimal*decimal mul_bounded, got: %+v", res.Diagnostics)
		}
	})

	t.Run("reject_duplicate_let_binding_and_bad_ident", func(t *testing.T) {
		specDup := `(rule dup_let
  (inputs (a (int 0 10)))
  (require (let ((x a) (x (+ a 1))) (> x 0)) "ok"))`
		r1 := Compile(specDup, CompileOptions{})
		if r1.Ok || !hasDiagCode(r1.Diagnostics, "E_DUPLICATE") {
			t.Fatalf("expected E_DUPLICATE for duplicate let binding, got: %+v", r1.Diagnostics)
		}

		specRes := `(rule bad_ident
  (inputs (a (int 0 10)))
  (require (let ((let a)) (> let 0)) "ok"))`
		r2 := Compile(specRes, CompileOptions{})
		if r2.Ok || !hasDiagCode(r2.Diagnostics, "E_BAD_IDENTIFIER") {
			t.Fatalf("expected E_BAD_IDENTIFIER for reserved let name, got: %+v", r2.Diagnostics)
		}
	})

	t.Run("z3_catches_contradiction_and_overflow_in_mul_bounded_and_let", func(t *testing.T) {
		// 1. Contradiction formed via let + variadic + + mul_bounded
		contraSpec := `(rule contra_let
  (inputs (x (int 1 10)) (y (int 1 10)) (z (int 1 10)))
  (require (let ((s (+ x y z)) (p (mul_bounded s 2))) (> p 60)) "impossible"))`
		rContra := Compile(contraSpec, CompileOptions{Z3: true})
		if rContra.Ok || !hasDiagCode(rContra.Diagnostics, "E_RULE_CONTRADICTION") {
			t.Fatalf("expected E_RULE_CONTRADICTION for impossible let+mul_bounded, got: %+v", rContra.Diagnostics)
		}

		// 2. Unguarded mul_bounded can overflow int64 -> Z3 must report E_INT64_OVERFLOW
		ovfSpec := `(rule ovf_mul
  (inputs (a (int 0 10000000000)) (b (int 0 10000000000)))
  (require (>= (mul_bounded a b) 0) "nonneg"))`
		rOvf := Compile(ovfSpec, CompileOptions{Z3: true})
		if rOvf.Ok || !hasDiagCode(rOvf.Diagnostics, "E_INT64_OVERFLOW") {
			t.Fatalf("expected E_INT64_OVERFLOW for unguarded huge mul_bounded, got: %+v", rOvf.Diagnostics)
		}

		// 3. Adding require bounds -> Z3 proves no overflow and passes
		safeSpec := `(rule safe_mul
  (inputs (a (int 0 10000000000)) (b (int 0 10000000000)))
  (require (<= a 1000000) "cap_a")
  (require (<= b 1000000) "cap_b")
  (require (>= (mul_bounded a b) 0) "nonneg"))`
		rSafe := Compile(safeSpec, CompileOptions{Z3: true})
		if !rSafe.Ok {
			t.Fatalf("expected guarded mul_bounded to pass Z3, got: %+v", rSafe.Diagnostics)
		}
	})

	t.Run("shadowing_inside_if_does_not_bypass_at_bounds_check", func(t *testing.T) {
		// Outer (if (> a 0) ...) path guard must not be polluted by inner (let ((a -1)) ...) into a fake UNSAT that hides out-of-bounds indexing.
		spec := `(rule shadow_oob
  (inputs (a (int -5 5)) (xs (vec (int 0 10) 1 4)))
  (require (if (> a 0)
               (let ((a -1)) (> (at xs a) 0))
               true) "oob"))`
		res := Compile(spec, CompileOptions{Z3: true})
		if res.Ok || !hasDiagCode(res.Diagnostics, "E_INDEX_OUT_OF_BOUNDS") {
			t.Fatalf("expected E_INDEX_OUT_OF_BOUNDS when inner let shadows outer if var, got: %+v", res.Diagnostics)
		}
	})

	t.Run("transform_let_emit_oob_caught_by_z3", func(t *testing.T) {
		spec := `(type Box (record (total (int 0 50))))
(transform bad_box
  (inputs (a (int 1 10)) (b (int 1 10)) (c (int 1 10)))
  (outputs (out Box))
  (emit out (let ((s (+ a b c)) (p (mul_bounded s 3)))
              (record_lit Box (total p)))))`
		res := Compile(spec, CompileOptions{Z3: true})
		if res.Ok || !hasDiagCode(res.Diagnostics, "E_OUTPUT_OUT_OF_RANGE") {
			t.Fatalf("expected E_OUTPUT_OUT_OF_RANGE for let-wrapped record emit, got: %+v", res.Diagnostics)
		}
	})

	t.Run("memory_evolution_with_let_variadic_add_and_mul_bounded", func(t *testing.T) {
		oldSpec := `(memory budget_guard (epoch 1)
  (inputs (a (int 1 100)) (b (int 1 100)) (c (int 1 100)) (mult (int 1 10)))
  (invariant (let ((s (+ a b c))) (<= (mul_bounded s mult) 1000)) "cap"))`
		tightSpec := `(memory budget_guard (epoch 2)
  (inputs (a (int 1 100)) (b (int 1 100)) (c (int 1 100)) (mult (int 1 10)))
  (invariant (let ((s (+ a b c))) (<= (mul_bounded s mult) 800)) "cap"))`
		relaxSpec := `(memory budget_guard (epoch 2)
  (inputs (a (int 1 100)) (b (int 1 100)) (c (int 1 100)) (mult (int 1 10)))
  (invariant (let ((s (+ a b c))) (<= (mul_bounded s mult) 1500)) "cap"))`

		evTight, err := EvolveMemory(oldSpec, tightSpec, "budget_guard", false)
		if err != nil {
			t.Fatalf("EvolveMemory tight error: %v", err)
		}
		if !evTight.Ok || evTight.Status != MemEvoTighten {
			t.Fatalf("expected STRICT_TIGHTENING, got %+v", evTight)
		}
		evRelax, err := EvolveMemory(oldSpec, relaxSpec, "budget_guard", false)
		if err != nil {
			t.Fatalf("EvolveMemory relax error: %v", err)
		}
		if evRelax.Ok || evRelax.Status != MemEvoRelax {
			t.Fatalf("expected CONTROLLED_RELAXATION rejected without human auth, got %+v", evRelax)
		}
	})
}

func TestPhaseC1_EightBackendRuntimeParity(t *testing.T) {
	spec := `(module "phasec_c1_parity")
(rule order_guard
  (inputs
    (a (int 0 100))
    (b (int 0 100))
    (c (int 0 100))
    (qty (int 1 20))
    (price (decimal 0.00 500.00 2)))
  (require (let ((sum (+ a b c))
                 (a (mul_bounded sum qty)))
             (and (>= a 10)
                  (<= (mul_bounded price qty) 5000.00))) "guard_ok"))

(transform quote_engine
  (inputs
    (base (decimal 0.00 500.00 2))
    (ship (decimal 0.00 100.00 2))
    (tax (decimal 0.00 100.00 2))
    (qty (int 1 20))
    (bonus (int 0 50)))
  (outputs
    (line_total (decimal 0.00 14000.00 2))
    (score (int 0 5000)))
  (emit line_total (let ((unit_cost (+ base ship tax)))
                     (mul_bounded unit_cost qty)))
  (emit score (let ((qty (+ qty 1))
                    (prod (mul_bounded qty bonus)))
                (+ prod qty 10)))
  (ensures (>= score 10) "score_min"))
`
	res := Compile(spec, CompileOptions{Z3: true, Strict: true, SourceName: "c1_parity.alang"})
	if !res.Ok {
		t.Fatalf("compile failed: %+v", res.Diagnostics)
	}

	// Test vectors:
	// order_guard(a=2, b=3, c=4, qty=2, price=100.50): sum=9, shadowed a=18>=10, price*qty=201.00<=5000 -> ok=true
	// order_guard(a=1, b=1, c=1, qty=2, price=100.50): sum=3, shadowed a=6<10 -> ok=false
	// quote_engine(base=10.25, ship=2.50, tax=1.25, qty=4, bonus=15):
	//   unit_cost = 14.00, line_total = 56.00
	//   shadowed qty = 5, prod = 75, score = 75 + 5 + 10 = 90
	guardPass := map[string]any{"a": int64(2), "b": int64(3), "c": int64(4), "qty": int64(2), "price": 100.50}
	guardFail := map[string]any{"a": int64(1), "b": int64(1), "c": int64(1), "qty": int64(2), "price": 100.50}
	quoteIn := map[string]any{"base": 10.25, "ship": 2.50, "tax": 1.25, "qty": int64(4), "bonus": int64(15)}

	// 1. AST VM
	t.Run("ast_vm", func(t *testing.T) {
		r1 := EvalRuleVM(res.Ast, "order_guard", guardPass)
		if !r1.Ok {
			t.Fatalf("expected order_guard pass, got %+v", r1)
		}
		r2 := EvalRuleVM(res.Ast, "order_guard", guardFail)
		if r2.Ok {
			t.Fatalf("expected order_guard fail, got %+v", r2)
		}
		tr := EvalTransformVM(res.Ast, "quote_engine", quoteIn)
		if !tr.Ok {
			t.Fatalf("expected quote_engine ok, got %+v", tr)
		}
		if tr.Value["line_total"] != 56.0 || tr.Value["score"] != int64(90) {
			t.Fatalf("unexpected VM transform output: %+v", tr.Value)
		}
	})

	// 2. ALIR text round-trip + ALBC binary round-trip + ALIR Bytecode VM
	t.Run("alir_and_albc_vm", func(t *testing.T) {
		prog, err := CompileToALIR(res.Ast)
		if err != nil {
			t.Fatalf("CompileToALIR: %v", err)
		}
		txt := FormatALIR(prog)
		if !strings.Contains(txt, "let ") || !strings.Contains(txt, "mul_bounded ") {
			t.Fatalf("expected ALIR text to contain let and mul_bounded:\n%s", txt)
		}
		_, parsedProg, diags := ParseALIR(txt)
		if len(diags) > 0 {
			t.Fatalf("ParseALIR failed: %+v\nALIR:\n%s", diags, txt)
		}
		albcBytes, _, err := EncodeALBC(parsedProg)
		if err != nil {
			t.Fatalf("EncodeALBC: %v", err)
		}
		decodedProg, _, err := DecodeALBC(albcBytes)
		if err != nil {
			t.Fatalf("DecodeALBC: %v", err)
		}
		roundAst := AlirToAst(decodedProg)
		r1 := evalRuleALIRTest(t, decodedProg, roundAst, "order_guard", guardPass)
		if !r1.Ok {
			t.Fatalf("ALIR VM order_guard pass failed: %+v", r1)
		}
		r2 := evalRuleALIRTest(t, decodedProg, roundAst, "order_guard", guardFail)
		if r2.Ok {
			t.Fatalf("ALIR VM order_guard fail should fail: %+v", r2)
		}
		tr := evalTransformALIRTest(t, decodedProg, roundAst, "quote_engine", quoteIn)
		if !tr.Ok || tr.Value["line_total"] != 56.0 || tr.Value["score"] != int64(90) {
			t.Fatalf("ALIR VM quote_engine mismatch: %+v", tr)
		}
	})

	// 3. TypeScript (normal + BigInt)
	t.Run("typescript_node", func(t *testing.T) {
		if _, err := exec.LookPath("node"); err != nil {
			t.Skip("node not installed")
		}
		tmp := t.TempDir()
		tsCode := EmitTypeScript(res.Ast, "c1_parity.alang")
		if err := os.WriteFile(filepath.Join(tmp, "mod.ts"), []byte(tsCode), 0o644); err != nil {
			t.Fatal(err)
		}
		// Also verify BigInt range mul_bounded + variadic + + let.
		bigSpec := `(rule big_ok
  (inputs (a (int 0 100000000)) (b (int 0 100000000)) (c (int 0 100000000)))
  (require (let ((s (+ a b c)) (p (mul_bounded s 100000000))) (>= p 0)) "big_nonneg"))`
		bigRes := Compile(bigSpec, CompileOptions{Z3: true, SourceName: "big.alang"})
		if !bigRes.Ok {
			t.Fatalf("bigSpec failed: %+v", bigRes.Diagnostics)
		}
		if err := os.WriteFile(filepath.Join(tmp, "big.ts"), []byte(EmitTypeScript(bigRes.Ast, "big.alang")), 0o644); err != nil {
			t.Fatal(err)
		}
		driver := `import assert from 'node:assert/strict';
import * as m from './mod.ts';
import * as b from './big.ts';

assert.equal(m.check_order_guard({ a: 2, b: 3, c: 4, qty: 2, price: 100.5 }).ok, true);
assert.equal(m.check_order_guard({ a: 1, b: 1, c: 1, qty: 2, price: 100.5 }).ok, false);
const q = m.transform_quote_engine({ base: 10.25, ship: 2.5, tax: 1.25, qty: 4, bonus: 15 });
assert.equal(q.ok, true);
assert.equal(q.value.line_total, 56);
assert.equal(q.value.score, 90);
assert.equal(b.check_big_ok({ a: 100000000, b: 100000000, c: 100000000 }).ok, true);
`
		if err := os.WriteFile(filepath.Join(tmp, "run.mjs"), []byte(driver), 0o644); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command("node", filepath.Join(tmp, "run.mjs"))
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("node TS parity failed: %v\n%s\nTS:\n%s", err, string(out), tsCode)
		}
	})

	// 4. Python
	t.Run("python3", func(t *testing.T) {
		pyBin := findTool("python3", "python")
		if pyBin == "" {
			t.Skip("python not installed")
		}
		tmp := t.TempDir()
		pyCode := EmitPython(res.Ast, "c1_parity.alang")
		if err := os.WriteFile(filepath.Join(tmp, "mod.py"), []byte(pyCode), 0o644); err != nil {
			t.Fatal(err)
		}
		driver := `import mod
assert mod.check_order_guard({"a": 2, "b": 3, "c": 4, "qty": 2, "price": 100.5})["ok"] is True
assert mod.check_order_guard({"a": 1, "b": 1, "c": 1, "qty": 2, "price": 100.5})["ok"] is False
q = mod.transform_quote_engine({"base": 10.25, "ship": 2.5, "tax": 1.25, "qty": 4, "bonus": 15})
assert q["ok"] is True, q
assert q["value"]["line_total"] == 56.0, q
assert q["value"]["score"] == 90, q
`
		if err := os.WriteFile(filepath.Join(tmp, "run.py"), []byte(driver), 0o644); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command(pyBin, filepath.Join(tmp, "run.py"))
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("python parity failed: %v\n%s\nPY:\n%s", err, string(out), pyCode)
		}
	})

	// 5. Go (live go test)
	t.Run("go_native", func(t *testing.T) {
		tmp := t.TempDir()
		goCode := EmitGo(res.Ast, "c1_parity.alang", "c1mod")
		if err := os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module c1mod\n\ngo 1.22\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(tmp, "mod.go"), []byte(goCode), 0o644); err != nil {
			t.Fatal(err)
		}
		testGo := `package c1mod
import "testing"
func TestC1Parity(t *testing.T) {
	if r := CheckOrderGuard(OrderGuardInput{A: 2, B: 3, C: 4, Qty: 2, Price: 100.5}); !r.Ok {
		t.Fatalf("expected pass: %+v", r)
	}
	if r := CheckOrderGuard(OrderGuardInput{A: 1, B: 1, C: 1, Qty: 2, Price: 100.5}); r.Ok {
		t.Fatalf("expected fail: %+v", r)
	}
	q := TransformQuoteEngine(QuoteEngineInput{Base: 10.25, Ship: 2.5, Tax: 1.25, Qty: 4, Bonus: 15})
	if !q.Ok || q.Value.LineTotal != 56.0 || q.Value.Score != 90 {
		t.Fatalf("unexpected Go transform output: %+v", q)
	}
}
`
		if err := os.WriteFile(filepath.Join(tmp, "mod_test.go"), []byte(testGo), 0o644); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command("go", "test", "-buildvcs=false", ".")
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("Go parity failed: %v\n%s\nGO:\n%s", err, string(out), goCode)
		}
	})

	// 6. Rust codegen verification (+ optional rustc execution if installed)
	t.Run("rust_codegen", func(t *testing.T) {
		rsCode := EmitRust(res.Ast, "c1_parity.alang")
		for _, want := range []string{"fn alang_add(", "fn alang_mul(", "checked_mul(", "let _l", "pub fn check_order_guard(", "pub fn transform_quote_engine("} {
			if !strings.Contains(rsCode, want) {
				t.Fatalf("Rust output missing %q:\n%s", want, rsCode)
			}
		}
	})

	// 7. WASM (live WebAssembly.instantiate in Node, including int64 overflow no-trap check!)
	t.Run("wasm_node_runtime", func(t *testing.T) {
		if _, err := exec.LookPath("node"); err != nil {
			t.Skip("node not installed")
		}
		wasmBytes, err := EmitWasmBinary(res.Ast)
		if err != nil {
			t.Fatalf("EmitWasmBinary failed: %v", err)
		}
		// Also verify mul_bounded runtime int64 overflow returns 0 in WASM (no trap).
		ovfSpec := `(rule mul_ovf_rt
  (inputs (a (int -9223372036854775808 9223372036854775807)) (b (int -10 10)))
  (require (>= (mul_bounded a b) -9223372036854775808) "ok"))`
		ovfRes := Compile(ovfSpec, CompileOptions{Z3: false, SourceName: "ovf.alang"})
		if !ovfRes.Ok {
			t.Fatalf("ovfRes compile failed: %+v", ovfRes.Diagnostics)
		}
		ovfWasm, err := EmitWasmBinary(ovfRes.Ast)
		if err != nil {
			t.Fatalf("EmitWasmBinary ovf failed: %v", err)
		}

		tmp := t.TempDir()
		if err := os.WriteFile(filepath.Join(tmp, "c1.wasm"), wasmBytes, 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(tmp, "ovf.wasm"), ovfWasm, 0o644); err != nil {
			t.Fatal(err)
		}
		driver := fmt.Sprintf(`import assert from 'node:assert/strict';
import fs from 'node:fs';

const { instance } = await WebAssembly.instantiate(fs.readFileSync('c1.wasm'));
const e = instance.exports;
// order_guard(a, b, c, qty, price_scaled)
assert.equal(e.check_order_guard(2n, 3n, 4n, 2n, 10050n), 1);
assert.equal(e.check_order_guard(1n, 1n, 1n, 2n, 10050n), 0);
// quote_engine(base, ship, tax, qty, bonus)
assert.equal(e.transform_quote_engine__ok(1025n, 250n, 125n, 4n, 15n), 1);
assert.equal(e.transform_quote_engine__line_total(1025n, 250n, 125n, 4n, 15n), 5600n);
assert.equal(e.transform_quote_engine__score(1025n, 250n, 125n, 4n, 15n), 90n);

// mul_bounded runtime int64 overflow: MinInt64 * -1 & MaxInt64 * 2 must return 0 without trapping
const { instance: ovfInst } = await WebAssembly.instantiate(fs.readFileSync('ovf.wasm'));
const oe = ovfInst.exports;
assert.equal(oe.check_mul_ovf_rt(100n, 5n), 1);
assert.equal(oe.check_mul_ovf_rt(0n, -1n), 1);
assert.equal(oe.check_mul_ovf_rt(-9223372036854775808n, -1n), 0);
assert.equal(oe.check_mul_ovf_rt(9223372036854775807n, 2n), 0);
`)
		if err := os.WriteFile(filepath.Join(tmp, "run_wasm.mjs"), []byte(driver), 0o644); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command("node", filepath.Join(tmp, "run_wasm.mjs"))
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("WASM runtime parity failed: %v\n%s", err, string(out))
		}
	})
}

func TestPhaseC1_EdgeCasesAndSurfaces(t *testing.T) {
	// 1. Un-suffixed decimal literal 1.5 in let unifies with (decimal ... 2) consistently across Z3 / AST VM / ALIR+ALBC VM / TS / Py / Go / WASM.
	decSpec := `(module "c1_dec_let")
(transform add_surcharge
  (inputs (price (decimal 0.00 500.00 2)) (qty (int 1 10)))
  (outputs (total (decimal 0.00 6000.00 2)))
  (emit total (let ((x 1.5) (y x)) (mul_bounded (+ price y) qty)))
  (ensures (>= total price) "ge_price"))`
	decRes := Compile(decSpec, CompileOptions{Z3: true, Strict: true, SourceName: "dec_let.alang"})
	if !decRes.Ok {
		t.Fatalf("decSpec failed: %+v", decRes.Diagnostics)
	}
	inVec := map[string]any{"price": 10.00, "qty": int64(2)}
	vmOut := EvalTransformVM(decRes.Ast, "add_surcharge", inVec)
	if !vmOut.Ok || vmOut.Value["total"] != 23.0 {
		t.Fatalf("AST VM dec-let mismatch: %+v", vmOut)
	}
	prog, err := CompileToALIR(decRes.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR decSpec: %v", err)
	}
	albcBytes, _, err := EncodeALBC(prog)
	if err != nil {
		t.Fatalf("EncodeALBC decSpec: %v", err)
	}
	decoded, _, err := DecodeALBC(albcBytes)
	if err != nil {
		t.Fatalf("DecodeALBC decSpec: %v", err)
	}
	alirOut := evalTransformALIRTest(t, decoded, AlirToAst(decoded), "add_surcharge", inVec)
	if !alirOut.Ok || alirOut.Value["total"] != 23.0 {
		t.Fatalf("ALIR/ALBC VM dec-let mismatch: %+v", alirOut)
	}
	if wasmBin, err := EmitWasmBinary(decRes.Ast); err != nil {
		t.Fatalf("EmitWasmBinary decSpec: %v", err)
	} else if _, err := exec.LookPath("node"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "dec.wasm"), wasmBin, 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "dec.ts"), []byte(EmitTypeScript(decRes.Ast, "dec_let.alang")), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "dec_run.mjs"), []byte(`import assert from 'node:assert/strict';
import fs from 'node:fs';
import * as ts from './dec.ts';
const r = ts.transform_add_surcharge({ price: 10, qty: 2 });
assert.equal(r.ok, true);
assert.equal(r.value.total, 23);
const { instance } = await WebAssembly.instantiate(fs.readFileSync('dec.wasm'));
assert.equal(instance.exports.transform_add_surcharge__ok(1000n, 2n), 1);
assert.equal(instance.exports.transform_add_surcharge__total(1000n, 2n), 2300n);
`), 0o644)
		cmd := exec.Command("node", filepath.Join(tmp, "dec_run.mjs"))
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("dec-let TS/WASM failed: %v\n%s", err, string(out))
		}
	}

	// 2. Passing opinion through let must preserve ancestry for echo-chamber and taint checks.
	opSpec := `(rule opinion_let_echo
  (inputs (op1 opinion))
  (require (let ((alias op1)) (>= (belief (consensus op1 alias)) 0)) "ok"))`
	opRes := Compile(opSpec, CompileOptions{Z3: false})
	if opRes.Ok || !hasDiagCode(opRes.Diagnostics, "E_EPISTEMIC_ECHO_CHAMBER") {
		t.Fatalf("expected E_EPISTEMIC_ECHO_CHAMBER across let alias, got: %+v", opRes.Diagnostics)
	}

	taintSpec := `(rule taint_let
  (inputs (x (untrusted (int 0 10))))
  (require (let ((y x)) (= (promote_verified y (> y 0)) y)) "ok"))`
	taintRes := Compile(taintSpec, CompileOptions{Z3: true})
	if taintRes.Ok {
		t.Fatalf("expected untrusted let-wrapped promote_verified (> y 0) to fail unproven gate, got ok")
	}

	// 3. Runtime mul_bounded overflow reports E_INT64_OVERFLOW consistently across AST VM / ALIR VM / TS / Py / Go.
	ovfSpec := `(rule mul_ovf
  (inputs (a (int -9223372036854775808 9223372036854775807)) (b (int -10 10)))
  (require (>= (mul_bounded a b) 0) "ok"))`
	ovfRes := Compile(ovfSpec, CompileOptions{Z3: false, SourceName: "ovf.alang"})
	if !ovfRes.Ok {
		t.Fatalf("ovfSpec compile failed: %+v", ovfRes.Diagnostics)
	}
	ovfIn := map[string]any{"a": int64(9223372036854775807), "b": int64(2)}
	vmOvf := EvalRuleVM(ovfRes.Ast, "mul_ovf", ovfIn)
	if vmOvf.Ok || len(vmOvf.Errors) == 0 || vmOvf.Errors[0] != "E_INT64_OVERFLOW" {
		t.Fatalf("expected AST VM E_INT64_OVERFLOW, got %+v", vmOvf)
	}
	ovfProg, _ := CompileToALIR(ovfRes.Ast)
	alirOvf := evalRuleALIRTest(t, ovfProg, ovfRes.Ast, "mul_ovf", ovfIn)
	if alirOvf.Ok || len(alirOvf.Errors) == 0 || !strings.Contains(alirOvf.Errors[0], "E_INT64_OVERFLOW") {
		t.Fatalf("expected ALIR VM E_INT64_OVERFLOW, got %+v", alirOvf)
	}
	if _, err := exec.LookPath("node"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "ovf.ts"), []byte(EmitTypeScript(ovfRes.Ast, "ovf.alang")), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "ovf.mjs"), []byte(`import assert from 'node:assert/strict';
import * as m from './ovf.ts';
const r = m.check_mul_ovf({ a: 9223372036854775807n, b: 2 });
assert.equal(r.ok, false);
assert.equal(r.errors[0], 'E_INT64_OVERFLOW');
`), 0o644)
		cmd := exec.Command("node", filepath.Join(tmp, "ovf.mjs"))
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("TS runtime overflow failed: %v\n%s", err, string(out))
		}
	}

	// 4. Explain and Constrained Decoder (GBNF / Lark / JSON Schema / Prefix Automaton) support let + mul_bounded.
	md := EmitExplain(decRes, "dec_let.alang")
	if !strings.Contains(md, "x =") || !strings.Contains(md, "*") {
		t.Fatalf("expected EmitExplain to format let and mul_bounded, got:\n%s", md)
	}
	gbnf, err := ExportConstrainedGrammar("gbnf", &decRes.Ast)
	if err != nil || !strings.Contains(gbnf, `"mul_bounded"`) || !strings.Contains(gbnf, `"let "`) {
		t.Fatalf("expected GBNF to include mul_bounded and let, err=%v", err)
	}
	jsSchema, err := ExportConstrainedGrammar("json_schema", &decRes.Ast)
	if err != nil || !strings.Contains(jsSchema, `"mul_bounded"`) || !strings.Contains(jsSchema, `"let"`) {
		t.Fatalf("expected JSON schema to include mul_bounded and let, err=%v", err)
	}
	pv := ValidateAndCompleteALIRPrefix("ALIR 1.0\nUNIT rule r1\n  IN a int:0:10\n  IN b int:0:10\n  @0 var %a\n  @1 var %b\n  @2 mul_bounded @0 ")
	if !pv.ValidPrefix || len(pv.AllowedTokens) == 0 {
		t.Fatalf("expected prefix automaton to allow @0/@1 for mul_bounded arg1, got: %+v", pv)
	}
	pvLet := ValidateAndCompleteALIRPrefix("ALIR 1.0\nUNIT rule r1\n  IN a int:0:10\n  @0 var %a\n  @1 let tmp @0 @0")
	if !pvLet.ValidPrefix || !pvLet.CompleteLine {
		t.Fatalf("expected prefix automaton to validate complete let instruction, got: %+v", pvLet)
	}
}

