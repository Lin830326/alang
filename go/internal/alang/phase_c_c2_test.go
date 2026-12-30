package alang

import (
	"crypto/sha256"
	"encoding/hex"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// ============================================================================
// Phase C2 test suite:
//   1. Large vec (>32, up to 1024) Z3 Array Theory symbolic proofs
//   2. Namespaced imports (import "..." (as alias))
// ============================================================================

func TestPhaseC2_LargeVecArrayTheoryZ3(t *testing.T) {
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available")
	}

	t.Run("large_vec_at_bounds_and_forall_proves_256_and_dead_require", func(t *testing.T) {
		// 1. 256-element vec, forall_vec + at bounds proof -> --z3 --strict passes
		validSpec := `(module "c2_vec_256")
(rule large_guard
  (inputs (xs (vec (int 0 1000) 1 256)) (idx (int 0 255)))
  (require (< idx (len xs)) "idx_in_bounds")
  (require (forall_vec item xs (>= item 10)) "all_ge_10")
  (require (<= (at xs idx) 500) "selected_le_500"))`
		res := Compile(validSpec, CompileOptions{Z3: true, Strict: true, SourceName: "vec256.alang"})
		if !res.Ok {
			t.Fatalf("expected 256-vec spec to pass Z3 strict, got: %+v", res.Diagnostics)
		}
		if len(res.Proofs) != 1 || res.Proofs[0].Witness == nil {
			t.Fatalf("expected proof witness for 256-vec rule, got: %+v", res.Proofs)
		}
		// Confirm witness input also passes in the native VM.
		vmRes := EvalRuleVM(res.Ast, "large_guard", res.Proofs[0].Witness)
		if !vmRes.Ok {
			t.Fatalf("expected Z3 witness to pass EvalRuleVM, witness=%+v vmRes=%+v", res.Proofs[0].Witness, vmRes)
		}

		// 2. forall_vec item >= 10 implies (at xs idx) >= 10, so the third require triggers W_DEAD_REQUIRE (proving Z3 links them via Array Theory).
		deadSpec := `(module "c2_vec_256_dead")
(rule large_dead
  (inputs (xs (vec (int 0 1000) 1 256)) (idx (int 0 255)))
  (require (< idx (len xs)) "idx_in_bounds")
  (require (forall_vec item xs (>= item 10)) "all_ge_10")
  (require (>= (at xs idx) 10) "redundant_at_ge_10"))`
		deadRes := Compile(deadSpec, CompileOptions{Z3: true, Strict: false, SourceName: "vec256_dead.alang"})
		if !hasDiagCode(deadRes.Diagnostics, "W_DEAD_REQUIRE") {
			t.Fatalf("expected W_DEAD_REQUIRE proving Array Theory connects forall_vec and at, got: %+v", deadRes.Diagnostics)
		}
	})

	t.Run("large_vec_record_and_opinion_512", func(t *testing.T) {
		spec := `(module "c2_vec_rec_512")
(type LineItem (record (unit_price (decimal 0.00 500.00 2)) (qty (int 1 100))))
(rule manifest_512
  (inputs (items (vec LineItem 1 512)) (idx (int 0 511)))
  (require (< idx (len items)) "idx_ok")
  (require (forall_vec it items (>= (get it unit_price) 5.00)) "min_price")
  (require (>= (get (at items idx) qty) 2) "lead_qty_min"))`
		res := Compile(spec, CompileOptions{Z3: true, Strict: true, SourceName: "rec512.alang"})
		if !res.Ok {
			t.Fatalf("expected 512-vec record rule to pass Z3 strict, got: %+v", res.Diagnostics)
		}
		if len(res.Proofs) == 0 || !EvalRuleVM(res.Ast, "manifest_512", res.Proofs[0].Witness).Ok {
			t.Fatalf("expected 512-vec record witness to pass VM: %+v", res.Proofs)
		}

		// High lower-bound (min=500..512) composite record vec: ensures UF encoding avoids MBQI rlimit divergence across Z3 4.13/5.4.
		highMinSpec := `(module "c2_vec_rec_500_512")
(type LineItem (record (unit_price (decimal 0.00 500.00 2)) (qty (int 1 100))))
(rule manifest_500_512
  (inputs (items (vec LineItem 500 512)) (idx (int 0 511)))
  (require (< idx (len items)) "idx_ok")
  (require (forall_vec it items (>= (get it unit_price) 5.00)) "min_price")
  (require (>= (get (at items idx) qty) 2) "lead_qty_min"))`
		resHi := Compile(highMinSpec, CompileOptions{Z3: true, Strict: true, SourceName: "rec500_512.alang"})
		if !resHi.Ok {
			t.Fatalf("expected 500..512-vec record rule to pass Z3 strict without MBQI divergence, got: %+v", resHi.Diagnostics)
		}
		if len(resHi.Proofs) == 0 || !EvalRuleVM(resHi.Ast, "manifest_500_512", resHi.Proofs[0].Witness).Ok {
			t.Fatalf("expected 500..512-vec record witness to pass VM: %+v", resHi.Proofs)
		}

		// Large opinion vec (128): forall vs exists contradiction must report E_RULE_CONTRADICTION.
		opContra := `(rule op_vec_128_contra
  (inputs (ops (vec opinion 1 128)))
  (require (forall_vec o ops (>= (belief o) 600000)) "all_high")
  (require (exists_vec o ops (< (belief o) 500000)) "one_low"))`
		opRes := Compile(opContra, CompileOptions{Z3: true, SourceName: "op128.alang"})
		if opRes.Ok || !hasDiagCode(opRes.Diagnostics, "E_RULE_CONTRADICTION") {
			t.Fatalf("expected E_RULE_CONTRADICTION for 128-opinion forall/exists clash, got: %+v", opRes.Diagnostics)
		}
	})

	t.Run("large_vec_1024_contradiction_and_oob_and_counterexample_vm_replay", func(t *testing.T) {
		// 1. 1024-element vec forall/exists contradiction -> E_RULE_CONTRADICTION in milliseconds
		contra1024 := `(rule contra_1024
  (inputs (xs (vec (int 0 1000) 1 1024)))
  (require (forall_vec x xs (>= x 100)) "all_hi")
  (require (exists_vec x xs (< x 50)) "any_lo"))`
		rContra := Compile(contra1024, CompileOptions{Z3: true})
		if rContra.Ok || !hasDiagCode(rContra.Diagnostics, "E_RULE_CONTRADICTION") {
			t.Fatalf("expected E_RULE_CONTRADICTION for 1024-vec, got: %+v", rContra.Diagnostics)
		}

		// 2. 64-vec missing (< idx (len xs)) guard -> Z3 catches E_INDEX_OUT_OF_BOUNDS
		oob64 := `(rule oob_64
  (inputs (xs (vec (int 0 100) 1 64)) (idx (int 0 64)))
  (require (>= (at xs idx) 0) "nonneg"))`
		rOob := Compile(oob64, CompileOptions{Z3: true})
		if rOob.Ok || !hasDiagCode(rOob.Diagnostics, "E_INDEX_OUT_OF_BOUNDS") {
			t.Fatalf("expected E_INDEX_OUT_OF_BOUNDS for unguarded 64-vec at, got: %+v", rOob.Diagnostics)
		}

		// 3. Reconstructed counterexample for min=40, max=64 vec must replay in VM and trigger failure.
		cexSpec := `(rule floor_40_64
  (inputs (xs (vec (int 0 100) 40 64)))
  (require (forall_vec x xs (>= x 10)) "floor10"))`
		rCex := Compile(cexSpec, CompileOptions{Z3: true, Strict: true})
		if !rCex.Ok || len(rCex.Proofs) != 1 {
			t.Fatalf("expected floor_40_64 to pass Z3 strict, got: %+v", rCex.Diagnostics)
		}
		cex := rCex.Proofs[0].RequireCounterexamples["floor10"]
		if cex == nil {
			t.Fatalf("expected counterexample for floor10, got nil")
		}
		if vmCex := EvalRuleVM(rCex.Ast, "floor_40_64", cex); vmCex.Ok {
			t.Fatalf("expected reconstructed 40..64 vec counterexample to FAIL EvalRuleVM, cex=%+v", cex)
		}
	})

	t.Run("large_vec_equality_and_transform_emit_ensures", func(t *testing.T) {
		eqSpec := `(module "c2_vec_eq_64")
(rule eq_contra
  (inputs (xs (vec (int 0 100) 1 64)) (ys (vec (int 0 100) 1 64)) (idx (int 0 63)))
  (require (= xs ys) "same")
  (require (< idx (len xs)) "idx_ok")
  (require (!= (at xs idx) (at ys idx)) "diff_at_idx"))`
		rEq := Compile(eqSpec, CompileOptions{Z3: true})
		if rEq.Ok || !hasDiagCode(rEq.Diagnostics, "E_RULE_CONTRADICTION") {
			t.Fatalf("expected E_RULE_CONTRADICTION for (= xs ys) vs (!= (at xs idx) (at ys idx)), got: %+v", rEq.Diagnostics)
		}

		// Narrowed large vec transform output without forall_vec guard -> must catch E_OUTPUT_OUT_OF_RANGE.
		badEmitSpec := `(transform narrow_64
  (inputs (xs (vec (int 0 100) 1 64)))
  (outputs (ys (vec (int 10 90) 1 64)))
  (emit ys xs))`
		rBadEmit := Compile(badEmitSpec, CompileOptions{Z3: true})
		if rBadEmit.Ok || !hasDiagCode(rBadEmit.Diagnostics, "E_OUTPUT_OUT_OF_RANGE") {
			t.Fatalf("expected E_OUTPUT_OUT_OF_RANGE for unconstrained large vec emit, got: %+v", rBadEmit.Diagnostics)
		}

		// With forall_vec guard -> Z3 proves all large vec output elements are in bounds and passes --strict.
		goodEmitSpec := `(transform narrow_64_ok
  (inputs (xs (vec (int 0 100) 1 64)))
  (outputs (ys (vec (int 10 90) 1 64)))
  (require (forall_vec x xs (and (>= x 10) (<= x 90))) "elem_in_target")
  (emit ys xs)
  (ensures (= (len ys) (len xs)) "len_preserved"))`
		rGoodEmit := Compile(goodEmitSpec, CompileOptions{Z3: true, Strict: true})
		if !rGoodEmit.Ok {
			t.Fatalf("expected guarded 64-vec transform to pass Z3 strict, got: %+v", rGoodEmit.Diagnostics)
		}
	})

	t.Run("large_vec_memory_evolution", func(t *testing.T) {
		oldMem := `(memory vec_mem (epoch 1)
  (inputs (xs (vec (int 0 1000) 1 128)))
  (invariant (forall_vec x xs (>= x 10)) "floor"))`
		tightMem := `(memory vec_mem (epoch 2)
  (inputs (xs (vec (int 0 1000) 1 128)))
  (invariant (forall_vec x xs (>= x 20)) "floor"))`
		relaxMem := `(memory vec_mem (epoch 2)
  (inputs (xs (vec (int 0 1000) 1 128)))
  (invariant (forall_vec x xs (>= x 5)) "floor"))`

		evT, err := EvolveMemory(oldMem, tightMem, "vec_mem", false)
		if err != nil {
			t.Fatalf("EvolveMemory tight large vec error: %v", err)
		}
		if !evT.Ok || evT.Status != MemEvoTighten {
			t.Fatalf("expected MemEvoTighten for 128-vec memory, got: %+v", evT)
		}
		evR, err := EvolveMemory(oldMem, relaxMem, "vec_mem", false)
		if err != nil {
			t.Fatalf("EvolveMemory relax large vec error: %v", err)
		}
		if evR.Ok || evR.Status != MemEvoRelax {
			t.Fatalf("expected MemEvoRelax rejected without human auth for 128-vec, got: %+v", evR)
		}
	})
}

func TestPhaseC2_NamespaceImport(t *testing.T) {
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available")
	}

	t.Run("two_conflicting_modules_isolated_by_as_alias_and_cross_backend_parity", func(t *testing.T) {
		dir := t.TempDir()
		modA := `(module "mod_a")
(type Money (decimal 0.00 1000.00 2))
(type Item (record (price Money) (qty (int 1 20))))
(rule item_ok
  (inputs (it Item))
  (require (>= (get it price) 10.00) "a_min_price"))
(transform calc
  (inputs (it Item))
  (outputs (total Money))
  (require (<= (mul_bounded (get it price) (get it qty)) 1000.00) "a_cap")
  (emit total (mul_bounded (get it price) (get it qty))))
(memory guard_mem (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (p Money))
  (invariant (>= p 5.00) "a_mem_min"))
`
		modB := `(module "mod_b")
(type Money (decimal 0.00 500.00 2))
(type Item (record (score (int 0 100))))
(rule item_ok
  (inputs (it Item))
  (require (>= (get it score) 60) "b_min_score"))
(transform calc
  (inputs (x Money))
  (outputs (doubled Money))
  (require (<= x 250.00) "b_half_cap")
  (emit doubled (+ x x)))
`
		if err := os.WriteFile(filepath.Join(dir, "mod_a.alang"), []byte(modA), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "mod_b.alang"), []byte(modB), 0o644); err != nil {
			t.Fatal(err)
		}
		sumA := sha256.Sum256([]byte(modA))
		hexA := hex.EncodeToString(sumA[:])

		mainSpec := `(module "ns_main")
(import "mod_a.alang" (sha256 "` + hexA + `") (as a))
(import "mod_b.alang" (as b))

(type Money (int 0 99999))
(rule item_ok
  (inputs (m Money))
  (require (>= m 1) "main_pos"))

(transform combine
  (inputs (pa a.Money) (pb b.Money) (m Money))
  (outputs (it a.Item) (out_b b.Money))
  (require (<= pa 500.00) "pa_cap")
  (emit it (record_lit a.Item (price pa) (qty 2)))
  (emit out_b pb)
  (ensures (>= (get it price) 0.00) "it_nonneg"))

(flow checkout
  (states draft approved)
  (start draft)
  (ends approved)
  (effects commit)
  (require_rule commit a.item_ok)
  (require_rule commit b.item_ok)
  (require_memory commit a.guard_mem)
  (edge draft approved (action "submit")
    (requires_rule a.item_ok b.item_ok item_ok)
    (requires_memory a.guard_mem)
    (effects commit)))

(protocol deal
  (roles buyer seller)
  (step s1 (from buyer) (to seller) (msg PROPOSE a.Item) (requires_rule a.item_ok a.guard_mem))
  (step s2 (from seller) (to buyer) (msg ACCEPT b.Item) (requires_rule b.item_ok)))
`
		mainPath := filepath.Join(dir, "main.alang")
		if err := os.WriteFile(mainPath, []byte(mainSpec), 0o644); err != nil {
			t.Fatal(err)
		}

		res := Compile(mainSpec, CompileOptions{
			Z3:         true,
			Strict:     true,
			SourceName: "main.alang",
			BaseDir:    dir,
		})
		if !res.Ok {
			t.Fatalf("expected namespaced import spec to compile & verify with Z3 strict, got: %+v", res.Diagnostics)
		}

		// 1. AST VM runs alias.unit alongside original rules without overwriting.
		if rA := EvalRuleVM(res.Ast, "a.item_ok", map[string]any{"it": map[string]any{"price": 15.0, "qty": int64(2)}}); !rA.Ok {
			t.Fatalf("expected a.item_ok pass: %+v", rA)
		}
		if rAFail := EvalRuleVM(res.Ast, "a.item_ok", map[string]any{"it": map[string]any{"price": 5.0, "qty": int64(2)}}); rAFail.Ok {
			t.Fatalf("expected a.item_ok fail for price=5: %+v", rAFail)
		}
		if rB := EvalRuleVM(res.Ast, "b.item_ok", map[string]any{"it": map[string]any{"score": int64(70)}}); !rB.Ok {
			t.Fatalf("expected b.item_ok pass: %+v", rB)
		}
		if rMain := EvalRuleVM(res.Ast, "item_ok", map[string]any{"m": int64(10)}); !rMain.Ok {
			t.Fatalf("expected main item_ok pass: %+v", rMain)
		}
		if tr := EvalTransformVM(res.Ast, "combine", map[string]any{"pa": 20.5, "pb": 12.25, "m": int64(3)}); !tr.Ok {
			t.Fatalf("expected combine transform pass: %+v", tr)
		}
		fl := StepFlowVM(res.Ast, "checkout", FlowRuntimeCtx{State: "draft"}, "submit", map[string]map[string]any{
			"a.item_ok":   {"it": map[string]any{"price": 15.0, "qty": int64(2)}},
			"b.item_ok":   {"it": map[string]any{"score": int64(80)}},
			"item_ok":     {"m": int64(5)},
			"a.guard_mem": {"p": 10.0},
		}, nil, nil)
		if !fl.Ok || fl.Ctx.State != "approved" {
			t.Fatalf("expected checkout flow with namespaced rules to pass, got: %+v", fl)
		}

		// 2. ALIR + ALBC round-trip
		prog, err := CompileToALIR(res.Ast)
		if err != nil {
			t.Fatalf("CompileToALIR: %v", err)
		}
		txt := FormatALIR(prog)
		_, parsedProg, diags := ParseALIR(txt)
		if len(diags) > 0 {
			t.Fatalf("ParseALIR failed: %+v", diags)
		}
		albcBytes, _, err := EncodeALBC(parsedProg)
		if err != nil {
			t.Fatalf("EncodeALBC: %v", err)
		}
		decProg, _, err := DecodeALBC(albcBytes)
		if err != nil {
			t.Fatalf("DecodeALBC: %v", err)
		}
		if rAlir := evalRuleALIRTest(t, decProg, AlirToAst(decProg), "a__item_ok", map[string]any{"it": map[string]any{"price": 15.0, "qty": int64(2)}}); !rAlir.Ok {
			t.Fatalf("expected ALIR VM a__item_ok pass: %+v", rAlir)
		}

		// 3. TS / Go / Rust / Python codegen has zero symbol collisions and compiles/runs cleanly.
		if _, err := exec.LookPath("node"); err == nil {
			tmp := t.TempDir()
			_ = os.WriteFile(filepath.Join(tmp, "mod.ts"), []byte(EmitTypeScript(res.Ast, "main.alang")), 0o644)
			_ = os.WriteFile(filepath.Join(tmp, "run.mjs"), []byte(`import assert from 'node:assert/strict';
import * as m from './mod.ts';
assert.equal(m.check_a__item_ok({ it: { price: 15, qty: 2 } }).ok, true);
assert.equal(m.check_b__item_ok({ it: { score: 75 } }).ok, true);
assert.equal(m.check_item_ok({ m: 5 }).ok, true);
const c = m.transform_combine({ pa: 20.5, pb: 12.25, m: 3 });
assert.equal(c.ok, true);
assert.equal(c.value.it.price, 20.5);
`), 0o644)
			cmd := exec.Command("node", filepath.Join(tmp, "run.mjs"))
			cmd.Dir = tmp
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("TS namespace parity failed: %v\n%s", err, string(out))
			}
		}

		goTmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(goTmp, "go.mod"), []byte("module nsverify\n\ngo 1.22\n"), 0o644)
		_ = os.WriteFile(filepath.Join(goTmp, "mod.go"), []byte(EmitGo(res.Ast, "main.alang", "nsverify")), 0o644)
		_ = os.WriteFile(filepath.Join(goTmp, "mod_test.go"), []byte(`package nsverify
import "testing"
func TestNS(t *testing.T) {
	if !CheckAItemOk(AItemOkInput{It: AItem{Price: 15, Qty: 2}}).Ok { t.Fatal("a.item_ok") }
	if !CheckBItemOk(BItemOkInput{It: BItem{Score: 75}}).Ok { t.Fatal("b.item_ok") }
	if !CheckItemOk(ItemOkInput{M: 5}).Ok { t.Fatal("item_ok") }
}`), 0o644)
		goCmd := exec.Command("go", "test", "-buildvcs=false", ".")
		goCmd.Dir = goTmp
		if out, err := goCmd.CombinedOutput(); err != nil {
			t.Fatalf("Go namespace compile/test failed: %v\n%s", err, string(out))
		}

		// Python / Rust / WASM symbol collision checks.
		pyCode := EmitPython(res.Ast, "main.alang")
		for _, want := range []string{"def check_a__item_ok(", "def check_b__item_ok(", "def transform_a__calc(", "def step_checkout("} {
			if !strings.Contains(pyCode, want) {
				t.Fatalf("Python output missing %q", want)
			}
		}
		rsCode := EmitRust(res.Ast, "main.alang")
		for _, want := range []string{"pub fn check_a__item_ok(", "pub fn check_b__item_ok(", "pub fn transform_a__calc(", "pub fn step_checkout("} {
			if !strings.Contains(rsCode, want) {
				t.Fatalf("Rust output missing %q", want)
			}
		}
		wasmExports := InspectWasmExports(res.Ast)
		if !containsStr(wasmExports, "check_a__item_ok") || !containsStr(wasmExports, "check_b__item_ok") {
			t.Fatalf("expected namespaced WASM exports check_a__item_ok and check_b__item_ok, got %+v", wasmExports)
		}
		if wasmBin, err := EmitWasmBinary(res.Ast); err != nil || len(wasmBin) < 8 {
			t.Fatalf("EmitWasmBinary with namespaced imports failed: err=%v len=%d", err, len(wasmBin))
		}
	})

	t.Run("namespace_isolation_errors_hash_pin_and_nested_scopes", func(t *testing.T) {
		dir := t.TempDir()
		lib := `(type BaseVal (int 1 100))
(rule base_ok (inputs (v BaseVal)) (require (>= v 10) "min10"))`
		_ = os.WriteFile(filepath.Join(dir, "base.alang"), []byte(lib), 0o644)

		left := `(import "base.alang" (as base))
(type Wrap (record (v base.BaseVal)))
(rule wrap_ok (inputs (w Wrap)) (require (>= (get w v) 20) "min20"))`
		right := `(import "base.alang" (as base))
(type Wrap (record (v base.BaseVal)))
(rule wrap_ok (inputs (w Wrap)) (require (>= (get w v) 30) "min30"))`
		_ = os.WriteFile(filepath.Join(dir, "left.alang"), []byte(left), 0o644)
		_ = os.WriteFile(filepath.Join(dir, "right.alang"), []byte(right), 0o644)

		// 1. Two-level nested aliased diamond imports where each uses alias `base` without conflict.
		nestedMain := `(import "left.alang" (as l))
(import "right.alang" (as r))
(rule top_ok (inputs (lw l.Wrap) (rw r.Wrap)) (require (< (get lw v) (get rw v)) "ord"))`
		rNested := Compile(nestedMain, CompileOptions{Z3: true, Strict: true, BaseDir: dir})
		if !rNested.Ok {
			t.Fatalf("expected nested aliased diamond imports to pass, got: %+v", rNested.Diagnostics)
		}

		// 2. Private submodule alias `base` must not leak to the root module.
		leakSpec := `(import "left.alang" (as l))
(rule leak (inputs (x base.BaseVal)) (require (> x 0) "ok"))`
		rLeak := Compile(leakSpec, CompileOptions{BaseDir: dir})
		if rLeak.Ok {
			t.Fatalf("expected transitive aliased namespace 'base' not to leak into main")
		}

		// 3. When imported only with (as a), bare BaseVal must not enter the root namespace.
		bareSpec := `(import "base.alang" (as a))
(rule bare (inputs (x BaseVal)) (require (> x 0) "ok"))`
		rBare := Compile(bareSpec, CompileOptions{BaseDir: dir})
		if rBare.Ok || !hasDiagCode(rBare.Diagnostics, "E_UNKNOWN_TYPE") {
			t.Fatalf("expected E_UNKNOWN_TYPE when using bare name from aliased import, got: %+v", rBare.Diagnostics)
		}

		// 4. Accessing nonexistent namespace member a.no_such -> E_IMPORT_SYMBOL_NOT_FOUND.
		missingMember := `(import "base.alang" (as a))
(rule bad_mem (inputs (x a.NoSuch)) (require (> x 0) "ok"))`
		rMiss := Compile(missingMember, CompileOptions{BaseDir: dir})
		if rMiss.Ok || !hasDiagCode(rMiss.Diagnostics, "E_IMPORT_SYMBOL_NOT_FOUND") {
			t.Fatalf("expected E_IMPORT_SYMBOL_NOT_FOUND, got: %+v", rMiss.Diagnostics)
		}

		// 5. Duplicate alias -> E_IMPORT_SYMBOL_CONFLICT.
		dupAlias := `(import "left.alang" (as same))
(import "right.alang" (as same))`
		rDup := Compile(dupAlias, CompileOptions{BaseDir: dir})
		if rDup.Ok || !hasDiagCode(rDup.Diagnostics, "E_IMPORT_SYMBOL_CONFLICT") {
			t.Fatalf("expected E_IMPORT_SYMBOL_CONFLICT for duplicate alias, got: %+v", rDup.Diagnostics)
		}

		// 6. Invalid/reserved alias -> E_BAD_IDENTIFIER.
		badAlias := `(import "base.alang" (as BadCap))`
		rBadA := Compile(badAlias, CompileOptions{BaseDir: dir})
		if rBadA.Ok || !hasDiagCode(rBadA.Diagnostics, "E_BAD_IDENTIFIER") {
			t.Fatalf("expected E_BAD_IDENTIFIER for uppercase alias, got: %+v", rBadA.Diagnostics)
		}

		// 7. Wrong hash pin + (as a) -> E_IMPORT_HASH_MISMATCH.
		badPin := `(import "base.alang" (as a) (sha256 "` + strings.Repeat("0", 64) + `"))`
		rBadPin := Compile(badPin, CompileOptions{BaseDir: dir})
		if rBadPin.Ok || !hasDiagCode(rBadPin.Diagnostics, "E_IMPORT_HASH_MISMATCH") {
			t.Fatalf("expected E_IMPORT_HASH_MISMATCH, got: %+v", rBadPin.Diagnostics)
		}

		// 8. Path escape remains strictly blocked.
		escSpec := `(import "../outside.alang" (as esc))`
		rEsc := Compile(escSpec, CompileOptions{BaseDir: dir})
		if rEsc.Ok || !hasDiagCode(rEsc.Diagnostics, "E_IMPORT_PATH_ESCAPE") {
			t.Fatalf("expected E_IMPORT_PATH_ESCAPE, got: %+v", rEsc.Diagnostics)
		}
	})
}
