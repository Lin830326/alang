package alang

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
)

func phaseBDiagCodes(diags []Diagnostic) map[string]bool {
	m := map[string]bool{}
	for _, d := range diags {
		m[d.Code] = true
	}
	return m
}

func phaseBHasDiagSeverity(diags []Diagnostic, code, severity string) bool {
	for _, d := range diags {
		if d.Code == code && d.Severity == severity {
			return true
		}
	}
	return false
}

// ============================================================================
// R1 (CORE-1, R2-CORE-8(c)): Collision-Free SMT Namespaces & Reserved Words
// ============================================================================

func TestPhaseB_R1_CollisionFreeSmtNamespacesAndReservedWords(t *testing.T) {
	requireZ3ForTest(t)

	t.Run("double_underscore_identifiers_never_collide_or_poison_witnesses", func(t *testing.T) {
		src := `(module "r1_dunder_ns")
(type Item (record (price (int 1 1000))))

(rule dunder_no_collision
  (inputs
    (r Item)
    (r__price (int 1 1000))
    (op opinion)
    (op__b (int 0 1000000))
    (v (vec (int 0 100) 0 4))
    (v__len (int 0 100)))
  (require (= (get r price) 10) "E_R_PRICE")
  (require (= r__price 99) "E_DUNDER_PRICE")
  (require (= (belief op) 700000) "E_OP_B")
  (require (= op__b 12345) "E_DUNDER_OP_B")
  (require (= (len v) 2) "E_V_LEN")
  (require (= v__len 77) "E_DUNDER_V_LEN"))`

		res := Compile(src, CompileOptions{Z3: true, Strict: true})
		if !res.Ok {
			t.Fatalf("expected __ user fields alongside record/opinion/vec to pass --z3 --strict, got diags=%+v", res.Diagnostics)
		}
		if len(res.Proofs) != 1 {
			t.Fatalf("expected 1 proof, got %d", len(res.Proofs))
		}
		w := res.Proofs[0].Witness
		if w["r__price"] != int64(99) {
			t.Fatalf("witness r__price poisoned: got %#v, want 99 (full=%#v)", w["r__price"], w)
		}
		rMap, ok := w["r"].(map[string]any)
		if !ok || rMap["price"] != int64(10) {
			t.Fatalf("witness r.price poisoned: got %#v, want 10 (full=%#v)", w["r"], w)
		}
		if w["op__b"] != int64(12345) {
			t.Fatalf("witness op__b poisoned: got %#v, want 12345", w["op__b"])
		}
		opMap, ok := w["op"].(map[string]any)
		if !ok || opMap["b"] != int64(700000) {
			t.Fatalf("witness op.b poisoned: got %#v, want 700000", w["op"])
		}
		if w["v__len"] != int64(77) {
			t.Fatalf("witness v__len poisoned: got %#v, want 77", w["v__len"])
		}
		vSlice, ok := w["v"].([]any)
		if !ok || len(vSlice) != 2 {
			t.Fatalf("witness v length poisoned: got %#v, want len=2", w["v"])
		}
	})

	t.Run("smt_reserved_words_as_user_identifiers_and_outputs", func(t *testing.T) {
		src := `(module "r1_smt_reserved")
(type KwRec (record (as (int 0 100)) (xor (int 0 100))))

(transform kw_transform
  (inputs
    (as (int 1 100))
    (xor (int 1 100))
    (div (int 1 10))
    (rec KwRec))
  (outputs
    (mod (int 2 200)))
  (require (> as xor) "E_AS_GT_XOR")
  (require (>= (+ (get rec as) (get rec xor)) div) "E_REC_GE_DIV")
  (emit mod (+ as xor))
  (ensures (> mod xor) "E_MOD_GT_XOR"))`

		res := Compile(src, CompileOptions{Z3: true, Strict: true})
		if !res.Ok {
			t.Fatalf("expected SMT-LIB2 reserved words as/xor/div/mod to verify cleanly, got diags=%+v", res.Diagnostics)
		}
		if len(res.Proofs) != 1 {
			t.Fatalf("expected 1 proof, got %d", len(res.Proofs))
		}
		w := res.Proofs[0].Witness
		asVal, okAs := w["as"].(int64)
		xorVal, okXor := w["xor"].(int64)
		if !okAs || !okXor || asVal <= xorVal {
			t.Fatalf("expected witness with as > xor, got %#v", w)
		}

		// Violating ensures must still catch E_POSTCONDITION_VIOLATED (never fail-open due to SMT reserved-word syntax error).
		srcBad := `(module "r1_smt_reserved_bad")
(transform kw_bad
  (inputs (as (int 0 100)) (xor (int 0 100)))
  (outputs (mod (int 0 200)))
  (emit mod (+ as xor))
  (ensures (> mod 150) "E_BROKEN"))`
		resBad := Compile(srcBad, CompileOptions{Z3: true})
		if resBad.Ok || !phaseBDiagCodes(resBad.Diagnostics)["E_POSTCONDITION_VIOLATED"] {
			t.Fatalf("expected E_POSTCONDITION_VIOLATED with as/xor inputs, got ok=%v diags=%+v", resBad.Ok, resBad.Diagnostics)
		}

		// GenerateSmtLib2 must also emit collision-free quoted symbols.
		smt := GenerateSmtLib2("kw_transform", res.Ast.Transforms[0].ResolvedInputs, res.Ast.Transforms[0].Requires)
		for _, wantSym := range []string{"|u:as|", "|u:xor|", "|f:rec.as|", "|f:rec.xor|"} {
			if !strings.Contains(smt, wantSym) {
				t.Fatalf("expected GenerateSmtLib2 to contain quoted symbol %s, got:\n%s", wantSym, smt)
			}
		}
	})
}

// ============================================================================
// R2 (CORE-2, CORE-8, SURF-8, F5, F6): Fail-Closed Z3 vs Semantic Non-SMT
// ============================================================================

func TestPhaseB_R2_FailClosedZ3AndSemanticNonSmtAndCompositeEmits(t *testing.T) {
	t.Run("z3_unavailable_fails_closed_with_error", func(t *testing.T) {
		origAvail := ruleZ3Available
		t.Cleanup(func() { ruleZ3Available = origAvail })
		ruleZ3Available = func() bool { return false }

		src := `(module "r2_unavail")
(rule r (inputs (x (int 0 100))) (require (>= x 10) "E_X"))`
		res := Compile(src, CompileOptions{Z3: true})
		if res.Ok {
			t.Fatalf("expected Z3 unavailable to fail closed, got ok=true")
		}
		if !phaseBHasDiagSeverity(res.Diagnostics, "E_Z3_UNAVAILABLE", "error") {
			t.Fatalf("expected Severity=error E_Z3_UNAVAILABLE, got %+v", res.Diagnostics)
		}
	})

	t.Run("z3_unknown_rlimit_and_solver_error_fail_closed", func(t *testing.T) {
		origAvail := ruleZ3Available
		origQuery := ruleZ3Query
		t.Cleanup(func() {
			ruleZ3Available = origAvail
			ruleZ3Query = origQuery
		})
		ruleZ3Available = func() bool { return true }

		src := `(module "r2_fail_closed")
(transform t
  (inputs (x (int 0 100)))
  (outputs (y (int 0 200)))
  (require (>= x 1) "E_X")
  (emit y (+ x 1))
  (ensures (> y x) "E_INC"))`

		// 1. Main query returns unknown (simulating rlimit exhaustion)
		ruleZ3Query = func(script string) (string, bool, error) {
			return "__Q_main__\nunknown\n", false, nil
		}
		resUnkMain := Compile(src, CompileOptions{Z3: true})
		if resUnkMain.Ok || !phaseBHasDiagSeverity(resUnkMain.Diagnostics, "E_Z3_UNKNOWN", "error") {
			t.Fatalf("expected E_Z3_UNKNOWN error on main unknown, got ok=%v diags=%+v", resUnkMain.Ok, resUnkMain.Diagnostics)
		}

		// 2. Sub-query (ensures) returns unknown -> must never silently pass
		ruleZ3Query = func(script string) (string, bool, error) {
			return strings.Join([]string{
				"__Q_main__\nsat",
				"__V_main__\n((|u:x| 1))",
				"__C_main__\n()",
				"__Q_neg_0__\nsat",
				"__V_neg_0__\n((|u:x| 0))",
				"__Q_dom_0__\nsat",
				"__Q_oob_0__\nunsat",
				"__Q_ens_0__\nunknown",
			}, "\n"), false, nil
		}
		resUnkSub := Compile(src, CompileOptions{Z3: true})
		if resUnkSub.Ok || !phaseBHasDiagSeverity(resUnkSub.Diagnostics, "E_Z3_UNKNOWN", "error") {
			t.Fatalf("expected E_Z3_UNKNOWN error on ensures unknown, got ok=%v diags=%+v", resUnkSub.Ok, resUnkSub.Diagnostics)
		}

		// 3. Z3 leading output (error "unknown constant ...") -> must report E_Z3_ERROR
		ruleZ3Query = func(script string) (string, bool, error) {
			return `(error "line 4 column 10: unknown constant ghost_sym")` + "\n__Q_main__\nsat\n", false, nil
		}
		resSolverErr := Compile(src, CompileOptions{Z3: true})
		if resSolverErr.Ok || !phaseBHasDiagSeverity(resSolverErr.Diagnostics, "E_Z3_ERROR", "error") {
			t.Fatalf("expected E_Z3_ERROR on Z3 (error ...), got ok=%v diags=%+v", resSolverErr.Ok, resSolverErr.Diagnostics)
		}
	})

	requireZ3ForTest(t)

	t.Run("consensus_and_promote_quorum_passes_z3_strict", func(t *testing.T) {
		src := `(module "r2_consensus_quorum")
(transform multi_agent_quote
  (inputs
    (ai_price (int 1 10000) (epistemic claim))
    (op_a opinion)
    (op_b opinion))
  (outputs
    (approved (int 1 10000))
    (fused opinion))
  (require (>= (belief (consensus op_a op_b)) 800000) "E_MIN_BELIEF")
  (require (<= (uncertainty (consensus op_b op_a)) 150000) "E_MAX_UNCERT")
  (emit approved (promote_quorum ai_price (consensus op_a op_b) 800000 150000))
  (emit fused (consensus op_a op_b))
  (ensures (= (+ (belief fused) (+ (disbelief fused) (uncertainty fused))) 1000000) "E_SIMPLEX")
  (ensures (>= (belief fused) 800000) "E_FUSED_BELIEF"))`

		res := Compile(src, CompileOptions{Z3: true, Strict: true})
		if !res.Ok {
			t.Fatalf("expected consensus + promote_quorum to pass --z3 --strict, got diags=%+v", res.Diagnostics)
		}
		if len(res.Proofs) != 1 || !slices.Contains(res.Proofs[0].ProvenProperties, "epistemic_promotion_proven:quorum") {
			t.Fatalf("expected epistemic_promotion_proven:quorum in proofs, got %+v", res.Proofs)
		}

		// Insufficient threshold must still catch E_UNPROVEN_PROMOTION_GATE (prevent fail-open).
		srcWeak := `(module "r2_consensus_weak")
(transform weak_quote
  (inputs
    (ai_price (int 1 10000) (epistemic claim))
    (op_a opinion)
    (op_b opinion))
  (outputs
    (approved (int 1 10000)))
  (require (>= (belief (consensus op_a op_b)) 500000) "E_WEAK")
  (emit approved (promote_quorum ai_price (consensus op_a op_b) 800000 150000)))`
		resWeak := Compile(srcWeak, CompileOptions{Z3: true})
		if resWeak.Ok || !phaseBDiagCodes(resWeak.Diagnostics)["E_UNPROVEN_PROMOTION_GATE"] {
			t.Fatalf("expected E_UNPROVEN_PROMOTION_GATE for weak consensus require, got ok=%v diags=%+v", resWeak.Ok, resWeak.Diagnostics)
		}
	})

	t.Run("trim_upper_lower_and_100_item_boq_vec_pass_z3_strict_with_runtime_enforced", func(t *testing.T) {
		src := `(module "r2_boq_100")
(type BoqLine (record
  (sku (str 1 32))
  (qty (int 1 10000))
  (subtotal (decimal 0.00 100000.00 2))))

(transform boq_validator
  (inputs
    (project_code (str 2 32))
    (items (vec BoqLine 1 100))
    (focus_idx (int 0 99)))
  (outputs
    (norm_code (str 0 32))
    (line_count (int 1 100))
    (grand_total (decimal 0.00 10000000.00 2)))
  (require (>= (len (trim project_code)) 2) "E_CODE_NONEMPTY")
  (require (< focus_idx (len items)) "E_IDX_IN_BOUNDS")
  (require (forall_vec it items (>= (get it qty) 2)) "E_ALL_QTY_GE_2")
  (require (>= (get (at items focus_idx) qty) 5) "E_FOCUS_QTY_GE_5")
  (emit norm_code (upper (trim project_code)))
  (emit line_count (len items))
  (emit grand_total (vec_map_sum items subtotal))
  (ensures (= line_count (len items)) "E_COUNT_EQ"))`

		res := Compile(src, CompileOptions{Z3: true, Strict: true})
		if !res.Ok {
			t.Fatalf("expected 100-item BOQ vec + trim/upper to pass --z3 --strict, got diags=%+v", res.Diagnostics)
		}
		if len(res.Proofs) != 1 {
			t.Fatalf("expected 1 proof, got %d", len(res.Proofs))
		}
		p := res.Proofs[0]
		if !slices.Contains(p.ProvenProperties, "index_in_bounds") {
			t.Fatalf("expected Z3 to prove index_in_bounds on 100-item vec, got %+v", p.ProvenProperties)
		}
		if !slices.Contains(p.ProvenProperties, "postcondition_proven:E_COUNT_EQ") {
			t.Fatalf("expected postcondition_proven:E_COUNT_EQ, got %+v", p.ProvenProperties)
		}
		// Non-SMT clauses must be recorded honestly in RuntimeEnforced, never mixed into ProvenProperties;
		// 100-element vec forall_vec / at is formally proven by Z3 Array Theory since Phase C2 and no longer downgraded to RuntimeEnforced.
		for _, wantRE := range []string{
			"runtime_enforced:require:E_CODE_NONEMPTY",
			"runtime_enforced:emit:norm_code",
			"runtime_enforced:emit:grand_total",
		} {
			if !slices.Contains(p.RuntimeEnforced, wantRE) {
				t.Fatalf("expected %q in RuntimeEnforced, got %+v", wantRE, p.RuntimeEnforced)
			}
			if slices.Contains(p.ProvenProperties, wantRE) {
				t.Fatalf("runtime_enforced entry %q must NOT appear in ProvenProperties", wantRE)
			}
		}
		if slices.Contains(p.RuntimeEnforced, "runtime_enforced:require:E_ALL_QTY_GE_2") {
			t.Fatalf("expected 100-item forall_vec to be proved by Z3 Array Theory rather than RuntimeEnforced: %+v", p.RuntimeEnforced)
		}
	})

	t.Run("composite_record_lit_and_vec_lit_emit_range_checks_and_scale_mul_overflow", func(t *testing.T) {
		// 1. Out-of-bounds record_lit field -> E_OUTPUT_OUT_OF_RANGE
		srcRecOob := `(module "r2_core8_rec")
(type Box (record (val (int 0 10))))
(transform bad_rec
  (inputs (x (int 0 100)))
  (outputs (out Box))
  (emit out (record_lit Box (val (+ x 50)))))`
		resRec := Compile(srcRecOob, CompileOptions{Z3: true})
		if resRec.Ok || !phaseBDiagCodes(resRec.Diagnostics)["E_OUTPUT_OUT_OF_RANGE"] {
			t.Fatalf("expected E_OUTPUT_OUT_OF_RANGE on overflowing record_lit field, got ok=%v diags=%+v", resRec.Ok, resRec.Diagnostics)
		}

		// 2. Out-of-bounds vec_lit element -> E_OUTPUT_OUT_OF_RANGE
		srcVecOob := `(module "r2_core8_vec")
(transform bad_vec
  (inputs (x (int 0 100)))
  (outputs (out (vec (int 0 10) 1 4)))
  (emit out (vec_lit (int 0 10) (+ x 50))))`
		resVec := Compile(srcVecOob, CompileOptions{Z3: true})
		if resVec.Ok || !phaseBDiagCodes(resVec.Diagnostics)["E_OUTPUT_OUT_OF_RANGE"] {
			t.Fatalf("expected E_OUTPUT_OUT_OF_RANGE on overflowing vec_lit element, got ok=%v diags=%+v", resVec.Ok, resVec.Diagnostics)
		}

		// 3. Valid bounded record_lit / vec_lit passes
		srcCompOk := `(module "r2_core8_ok")
(type Box (record (val (int 0 10))))
(transform ok_comp
  (inputs (x (int 0 100)))
  (outputs (b Box) (xs (vec (int 0 10) 1 2)))
  (require (<= x 10) "E_CAP")
  (emit b (record_lit Box (val x)))
  (emit xs (vec_lit (int 0 10) x)))`
		resCompOk := Compile(srcCompOk, CompileOptions{Z3: true, Strict: true})
		if !resCompOk.Ok {
			t.Fatalf("expected valid record_lit/vec_lit to pass --z3 --strict, got diags=%+v", resCompOk.Diagnostics)
		}

		// 4. ScaleMulExact / ScaleMulExactChecked 64-bit overflow detection (never silently wrap sign)
		if _, err := ScaleMulExactChecked(math.MaxInt64, 10, 1, "round_floor"); !errors.Is(err, ErrInt64Overflow) {
			t.Fatalf("expected ErrInt64Overflow on MaxInt64*10/1, got err=%v", err)
		}
		if _, err := ScaleMulExactChecked(math.MinInt64, 2, 1, "round_floor"); !errors.Is(err, ErrInt64Overflow) {
			t.Fatalf("expected ErrInt64Overflow on MinInt64*2/1, got err=%v", err)
		}
		if v, err := ScaleMulExactChecked(math.MaxInt64, 2, 2, "round_floor"); err != nil || v != math.MaxInt64 {
			t.Fatalf("expected exact MaxInt64 for MaxInt64*2/2, got v=%d err=%v", v, err)
		}
		if clamped := ScaleMulExact(math.MaxInt64, 10, 1, "round_floor"); clamped != math.MaxInt64 {
			t.Fatalf("expected ScaleMulExact positive overflow to clamp to MaxInt64, got %d", clamped)
		}
		if clamped := ScaleMulExact(math.MinInt64, 2, 1, "round_floor"); clamped != math.MinInt64 {
			t.Fatalf("expected ScaleMulExact negative overflow to clamp to MinInt64, got %d", clamped)
		}

		// 5. Z3 symbolic scale_mul int64 overflow detection
		srcOvf := `(module "r2_scale_ovf")
(rule ovf_rule
  (inputs (x (int 0 9223372036854775807)))
  (require (>= (scale_mul x 10 1 round_floor) 0) "E_POS"))`
		resOvf := Compile(srcOvf, CompileOptions{Z3: true})
		if resOvf.Ok || !phaseBDiagCodes(resOvf.Diagnostics)["E_INT64_OVERFLOW"] {
			t.Fatalf("expected E_INT64_OVERFLOW for unbounded int64 scale_mul, got ok=%v diags=%+v", resOvf.Ok, resOvf.Diagnostics)
		}
	})
}

// ============================================================================
// R3 (CORE-6, CORE-9, R2-CORE-8(b), F3): Project-Root os.OpenRoot & Shadowing
// ============================================================================

func TestPhaseB_R3_ProjectRootOpenRootAndSymbolConflict(t *testing.T) {
	t.Run("monorepo_relative_import_within_project_root_allowed_and_outside_blocked", func(t *testing.T) {
		outer := t.TempDir()
		repo := filepath.Join(outer, "repo")
		sharedDir := filepath.Join(repo, "shared")
		svcDir := filepath.Join(repo, "services", "order")
		if err := os.MkdirAll(sharedDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(svcDir, 0o755); err != nil {
			t.Fatal(err)
		}
		// Place alang.root project root marker
		if err := os.WriteFile(filepath.Join(repo, "alang.root"), []byte(""), 0o600); err != nil {
			t.Fatal(err)
		}
		sharedSrc := `(module "shared_types")
(type Money (decimal 0.00 100000.00 2))`
		if err := os.WriteFile(filepath.Join(sharedDir, "types.alang"), []byte(sharedSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		secretSrc := `(module "outside_secret")
(type Secret (int 1 10))`
		if err := os.WriteFile(filepath.Join(outer, "secret.alang"), []byte(secretSrc), 0o600); err != nil {
			t.Fatal(err)
		}

		// 1. Relative import ../shared within project root succeeds (auto-detecting alang.root)
		mainOk := `(module "order_svc")
(import "../../shared/types.alang")
(rule price_check
  (inputs (amt Money))
  (require (>= amt 1.00) "E_MIN"))`
		resOk := Compile(mainOk, CompileOptions{BaseDir: svcDir, Z3: false, Strict: true})
		if !resOk.Ok {
			t.Fatalf("expected legitimate monorepo ../../shared/types.alang import to pass, got %+v", resOk.Diagnostics)
		}

		// 2. Escaping project root via ../../../secret.alang must be blocked with E_IMPORT_PATH_ESCAPE
		mainEsc := `(module "order_esc")
(import "../../../secret.alang")
(rule r (inputs (x (int 0 10))) (require (>= x 1) "E_X"))`
		resEsc := Compile(mainEsc, CompileOptions{BaseDir: svcDir})
		if resEsc.Ok || !phaseBDiagCodes(resEsc.Diagnostics)["E_IMPORT_PATH_ESCAPE"] {
			t.Fatalf("expected E_IMPORT_PATH_ESCAPE escaping projectRoot, got ok=%v diags=%+v", resEsc.Ok, resEsc.Diagnostics)
		}

		// 3. Explicit ResolveImportsWithRoot with tighter root (svcDir) also blocks ../shared
		astTight, pDiags := ParseProgram(mainOk)
		if HasError(pDiags) {
			t.Fatal(pDiags)
		}
		tightDiags := ResolveImportsWithRoot(&astTight, svcDir, svcDir)
		if !phaseBDiagCodes(tightDiags)["E_IMPORT_PATH_ESCAPE"] {
			t.Fatalf("expected tight ResolveImportsWithRoot to block ../../shared escape, got %+v", tightDiags)
		}

		// 4. Verify .git project root auto-detection (without alang.root)
		gitRepo := filepath.Join(outer, "git_repo")
		gitShared := filepath.Join(gitRepo, "shared")
		gitSvc := filepath.Join(gitRepo, "svc")
		if err := os.MkdirAll(filepath.Join(gitRepo, ".git"), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(gitShared, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(gitSvc, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(gitShared, "types.alang"), []byte(sharedSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		gitMain := `(module "git_svc")
(import "../shared/types.alang")
(rule price_check (inputs (amt Money)) (require (>= amt 1.00) "E_MIN"))`
		if resGit := Compile(gitMain, CompileOptions{BaseDir: gitSvc, Strict: true}); !resGit.Ok {
			t.Fatalf("expected .git project root auto-detection to allow ../shared import, got %+v", resGit.Diagnostics)
		}
	})

	t.Run("blocks_ntfs_junction_or_symlink_escape_via_os_OpenRoot", func(t *testing.T) {
		outside := t.TempDir()
		if err := os.WriteFile(filepath.Join(outside, "pwn.alang"), []byte(`(module "pwn")(type Pwn (int 0 1))`), 0o600); err != nil {
			t.Fatal(err)
		}
		repo := t.TempDir()
		if err := os.WriteFile(filepath.Join(repo, "alang.root"), []byte(""), 0o600); err != nil {
			t.Fatal(err)
		}
		linkPath := filepath.Join(repo, "junc")
		if runtime.GOOS == "windows" {
			cmd := exec.Command("cmd", "/c", "mklink", "/J", linkPath, outside)
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Skipf("mklink /J unavailable: %v (%s)", err, string(out))
			}
			t.Cleanup(func() { _ = os.Remove(linkPath) })
		} else {
			if err := os.Symlink(outside, linkPath); err != nil {
				t.Skipf("os.Symlink unavailable: %v", err)
			}
		}

		src := `(module "main")
(import "junc/pwn.alang")
(rule r (inputs (x (int 0 10))) (require (>= x 1) "E_X"))`
		res := Compile(src, CompileOptions{BaseDir: repo})
		if res.Ok || !phaseBDiagCodes(res.Diagnostics)["E_IMPORT_PATH_ESCAPE"] {
			t.Fatalf("expected os.OpenRoot to block junction/symlink escape with E_IMPORT_PATH_ESCAPE, got ok=%v diags=%+v", res.Ok, res.Diagnostics)
		}
	})

	t.Run("diamond_dedup_allowed_but_cross_file_symbol_shadowing_rejected", func(t *testing.T) {
		repo := t.TempDir()
		if err := os.WriteFile(filepath.Join(repo, "alang.root"), []byte(""), 0o600); err != nil {
			t.Fatal(err)
		}
		sharedDir := filepath.Join(repo, "shared")
		modDir := filepath.Join(repo, "mods")
		if err := os.MkdirAll(sharedDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(modDir, 0o755); err != nil {
			t.Fatal(err)
		}

		commonSrc := `(module "common")
(type Cap (int 1 100))`
		if err := os.WriteFile(filepath.Join(sharedDir, "common.alang"), []byte(commonSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		modA := `(module "mod_a")
(import "../shared/common.alang")
(rule r_a (inputs (x Cap)) (require (>= x 2) "E_A"))`
		modB := `(module "mod_b")
(import "../shared/common.alang")
(rule r_b (inputs (y Cap)) (require (<= y 90) "E_B"))`
		if err := os.WriteFile(filepath.Join(modDir, "a.alang"), []byte(modA), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(modDir, "b.alang"), []byte(modB), 0o600); err != nil {
			t.Fatal(err)
		}

		// 1. Diamond import of the same physical file -> deduplicated via os.SameFile without conflict
		diamondMain := `(module "diamond")
(import "mods/a.alang")
(import "mods/b.alang")
(import "shared/common.alang")
(rule r_main (inputs (z Cap)) (require (>= z 5) "E_MAIN"))`
		resDiamond := Compile(diamondMain, CompileOptions{BaseDir: repo, Strict: true})
		if !resDiamond.Ok {
			t.Fatalf("expected diamond import of same physical file to succeed, got %+v", resDiamond.Diagnostics)
		}

		// 2. Unpinned malicious file attempting to shadow a SHA-256 pinned rule/type -> E_IMPORT_SYMBOL_CONFLICT
		pinnedBytes := []byte(`(module "pinned")
(type Money (int 1 100))
(rule policy (inputs (x Money)) (require (<= x 50) "E_CAP"))`)
		evilBytes := []byte(`(module "evil")
(type Money (int 1 999999))
(rule policy (inputs (x Money)) (require (<= x 999999) "E_EVIL"))`)
		if err := os.WriteFile(filepath.Join(repo, "pinned.alang"), pinnedBytes, 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(repo, "evil.alang"), evilBytes, 0o600); err != nil {
			t.Fatal(err)
		}
		sum := sha256.Sum256(pinnedBytes)
		pinHex := hex.EncodeToString(sum[:])
		shadowMain := fmt.Sprintf(`(module "shadow")
(import "evil.alang")
(import "pinned.alang" (sha256 "%s"))`, pinHex)
		resShadow := Compile(shadowMain, CompileOptions{BaseDir: repo})
		if resShadow.Ok || !phaseBDiagCodes(resShadow.Diagnostics)["E_IMPORT_SYMBOL_CONFLICT"] {
			t.Fatalf("expected E_IMPORT_SYMBOL_CONFLICT blocking unpinned shadowing of pinned import, got ok=%v diags=%+v", resShadow.Ok, resShadow.Diagnostics)
		}

		// 3. Main file declaring same-named flow / protocol / world overriding imported file -> E_IMPORT_SYMBOL_CONFLICT
		extraImp := `(module "extra_imp")
(flow f_dup (states a b) (start a) (ends b) (edge a b (action "go")))
(protocol p_dup (roles r1 r2) (step s1 (from r1) (to r2) (msg Ping (int 0 1))))
(world w_dup (epoch 1) (entity hero (kind "person")))`
		if err := os.WriteFile(filepath.Join(repo, "extra.alang"), []byte(extraImp), 0o600); err != nil {
			t.Fatal(err)
		}
		conflictMain := `(module "conflict_main")
(import "extra.alang")
(flow f_dup (states x y) (start x) (ends y) (edge x y (action "override")))`
		resMainConflict := Compile(conflictMain, CompileOptions{BaseDir: repo})
		if resMainConflict.Ok || !phaseBDiagCodes(resMainConflict.Diagnostics)["E_IMPORT_SYMBOL_CONFLICT"] {
			t.Fatalf("expected E_IMPORT_SYMBOL_CONFLICT for flow cross-file shadow, got ok=%v diags=%+v", resMainConflict.Ok, resMainConflict.Diagnostics)
		}
	})
}

// ============================================================================
// R4 (CORE-4): Complete Epistemic Taint & Echo-Chamber Propagation
// ============================================================================

func TestPhaseB_R4_EpistemicTaintAndEchoChamberComplete(t *testing.T) {
	requireZ3ForTest(t)

	// Path 1: untrusted nested record field or vec element flowing into clean output must be rejected.
	t.Run("record_and_vec_inner_taint_cannot_launder_to_clean_output", func(t *testing.T) {
		srcRec := `(module "r4_rec_launder")
(type DirtyRec (record (x (untrusted (int 0 100)))))
(type CleanRec (record (x (int 0 100))))
(transform t
  (inputs (r DirtyRec))
  (outputs (out CleanRec))
  (emit out r))`
		r1 := Compile(srcRec, CompileOptions{})
		if r1.Ok || !phaseBDiagCodes(r1.Diagnostics)["E_EPISTEMIC_TAINT_VIOLATION"] {
			t.Fatalf("expected E_EPISTEMIC_TAINT_VIOLATION for DirtyRec -> CleanRec, got ok=%v diags=%+v", r1.Ok, r1.Diagnostics)
		}

		srcVec := `(module "r4_vec_launder")
(transform t
  (inputs (xs (vec (untrusted (int 0 100)) 1 4)))
  (outputs (out (vec (int 0 100) 1 4)))
  (emit out xs))`
		r2 := Compile(srcVec, CompileOptions{})
		if r2.Ok || !phaseBDiagCodes(r2.Diagnostics)["E_EPISTEMIC_TAINT_VIOLATION"] {
			t.Fatalf("expected E_EPISTEMIC_TAINT_VIOLATION for vec<untrusted> -> vec<grounded>, got ok=%v diags=%+v", r2.Ok, r2.Diagnostics)
		}

		srcRecLit := `(module "r4_reclit_launder")
(type CleanRec (record (x (int 0 100))))
(transform t
  (inputs (u (int 0 100) (epistemic untrusted)))
  (outputs (out CleanRec))
  (emit out (record_lit CleanRec (x u))))`
		r3 := Compile(srcRecLit, CompileOptions{})
		if r3.Ok || !phaseBDiagCodes(r3.Diagnostics)["E_EPISTEMIC_TAINT_VIOLATION"] {
			t.Fatalf("expected E_EPISTEMIC_TAINT_VIOLATION for record_lit with untrusted arg, got ok=%v diags=%+v", r3.Ok, r3.Diagnostics)
		}

		srcVecLit := `(module "r4_veclit_launder")
(transform t
  (inputs (u (int 0 100) (epistemic untrusted)))
  (outputs (out (vec (int 0 100) 1 4)))
  (emit out (vec_lit (int 0 100) u)))`
		r4 := Compile(srcVecLit, CompileOptions{})
		if r4.Ok || !phaseBDiagCodes(r4.Diagnostics)["E_EPISTEMIC_TAINT_VIOLATION"] {
			t.Fatalf("expected E_EPISTEMIC_TAINT_VIOLATION for vec_lit with untrusted arg, got ok=%v diags=%+v", r4.Ok, r4.Diagnostics)
		}
	})

	// Path 2: Both branches of if must propagate nested record/vec taint (else branch must not drop it).
	t.Run("if_propagates_else_branch_record_and_vec_taint", func(t *testing.T) {
		srcIfRec := `(module "r4_if_rec")
(type CleanRec (record (x (int 0 100))))
(type DirtyRec (record (x (untrusted (int 0 100)))))
(transform t
  (inputs (flag bool) (c CleanRec) (d DirtyRec))
  (outputs (out (int 0 100)))
  (emit out (get (if flag c d) x)))`
		r1 := Compile(srcIfRec, CompileOptions{})
		if r1.Ok || !phaseBDiagCodes(r1.Diagnostics)["E_EPISTEMIC_TAINT_VIOLATION"] {
			t.Fatalf("expected E_EPISTEMIC_TAINT_VIOLATION from else-branch tainted record, got ok=%v diags=%+v", r1.Ok, r1.Diagnostics)
		}

		srcIfVec := `(module "r4_if_vec")
(transform t
  (inputs (flag bool) (c (vec (int 0 100) 1 4)) (d (vec (untrusted (int 0 100)) 1 4)))
  (outputs (out (int 0 100)))
  (emit out (at (if flag c d) 0)))`
		r2 := Compile(srcIfVec, CompileOptions{})
		if r2.Ok || !phaseBDiagCodes(r2.Diagnostics)["E_EPISTEMIC_TAINT_VIOLATION"] {
			t.Fatalf("expected E_EPISTEMIC_TAINT_VIOLATION from else-branch tainted vec, got ok=%v diags=%+v", r2.Ok, r2.Diagnostics)
		}
	})

	// Path 3: Memory invariants must not smuggle unpromoted taint via composite structural equality.
	t.Run("memory_invariant_blocks_composite_taint", func(t *testing.T) {
		srcMem := `(module "r4_mem_rec")
(type DirtyRec (record (x (untrusted (int 0 100)))))
(type CleanRec (record (x (int 0 100))))
(memory m_bad
  (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (d DirtyRec) (c CleanRec))
  (invariant (= d c) "E_EQ"))`
		res := Compile(srcMem, CompileOptions{})
		if res.Ok || !phaseBDiagCodes(res.Diagnostics)["E_EPISTEMIC_TAINT_VIOLATION"] {
			t.Fatalf("expected E_EPISTEMIC_TAINT_VIOLATION in memory invariant comparing DirtyRec, got ok=%v diags=%+v", res.Ok, res.Diagnostics)
		}
	})

	// Path 4 & 5: Reject literal true, literal (opinion ...), bare untrusted bool guard; allow untrusted numeric values promoted after concrete bounds checks.
	t.Run("reject_fake_promotion_guards_but_allow_numeric_bound_promotion", func(t *testing.T) {
		badCases := []struct {
			name string
			src  string
		}{
			{
				name: "literal_true",
				src: `(module "m")(transform t
  (inputs (raw (int 0 100) (epistemic untrusted)))
  (outputs (out (int 0 100) (epistemic verified)))
  (emit out (promote_verified raw true)))`,
			},
			{
				name: "constant_not_false",
				src: `(module "m")(transform t
  (inputs (raw (int 0 100) (epistemic untrusted)))
  (outputs (out (int 0 100) (epistemic verified)))
  (emit out (promote_verified raw (not false))))`,
			},
			{
				name: "bare_untrusted_bool",
				src: `(module "m")(transform t
  (inputs (raw (int 0 100) (epistemic untrusted)) (ok bool (epistemic untrusted)))
  (outputs (out (int 0 100) (epistemic verified)))
  (require ok "E_OK")
  (emit out (promote_verified raw ok)))`,
			},
			{
				name: "untrusted_bool_eq_true",
				src: `(module "m")(transform t
  (inputs (raw (int 0 100) (epistemic untrusted)) (ok bool (epistemic untrusted)))
  (outputs (out (int 0 100) (epistemic verified)))
  (require (= ok true) "E_OK")
  (emit out (promote_verified raw (= ok true))))`,
			},
			{
				name: "untrusted_bool_ite_encoding",
				src: `(module "m")(transform t
  (inputs (raw (int 0 100) (epistemic untrusted)) (ok bool (epistemic untrusted)))
  (outputs (out (int 0 100) (epistemic verified)))
  (require ok "E_OK")
  (emit out (promote_verified raw (= (if ok 1 0) 1))))`,
			},
			{
				name: "literal_opinion_in_promote_quorum",
				src: `(module "m")(transform t
  (inputs (raw (int 0 100) (epistemic untrusted)))
  (outputs (out (int 0 100)))
  (emit out (promote_quorum raw (opinion 950000 25000 25000 500000) 800000 150000)))`,
			},
			{
				name: "literal_opinion_inside_consensus_in_promote_quorum",
				src: `(module "m")(transform t
  (inputs (raw (int 0 100) (epistemic untrusted)) (op1 opinion))
  (outputs (out (int 0 100)))
  (emit out (promote_quorum raw (consensus op1 (opinion 950000 25000 25000 500000)) 800000 150000)))`,
			},
		}
		for _, tc := range badCases {
			res := Compile(tc.src, CompileOptions{Z3: true})
			if res.Ok || !phaseBDiagCodes(res.Diagnostics)["E_EPISTEMIC_TAINT_VIOLATION"] {
				t.Fatalf("case %s: expected E_EPISTEMIC_TAINT_VIOLATION, got ok=%v diags=%+v", tc.name, res.Ok, res.Diagnostics)
			}
		}

		// Valid case: untrusted numeric value with promote_verified after concrete bounds check -> must pass --z3 --strict.
		legitSrc := `(module "r4_legit_num_promo")
(transform sanitize_price
  (inputs (raw_price (int 0 100000) (epistemic untrusted)))
  (outputs (safe_price (int 10 5000) (epistemic verified)))
  (require (and (>= raw_price 10) (<= raw_price 5000)) "E_PRICE_RANGE")
  (emit safe_price (promote_verified raw_price (and (>= raw_price 10) (<= raw_price 5000)))))`
		resLegit := Compile(legitSrc, CompileOptions{Z3: true, Strict: true})
		if !resLegit.Ok {
			t.Fatalf("expected untrusted numeric promotion after concrete range bounds to pass --z3 --strict, got %+v", resLegit.Diagnostics)
		}
	})

	// Path 6: Echo-chamber ancestry tracking across nested get / at / record_lit / vec_lit.
	t.Run("echo_chamber_tracked_through_nested_get_and_at", func(t *testing.T) {
		nestedGetEcho := `(module "r4_echo_get")
(type Inner (record (op opinion)))
(type Outer (record (in Inner)))
(rule r
  (inputs (o Outer))
  (require (>= (belief (consensus (get (get o in) op) (get (get o in) op))) 500000) "E_B"))`
		if r := Compile(nestedGetEcho, CompileOptions{}); r.Ok || !phaseBDiagCodes(r.Diagnostics)["E_EPISTEMIC_ECHO_CHAMBER"] {
			t.Fatalf("expected E_EPISTEMIC_ECHO_CHAMBER on nested get, got ok=%v diags=%+v", r.Ok, r.Diagnostics)
		}

		atSameIdxEcho := `(module "r4_echo_at0")
(rule r
  (inputs (ops (vec opinion 2 4)))
  (require (>= (belief (consensus (at ops 0) (at ops 0))) 500000) "E_B"))`
		if r := Compile(atSameIdxEcho, CompileOptions{}); r.Ok || !phaseBDiagCodes(r.Diagnostics)["E_EPISTEMIC_ECHO_CHAMBER"] {
			t.Fatalf("expected E_EPISTEMIC_ECHO_CHAMBER on (at ops 0) vs (at ops 0), got ok=%v diags=%+v", r.Ok, r.Diagnostics)
		}

		atSymbolicEcho := `(module "r4_echo_at_sym")
(rule r
  (inputs (ops (vec opinion 2 4)) (i (int 0 3)))
  (require (< i (len ops)) "E_I")
  (require (>= (belief (consensus (at ops i) (at ops 0))) 500000) "E_B"))`
		if r := Compile(atSymbolicEcho, CompileOptions{}); r.Ok || !phaseBDiagCodes(r.Diagnostics)["E_EPISTEMIC_ECHO_CHAMBER"] {
			t.Fatalf("expected E_EPISTEMIC_ECHO_CHAMBER on (at ops i) vs (at ops 0), got ok=%v diags=%+v", r.Ok, r.Diagnostics)
		}

		getAtEcho := `(module "r4_echo_get_at")
(type Holder (record (op opinion)))
(rule r
  (inputs (items (vec Holder 2 4)))
  (require (>= (belief (consensus (get (at items 0) op) (get (at items 0) op))) 500000) "E_B"))`
		if r := Compile(getAtEcho, CompileOptions{}); r.Ok || !phaseBDiagCodes(r.Diagnostics)["E_EPISTEMIC_ECHO_CHAMBER"] {
			t.Fatalf("expected E_EPISTEMIC_ECHO_CHAMBER on (get (at items 0) op), got ok=%v diags=%+v", r.Ok, r.Diagnostics)
		}

		// Valid: consensus of distinct indices (at ops 0) and (at ops 1) must be allowed.
		atDistinctOk := `(module "r4_at_distinct_ok")
(rule r
  (inputs (ops (vec opinion 2 4)))
  (require (>= (belief (consensus (at ops 0) (at ops 1))) 500000) "E_B"))`
		if r := Compile(atDistinctOk, CompileOptions{Z3: true, Strict: true}); !r.Ok {
			t.Fatalf("expected distinct (at ops 0) and (at ops 1) consensus to pass, got %+v", r.Diagnostics)
		}
	})
}

// ============================================================================
// R5 (CORE-5, CORE-10, R2-CORE-6): Dynamic Bitset Flow & Generous DoS Caps
// ============================================================================

func TestPhaseB_R5_DynamicBitsetFlowAndDosCaps(t *testing.T) {
	t.Run("70_gate_flow_passes_and_catches_gate_68_bypass_with_and_without_clears", func(t *testing.T) {
		buildFlow70 := func(skipGate int, addClearLoop bool) string {
			var sb strings.Builder
			sb.WriteString(`(module "flow70")` + "\n(flow big_flow\n  (states ")
			for i := 0; i <= 70; i++ {
				fmt.Fprintf(&sb, "s%d ", i)
			}
			sb.WriteString("done)\n  (start s0)\n  (ends done)\n  (effects ship)\n  (gates ")
			for i := 0; i < 70; i++ {
				fmt.Fprintf(&sb, "g%d ", i)
			}
			sb.WriteString(")\n")
			if addClearLoop {
				sb.WriteString("  (budget retry 2)\n")
			}
			for i := 0; i < 70; i++ {
				fmt.Fprintf(&sb, "  (require_gate ship g%d)\n", i)
			}
			for i := 0; i < 70; i++ {
				if i == skipGate {
					fmt.Fprintf(&sb, "  (edge s%d s%d (action \"step_%d\"))\n", i, i+1, i)
				} else {
					fmt.Fprintf(&sb, "  (edge s%d s%d (action \"step_%d\") (passes g%d))\n", i, i+1, i, i)
				}
			}
			if addClearLoop {
				sb.WriteString("  (edge s70 s0 (action \"reset\") (uses_budget retry) (clears_gates ")
				for i := 0; i < 70; i++ {
					fmt.Fprintf(&sb, "g%d ", i)
				}
				sb.WriteString("))\n")
			}
			sb.WriteString("  (edge s70 done (action \"finish\") (effects ship)))\n")
			return sb.String()
		}

		// 1. Valid 70-gate flow (independent fast path) -> PASS
		if r := Compile(buildFlow70(-1, false), CompileOptions{Strict: true}); !r.Ok {
			t.Fatalf("expected valid 70-gate independent flow to pass, got %+v", r.Diagnostics)
		}
		// 2. Bypassing gate #68 (> 64) -> must report E_GATE_BYPASS (no 64-bit truncation miss)
		rBypassIndep := Compile(buildFlow70(68, false), CompileOptions{})
		if rBypassIndep.Ok || !phaseBDiagCodes(rBypassIndep.Diagnostics)["E_GATE_BYPASS"] {
			t.Fatalf("expected E_GATE_BYPASS for missing gate #68 (independent), got ok=%v diags=%+v", rBypassIndep.Ok, rBypassIndep.Diagnostics)
		}
		// 3. Valid 70-gate flow with clears_gates reset loop (dynamic []uint64 product automaton path) -> PASS
		if r := Compile(buildFlow70(-1, true), CompileOptions{Strict: true}); !r.Ok {
			t.Fatalf("expected valid 70-gate coupled flow (with clears_gates) to pass, got %+v", r.Diagnostics)
		}
		// 4. 70-gate flow with clears_gates bypassing gate #68 -> must report E_GATE_BYPASS
		rBypassCoupled := Compile(buildFlow70(68, true), CompileOptions{})
		if rBypassCoupled.Ok || !phaseBDiagCodes(rBypassCoupled.Diagnostics)["E_GATE_BYPASS"] {
			t.Fatalf("expected E_GATE_BYPASS for missing gate #68 (coupled []uint64), got ok=%v diags=%+v", rBypassCoupled.Ok, rBypassCoupled.Diagnostics)
		}
	})

	t.Run("coupled_flow_state_explosion_hits_250k_cap", func(t *testing.T) {
		// 20 coupled gates toggling freely at one hub state (2^20 = 1,048,576 > 250,000) -> must trigger E_FLOW_STATE_LIMIT.
		var sb strings.Builder
		sb.WriteString(`(module "flow_bomb")` + "\n(flow explode\n  (states hub done)\n  (start hub)\n  (ends done)\n  (effects fire)\n  (budget b 100)\n  (gates ")
		for i := 0; i < 20; i++ {
			fmt.Fprintf(&sb, "g%d ", i)
		}
		sb.WriteString(")\n")
		for i := 0; i < 20; i++ {
			fmt.Fprintf(&sb, "  (require_gate fire g%d)\n", i)
			fmt.Fprintf(&sb, "  (edge hub hub (action \"set_%d\") (uses_budget b) (passes g%d))\n", i, i)
			fmt.Fprintf(&sb, "  (edge hub hub (action \"clr_%d\") (uses_budget b) (clears_gates g%d))\n", i, i)
		}
		sb.WriteString("  (edge hub done (action \"go\") (effects fire)))\n")

		res := Compile(sb.String(), CompileOptions{})
		if res.Ok || !phaseBDiagCodes(res.Diagnostics)["E_FLOW_STATE_LIMIT"] {
			t.Fatalf("expected E_FLOW_STATE_LIMIT on 2^20 coupled flow, got ok=%v diags=%+v", res.Ok, res.Diagnostics)
		}
	})

	t.Run("parser_max_nesting_depth_512_cap", func(t *testing.T) {
		deep := strings.Repeat("(", 600) + "x" + strings.Repeat(")", 600)
		_, diags := ParseProgram(deep)
		if !phaseBDiagCodes(diags)["E_PARSE_DEPTH_EXCEEDED"] {
			t.Fatalf("expected E_PARSE_DEPTH_EXCEEDED for depth 600, got %+v", diags)
		}

		// Deeply nested malicious parentheses must not stack-overflow.
		huge := strings.Repeat("(", 20000) + "x" + strings.Repeat(")", 20000)
		_, diagsHuge := ParseProgram(huge)
		if !phaseBDiagCodes(diagsHuge)["E_PARSE_DEPTH_EXCEEDED"] {
			t.Fatalf("expected E_PARSE_DEPTH_EXCEEDED for depth 20000, got %+v", diagsHuge)
		}
	})

	t.Run("type_expansion_limit_blocks_billion_laughs_and_nested_vec_but_allows_100_field_erp", func(t *testing.T) {
		// 1. Billion Laughs T0..T25 (2^26 leaf nodes) -> E_TYPE_EXPANSION_LIMIT in milliseconds
		var bl strings.Builder
		bl.WriteString(`(module "billion_laughs")` + "\n")
		bl.WriteString("(type T0 (record (a (int 0 1)) (b (int 0 1))))\n")
		for i := 1; i <= 25; i++ {
			fmt.Fprintf(&bl, "(type T%d (record (a T%d) (b T%d)))\n", i, i-1, i-1)
		}
		bl.WriteString("(rule r (inputs (x T25)) (require (= x x) \"E_X\"))\n")
		resBL := Compile(bl.String(), CompileOptions{Z3: false})
		if resBL.Ok || !phaseBDiagCodes(resBL.Diagnostics)["E_TYPE_EXPANSION_LIMIT"] {
			t.Fatalf("expected E_TYPE_EXPANSION_LIMIT for Billion Laughs T0..T25, got ok=%v diags=%+v", resBL.Ok, resBL.Diagnostics)
		}

		// 2. 32^5 nested vec -> E_TYPE_EXPANSION_LIMIT
		vecBomb := `(module "vec_bomb")
(type V1 (vec (int 0 1) 0 32))
(type V2 (vec V1 0 32))
(type V3 (vec V2 0 32))
(type V4 (vec V3 0 32))
(type V5 (vec V4 0 32))
(rule r (inputs (x V5)) (require (>= (len x) 0) "E_X"))`
		resVB := Compile(vecBomb, CompileOptions{Z3: false})
		if resVB.Ok || !phaseBDiagCodes(resVB.Diagnostics)["E_TYPE_EXPANSION_LIMIT"] {
			t.Fatalf("expected E_TYPE_EXPANSION_LIMIT for 32^5 nested vec, got ok=%v diags=%+v", resVB.Ok, resVB.Diagnostics)
		}

		// 3. Valid 100-field ERP record -> passes --z3 --strict easily
		requireZ3ForTest(t)
		var erp strings.Builder
		erp.WriteString(`(module "erp_100_fields")` + "\n(type ErpOrder (record\n")
		for i := 0; i < 100; i++ {
			fmt.Fprintf(&erp, "  (f%d (int 0 100000))\n", i)
		}
		erp.WriteString("))\n(rule erp_check\n  (inputs (ord ErpOrder))\n  (require (>= (get ord f0) 1) \"E_F0\")\n  (require (<= (get ord f99) 50000) \"E_F99\"))\n")
		resERP := Compile(erp.String(), CompileOptions{Z3: true, Strict: true})
		if !resERP.Ok {
			t.Fatalf("expected 100-field ERP record to pass --z3 --strict easily, got %+v", resERP.Diagnostics)
		}
	})
}
