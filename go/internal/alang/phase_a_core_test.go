package alang

import (
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"testing"
)

func phaseADiagCodes(diags []Diagnostic) map[string]bool {
	m := map[string]bool{}
	for _, d := range diags {
		m[d.Code] = true
	}
	return m
}

func requireZ3ForTest(t *testing.T) {
	t.Helper()
	if !defaultZ3Pool.Available() {
		t.Skip("z3 executable unavailable")
	}
}

// ---------- 1. CORE-3: vec_lit / TyVec / TyRecord / TyOpinion structural equality ----------

func TestPhaseACore3VecLitAndStructEquality(t *testing.T) {
	requireZ3ForTest(t)

	t.Run("vec_lit_equality_checks_elements_not_length", func(t *testing.T) {
		src := `(module "core3_veclit")
(transform t_bad
  (inputs (y (int 0 100)))
  (outputs (out (int 0 100)))
  (emit out y)
  (ensures (= (vec_lit (int 0 100) y) (vec_lit (int 0 100) 0)) "E_MUST_BE_ZERO"))`
		res := Compile(src, CompileOptions{Z3: true, Strict: true})
		if res.Ok {
			t.Fatalf("expected E_POSTCONDITION_VIOLATED for unequal vec_lit elements, got ok=true proofs=%+v", res.Proofs)
		}
		if !phaseADiagCodes(res.Diagnostics)["E_POSTCONDITION_VIOLATED"] {
			t.Fatalf("expected E_POSTCONDITION_VIOLATED, got %+v", res.Diagnostics)
		}
	})

	t.Run("vec_lit_literal_contradiction_same_length_diff_elem", func(t *testing.T) {
		src := `(module "core3_contra")
(rule r_bad
  (inputs (x (int 0 10)))
  (require (= (vec_lit (int 0 10) 1 2) (vec_lit (int 0 10) 1 3)) "E_DIFF_ELEM")
  (require (>= x 0) "E_X"))`
		res := Compile(src, CompileOptions{Z3: true})
		if !phaseADiagCodes(res.Diagnostics)["E_RULE_CONTRADICTION"] {
			t.Fatalf("expected E_RULE_CONTRADICTION for [1,2] == [1,3], got %+v", res.Diagnostics)
		}
	})

	t.Run("vec_lit_diff_length_contradiction", func(t *testing.T) {
		src := `(module "core3_len")
(rule r_len
  (inputs (x (int 0 10)))
  (require (= (vec_lit (int 0 10) 1) (vec_lit (int 0 10) 1 2)) "E_DIFF_LEN"))`
		res := Compile(src, CompileOptions{Z3: true})
		if !phaseADiagCodes(res.Diagnostics)["E_RULE_CONTRADICTION"] {
			t.Fatalf("expected E_RULE_CONTRADICTION for [1] == [1,2], got %+v", res.Diagnostics)
		}
	})

	t.Run("symbolic_vec_equals_vec_lit_proves_element_sum", func(t *testing.T) {
		src := `(module "core3_sym")
(transform t_ok
  (inputs (v (vec (int 0 10) 0 4)))
  (outputs (s (int 0 20)))
  (require (= v (vec_lit (int 0 10) 3 7)) "E_EQ_LIT")
  (emit s (+ (at v 0) (at v 1)))
  (ensures (= s 10) "E_SUM_10"))`
		res := Compile(src, CompileOptions{Z3: true, Strict: true})
		if !res.Ok {
			t.Fatalf("expected symbolic vec == vec_lit to prove sum==10, got diags=%+v", res.Diagnostics)
		}
	})

	t.Run("vec_in_and_record_opinion_equality", func(t *testing.T) {
		srcIn := `(module "core3_in")
(transform t_in
  (inputs (x (int 0 10)))
  (outputs (out (int 0 10)))
  (require (in (vec_lit (int 0 10) x) (vec_lit (int 0 10) 2) (vec_lit (int 0 10) 5)) "E_IN")
  (emit out x)
  (ensures (or (= out 2) (= out 5)) "E_OUT_2_OR_5"))`
		resIn := Compile(srcIn, CompileOptions{Z3: true, Strict: true})
		if !resIn.Ok {
			t.Fatalf("expected vec_lit in to prove out in {2,5}, got diags=%+v", resIn.Diagnostics)
		}

		srcRec := `(module "core3_rec")
(type Pair (record (a (int 0 10)) (b (int 0 10))))
(rule r_rec
  (inputs (p1 Pair) (p2 Pair))
  (require (= p1 p2) "E_EQ")
  (require (!= (get p1 a) (get p2 a)) "E_NEQ_A"))`
		resRec := Compile(srcRec, CompileOptions{Z3: true})
		if !phaseADiagCodes(resRec.Diagnostics)["E_RULE_CONTRADICTION"] {
			t.Fatalf("expected E_RULE_CONTRADICTION for p1==p2 and p1.a!=p2.a, got %+v", resRec.Diagnostics)
		}

		srcOp := `(module "core3_op")
(rule r_op
  (inputs (o1 opinion) (o2 opinion))
  (require (= o1 o2) "E_EQ")
  (require (!= (belief o1) (belief o2)) "E_NEQ_B"))`
		resOp := Compile(srcOp, CompileOptions{Z3: true})
		if !phaseADiagCodes(resOp.Diagnostics)["E_RULE_CONTRADICTION"] {
			t.Fatalf("expected E_RULE_CONTRADICTION for o1==o2 and belief(o1)!=belief(o2), got %+v", resOp.Diagnostics)
		}
	})

	t.Run("checker_rejects_mismatched_vec_element_types_in_eq", func(t *testing.T) {
		src := `(module "core3_ty")
(rule r_bad_ty
  (inputs (x (int 0 10)))
  (require (= (vec_lit (int 0 10) x) (vec_lit (str 1 5) "a")) "E_BAD"))`
		res := Compile(src, CompileOptions{Z3: false})
		if !phaseADiagCodes(res.Diagnostics)["E_IMPLICIT_CAST_FORBIDDEN"] {
			t.Fatalf("expected E_IMPLICIT_CAST_FORBIDDEN for comparing vec<int> and vec<str>, got %+v", res.Diagnostics)
		}
	})
}

// ---------- 2. CORE-7: at output shadowing, require ordering, short-circuit guards, and if recursion stack-overflow guard ----------

func TestPhaseACore7AtShadowingOrderAndIfRecursion(t *testing.T) {
	requireZ3ForTest(t)

	t.Run("emit_if_shadowing_input_no_stack_overflow", func(t *testing.T) {
		src := `(module "core7_no_so")
(transform t_safe
  (inputs (flag bool) (v (vec (int 1 10) 1 5)) (v2 (vec (int 1 10) 1 5)))
  (outputs (v (vec (int 1 10) 1 5)))
  (emit v (if flag v v2))
  (ensures (>= (at v 0) 1) "E_AT_GE_1")
  (ensures (forall_vec elem v (>= elem 1)) "E_ALL_GE_1"))`
		res := Compile(src, CompileOptions{Z3: true, Strict: true})
		if !res.Ok {
			t.Fatalf("expected (emit v (if flag v v2)) to verify cleanly without stack overflow, got %+v", res.Diagnostics)
		}

		srcFail := `(module "core7_no_so_fail")
(transform t_fail
  (inputs (flag bool) (v (vec (int 0 10) 1 5)) (v2 (vec (int 0 10) 1 5)))
  (outputs (v (vec (int 0 10) 1 5)))
  (emit v (if flag v v2))
  (ensures (> (at v 0) 5) "E_MUST_GT_5"))`
		resFail := Compile(srcFail, CompileOptions{Z3: true})
		if !phaseADiagCodes(resFail.Diagnostics)["E_POSTCONDITION_VIOLATED"] {
			t.Fatalf("expected E_POSTCONDITION_VIOLATED on shadowed if vec, got %+v", resFail.Diagnostics)
		}
	})

	t.Run("at_in_ensures_uses_output_len_not_shadowed_input_len", func(t *testing.T) {
		src := `(module "core7_shadow_oob")
(transform shadow_at
  (inputs (v (vec (int 1 100) 0 5)) (i (int 0 4)))
  (outputs (v (vec (int 1 100) 0 5)))
  (require (= (len v) 5) "E_IN_LEN_5")
  (emit v (vec_lit (int 1 100) 42))
  (ensures (> (at v i) 0) "E_POST_AT"))`
		res := Compile(src, CompileOptions{Z3: true})
		if !phaseADiagCodes(res.Diagnostics)["E_INDEX_OUT_OF_BOUNDS"] {
			t.Fatalf("expected E_INDEX_OUT_OF_BOUNDS when output v has len 1 but i in 0..4, got %+v", res.Diagnostics)
		}
	})

	t.Run("at_respects_require_order", func(t *testing.T) {
		srcBadOrder := `(module "core7_req_order_bad")
(rule r_bad
  (inputs (v (vec (int 0 100) 0 5)) (i (int 0 5)))
  (require (> (at v i) 10) "E_USE_BEFORE_CHECK")
  (require (< i (len v)) "E_CHECK_LATE"))`
		resBad := Compile(srcBadOrder, CompileOptions{Z3: true})
		if !phaseADiagCodes(resBad.Diagnostics)["E_INDEX_OUT_OF_BOUNDS"] {
			t.Fatalf("expected E_INDEX_OUT_OF_BOUNDS when at precedes bounds require, got %+v", resBad.Diagnostics)
		}

		srcGoodOrder := `(module "core7_req_order_ok")
(rule r_ok
  (inputs (v (vec (int 0 100) 0 5)) (i (int 0 5)))
  (require (< i (len v)) "E_CHECK_FIRST")
  (require (> (at v i) 10) "E_USE_AFTER_CHECK"))`
		resGood := Compile(srcGoodOrder, CompileOptions{Z3: true, Strict: true})
		if !resGood.Ok {
			t.Fatalf("expected ordered requires to pass, got %+v", resGood.Diagnostics)
		}
	})

	t.Run("at_respects_short_circuit_path_guards", func(t *testing.T) {
		srcGoodAnd := `(module "core7_sc_ok")
(rule r_sc_ok
  (inputs (v (vec (int 0 100) 0 5)) (i (int -2 5)))
  (require (and (>= i 0) (< i (len v)) (> (at v i) 10)) "E_SC_AND"))`
		resGoodAnd := Compile(srcGoodAnd, CompileOptions{Z3: true, Strict: true})
		if !resGoodAnd.Ok {
			t.Fatalf("expected short-circuit (and (>= i 0) (< i (len v)) (at v i)) to pass, got %+v", resGoodAnd.Diagnostics)
		}

		srcBadAnd := `(module "core7_sc_bad")
(rule r_sc_bad
  (inputs (v (vec (int 0 100) 0 5)) (i (int 0 5)))
  (require (and (> (at v i) 10) (< i (len v))) "E_SC_REVERSED"))`
		resBadAnd := Compile(srcBadAnd, CompileOptions{Z3: true})
		if !phaseADiagCodes(resBadAnd.Diagnostics)["E_INDEX_OUT_OF_BOUNDS"] {
			t.Fatalf("expected E_INDEX_OUT_OF_BOUNDS for reversed (and (at v i) (< i (len v))), got %+v", resBadAnd.Diagnostics)
		}

		srcImplies := `(module "core7_sc_imp")
(rule r_imp
  (inputs (v (vec (int 0 100) 0 5)) (i (int 0 5)))
  (require (implies (< i (len v)) (> (at v i) 10)) "E_IMP"))`
		resImp := Compile(srcImplies, CompileOptions{Z3: true, Strict: true})
		if !resImp.Ok {
			t.Fatalf("expected guarded implies to pass, got %+v", resImp.Diagnostics)
		}

		srcIfEmit := `(module "core7_sc_if")
(transform t_if
  (inputs (v (vec (int 0 100) 0 5)) (i (int 0 5)))
  (outputs (out (int 0 100)))
  (emit out (if (< i (len v)) (at v i) 0)))`
		resIf := Compile(srcIfEmit, CompileOptions{Z3: true, Strict: true})
		if !resIf.Ok {
			t.Fatalf("expected if-guarded at in emit to pass, got %+v", resIf.Diagnostics)
		}
	})
}

// ---------- 3. CORE-11: SMT comment newline sanitization, smtStr backslash escaping, MinInt64 overflow fix ----------

func TestPhaseACore11SmtSanitizationEscapesAndMinInt64(t *testing.T) {
	requireZ3ForTest(t)

	t.Run("generate_smtlib2_sanitizes_comment_newlines", func(t *testing.T) {
		inputs := []ResolvedField{{Name: "x", Ty: RType{Kind: TyInt, Min: 0, Max: 10}}}
		reqs := []RequireClause{
			{
				Code: "E_OK\"\n(assert false)\r\n;evil",
				Expr: &Expr{Kind: ExprBool, Bool: true, Ty: &RType{Kind: TyBool}},
			},
		}
		smt := GenerateSmtLib2("evil_unit\n(assert false)", inputs, reqs)
		for _, line := range strings.Split(smt, "\n") {
			trimmed := strings.TrimSpace(line)
			if trimmed == "(assert false)" {
				t.Fatalf("SMT comment newline injection leaked bare command:\n%s", smt)
			}
		}
	})

	t.Run("smtStr_backslash_escape_prevents_unicode_aliasing", func(t *testing.T) {
		// In A-Lang, "\\u{61}" is the 6-character literal \u{61} and must never equal the 1-character string "a".
		srcContra := `(module "core11_esc")
(rule r_esc
  (inputs (s (str 1 16)))
  (require (= s "\\u{61}") "E_LIT_ESC")
  (require (= s "a") "E_LIT_A"))`
		res := Compile(srcContra, CompileOptions{Z3: true})
		if !phaseADiagCodes(res.Diagnostics)["E_RULE_CONTRADICTION"] {
			t.Fatalf("expected E_RULE_CONTRADICTION between \\u{61} and \"a\", got %+v (proofs=%+v)", res.Diagnostics, res.Proofs)
		}

		// Standalone constraint (= s "\\u{61}") must be satisfiable and Z3 get-value must round-trip back to the 6-char `\u{61}`.
		srcSat := `(module "core11_esc_rt")
(rule r_rt
  (inputs (s (str 1 16)))
  (require (= s "\\u{61}") "E_LIT_ESC"))`
		resSat := Compile(srcSat, CompileOptions{Z3: true})
		if !resSat.Ok || len(resSat.Proofs) != 1 {
			t.Fatalf("expected satisfiable rule with \\u{61}, got ok=%v diags=%+v", resSat.Ok, resSat.Diagnostics)
		}
		got, _ := resSat.Proofs[0].Witness["s"].(string)
		if got != `\u{61}` {
			t.Fatalf("expected round-tripped witness %q, got %q", `\u{61}`, got)
		}
	})

	t.Run("min_int64_no_overflow_in_bellman_ford_or_z3", func(t *testing.T) {
		if got := smtInt(math.MinInt64); got != "(- 9223372036854775808)" {
			t.Fatalf("smtInt(MinInt64) = %q, want (- 9223372036854775808)", got)
		}
		sx, ok := parseSmtSx("(- 9223372036854775808)")
		if !ok {
			t.Fatalf("parseSmtSx failed on MinInt64")
		}
		if v, ok := smtValToGo(sx, RType{Kind: TyInt}).(int64); !ok || v != math.MinInt64 {
			t.Fatalf("smtValToGo(MinInt64) = %#v, want %d", v, int64(math.MinInt64))
		}

		src := `(module "core11_minint")
(rule r_min
  (inputs (x (int -9223372036854775808 100)))
  (require (<= x 50) "E_LE_50"))`
		res := Compile(src, CompileOptions{Z3: true, Strict: true})
		if !res.Ok {
			t.Fatalf("expected valid MinInt64 domain to pass without false negative cycle, got %+v", res.Diagnostics)
		}
	})
}

// ---------- 4. CORE-12: Flow empty action, clears_gates+passes consistency, Protocol hardening ----------

func TestPhaseACore12FlowEmptyActionAndProtocolHardening(t *testing.T) {
	t.Run("reject_empty_action_in_parser_and_checker", func(t *testing.T) {
		src := `(module "core12_empty_act")
(flow f
  (states a b c)
  (start a)
  (ends b c)
  (edge a b (action ""))
  (edge a c (action "   ")))`
		res := Compile(src, CompileOptions{Z3: false})
		if res.Ok || !phaseADiagCodes(res.Diagnostics)["E_SYNTAX"] {
			t.Fatalf("expected E_SYNTAX for empty/whitespace flow action, got %+v", res.Diagnostics)
		}

		// Directly construct AST to verify checker also rejects empty actions without skipping determinism checks.
		ast := ProgramAst{
			Module: "prog_flow",
			Flows: []FlowDecl{
				{
					Name:   "f",
					States: []string{"a", "b", "c"},
					Start:  "a",
					Ends:   []string{"b", "c"},
					Edges: []EdgeDecl{
						{From: "a", To: "b", Action: ""},
						{From: "a", To: "c", Action: ""},
					},
				},
			},
		}
		diags := CheckProgram(&ast)
		codes := phaseADiagCodes(diags)
		if !codes["E_SYNTAX"] || !codes["E_NONDETERMINISTIC_EDGE"] {
			t.Fatalf("expected both E_SYNTAX and E_NONDETERMINISTIC_EDGE on programmatic empty actions, got %+v", diags)
		}
	})

	t.Run("clears_gates_then_passes_consistent_semantics", func(t *testing.T) {
		src := `(module "core12_clear_pass")
(flow f
  (states start done)
  (start start)
  (ends done)
  (gates approval)
  (effects ship)
  (require_gate ship approval)
  (edge start done (action "reapprove_and_ship") (clears_gates approval) (passes approval) (effects ship)))`
		res := Compile(src, CompileOptions{Z3: false, Strict: true})
		if !res.Ok {
			t.Fatalf("expected clear-first-then-pass edge to be valid in Go flow verifier, got %+v", res.Diagnostics)
		}
	})

	t.Run("protocol_rejects_duplicate_budgets_and_bad_identifiers", func(t *testing.T) {
		src := `(module "core12_proto_dup")
(protocol p
  (roles a b)
  (budget retries 3)
  (budget retries 5)
  (step BadStep (from a) (to b) (msg 123bad (int 0 10))))`
		res := Compile(src, CompileOptions{Z3: false})
		codes := phaseADiagCodes(res.Diagnostics)
		if !codes["E_DUPLICATE"] {
			t.Fatalf("expected E_DUPLICATE for duplicate protocol budget, got %+v", res.Diagnostics)
		}
		if !codes["E_BAD_IDENTIFIER"] {
			t.Fatalf("expected E_BAD_IDENTIFIER for invalid step/msg identifier, got %+v", res.Diagnostics)
		}
	})

	t.Run("protocol_blocks_cross_branch_loop_to_and_updates_post_choice_informed", func(t *testing.T) {
		srcCross := `(module "core12_cross_loop")
(protocol p
  (roles a b)
  (budget retries 2)
  (step s0 (from a) (to b) (msg PROPOSE (int 0 10)))
  (choice (at b)
    (branch b1
      (step s_in_b1 (from b) (to a) (msg ACK (int 0 10))))
    (branch b2
      (step s_in_b2 (from b) (to a) (msg RETRY (int 0 10)))
      (loop_to s_in_b1 (uses_budget retries)))))`
		resCross := Compile(srcCross, CompileOptions{Z3: false})
		if !phaseADiagCodes(resCross.Diagnostics)["E_PROTOCOL_CAUSAL_GAP"] {
			t.Fatalf("expected E_PROTOCOL_CAUSAL_GAP for cross-branch loop_to, got %+v", resCross.Diagnostics)
		}

		// Valid loop_to jumping back to an outer ancestor step s0 must pass.
		srcValidLoop := `(module "core12_ok_loop")
(protocol p
  (roles a b)
  (budget retries 2)
  (step s0 (from a) (to b) (msg PROPOSE (int 0 10)))
  (choice (at b)
    (branch accept
      (step s_ok (from b) (to a) (msg ACCEPT (int 0 10))))
    (branch retry
      (step s_retry (from b) (to a) (msg RETRY (int 0 10)))
      (loop_to s0 (uses_budget retries)))))`
		resValidLoop := Compile(srcValidLoop, CompileOptions{Z3: false, Strict: true})
		if !resValidLoop.Ok {
			t.Fatalf("expected valid ancestor loop_to to pass, got %+v", resValidLoop.Diagnostics)
		}

		// After choice, if role c only appeared in b1 and not b2, c must not initiate the post-choice step.
		srcPostGap := `(module "core12_post_choice")
(protocol p
  (roles a b c)
  (step s0 (from a) (to b) (msg INIT (int 0 10)))
  (choice (at b)
    (branch b1
      (step s1 (from b) (to c) (msg NOTIFY_C (int 0 10))))
    (branch b2
      (step s2 (from b) (to a) (msg NOTIFY_A (int 0 10)))))
  (step s3 (from c) (to a) (msg DONE (int 0 10))))`
		resPostGap := Compile(srcPostGap, CompileOptions{Z3: false})
		if !phaseADiagCodes(resPostGap.Diagnostics)["E_PROTOCOL_CAUSAL_GAP"] {
			t.Fatalf("expected E_PROTOCOL_CAUSAL_GAP when role c is uninformed on branch b2, got %+v", resPostGap.Diagnostics)
		}
	})
}

// ---------- 5. R2-CORE-1 + SURF-11: Ctrl-Z blocking, thread-safe LRU cache, ALANG_Z3_PATH absolute path ----------

func TestPhaseAR2Core1AndSurf11CtrlZPoolCacheAndZ3Path(t *testing.T) {
	t.Run("reject_ctrl_z_in_parser_and_escape_in_smtStr", func(t *testing.T) {
		srcStr := "(module \"m\")\n(rule r (inputs (s (str 1 10))) (require (= s \"a\x1ab\") \"E_CZ\"))"
		_, diags := ParseProgram(srcStr)
		if !phaseADiagCodes(diags)["E_SYNTAX"] {
			t.Fatalf("expected E_SYNTAX for 0x1a in string literal, got %+v", diags)
		}

		srcTop := "(module \"m\")\x1a\n"
		_, diagsTop := ParseProgram(srcTop)
		if !phaseADiagCodes(diagsTop)["E_SYNTAX"] {
			t.Fatalf("expected E_SYNTAX for top-level 0x1a, got %+v", diagsTop)
		}

		escaped := smtStr("a\x1ab\nc\\u{61}")
		if strings.IndexByte(escaped, 0x1a) >= 0 {
			t.Fatalf("smtStr leaked raw 0x1a byte: %q", escaped)
		}
		if !strings.Contains(escaped, `\u{1a}`) || !strings.Contains(escaped, `\u{5c}u{61}`) {
			t.Fatalf("unexpected smtStr escaping: %q", escaped)
		}

		pool := &Z3SolverPool{}
		if _, _, err := pool.Query("(assert (= s \"\x1a\"))"); err == nil {
			t.Fatalf("expected Z3SolverPool.Query to reject raw 0x1a script")
		}
	})

	t.Run("solver_pool_bounded_lru_and_concurrent_reset_race_free", func(t *testing.T) {
		pool := &Z3SolverPool{cacheMax: 8}
		for i := 0; i < 20; i++ {
			pool.cachePut(fmt.Sprintf("k%d", i), fmt.Sprintf("v%d", i))
		}
		if n := pool.cacheLen(); n != 8 {
			t.Fatalf("expected bounded LRU size 8, got %d", n)
		}
		if _, ok := pool.cacheGet("k0"); ok {
			t.Fatalf("expected oldest key k0 to be evicted")
		}
		if v, ok := pool.cacheGet("k19"); !ok || v != "v19" {
			t.Fatalf("expected newest key k19 to remain, got ok=%v v=%q", ok, v)
		}

		// Concurrent writes, reads, and ResetCache (verify race-free under go test -race).
		var wg sync.WaitGroup
		for g := 0; g < 8; g++ {
			wg.Add(1)
			go func(id int) {
				defer wg.Done()
				for i := 0; i < 200; i++ {
					key := fmt.Sprintf("g%d_k%d", id, i%16)
					pool.cachePut(key, "ok")
					_, _ = pool.cacheGet(key)
					if i%25 == 0 {
						pool.ResetCache()
					}
				}
			}(g)
		}
		wg.Wait()
		if n := pool.cacheLen(); n > 8 {
			t.Fatalf("cache exceeded max cap after concurrent load: %d", n)
		}
	})

	t.Run("resolve_z3_requires_absolute_env_path", func(t *testing.T) {
		t.Setenv("ALANG_Z3_PATH", "./z3.exe")
		if p, err := ResolveZ3Executable(); err == nil || !errors.Is(err, ErrZ3Unavailable) {
			t.Fatalf("expected ErrZ3Unavailable for relative ALANG_Z3_PATH, got path=%q err=%v", p, err)
		}

		t.Setenv("ALANG_Z3_PATH", "z3")
		if p, err := ResolveZ3Executable(); err == nil || !errors.Is(err, ErrZ3Unavailable) {
			t.Fatalf("expected ErrZ3Unavailable for bare ALANG_Z3_PATH, got path=%q err=%v", p, err)
		}

		if runtime.GOOS == "windows" {
			t.Setenv("ALANG_Z3_PATH", `\\attacker.example\share\z3.exe`)
			if p, err := ResolveZ3Executable(); err == nil || !errors.Is(err, ErrZ3Unavailable) {
				t.Fatalf("expected ErrZ3Unavailable for UNC ALANG_Z3_PATH on Windows, got path=%q err=%v", p, err)
			}
		}

		// Valid local absolute path must be returned.
		fakeZ3 := filepath.Join(t.TempDir(), "fake_z3.exe")
		if err := os.WriteFile(fakeZ3, []byte("stub"), 0o600); err != nil {
			t.Fatalf("write fake z3: %v", err)
		}
		t.Setenv("ALANG_Z3_PATH", fakeZ3)
		got, err := ResolveZ3Executable()
		if err != nil || got != filepath.Clean(fakeZ3) {
			t.Fatalf("expected valid absolute ALANG_Z3_PATH %q, got %q err=%v", fakeZ3, got, err)
		}
	})
}

// ---------- 6. R2-CORE-8(a): E-Graph strict node cap and VecElemRef preservation ----------

func TestPhaseAR2Core8aEGraphCapAndVecElemRef(t *testing.T) {
	t.Run("egraph_strictly_enforces_maxNodes", func(t *testing.T) {
		g := newEGraph(10)
		for i := 0; i < 100; i++ {
			g.add(egNode{op: "int", extra: fmt.Sprintf("%d", i)})
		}
		if !g.capped {
			t.Fatalf("expected eGraph.capped == true after exceeding maxNodes=10")
		}
		if len(g.uf) > 10 {
			t.Fatalf("eGraph.uf exceeded maxNodes=10: len=%d", len(g.uf))
		}
		if len(g.classes) > 10 {
			t.Fatalf("eGraph.classes exceeded maxNodes=10: len=%d", len(g.classes))
		}
		if g.totalNodes > 10 {
			t.Fatalf("eGraph.totalNodes exceeded maxNodes=10: %d", g.totalNodes)
		}
	})

	t.Run("egraph_preserves_vec_lit_elem_ref", func(t *testing.T) {
		src := `(module "egraph_vecref")
(rule r1
  (inputs (x (int 0 100)) (y (int 0 100)))
  (require (> (vec_sum (vec_lit (int 0 100) x 1)) 0) "E_1")
  (require (> (vec_sum (vec_lit (int 0 100) y 1)) 0) "E_2"))`
		ast, diags := ParseProgram(src)
		if HasError(diags) {
			t.Fatalf("parse failed: %+v", diags)
		}

		// Directly verify eGraph round-trip preserves VecElemRef.
		g := newEGraph(1000)
		rid := g.addExpr(ast.Rules[0].Requires[0].Expr)
		g.Rebuild()
		g.saturate()
		extracted := g.extractExpr(rid, g.extractBestMap(), map[int]bool{})
		sexpr := FormatExprSExpr(extracted)
		if strings.Contains(sexpr, "(vec_lit bool") {
			t.Fatalf("eGraph dropped VecElemRef and degraded vec_lit to bool: %s", sexpr)
		}
		if !strings.Contains(sexpr, "(vec_lit (int 0 100)") {
			t.Fatalf("expected extracted expr to preserve (vec_lit (int 0 100) ...), got: %s", sexpr)
		}

		// CompressAndSynthesize must also not emit synthetic (vec_lit bool ...) primitives.
		rep, err := CompressAndSynthesize(ast)
		if err != nil {
			t.Fatalf("CompressAndSynthesize: %v", err)
		}
		for _, p := range rep.Primitives {
			if strings.Contains(p.PatternSExpr, "(vec_lit bool") {
				t.Fatalf("synthesized primitive lost VecElemRef: %+v", p)
			}
		}
	})
}

// ---------- 7. EMIT-16: IsoToDay / DayToIso pure-integer Howard Hinnant and 0000-01-01 rejection ----------

func TestPhaseAEmit16IsoToDayPureInteger(t *testing.T) {
	if got := IsoToDay("2000-01-01"); got != 0 {
		t.Fatalf("IsoToDay(2000-01-01) = %d, want 0", got)
	}
	if got := IsoToDay("2099-12-31"); got != 36524 {
		t.Fatalf("IsoToDay(2099-12-31) = %d, want 36524", got)
	}
	if got := DayToIso(0); got != "2000-01-01" {
		t.Fatalf("DayToIso(0) = %q, want 2000-01-01", got)
	}
	if got := DayToIso(36524); got != "2099-12-31" {
		t.Fatalf("DayToIso(36524) = %q, want 2099-12-31", got)
	}

	// Far-future dates beyond time.Duration's 290-year limit must compute accurately without clamping.
	diff := IsoToDay("2500-01-01") - IsoToDay("2400-01-01")
	if diff != 36525 {
		t.Fatalf("IsoToDay(2500-01-01) - IsoToDay(2400-01-01) = %d, want 36525", diff)
	}
	if IsoToDay("9999-12-31") <= IsoToDay("2500-01-01") {
		t.Fatalf("expected 9999-12-31 > 2500-01-01, got %d vs %d", IsoToDay("9999-12-31"), IsoToDay("2500-01-01"))
	}
	if IsoToDay("0001-01-01") >= IsoToDay("1900-01-01") {
		t.Fatalf("expected 0001-01-01 < 1900-01-01, got %d vs %d", IsoToDay("0001-01-01"), IsoToDay("1900-01-01"))
	}

	// Uniform validation for leap years and invalid dates (including 0000-01-01).
	if _, ok := ParseIsoDateDays("2000-02-29"); !ok {
		t.Fatalf("expected 2000-02-29 to be valid leap day")
	}
	if _, ok := ParseIsoDateDays("2400-02-29"); !ok {
		t.Fatalf("expected 2400-02-29 to be valid leap day")
	}
	for _, bad := range []string{"0000-01-01", "2100-02-29", "2026-02-30", "2026-13-01", "2026-04-31"} {
		if _, ok := ParseIsoDateDays(bad); ok {
			t.Fatalf("expected ParseIsoDateDays(%q) to reject invalid date", bad)
		}
	}

	for _, bad := range []string{"0000-01-01", "2026-02-30"} {
		src := fmt.Sprintf(`(module "m")
(rule r (inputs (d date)) (require (>= d (date %q)) "E_D"))`, bad)
		_, diags := ParseProgram(src)
		if !phaseADiagCodes(diags)["E_BAD_DATE_LITERAL"] {
			t.Fatalf("expected E_BAD_DATE_LITERAL for (date %q), got %+v", bad, diags)
		}
	}
}

// ---------- 8. F4: Cross-file import diagnostics carry exact source filename in Diagnostic.File ----------

func TestPhaseAF4ImportedDiagnosticFileField(t *testing.T) {
	dir := t.TempDir()
	subDir := filepath.Join(dir, "sub")
	if err := os.MkdirAll(subDir, 0o755); err != nil {
		t.Fatalf("mkdir sub: %v", err)
	}

	// 1. Syntax error in imported file
	badParsePath := filepath.Join(subDir, "bad_parse.alang")
	if err := os.WriteFile(badParsePath, []byte("(module \"bp\")\n(rule broken\n"), 0o600); err != nil {
		t.Fatalf("write bad_parse: %v", err)
	}
	mainParse := "(module \"main_p\")\n(import \"sub/bad_parse.alang\")\n"
	resParse := Compile(mainParse, CompileOptions{BaseDir: dir})
	foundParseFile := false
	for _, d := range resParse.Diagnostics {
		if d.File == "sub/bad_parse.alang" {
			foundParseFile = true
		}
	}
	if !foundParseFile {
		t.Fatalf("expected imported syntax diagnostic to have File=sub/bad_parse.alang, got %+v", resParse.Diagnostics)
	}

	// 2. Type-check error in imported file
	badCheckPath := filepath.Join(subDir, "bad_check.alang")
	badCheckSrc := `(module "bc")
(rule bad_rule
  (inputs (x (int 0 10)))
  (require (> unknown_var 0) "E_UNK"))`
	if err := os.WriteFile(badCheckPath, []byte(badCheckSrc), 0o600); err != nil {
		t.Fatalf("write bad_check: %v", err)
	}
	mainCheck := "(module \"main_c\")\n(import \"sub/bad_check.alang\")\n"
	resCheck := Compile(mainCheck, CompileOptions{BaseDir: dir})
	foundCheckFile := false
	for _, d := range resCheck.Diagnostics {
		if d.Code == "E_ISOLATION_VIOLATION" && d.File == "sub/bad_check.alang" {
			foundCheckFile = true
		}
	}
	if !foundCheckFile {
		t.Fatalf("expected imported checker diagnostic to have File=sub/bad_check.alang, got %+v", resCheck.Diagnostics)
	}

	// 3. Rule contradiction in imported file + main file omits File (omitempty)
	badVerifyPath := filepath.Join(subDir, "bad_verify.alang")
	badVerifySrc := `(module "bv")
(rule contra_rule
  (inputs (x (int 0 10)))
  (require (> x 20) "E_IMPOSSIBLE"))`
	if err := os.WriteFile(badVerifyPath, []byte(badVerifySrc), 0o600); err != nil {
		t.Fatalf("write bad_verify: %v", err)
	}
	mainVerify := `(module "main_v")
(import "sub/bad_verify.alang")
(rule root_bad
  (inputs (y (int 0 10)))
  (require (> y 30) "E_ROOT_IMPOSSIBLE"))`
	resVerify := Compile(mainVerify, CompileOptions{BaseDir: dir, Z3: false})
	var impDiag, rootDiag *Diagnostic
	for i := range resVerify.Diagnostics {
		d := &resVerify.Diagnostics[i]
		if d.Unit == "contra_rule" && d.Code == "E_UNSAT_REQUIRE" {
			impDiag = d
		}
		if d.Unit == "root_bad" && d.Code == "E_UNSAT_REQUIRE" {
			rootDiag = d
		}
	}
	if impDiag == nil || impDiag.File != "sub/bad_verify.alang" {
		t.Fatalf("expected imported verifier diagnostic File=sub/bad_verify.alang, got %+v", resVerify.Diagnostics)
	}
	if rootDiag == nil || rootDiag.File != "" {
		t.Fatalf("expected root diagnostic File to be empty, got %+v", rootDiag)
	}
	rawJSON, err := json.Marshal(rootDiag)
	if err != nil {
		t.Fatalf("json.Marshal(rootDiag): %v", err)
	}
	if strings.Contains(string(rawJSON), `"file"`) {
		t.Fatalf("expected empty Diagnostic.File to be omitted from JSON, got %s", string(rawJSON))
	}
}
