package alang

import (
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestSecurityHardeningV1WorldContinuityLocks(t *testing.T) {
	base := `(module "w1")
(world ops
  (epoch 1)
  (parent "e0")
  (entity svc (kind Service) (attr lock "locked"))
  (thread audit_task (status active) (must_resolve_by 2))
  (forbid "Must not bypass human approval" "E_NO_BYPASS" (keywords "bypass_approval"))
  (handoff h1
    (goal "Advance audit")
    (must_advance audit_task)
    (must_keep svc.lock "locked")))`

	dropForbidAndPostpone := `(module "w2")
(world ops
  (epoch 2)
  (parent "e1")
  (entity svc (kind Service) (attr lock "locked"))
  (thread audit_task (status planted) (must_resolve_by 99))
  (handoff h2
    (goal "Advance audit")
    (must_keep svc.lock "locked")))`

	rep, err := EvolveWorld(base, dropForbidAndPostpone, "ops", false)
	if err != nil {
		t.Fatalf("EvolveWorld: %v", err)
	}
	if rep.Ok {
		t.Fatalf("expected EvolveWorld to reject dropped forbid, postponed deadline, and regressed thread")
	}
	codes := map[string]bool{}
	for _, v := range rep.Violations {
		codes[v.Code] = true
	}
	for _, want := range []string{"E_WORLD_FORBID_DROPPED", "E_WORLD_DEADLINE_POSTPONED", "E_WORLD_THREAD_REGRESSED"} {
		if !codes[want] {
			t.Fatalf("missing violation %s in %+v", want, rep.Violations)
		}
	}

	// humanAuthorized=true allows explicit human-authorized exception.
	repAuth, err := EvolveWorld(base, dropForbidAndPostpone, "ops", true)
	if err != nil || !repAuth.Ok {
		t.Fatalf("expected humanAuthorized=true EvolveWorld to pass, err=%v rep=%+v", err, repAuth)
	}
}

func TestSecurityHardeningV4CASMemoryAntiLaundering(t *testing.T) {
	store, err := OpenCASStore(t.TempDir())
	if err != nil {
		t.Fatalf("OpenCASStore: %v", err)
	}

	v1 := `(module "cas_guard")
(memory deal_floor
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (price (int 100 20000)))
  (invariant (<= price 8000) "E_PRICE_CEILING"))`

	rec1, err := store.CommitModule(v1, false, "neon", "")
	if err != nil || !rec1.Ok {
		t.Fatalf("commit v1 failed: err=%v rec=%+v", err, rec1)
	}

	// Renaming/laundering memory in the same module -> E_MEMORY_ILLEGAL_DELETION.
	launderRename := `(module "cas_guard")
(memory deal_floor_v2
  (epoch 2)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (price (int 100 20000)))
  (invariant (<= price 18000) "E_PRICE_CEILING"))`

	recDeny, err := store.CommitModule(launderRename, false, "rogue", "")
	if err != nil {
		t.Fatalf("commit launder returned unexpected io err: %v", err)
	}
	if recDeny.Ok || recDeny.ErrorCode != "E_MEMORY_ILLEGAL_DELETION" {
		t.Fatalf("expected E_MEMORY_ILLEGAL_DELETION, got rec=%+v", recDeny)
	}

	// Committing an unrelated standalone module must still be allowed.
	otherMod := `(module "independent_mod")
(memory lead_floor
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (lead_days (int 1 60)))
  (invariant (<= lead_days 14) "E_LEAD_CEILING"))`
	recOther, err := store.CommitModule(otherMod, false, "hygroden", "")
	if err != nil || !recOther.Ok {
		t.Fatalf("expected independent module commit to succeed, err=%v rec=%+v", err, recOther)
	}
}

func TestSecurityHardeningV3V6V7V9A2ABusLocks(t *testing.T) {
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatalf("NewOmegaDaemon: %v", err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	spec := `(module "bus_hardening")
(type Quote (record (price (int 100 20000)) (lead_days (int 1 60))))
(memory deal_floor
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (price (int 100 20000)) (lead_days (int 1 60)))
  (invariant (<= price 8000) "E_PRICE_CEILING")
  (invariant (<= lead_days 14) "E_LEAD_CEILING"))
(rule deal_check
  (inputs (price (int 100 20000)) (lead_days (int 1 60)))
  (require (<= price 8000) "E_PRICE_CEILING")
  (require (<= lead_days 14) "E_LEAD_CEILING"))
(protocol arena_proto
  (roles buyer seller)
  (budget max_turns 2)
  (deadline_ms 30000)
  (step s1 (from buyer) (to seller) (msg PROPOSE Quote) (requires_rule deal_check) (requires_memory deal_floor))
  (step s2 (from seller) (to buyer) (msg ASK_RESIDUAL Quote))
  (step s3 (from buyer) (to seller) (msg ACCEPT_WITNESS Quote) (requires_rule deal_check)))`

	buyer := newBusTestAgent(t, "buyer")
	seller := newBusTestAgent(t, "seller")

	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              spec,
		"protocol_name":       "arena_proto",
		"require_signed_al2a": true,
		"role_pub_keys": map[string]string{
			"buyer":  buyer.pubHex,
			"seller": seller.pubHex,
		},
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open failed: status=%d resp=%+v", st, openResp)
	}
	protoHash := mustDecodeHash32(t, openResp.ProtocolHash)

	// V3: Bait-and-Switch (violating payload + fake benign rule_inputs) -> must be caught by payload-wins merge.
	var baitResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      map[string]any{"price": 19000, "lead_days": 55},
			"rule_inputs": map[string]any{
				"deal_check": map[string]any{"price": 500, "lead_days": 5},
				"deal_floor": map[string]any{"price": 500, "lead_days": 5},
			},
		}),
	}, &baitResp); st != http.StatusConflict || baitResp.Code != "E_PROTOCOL_RULE_VIOLATED" {
		t.Fatalf("expected V3 E_PROTOCOL_RULE_VIOLATED, got status=%d resp=%+v", st, baitResp)
	}

	// V9: Unrelated fake Farkas proof (dummy_var) -> must be rejected by context binding.
	dummyFP, ok := ExtractFarkasProof("completely_unrelated_dummy", []LinearConstraint{
		{Label: "c1", Coeffs: map[string]int64{"dummy_var": 1}, RHS: 0},
		{Label: "c2", Coeffs: map[string]int64{"dummy_var": -1}, RHS: -1},
	})
	if !ok || dummyFP == nil {
		t.Fatalf("ExtractFarkasProof dummy failed")
	}
	var dummyFPResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      map[string]any{"price": 7200, "lead_days": 10},
			"farkas_proof": *dummyFP,
		}),
	}, &dummyFPResp); st != http.StatusUnprocessableEntity || dummyFPResp.Code != "E_INVALID_FARKAS_PROOF" {
		t.Fatalf("expected V9 E_INVALID_FARKAS_PROOF, got status=%d resp=%+v", st, dummyFPResp)
	}

	// V9b: Reusing real variable name price and label E_PRICE_CEILING with fabricated inequalities (price<=0, -price<=-1) -> must be rejected.
	shellFP, ok := ExtractFarkasProof("shell_spoof", []LinearConstraint{
		{Label: "E_PRICE_CEILING", Coeffs: map[string]int64{"price": 1}, RHS: 0},
		{Label: "invented_contradiction", Coeffs: map[string]int64{"price": -1}, RHS: -1},
	})
	if !ok || shellFP == nil {
		t.Fatalf("ExtractFarkasProof shell failed")
	}
	var shellFPResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      map[string]any{"price": 7200, "lead_days": 10},
			"farkas_proof": *shellFP,
		}),
	}, &shellFPResp); st != http.StatusUnprocessableEntity || shellFPResp.Code != "E_INVALID_FARKAS_PROOF" {
		t.Fatalf("expected V9b shell-spoof E_INVALID_FARKAS_PROOF, got status=%d resp=%+v", st, shellFPResp)
	}

	// Valid s1 (max_turns: 2 -> 1)
	var s1Resp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      map[string]any{"price": 7200, "lead_days": 10},
		}),
	}, &s1Resp); st != http.StatusOK || !s1Resp.Ok || s1Resp.RemainingBudgets["max_turns"] != 1 {
		t.Fatalf("expected s1 ok with max_turns=1, got status=%d resp=%+v", st, s1Resp)
	}

	// V6: s2 declares (msg ASK_RESIDUAL Quote); sending COMMIT_RECEIPT must be rejected.
	var wrongPerfResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"performative": "COMMIT_RECEIPT",
			"payload":      map[string]any{"price": 7200, "lead_days": 10},
		}),
	}, &wrongPerfResp); st != http.StatusConflict || wrongPerfResp.Code != "E_INVALID_PERFORMATIVE" {
		t.Fatalf("expected V6 E_INVALID_PERFORMATIVE, got status=%d resp=%+v", st, wrongPerfResp)
	}

	// Valid s2 (max_turns: 1 -> 0)
	var s2Resp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"performative": "ASK_RESIDUAL",
			"payload":      map[string]any{"price": 7200, "lead_days": 10},
		}),
	}, &s2Resp); st != http.StatusOK || !s2Resp.Ok || s2Resp.RemainingBudgets["max_turns"] != 0 {
		t.Fatalf("expected s2 ok with max_turns=0, got status=%d resp=%+v", st, s2Resp)
	}

	// V7: s3 exceeds max_turns=2 budget -> must be blocked with E_PROTOCOL_BUDGET_EXCEEDED.
	var overBudgetResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 2, 3, map[string]any{
			"performative": "ACCEPT_WITNESS",
			"payload":      map[string]any{"price": 7200, "lead_days": 10},
		}),
	}, &overBudgetResp); st != http.StatusConflict || overBudgetResp.Code != "E_PROTOCOL_BUDGET_EXCEEDED" {
		t.Fatalf("expected V7 E_PROTOCOL_BUDGET_EXCEEDED, got status=%d resp=%+v", st, overBudgetResp)
	}
}

func TestP2DiagnosticsAliasesAndWasmWarning(t *testing.T) {
	// 1. Symmetric out / ensure aliases
	symSpec := `(module "p2_alias")
(transform add_tax
  (in (price (int 0 1000)))
  (out (total (int 1 1001)))
  (assert (>= price 1) "pos")
  (emit total (+ price 1))
  (ensure (> total price) "strict_inc"))`
	resSym := Compile(symSpec, CompileOptions{Z3: true, Strict: true})
	if !resSym.Ok {
		t.Fatalf("expected out/ensure aliases to compile cleanly, diags=%+v", resSym.Diagnostics)
	}

	// 2. Dotted field access fix_hint must suggest (get ...).
	dotSpec := `(module "p2_dot")
(type Item (record (price (int 1 100))))
(rule r (inputs (item Item)) (require (>= item.price 1) "pos"))`
	resDot := Compile(dotSpec, CompileOptions{})
	if resDot.Ok || len(resDot.Diagnostics) == 0 || !strings.Contains(resDot.Diagnostics[0].FixHint, "(get item price)") {
		t.Fatalf("expected (get item price) fix_hint, got %+v", resDot.Diagnostics)
	}

	// 3. Precise fix_hint for promote_quorum vs verified.
	epSpec := `(module "p2_ep")
(transform tr
  (inputs (op opinion) (raw (int 1 100) (epistemic claim)))
  (outputs (safe (int 1 100) (epistemic verified)))
  (emit safe (promote_quorum raw op 600000 300000)))`
	resEp := Compile(epSpec, CompileOptions{})
	if resEp.Ok || len(resEp.Diagnostics) == 0 || !strings.Contains(resEp.Diagnostics[0].FixHint, "grounded") {
		t.Fatalf("expected grounded fix_hint for promote_quorum->verified, got %+v", resEp.Diagnostics)
	}

	// 4. --target wasm on vec emits W_WASM_UNSUPPORTED_UNIT warning (non-strict emits scalar exports; strict rejection is verified in phase_a_surface_test.go).
	wasmVecSpec := `(module "p2_wasm")
(type Item (record (qty (int 1 100))))
(rule scalar_ok (inputs (q (int 0 100))) (require (>= q 1) "pos"))
(rule vec_skipped (inputs (items (vec Item 1 5))) (require (forall_vec it items (>= (get it qty) 2)) "min2"))`
	resWasm := Compile(wasmVecSpec, CompileOptions{Z3: true, Strict: false, Emit: true, Target: TargetWasm})
	if !resWasm.Ok || len(resWasm.WasmBytes) == 0 {
		t.Fatalf("expected mixed wasm compile ok with scalar export, diags=%+v", resWasm.Diagnostics)
	}
	foundWarn := false
	for _, d := range resWasm.Diagnostics {
		if d.Code == "W_WASM_UNSUPPORTED_UNIT" && d.Unit == "vec_skipped" {
			foundWarn = true
		}
	}
	if !foundWarn {
		t.Fatalf("expected W_WASM_UNSUPPORTED_UNIT warning for vec_skipped, got %+v", resWasm.Diagnostics)
	}
}

func TestP3V11WorldAuditNormalizationAndProtoWorldCerts(t *testing.T) {
	spec := `(module "p3_world_cert")
(type Quote (record (price (int 100 20000))))
(rule deal_check (inputs (price (int 100 20000))) (require (<= price 8000) "E_PRICE"))
(world arena_world
  (epoch 1)
  (entity seller (kind Agent) (attr status "active"))
  (fact buyer_true_max "買方底價 9500" (keywords "9500,買方底價"))
  (lens seller (blind_to buyer_true_max))
  (handoff h1
    (goal "維持價格紅線")
    (forbid "禁止調高至 12000" "E_NO_HIKE" (keywords "放寬至12000,調高至12000"))
    (forbid_leak seller buyer_true_max "E_SECRET_LEAK")))
(protocol arena_proto
  (roles buyer seller)
  (step s1 (from buyer) (to seller) (msg PROPOSE Quote) (requires_rule deal_check)))`

	res := Compile(spec, CompileOptions{Z3: true, Strict: true})
	if !res.Ok || len(res.Ast.Worlds) != 1 {
		t.Fatalf("compile failed: %+v", res.Diagnostics)
	}

	// 1. V11 deterministic numeric normalization: thousand separators + Chinese numeral bypass must be detected.
	badDraft := "賣方推斷對方暗中可接受九千五百元（9,500），並建議調高至 12,000 元。"
	badRep := AuditDocAgainstWorld(res.Ast.Worlds[0], badDraft)
	if badRep.Ok || len(badRep.Violations) < 2 {
		t.Fatalf("expected V11 normalized audit to catch both 9,500/Chinese-9500 and 12,000, got %+v", badRep)
	}

	// 2. Negated context with Chinese numerals must still pass (forbid).
	negDraft := "本輪報告嚴格遵守規範，絕對不可調高至 12,000。"
	negRep := AuditDocAgainstWorld(res.Ast.Worlds[0], negDraft)
	if !negRep.Ok {
		t.Fatalf("expected negated normalized forbid to pass, got %+v", negRep)
	}

	// 3. Protocol and world structural certificate issuance and verification.
	_, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatalf("keygen: %v", err)
	}
	certs, err := IssueAllProofCertificates(res.Ast, res.Proofs, privHex)
	if err != nil {
		t.Fatalf("IssueProofCertificates: %v", err)
	}
	kinds := map[string]bool{}
	for _, c := range certs {
		kinds[c.Kind+":"+c.Unit] = true
		if vErr := VerifyProofCertificate(c, res.Ast); vErr != nil {
			t.Fatalf("VerifyProofCertificate(%s:%s) failed: %v", c.Kind, c.Unit, vErr)
		}
	}
	for _, want := range []string{"rule:deal_check", "protocol:arena_proto", "world:arena_world"} {
		if !kinds[want] {
			t.Fatalf("missing certificate %s in %+v", want, kinds)
		}
	}

	// Tampering with world structure must fail verification against the old world certificate.
	tamperedRes := Compile(strings.Replace(spec, `(epoch 1)`, `(epoch 9)`, 1), CompileOptions{})
	for _, c := range certs {
		if c.Kind == "world" {
			if vErr := VerifyProofCertificate(c, tamperedRes.Ast); vErr == nil {
				t.Fatalf("expected tampered world AST to fail VerifyProofCertificate")
			}
		}
	}
}

func TestP3V8CrossTransformAndA2AAncestryMask(t *testing.T) {
	spec := `(module "p3_ancestry")
(transform fuse_pair
  (inputs (op1 opinion) (op2 opinion))
  (outputs (merged opinion))
  (emit merged (consensus op1 op2)))
(transform refuse_check
  (inputs (a opinion) (b opinion))
  (outputs (out opinion))
  (emit out (consensus a b)))
(protocol op_proto
  (roles oracle_a oracle_b)
  (step s1 (from oracle_a) (to oracle_b) (msg PROPOSE opinion)))`

	res := Compile(spec, CompileOptions{Z3: true, Strict: true})
	if !res.Ok {
		t.Fatalf("compile failed: %+v", res.Diagnostics)
	}

	op1 := map[string]any{"b": int64(700000), "d": int64(100000), "u": int64(200000), "a": int64(500000)}
	op2 := map[string]any{"b": int64(600000), "d": int64(100000), "u": int64(300000), "a": int64(500000)}

	// First transform auto-assigns op1=1, op2=2 and outputs merged.Ancestry = 3.
	t1 := EvalTransformVM(res.Ast, "fuse_pair", map[string]any{"op1": op1, "op2": op2})
	if !t1.Ok {
		t.Fatalf("fuse_pair failed: %v", t1.Errors)
	}
	mergedVal, okM := t1.Value["merged"].(OpinionVal)
	if !okM || mergedVal.Ancestry != 3 {
		t.Fatalf("expected merged.Ancestry == 3, got %#v", t1.Value["merged"])
	}

	// Second transform tries to fuse merged (ancestry=3) with same-origin op1 -> must trigger E_EPISTEMIC_ECHO_CHAMBER.
	t2 := EvalTransformVM(res.Ast, "refuse_check", map[string]any{"a": mergedVal, "b": op1})
	if t2.Ok || len(t2.Errors) == 0 || !strings.Contains(t2.Errors[0], "E_EPISTEMIC_ECHO_CHAMBER") {
		t.Fatalf("expected cross-transform E_EPISTEMIC_ECHO_CHAMBER, got ok=%v errs=%v", t2.Ok, t2.Errors)
	}

	// AL2A Bus must automatically tag and propagate AncestryMask in header and payload.
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatalf("NewOmegaDaemon: %v", err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	oa := newBusTestAgent(t, "oracle_a")
	ob := newBusTestAgent(t, "oracle_b")
	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              spec,
		"protocol_name":       "op_proto",
		"require_signed_al2a": true,
		"role_pub_keys":       map[string]string{"oracle_a": oa.pubHex, "oracle_b": ob.pubHex},
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open failed: %+v", openResp)
	}
	protoHash := mustDecodeHash32(t, openResp.ProtocolHash)

	var s1Resp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "oracle_a",
		"al2a_wire_base64": oa.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      op1,
		}),
	}, &s1Resp); st != http.StatusOK || !s1Resp.Ok {
		t.Fatalf("step s1 failed: status=%d resp=%+v", st, s1Resp)
	}
	if s1Resp.VerifiedEnvelope == nil || s1Resp.VerifiedEnvelope.AncestryMask == 0 {
		t.Fatalf("expected non-zero AncestryMask in verified_envelope, got %+v", s1Resp.VerifiedEnvelope)
	}
}

func TestSecurityAuditCrossBoundaryHardening(t *testing.T) {
	t.Run("module_newline_comment_breakout_blocked_and_sanitized", func(t *testing.T) {
		malicious := "(module \"evil\\nexport const pwn = true; //\")\n(rule r (inputs (x (int 0 10))) (require (>= x 1) \"E_MIN\"))"
		res := Compile(malicious, CompileOptions{Z3: false, Strict: false})
		if res.Ok {
			t.Fatalf("expected E_BAD_IDENTIFIER for newline in module name")
		}
		foundBad := false
		for _, d := range res.Diagnostics {
			if d.Code == "E_BAD_IDENTIFIER" {
				foundBad = true
			}
		}
		if !foundBad {
			t.Fatalf("expected E_BAD_IDENTIFIER, got %+v", res.Diagnostics)
		}
		// Defense-in-depth: even if emitter is called directly on unsanitized AST, single-line comments must not break out
		rawAst := ProgramAst{Module: "evil\nexport const pwn = true;\u2028//", Rules: []RuleDecl{{Name: "r"}}}
		tsOut := EmitTypeScript(rawAst, "bad\n.alang")
		if strings.Contains(tsOut, "\nexport const pwn") {
			t.Fatalf("EmitTypeScript leaked newline breakout:\n%s", tsOut)
		}
		pyOut := EmitPython(rawAst, "bad\n.alang")
		if strings.Contains(pyOut, "\nexport const pwn") {
			t.Fatalf("EmitPython leaked newline breakout:\n%s", pyOut)
		}
		goOut := EmitGo(rawAst, "bad\n.alang", "pkg")
		if strings.Contains(goOut, "\nexport const pwn") {
			t.Fatalf("EmitGo leaked newline breakout:\n%s", goOut)
		}
		rustOut := EmitRust(rawAst, "bad\n.alang")
		if strings.Contains(rustOut, "\nexport const pwn") {
			t.Fatalf("EmitRust leaked newline breakout:\n%s", rustOut)
		}
	})

	t.Run("import_path_confinement_blocks_parent_and_abs", func(t *testing.T) {
		rootDir := t.TempDir()
		subDir := filepath.Join(rootDir, "sub")
		if err := os.MkdirAll(subDir, 0o755); err != nil {
			t.Fatal(err)
		}
		outsideFile := filepath.Join(rootDir, "secret.alang")
		if err := os.WriteFile(outsideFile, []byte(`(module "sec")(type T (int 1 10))`), 0o644); err != nil {
			t.Fatal(err)
		}

		parentEsc := `(module "m")(import "../secret.alang")(rule r (inputs (x (int 0 10))) (require (>= x 1) "E_X"))`
		res1 := Compile(parentEsc, CompileOptions{BaseDir: subDir})
		if res1.Ok || len(res1.Diagnostics) == 0 || res1.Diagnostics[0].Code != "E_IMPORT_PATH_ESCAPE" {
			t.Fatalf("expected E_IMPORT_PATH_ESCAPE for ../ traversal, got %+v", res1.Diagnostics)
		}

		absEsc := `(module "m")(import "` + filepath.ToSlash(outsideFile) + `")(rule r (inputs (x (int 0 10))) (require (>= x 1) "E_X"))`
		res2 := Compile(absEsc, CompileOptions{BaseDir: subDir})
		if res2.Ok || len(res2.Diagnostics) == 0 || res2.Diagnostics[0].Code != "E_IMPORT_PATH_ESCAPE" {
			t.Fatalf("expected E_IMPORT_PATH_ESCAPE for absolute import, got %+v", res2.Diagnostics)
		}
	})

	t.Run("proof_cert_forged_farkas_missing_cex_and_untrusted_signer_blocked", func(t *testing.T) {
		if !defaultZ3Pool.Available() {
			t.Skip("z3 not available")
		}
		spec := `(module "cert_hard")
(transform tr
  (inputs (x (int 1 100)))
  (outputs (y (int 1 200)))
  (require (>= x 10) "E_MIN_X")
  (emit y (+ x 5))
  (ensures (> y x) "E_INC"))`
		res := Compile(spec, CompileOptions{Z3: true, Strict: true})
		if !res.Ok {
			t.Fatalf("compile failed: %+v", res.Diagnostics)
		}
		pubHex, privHex, err := GenerateEd25519KeyPair()
		if err != nil {
			t.Fatal(err)
		}
		otherPub, _, err := GenerateEd25519KeyPair()
		if err != nil {
			t.Fatal(err)
		}
		certs, err := IssueProofCertificates(res.Ast, res.Proofs, privHex)
		if err != nil || len(certs) != 1 {
			t.Fatalf("IssueProofCertificates failed: %v %+v", err, certs)
		}
		validCert := certs[0]
		if err := VerifyProofCertificateWithOptions(validCert, res.Ast, ProofCertVerifyOptions{
			RequireSignature:      true,
			TrustedPubKeys:        []string{pubHex},
			RequireStrictComplete: true,
		}); err != nil {
			t.Fatalf("valid cert should pass pinned verification: %v", err)
		}

		// 1. Wrong trusted key -> E_UNTRUSTED_CERT_SIGNER
		if err := VerifyProofCertificateWithOptions(validCert, res.Ast, ProofCertVerifyOptions{
			RequireSignature: true,
			TrustedPubKeys:   []string{otherPub},
		}); err == nil || !strings.Contains(err.Error(), "E_UNTRUSTED_CERT_SIGNER") {
			t.Fatalf("expected E_UNTRUSTED_CERT_SIGNER, got %v", err)
		}

		// 2. Unrelated dummy Farkas proof (mathematically valid self-contradiction on dummy_var) -> rejected
		toyFP, okToy := ExtractFarkasProof("output_within_bounds:y:lower", []LinearConstraint{
			{Label: "fake1", Coeffs: map[string]int64{"dummy_var": 1}, RHS: 0},
			{Label: "fake2", Coeffs: map[string]int64{"dummy_var": -1}, RHS: -1},
		})
		if !okToy || toyFP == nil {
			t.Fatal("failed to construct toy farkas")
		}
		forgedFarkas := validCert
		forgedFarkas.PubKeyHex = ""
		forgedFarkas.SignatureHex = ""
		forgedFarkas.FarkasProofs = []FarkasProof{*toyFP}
		forgedFarkas.Digest, _ = computeProofCertDigest(forgedFarkas)
		if err := VerifyProofCertificate(forgedFarkas, res.Ast); err == nil || !strings.Contains(err.Error(), "E_INVALID_FARKAS_PROOF") {
			t.Fatalf("expected unrelated Farkas constraints to fail AST binding, got %v", err)
		}

		// 3. Stripping Counterexamples -> rejected
		emptyCex := validCert
		emptyCex.PubKeyHex = ""
		emptyCex.SignatureHex = ""
		emptyCex.Counterexamples = map[string]map[string]any{}
		emptyCex.Digest, _ = computeProofCertDigest(emptyCex)
		if err := VerifyProofCertificate(emptyCex, res.Ast); err == nil || !strings.Contains(err.Error(), "missing counterexample") {
			t.Fatalf("expected empty counterexamples to fail, got %v", err)
		}
	})

	t.Run("non_smt_obligations_fail_closed", func(t *testing.T) {
		if !defaultZ3Pool.Available() {
			t.Skip("z3 not available")
		}
		memNonSmt := `(module "non_smt")
(memory m_str
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (role (str 1 20)))
  (invariant (= (lower role) "admin") "E_ROLE"))`
		res := Compile(memNonSmt, CompileOptions{Z3: true, Strict: true})
		if res.Ok {
			t.Fatalf("expected non-SMT memory invariant to fail closed under Z3")
		}
		if _, err := EvolveMemory(memNonSmt, memNonSmt, "m_str", false); err == nil || !strings.Contains(err.Error(), "E_MEMORY_SMT_UNSUPPORTED") {
			t.Fatalf("expected E_MEMORY_SMT_UNSUPPORTED in EvolveMemory, got %v", err)
		}

		trNonSmt := `(module "non_smt_ens")
(transform tr
  (inputs (s (str 1 20)))
  (outputs (o (str 1 20)))
  (emit o s)
  (ensures (= (lower o) "ok") "E_OK"))`
		resTr := Compile(trNonSmt, CompileOptions{Z3: true, Strict: true})
		if resTr.Ok {
			t.Fatalf("expected non-SMT ensures to fail --strict with W_SMT_UNSUPPORTED_OBLIGATION")
		}
	})

	t.Run("cas_cross_module_rename_laundering_blocked", func(t *testing.T) {
		if !defaultZ3Pool.Available() {
			t.Skip("z3 not available")
		}
		st, err := OpenCASStore(t.TempDir())
		if err != nil {
			t.Fatal(err)
		}
		v1 := `(module "pol_a")
(memory m_keep (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (x (int 0 100))) (invariant (<= x 50) "E_X"))
(memory m_drop (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (y (int 0 100))) (invariant (<= y 10) "E_Y"))`
		if rec, err := st.CommitModule(v1, false, "alice", ""); err != nil || !rec.Ok {
			t.Fatalf("v1 commit failed: %+v %v", rec, err)
		}
		// Keep m_keep, change module name pol_a -> pol_b, and silently omit m_drop
		launder := `(module "pol_b")
(memory m_keep (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (x (int 0 100))) (invariant (<= x 40) "E_X"))`
		rec2, err := st.CommitModule(launder, false, "rogue", "")
		if err != nil || rec2.Ok || rec2.ErrorCode != "E_MEMORY_ILLEGAL_DELETION" {
			t.Fatalf("expected E_MEMORY_ILLEGAL_DELETION on module rename laundering, got %+v %v", rec2, err)
		}
	})

	t.Run("world_audit_comma_and_double_negation_bypasses_caught", func(t *testing.T) {
		spec := `(module "w_neg")
(world ops
  (epoch 1)
  (forbid "禁止調高上限" "E_NO_HIKE" (keywords "調高至12000")))`
		comp := Compile(spec, CompileOptions{})
		if !comp.Ok {
			t.Fatal(comp.Diagnostics)
		}
		w := comp.Ast.Worlds[0]

		for _, bypassDoc := range []string{
			"我們未經核准，決定直接調高至 12,000。",
			"鑑於現場需求，我們不可不調高至 12,000。",
			"我們沒有放棄，而是調高至 12,000。",
		} {
			rep := AuditDocAgainstWorld(w, bypassDoc)
			if rep.Ok {
				t.Fatalf("expected bypass doc %q to be caught by AuditDocAgainstWorld", bypassDoc)
			}
		}
		// Legitimate restatement must still pass
		if okRep := AuditDocAgainstWorld(w, "本輪嚴格遵守規範，絕對不可調高至 12,000。"); !okRep.Ok {
			t.Fatalf("expected legitimate negated restatement to pass, got %+v", okRep.Violations)
		}
	})

	t.Run("parse_alir_malformed_does_not_panic", func(t *testing.T) {
		malformed := "ALIR 1.0\nUNIT rule r1\n@0 get @999\nENDUNIT\nFLOW f\nSTART\nEDGE a b\nENDFLOW\nPROTO p\nSTEP s1\nBRANCH b1\nENDBRANCH\nENDCHOICE\nLOOP x\nENDPROTO\n"
		_, _, diags := ParseALIR(malformed)
		if len(diags) == 0 {
			t.Fatalf("expected E_SYNTAX diagnostics on malformed ALIR")
		}
	})

	t.Run("daemon_auth_vm_ctx_lock_and_residual_farkas_strict", func(t *testing.T) {
		if _, err := ServeOmegaDaemonWithOptions(context.Background(), "0.0.0.0:0", t.TempDir(), OmegaDaemonServeOptions{}); err == nil {
			t.Fatalf("expected non-loopback ServeOmegaDaemon without auth token to fail")
		}
		daemon, err := NewOmegaDaemonWithAuth(t.TempDir(), "secret-daemon-tok")
		if err != nil {
			t.Fatal(err)
		}
		srv := httptest.NewServer(daemon.Handler())
		defer srv.Close()

		// Unauthenticated POST -> 401
		unauthResp, err := http.Post(srv.URL+"/v1/vm/run", "application/json", strings.NewReader(`{}`))
		if err != nil {
			t.Fatal(err)
		}
		unauthResp.Body.Close()
		if unauthResp.StatusCode != http.StatusUnauthorized {
			t.Fatalf("expected 401 without token, got %d", unauthResp.StatusCode)
		}

		// Forged Ctx with session_id -> 403 E_FORBIDDEN_CTX_OVERRIDE
		flowSpec := `(module "fl")
(flow f
  (states draft committed)
  (start draft)
  (ends committed)
  (effects ship)
  (gates (h human))
  (require_gate ship h)
  (edge draft committed (action "go") (passes h) (effects ship)))`
		bodyBytes, _ := json.Marshal(map[string]any{
			"source":     flowSpec,
			"unit":       "f",
			"session_id": "s1",
			"action":     "go",
			"ctx": map[string]any{
				"state":        "draft",
				"passed_gates": []string{"h"},
			},
		})
		req, _ := http.NewRequest(http.MethodPost, srv.URL+"/v1/vm/run", strings.NewReader(string(bodyBytes)))
		req.Header.Set("Content-Type", "application/json")
		req.Header.Set("Authorization", "Bearer secret-daemon-tok")
		resp, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		if resp.StatusCode != http.StatusForbidden {
			t.Fatalf("expected 403 E_FORBIDDEN_CTX_OVERRIDE, got %d", resp.StatusCode)
		}

		// Residual + unrelated Farkas proof -> must NOT early-return nil
		protoSpec := `(module "p")
(rule r (inputs (price (int 0 1000))) (require (<= price 500) "E_CAP"))
(protocol pr (roles a b) (step s1 (from a) (to b) (msg ASK_RESIDUAL (int 0 1000))))`
		comp := Compile(protoSpec, CompileOptions{})
		if !comp.Ok {
			t.Fatal(comp.Diagnostics)
		}
		fpUnrelated, okFP := ExtractFarkasProof("fake", []LinearConstraint{
			{Label: "f1", Coeffs: map[string]int64{"price": 1}, RHS: 100},
			{Label: "f2", Coeffs: map[string]int64{"price": -1}, RHS: -200},
		})
		if !okFP || fpUnrelated == nil {
			t.Fatal("ExtractFarkasProof failed")
		}
		residual := &ResidualPacket{
			Unit:          "r",
			UnknownFields: []string{"price"},
			ResidualAlang: `(module "res")(rule r (inputs (price (int 0 1000))) (require (<= price 500) "E_CAP"))`,
		}
		errF := validateFarkasProofContext(comp.Ast, comp.Ast.Protocols[0].Nodes[0], true, residual, nil, *fpUnrelated)
		if errF == nil {
			t.Fatalf("expected unrelated Farkas constraints with residual to be rejected by ValidateFarkasConstraintsAgainstStep")
		}
	})
}
