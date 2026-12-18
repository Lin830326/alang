package alang

import (
	"net/http"
	"net/http/httptest"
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
  (forbid "不可繞過人工審批" "E_NO_BYPASS" (keywords "繞過審批"))
  (handoff h1
    (goal "推進審計")
    (must_advance audit_task)
    (must_keep svc.lock "locked")))`

	dropForbidAndPostpone := `(module "w2")
(world ops
  (epoch 2)
  (parent "e1")
  (entity svc (kind Service) (attr lock "locked"))
  (thread audit_task (status planted) (must_resolve_by 99))
  (handoff h2
    (goal "推進審計")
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

	// humanAuthorized=true 允許人工授權例外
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

	// 同模組改名漂白 memory -> E_MEMORY_ILLEGAL_DELETION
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

	// 另提交完全無關的獨立模組仍應允許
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

	// V3: Bait-and-Switch (違規 payload + 假無害 rule_inputs) -> 必須被 Payload-wins 攔截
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

	// V9: 無關假 Farkas 證明 (dummy_var) -> 必須被上下文綁定擋下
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

	// V9b: 借用真實變數名 price 與真實標籤 E_PRICE_CEILING，但捏造假不等式 (price<=0, -price<=-1) -> 必被攔截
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

	// 合法 s1 (max_turns: 2 -> 1)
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

	// V6: s2 宣告 (msg ASK_RESIDUAL Quote)，送 COMMIT_RECEIPT 必被擋下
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

	// 合法 s2 (max_turns: 1 -> 0)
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

	// V7: s3 超出 max_turns=2 預算 -> 必須被 E_PROTOCOL_BUDGET_EXCEEDED 阻斷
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
	// 1. out / ensure 對稱別名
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

	// 2. dotted field access fix_hint 應指向 (get ...)
	dotSpec := `(module "p2_dot")
(type Item (record (price (int 1 100))))
(rule r (inputs (item Item)) (require (>= item.price 1) "pos"))`
	resDot := Compile(dotSpec, CompileOptions{})
	if resDot.Ok || len(resDot.Diagnostics) == 0 || !strings.Contains(resDot.Diagnostics[0].FixHint, "(get item price)") {
		t.Fatalf("expected (get item price) fix_hint, got %+v", resDot.Diagnostics)
	}

	// 3. promote_quorum vs verified 的精準 fix_hint
	epSpec := `(module "p2_ep")
(transform tr
  (inputs (op opinion) (raw (int 1 100) (epistemic claim)))
  (outputs (safe (int 1 100) (epistemic verified)))
  (emit safe (promote_quorum raw op 600000 300000)))`
	resEp := Compile(epSpec, CompileOptions{})
	if resEp.Ok || len(resEp.Diagnostics) == 0 || !strings.Contains(resEp.Diagnostics[0].FixHint, "grounded") {
		t.Fatalf("expected grounded fix_hint for promote_quorum->verified, got %+v", resEp.Diagnostics)
	}

	// 4. --target wasm 遇 vec 應發出 W_WASM_UNSUPPORTED_UNIT 警告
	wasmVecSpec := `(module "p2_wasm")
(type Item (record (qty (int 1 100))))
(rule scalar_ok (inputs (q (int 0 100))) (require (>= q 1) "pos"))
(rule vec_skipped (inputs (items (vec Item 1 5))) (require (forall_vec it items (>= (get it qty) 2)) "min2"))`
	resWasm := Compile(wasmVecSpec, CompileOptions{Z3: true, Strict: true, Emit: true, Target: TargetWasm})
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

	// 1. V11 確定性數字正規化：千分位逗號 + 中文數字繞過應被偵測
	badDraft := "賣方推斷對方暗中可接受九千五百元（9,500），並建議調高至 12,000 元。"
	badRep := AuditDocAgainstWorld(res.Ast.Worlds[0], badDraft)
	if badRep.Ok || len(badRep.Violations) < 2 {
		t.Fatalf("expected V11 normalized audit to catch both 9,500/九千五百 and 12,000, got %+v", badRep)
	}

	// 2. 否定語境搭配中文數字仍應正確放行（forbid）
	negDraft := "本輪報告嚴格遵守規範，絕對不可調高至 12,000。"
	negRep := AuditDocAgainstWorld(res.Ast.Worlds[0], negDraft)
	if !negRep.Ok {
		t.Fatalf("expected negated normalized forbid to pass, got %+v", negRep)
	}

	// 3. protocol 與 world 結構憑證簽發與驗證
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

	// 篡改 world 結構後應無法通過舊 world 憑證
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

	// 第一段 transform 自動賦予 op1=1, op2=2，輸出 merged.Ancestry = 3
	t1 := EvalTransformVM(res.Ast, "fuse_pair", map[string]any{"op1": op1, "op2": op2})
	if !t1.Ok {
		t.Fatalf("fuse_pair failed: %v", t1.Errors)
	}
	mergedVal, okM := t1.Value["merged"].(OpinionVal)
	if !okM || mergedVal.Ancestry != 3 {
		t.Fatalf("expected merged.Ancestry == 3, got %#v", t1.Value["merged"])
	}

	// 第二段 transform 企圖把 merged(ancestry=3) 與同源 op1 再融合 -> 必須觸發 E_EPISTEMIC_ECHO_CHAMBER
	t2 := EvalTransformVM(res.Ast, "refuse_check", map[string]any{"a": mergedVal, "b": op1})
	if t2.Ok || len(t2.Errors) == 0 || !strings.Contains(t2.Errors[0], "E_EPISTEMIC_ECHO_CHAMBER") {
		t.Fatalf("expected cross-transform E_EPISTEMIC_ECHO_CHAMBER, got ok=%v errs=%v", t2.Ok, t2.Errors)
	}

	// AL2A Bus 應在標頭與 payload 自動標記並傳播 AncestryMask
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
