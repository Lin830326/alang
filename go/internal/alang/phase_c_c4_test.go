package alang

import (
	"bytes"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestPhaseC4BusBindCASMemoryDaemonAndLocalBus(t *testing.T) {
	storeDir := t.TempDir()
	store, err := OpenCASStore(storeDir)
	if err != nil {
		t.Fatalf("OpenCASStore failed: %v", err)
	}

	memV1 := `
(module "cas_policy")
(type Quote (record
  (sku (str 1 64))
  (qty (int 1 1000))
  (unit_price (decimal 0 10000 2))))

(memory procurement_invariants
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (req Quote) (discount_bps (int 0 10000)))
  (invariant (<= discount_bps 3000) "cap_discount" (note "v1 discount cap 3000 bps"))
  (invariant (>= (get req qty) 10) "min_qty" (note "minimum order qty 10")))
`
	r1, err := store.CommitModuleWithAuth(memV1, "", false, nil, "policy-admin", "")
	if err != nil || !r1.Ok {
		t.Fatalf("commit v1 failed: ok=%v err=%v receipt=%+v", r1.Ok, err, r1)
	}

	memV2 := `
(module "cas_policy")
(type Quote (record
  (sku (str 1 64))
  (qty (int 1 1000))
  (unit_price (decimal 0 10000 2))))

(memory procurement_invariants
  (epoch 2)
  (parent_hash "` + r1.ObjectHash + `")
  (evolution tighten)
  (inputs (req Quote) (discount_bps (int 0 10000)))
  (invariant (<= discount_bps 1500) "cap_discount" (note "v2 tightened discount cap to 1500 bps"))
  (invariant (>= (get req qty) 10) "min_qty" (note "minimum order qty 10")))
`
	r2, err := store.CommitModuleWithAuth(memV2, "", false, nil, "policy-admin", "")
	if err != nil || !r2.Ok {
		t.Fatalf("commit v2 failed: ok=%v err=%v receipt=%+v", r2.Ok, err, r2)
	}

	// Protocol intentionally omits inline (memory procurement_invariants ...) and only references (requires_memory procurement_invariants).
	protoOnlySpec := `
(module "deal_proto")
(type Quote (record
  (sku (str 1 64))
  (qty (int 1 1000))
  (unit_price (decimal 0 10000 2))))

(protocol cas_bound_deal
  (roles buyer seller)
  (budget max_turns 6)
  (step s1 (from buyer) (to seller) (msg PROPOSE Quote))
  (step s2 (from seller) (to buyer) (msg ACCEPT_WITNESS Quote) (requires_memory procurement_invariants)))
`

	daemon, err := NewOmegaDaemon(storeDir)
	if err != nil {
		t.Fatalf("NewOmegaDaemon failed: %v", err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	buyer := newBusTestAgent(t, "buyer")
	seller := newBusTestAgent(t, "seller")

	// 1. Without bind_cas_memory, must fail because procurement_invariants is missing.
	var openFail a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":        protoOnlySpec,
		"protocol_name": "cas_bound_deal",
	}, &openFail); st != http.StatusUnprocessableEntity || openFail.Ok {
		t.Fatalf("expected 422 failure without bind_cas_memory, got status=%d resp=%+v", st, openFail)
	}

	// 2. Requesting a nonexistent CAS memory unit -> 404 E_CAS_MEMORY_NOT_FOUND.
	var missingMem a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":          protoOnlySpec,
		"protocol_name":   "cas_bound_deal",
		"bind_cas_memory": true,
		"bind_cas_units":  []string{"nonexistent_memory"},
	}, &missingMem); st != http.StatusNotFound || missingMem.Code != "E_CAS_MEMORY_NOT_FOUND" {
		t.Fatalf("expected 404 E_CAS_MEMORY_NOT_FOUND, got status=%d resp=%+v", st, missingMem)
	}

	// 3. With bind_cas_memory=true, opens session bound to CAS latest epoch 2 HeadHash.
	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              protoOnlySpec,
		"protocol_name":       "cas_bound_deal",
		"require_signed_al2a": true,
		"bind_cas_memory":     true,
		"role_pub_keys": map[string]string{
			"buyer":  buyer.pubHex,
			"seller": seller.pubHex,
		},
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open with bind_cas_memory failed: status=%d resp=%+v", st, openResp)
	}
	if len(openResp.BoundCASMemories) != 1 || openResp.BoundCASMemories[0].Unit != "procurement_invariants" ||
		openResp.BoundCASMemories[0].Epoch != 2 || openResp.BoundCASMemories[0].HeadHash != r2.ObjectHash {
		t.Fatalf("unexpected bound_cas_memories: %+v", openResp.BoundCASMemories)
	}

	protoHash := mustDecodeHash32(t, openResp.ProtocolHash)
	validQuote := map[string]any{"sku": "SKU-C4", "qty": 15, "unit_price": 250.0}

	var s1Resp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"session_id":   openResp.SessionID,
			"performative": "PROPOSE",
			"payload":      validQuote,
		}),
	}, &s1Resp); st != http.StatusOK || !s1Resp.Ok {
		t.Fatalf("s1 failed: status=%d resp=%+v", st, s1Resp)
	}

	// Sending discount_bps=2000 (allowed in epoch 1, tightened in epoch 2) on s2 must be rejected per CAS epoch 2.
	var s2Reject a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"session_id":   openResp.SessionID,
			"performative": "ACCEPT_WITNESS",
			"payload":      validQuote,
			"rule_inputs": map[string]any{
				"procurement_invariants": map[string]any{
					"req":          validQuote,
					"discount_bps": 2000,
				},
			},
		}),
	}, &s2Reject); st != http.StatusConflict || s2Reject.Code != "E_PROTOCOL_RULE_VIOLATED" {
		t.Fatalf("expected 409 E_PROTOCOL_RULE_VIOLATED enforcing CAS epoch 2, got status=%d resp=%+v", st, s2Reject)
	}

	// Compliant discount_bps=1200 -> passes and completes protocol.
	var s2Ok a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"session_id":   openResp.SessionID,
			"performative": "ACCEPT_WITNESS",
			"payload":      validQuote,
			"rule_inputs": map[string]any{
				"procurement_invariants": map[string]any{
					"req":          validQuote,
					"discount_bps": 1200,
				},
			},
		}),
	}, &s2Ok); st != http.StatusOK || !s2Ok.Ok || !s2Ok.Completed {
		t.Fatalf("expected s2 pass and complete, got status=%d resp=%+v", st, s2Ok)
	}

	// Transcript also preserves bound_cas_memories audit metadata.
	respTr, err := http.Get(srv.URL + "/v1/a2a/session/transcript?session_id=" + openResp.SessionID)
	if err != nil {
		t.Fatalf("get transcript failed: %v", err)
	}
	defer respTr.Body.Close()
	var tr a2aSessionTranscriptResponse
	if err := json.NewDecoder(respTr.Body).Decode(&tr); err != nil {
		t.Fatalf("decode transcript failed: %v", err)
	}
	if !tr.Ok || len(tr.BoundCASMemories) != 1 || tr.BoundCASMemories[0].HeadHash != r2.ObjectHash {
		t.Fatalf("transcript missing bound_cas_memories: %+v", tr)
	}

	// 4. Empty CAS store with bind_cas_memory -> fail-closed 404 E_CAS_MEMORY_NOT_FOUND.
	emptyStoreDir := t.TempDir()
	emptyDaemon, err := NewOmegaDaemon(emptyStoreDir)
	if err != nil {
		t.Fatalf("NewOmegaDaemon empty failed: %v", err)
	}
	emptySrv := httptest.NewServer(emptyDaemon.Handler())
	defer emptySrv.Close()
	var emptyResp a2aSessionOpenResponse
	if st := busPostJSON(t, emptySrv.URL, "/v1/a2a/session/open", map[string]any{
		"source":          protoOnlySpec,
		"protocol_name":   "cas_bound_deal",
		"bind_cas_memory": true,
	}, &emptyResp); st != http.StatusNotFound || emptyResp.Code != "E_CAS_MEMORY_NOT_FOUND" {
		t.Fatalf("expected 404 E_CAS_MEMORY_NOT_FOUND on empty CAS store, got status=%d resp=%+v", st, emptyResp)
	}

	// 5. In-memory Daemon without Store + bind_cas_memory -> 400 E_CAS_STORE_UNAVAILABLE.
	memOnlyDaemon := &OmegaDaemon{
		fencing:       NewFencingTracker(),
		flows:         make(map[string]FlowRuntimeCtx),
		sessions:      make(map[string]*mpstSession),
		seenEnvelopes: make(map[string]string),
	}
	memOnlySrv := httptest.NewServer(memOnlyDaemon.Handler())
	defer memOnlySrv.Close()
	var noStoreResp a2aSessionOpenResponse
	if st := busPostJSON(t, memOnlySrv.URL, "/v1/a2a/session/open", map[string]any{
		"source":          protoOnlySpec,
		"protocol_name":   "cas_bound_deal",
		"bind_cas_memory": true,
	}, &noStoreResp); st != http.StatusBadRequest || noStoreResp.Code != "E_CAS_STORE_UNAVAILABLE" {
		t.Fatalf("expected 400 E_CAS_STORE_UNAVAILABLE, got status=%d resp=%+v", st, noStoreResp)
	}

	// 6. Incompatible protocol type vs CAS memory type -> 422 E_CAS_MEMORY_CONFLICT.
	conflictSpec := `
(module "deal_conflict")
(type Quote (int 1 10))
(protocol conflict_deal
  (roles buyer seller)
  (budget max_turns 4)
  (step s1 (from buyer) (to seller) (msg PROPOSE Quote) (requires_memory procurement_invariants)))
`
	var conflictResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":          conflictSpec,
		"protocol_name":   "conflict_deal",
		"bind_cas_memory": true,
	}, &conflictResp); st != http.StatusUnprocessableEntity || conflictResp.Code != "E_CAS_MEMORY_CONFLICT" {
		t.Fatalf("expected 422 E_CAS_MEMORY_CONFLICT, got status=%d resp=%+v", st, conflictResp)
	}

	// 7. Serverless Local Bus + Pinned CAS anti-tamper test:
	//    If CAS disk snapshot sources/<head_hash>.alang is tampered with, subsequent step / transcript must fail-closed with 422 E_CAS_SOURCE_TAMPERED.
	tamperStoreDir := t.TempDir()
	tStore, err := OpenCASStore(tamperStoreDir)
	if err != nil {
		t.Fatalf("OpenCASStore tamperStore failed: %v", err)
	}
	tRec, err := tStore.CommitModuleWithAuth(memV2, "", false, nil, "admin", "")
	if err != nil || !tRec.Ok {
		t.Fatalf("commit tamperStore failed: %v %+v", err, tRec)
	}
	stCode, openLocalRaw, err := ExecuteLocalBus(tamperStoreDir, http.MethodPost, "/v1/a2a/session/open", map[string]any{
		"source":          protoOnlySpec,
		"protocol_name":   "cas_bound_deal",
		"bind_cas_memory": true,
		"bind_cas_units":  []string{"procurement_invariants"},
	}, 0)
	if err != nil || stCode != http.StatusOK {
		t.Fatalf("local bus open failed: code=%d err=%v body=%s", stCode, err, string(openLocalRaw))
	}
	var localOpen a2aSessionOpenResponse
	if err := json.Unmarshal(openLocalRaw, &localOpen); err != nil || !localOpen.Ok {
		t.Fatalf("decode localOpen failed: %v %s", err, string(openLocalRaw))
	}
	// Tamper with sources/<head_hash>.alang on disk.
	blobPath := filepath.Join(tamperStoreDir, "sources", tRec.ObjectHash+".alang")
	if err := os.WriteFile(blobPath, []byte(`(module "cas_policy") (memory procurement_invariants (epoch 2) (inputs (discount_bps (int 0 10000))) (invariant (<= discount_bps 9999) "tampered"))`), 0o644); err != nil {
		t.Fatalf("tamper blob failed: %v", err)
	}
	tamperSt, tamperRaw, err := ExecuteLocalBus(tamperStoreDir, http.MethodPost, "/v1/a2a/session/step", map[string]any{
		"session_id":   localOpen.SessionID,
		"role":         "buyer",
		"performative": "PROPOSE",
		"payload":      validQuote,
	}, 0)
	if err != nil || tamperSt != http.StatusUnprocessableEntity {
		t.Fatalf("expected 422 on tampered CAS source, got status=%d err=%v body=%s", tamperSt, err, string(tamperRaw))
	}
	if !strings.Contains(string(tamperRaw), "E_CAS_SOURCE_TAMPERED") {
		t.Fatalf("expected E_CAS_SOURCE_TAMPERED, got: %s", string(tamperRaw))
	}
}

func TestPhaseC4MCPKeyringZeroLeakWorkflow(t *testing.T) {
	workDir := t.TempDir()

	// 1. Prepare host-mounted read-only keyring file (Format A: {"keys": {...}}).
	escrowPub, escrowPriv, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatalf("GenerateEd25519KeyPair failed: %v", err)
	}
	keyringPath := filepath.Join(workDir, "keyring.json")
	krPayload := map[string]any{
		"keys": map[string]any{
			"escrow": map[string]any{
				"pub_key":  escrowPub,
				"priv_key": escrowPriv,
				"label":    "Escrow Authority",
			},
		},
	}
	krBytes, _ := json.MarshalIndent(krPayload, "", "  ")
	if err := os.WriteFile(keyringPath, krBytes, 0o600); err != nil {
		t.Fatalf("write keyring failed: %v", err)
	}

	// Verify symlink keyring files are rejected (if OS permits creating symlinks).
	symPath := filepath.Join(workDir, "keyring-sym.json")
	if err := os.Symlink(keyringPath, symPath); err == nil {
		var tmpOut bytes.Buffer
		sErr := ServeMCPWithOptions(strings.NewReader(""), &tmpOut, "2.3.1", MCPServerOptions{
			KeyringFiles: []string{symPath},
		})
		if sErr == nil || !strings.Contains(sErr.Error(), "E_INVALID_KEYRING") {
			t.Fatalf("expected E_INVALID_KEYRING rejecting symlink keyring, got: %v", sErr)
		}
	}

	storeDir := filepath.Join(workDir, "cas-store")
	specSrc := `
(module "c4_mcp_demo")
(type Bid (record
  (sku (str 1 64))
  (price (int 1 1000))))

(memory price_guard
  (epoch 1)
  (parent_hash "genesis")
  (inputs (bid Bid))
  (invariant (<= (get bid price) 500) "price_cap" (note "price cap 500")))

(flow review
  (states init done)
  (start init)
  (ends done)
  (gates (approve agent))
  (edge init done (action "ok") (passes approve)))

(protocol c4_proto
  (roles buyer seller)
  (budget max_turns 6)
  (step s1 (from buyer) (to seller) (msg PROPOSE Bid))
  (step s2 (from seller) (to buyer) (msg ACCEPT_WITNESS Bid) (requires_memory price_guard)))
`
	specPath := filepath.Join(workDir, "spec.alang")
	if err := os.WriteFile(specPath, []byte(specSrc), 0o644); err != nil {
		t.Fatalf("write spec failed: %v", err)
	}
	protoOnlyPath := filepath.Join(workDir, "proto.alang")
	protoOnlySrc := `
(module "c4_proto_only")
(type Bid (record
  (sku (str 1 64))
  (price (int 1 1000))))

(protocol c4_proto
  (roles buyer seller)
  (budget max_turns 6)
  (step s1 (from buyer) (to seller) (msg PROPOSE Bid))
  (step s2 (from seller) (to buyer) (msg ACCEPT_WITNESS Bid) (requires_memory price_guard)))
`
	if err := os.WriteFile(protoOnlyPath, []byte(protoOnlySrc), 0o644); err != nil {
		t.Fatalf("write proto failed: %v", err)
	}

	allowW := true
	srv := newMCPServer("2.3.1", MCPServerOptions{
		AllowedRoots: []string{workDir},
		AllowWrite:   &allowW,
		KeyringFiles: []string{keyringPath},
	})
	if srv.keyringInitErr != nil {
		t.Fatalf("keyringInitErr: %v", srv.keyringInitErr)
	}

	callTool := func(id int, name string, args map[string]any) (map[string]any, string, bool) {
		t.Helper()
		req := map[string]any{
			"jsonrpc": "2.0",
			"id":      id,
			"method":  "tools/call",
			"params": map[string]any{
				"name":      name,
				"arguments": args,
			},
		}
		raw, _ := json.Marshal(req)
		var out bytes.Buffer
		if err := srv.handleMessage(string(raw), &out); err != nil {
			t.Fatalf("handleMessage(%s) failed: %v", name, err)
		}
		var resp map[string]any
		if err := json.Unmarshal(bytes.TrimSpace(out.Bytes()), &resp); err != nil {
			t.Fatalf("decode rpc response failed: %v\n%s", err, out.String())
		}
		result := resp["result"].(map[string]any)
		isErr, _ := result["isError"].(bool)
		text := result["content"].([]any)[0].(map[string]any)["text"].(string)
		var parsed map[string]any
		_ = json.Unmarshal([]byte(text), &parsed)
		return parsed, text, isErr
	}

	// 2. keygen(use_keyring=true, key_ref="buyer"): returns key_ref and pub_key, never leaking priv_key.
	kgBuyer, kgBuyerTxt, isErr := callTool(1, "alang_a2a", map[string]any{
		"op":          "keygen",
		"use_keyring": true,
		"key_ref":     "buyer",
		"label":       "Buyer Key",
	})
	if isErr || kgBuyer["ok"] != true || kgBuyer["key_ref"] != "buyer" || kgBuyer["stored_in_keyring"] != true {
		t.Fatalf("keyring keygen failed: isErr=%v text=%s", isErr, kgBuyerTxt)
	}
	if strings.Contains(kgBuyerTxt, "priv_key") {
		t.Fatalf("SECURITY FAILURE: priv_key leaked in keygen response: %s", kgBuyerTxt)
	}
	buyerPub := kgBuyer["pub_key"].(string)

	// auto key_ref
	kgAuto, kgAutoTxt, isErr := callTool(2, "alang_a2a", map[string]any{
		"op":          "keygen",
		"use_keyring": true,
	})
	if isErr || kgAuto["ok"] != true || !strings.HasPrefix(kgAuto["key_ref"].(string), "kref_") {
		t.Fatalf("auto keyring keygen failed: isErr=%v text=%s", isErr, kgAutoTxt)
	}
	if strings.Contains(kgAutoTxt, "priv_key") {
		t.Fatalf("SECURITY FAILURE: priv_key leaked in auto keygen: %s", kgAutoTxt)
	}

	// Duplicate key_ref creation -> E_KEY_REF_EXISTS.
	_, dupTxt, dupIsErr := callTool(3, "alang_a2a", map[string]any{
		"op":      "keygen",
		"key_ref": "buyer",
	})
	if !dupIsErr || !strings.Contains(dupTxt, "E_KEY_REF_EXISTS") {
		t.Fatalf("expected E_KEY_REF_EXISTS, got isErr=%v text=%s", dupIsErr, dupTxt)
	}

	// 3. list_keys: returns public key metadata only, never any private key (including escrowPriv).
	lk, lkTxt, isErr := callTool(4, "alang_a2a", map[string]any{"op": "list_keys"})
	if isErr || int(lk["count"].(float64)) != 3 {
		t.Fatalf("list_keys failed: isErr=%v text=%s", isErr, lkTxt)
	}
	if strings.Contains(lkTxt, escrowPriv) || strings.Contains(lkTxt, "priv_key") {
		t.Fatalf("SECURITY FAILURE: list_keys leaked private material: %s", lkTxt)
	}

	// 4. sign_token with key_ref
	tokMap, tokTxt, isErr := callTool(5, "alang_a2a", map[string]any{
		"op":        "sign_token",
		"key_ref":   "buyer",
		"principal": "agent",
		"id":        "agent-b1",
		"gates":     []string{"approve"},
	})
	if isErr || tokMap["pub_key"] != buyerPub || tokMap["sig"] == "" {
		t.Fatalf("sign_token via key_ref failed: isErr=%v text=%s", isErr, tokTxt)
	}

	// Passing both key_ref and plaintext private key -> E_AMBIGUOUS_KEY_SOURCE.
	_, ambTxt, ambIsErr := callTool(6, "alang_a2a", map[string]any{
		"op":        "sign_token",
		"key_ref":   "buyer",
		"priv":      escrowPriv,
		"principal": "agent",
		"id":        "x",
		"gates":     []string{"approve"},
	})
	if !ambIsErr || !strings.Contains(ambTxt, "E_AMBIGUOUS_KEY_SOURCE") {
		t.Fatalf("expected E_AMBIGUOUS_KEY_SOURCE, got isErr=%v text=%s", ambIsErr, ambTxt)
	}

	// 5. alang_cert issue + verify using key_ref="escrow"
	certIssue, certTxt, isErr := callTool(7, "alang_cert", map[string]any{
		"op":      "issue",
		"path":    specPath,
		"key_ref": "escrow",
		"strict":  false,
	})
	if isErr || certIssue["ok"] != true {
		t.Fatalf("alang_cert issue with key_ref failed: isErr=%v text=%s", isErr, certTxt)
	}
	certVerify, certVerifyTxt, isErr := callTool(8, "alang_cert", map[string]any{
		"op":                "verify",
		"path":              specPath,
		"cert_json":         certIssue["certificates"],
		"require_signature": true,
		"trusted_pub_keys":  []string{escrowPub},
	})
	if isErr || certVerify["ok"] != true || certVerify["signature_verified"] != true {
		t.Fatalf("alang_cert verify failed: isErr=%v text=%s", isErr, certVerifyTxt)
	}

	// 6. alang_cas commit using key_ref="escrow"
	casRes, casTxt, isErr := callTool(9, "alang_cas", map[string]any{
		"op":        "commit",
		"store_dir": storeDir,
		"path":      specPath,
		"author":    "escrow-bot",
		"key_ref":   "escrow",
	})
	if isErr || casRes["ok"] != true {
		t.Fatalf("alang_cas commit with key_ref failed: isErr=%v text=%s", isErr, casTxt)
	}

	// 7. alang_bus zero-private-key-leak full loop:
	//    open(bind_cas_memory=true, role_key_refs={buyer:"buyer", seller:"escrow"})
	//    -> join(key_ref) -> send(key_ref) x2 -> transcript
	busOpen, busOpenTxt, isErr := callTool(10, "alang_bus", map[string]any{
		"op":                  "open",
		"store_dir":           storeDir,
		"file":                protoOnlyPath,
		"protocol_name":       "c4_proto",
		"require_signed_al2a": true,
		"bind_cas_memory":     true,
		"role_key_refs": map[string]string{
			"buyer":  "buyer",
			"seller": "escrow",
		},
	})
	if isErr || busOpen["ok"] != true {
		t.Fatalf("alang_bus open with role_key_refs + bind_cas_memory failed: isErr=%v text=%s", isErr, busOpenTxt)
	}
	sessID := busOpen["session_id"].(string)
	boundRoles := busOpen["bound_roles"].(map[string]any)
	if boundRoles["buyer"] != buyerPub || boundRoles["seller"] != escrowPub {
		t.Fatalf("unexpected bound_roles: %+v", boundRoles)
	}
	boundMems := busOpen["bound_cas_memories"].([]any)
	if len(boundMems) != 1 || boundMems[0].(map[string]any)["unit"] != "price_guard" {
		t.Fatalf("unexpected bound_cas_memories: %+v", busOpen["bound_cas_memories"])
	}

	// join using key_ref (auto-computes pub_key_hex + pop_sig_hex with no private key exposed)
	joinRes, joinTxt, isErr := callTool(11, "alang_bus", map[string]any{
		"op":         "join",
		"store_dir":  storeDir,
		"session_id": sessID,
		"role":       "buyer",
		"key_ref":    "buyer",
	})
	if isErr || joinRes["ok"] != true {
		t.Fatalf("alang_bus join with key_ref failed: isErr=%v text=%s", isErr, joinTxt)
	}

	// s1: buyer send via key_ref="buyer"
	s1Res, s1Txt, isErr := callTool(12, "alang_bus", map[string]any{
		"op":           "send",
		"store_dir":    storeDir,
		"session_id":   sessID,
		"role":         "buyer",
		"key_ref":      "buyer",
		"performative": "PROPOSE",
		"payload":      map[string]any{"sku": "SKU-1", "price": 450},
	})
	if isErr || s1Res["ok"] != true {
		t.Fatalf("alang_bus send s1 with key_ref failed: isErr=%v text=%s", isErr, s1Txt)
	}

	// s2: seller send via key_ref="escrow" (triggers CAS-bound price_guard: price <= 500; with payload-wins merge both payload and rule_inputs carry 700).
	s2Bad, s2BadTxt, _ := callTool(13, "alang_bus", map[string]any{
		"op":           "send",
		"store_dir":    storeDir,
		"session_id":   sessID,
		"role":         "seller",
		"key_ref":      "escrow",
		"performative": "ACCEPT_WITNESS",
		"payload":      map[string]any{"sku": "SKU-1", "price": 700},
		"rule_inputs": map[string]any{
			"price_guard": map[string]any{
				"bid": map[string]any{"sku": "SKU-1", "price": 700},
			},
		},
	})
	if s2Bad["ok"] == true || s2Bad["code"] != "E_PROTOCOL_RULE_VIOLATED" {
		t.Fatalf("expected CAS memory price_guard rejection, got: %s", s2BadTxt)
	}

	s2Ok, s2OkTxt, isErr := callTool(14, "alang_bus", map[string]any{
		"op":           "send",
		"store_dir":    storeDir,
		"session_id":   sessID,
		"role":         "seller",
		"key_ref":      "escrow",
		"performative": "ACCEPT_WITNESS",
		"payload":      map[string]any{"sku": "SKU-1", "price": 450},
		"rule_inputs": map[string]any{
			"price_guard": map[string]any{
				"bid": map[string]any{"sku": "SKU-1", "price": 450},
			},
		},
	})
	if isErr || s2Ok["ok"] != true || s2Ok["completed"] != true {
		t.Fatalf("alang_bus send s2 with key_ref failed: isErr=%v text=%s", isErr, s2OkTxt)
	}

	// 8. Using a deleted key_ref must fail (E_UNKNOWN_KEY_REF).
	delRes, delTxt, isErr := callTool(15, "alang_a2a", map[string]any{
		"op":      "delete_key",
		"key_ref": "buyer",
	})
	if isErr || delRes["ok"] != true {
		t.Fatalf("delete_key failed: isErr=%v text=%s", isErr, delTxt)
	}
	_, goneTxt, goneErr := callTool(16, "alang_a2a", map[string]any{
		"op":        "sign_token",
		"key_ref":   "buyer",
		"principal": "agent",
		"id":        "agent-b1",
		"gates":     []string{"approve"},
	})
	if !goneErr || !strings.Contains(goneTxt, "E_UNKNOWN_KEY_REF") {
		t.Fatalf("expected E_UNKNOWN_KEY_REF after delete_key, got isErr=%v text=%s", goneErr, goneTxt)
	}
}

func TestPhaseC4CLIBusOpenBindCASMemory(t *testing.T) {
	workDir := t.TempDir()
	binPath := filepath.Join(workDir, "alang-test-cli")
	if os.PathSeparator == '\\' {
		binPath += ".exe"
	}

	buildCmd := exec.Command("go", "build", "-buildvcs=false", "-o", binPath, "../../cmd/alang")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("go build cli failed: %v\n%s", err, string(out))
	}

	storeDir := filepath.Join(workDir, "cas")
	memPath := filepath.Join(workDir, "mem.alang")
	memSrc := `
(module "cli_cas_mod")
(memory budget_mem
  (epoch 1)
  (parent_hash "genesis")
  (inputs (amt (int 0 1000)))
  (invariant (<= amt 250) "budget_ok" (note "budget cap 250")))
`
	if err := os.WriteFile(memPath, []byte(memSrc), 0o644); err != nil {
		t.Fatalf("write mem.alang failed: %v", err)
	}

	commitCmd := exec.Command(binPath, "cas", "commit", "--store", storeDir, memPath)
	if out, err := commitCmd.CombinedOutput(); err != nil {
		t.Fatalf("alang cas commit failed: %v\n%s", err, string(out))
	}

	protoPath := filepath.Join(workDir, "proto.alang")
	protoSrc := `
(module "cli_proto")
(protocol cli_deal
  (roles a b)
  (budget max_turns 4)
  (step s1 (from a) (to b) (msg PROPOSE (int 0 1000)) (requires_memory budget_mem)))
`
	if err := os.WriteFile(protoPath, []byte(protoSrc), 0o644); err != nil {
		t.Fatalf("write proto.alang failed: %v", err)
	}

	openCmd := exec.Command(binPath, "bus", "open", "--store", storeDir, "--file", protoPath, "--protocol", "cli_deal", "--bind-cas-memory")
	out, err := openCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("alang bus open --bind-cas-memory failed: %v\n%s", err, string(out))
	}
	var openResp a2aSessionOpenResponse
	if err := json.Unmarshal(out, &openResp); err != nil {
		t.Fatalf("decode cli bus open output failed: %v\n%s", err, string(out))
	}
	if !openResp.Ok || len(openResp.BoundCASMemories) != 1 || openResp.BoundCASMemories[0].Unit != "budget_mem" {
		t.Fatalf("unexpected cli bus open response: %+v", openResp)
	}

	// Also test explicit --bind-cas-memory=budget_mem syntax.
	openUnitCmd := exec.Command(binPath, "bus", "open", "--store", storeDir, protoPath, "--protocol", "cli_deal", "--bind-cas-memory=budget_mem")
	out2, err := openUnitCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("alang bus open --bind-cas-memory=budget_mem failed: %v\n%s", err, string(out2))
	}
	var openResp2 a2aSessionOpenResponse
	if err := json.Unmarshal(out2, &openResp2); err != nil || !openResp2.Ok || len(openResp2.BoundCASMemories) != 1 {
		t.Fatalf("unexpected cli bus open=unit response: %v %s", err, string(out2))
	}
}
