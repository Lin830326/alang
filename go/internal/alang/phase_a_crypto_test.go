package alang

import (
	"bytes"
	"crypto/ed25519"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// ============================================================================
// Phase A (W2 fix-crypto) full regression test suite
// Covers: R2-CORE-5, CRYPTO-2/6/7/8/9/10/11/14, R2-CRYPTO-1/2/3/4/5(b)(c),
//       R2-SURF-4, F2, F19, F22, F23, F24, F25
// ============================================================================

func TestPhaseA_R2Core5_MergeMemoriesRecordBoundsAndNonSMT(t *testing.T) {
	// 1. Two branches tighten different bounds on a named Record; merged result must preserve intersection [200..800] (never reverting to untightened named type).
	branchA := `(module "rec_merge")
(type Quote (record (price (int 100 800)) (qty (int 1 100))))
(memory m_rec
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (q Quote))
  (invariant (>= (get q qty) 2) "min_qty"))`

	branchB := `(module "rec_merge")
(type Quote (record (price (int 200 1000)) (qty (int 1 100))))
(memory m_rec
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (q Quote))
  (invariant (<= (get q qty) 50) "max_qty"))`

	rep, err := MergeMemoriesSemilattice(branchA, branchB, "m_rec")
	if err != nil || !rep.Ok {
		t.Fatalf("MergeMemoriesSemilattice failed: err=%v rep=%+v", err, rep)
	}
	mergedComp := Compile(rep.MergedAlang, CompileOptions{Z3: false, Strict: false})
	if !mergedComp.Ok {
		t.Fatalf("merged alang failed to compile: %+v\n%s", mergedComp.Diagnostics, rep.MergedAlang)
	}
	// price=150 is below intersection lower bound 200 and price=900 is above upper bound 800; both must be rejected.
	resLow := EvalMemoryVM(mergedComp.Ast, "m_rec", map[string]any{"q": map[string]any{"price": int64(150), "qty": int64(10)}})
	if resLow.Ok {
		t.Fatalf("expected merged memory to reject price=150 (< 200), merged:\n%s", rep.MergedAlang)
	}
	resHigh := EvalMemoryVM(mergedComp.Ast, "m_rec", map[string]any{"q": map[string]any{"price": int64(900), "qty": int64(10)}})
	if resHigh.Ok {
		t.Fatalf("expected merged memory to reject price=900 (> 800), merged:\n%s", rep.MergedAlang)
	}
	resMid := EvalMemoryVM(mergedComp.Ast, "m_rec", map[string]any{"q": map[string]any{"price": int64(500), "qty": int64(10)}})
	if !resMid.Ok {
		t.Fatalf("expected merged memory to accept price=500, errs=%v", resMid.Errors)
	}

	// 2. Contradictory non-SMT clauses (trim) must fail-closed with an error rather than silently returning Ok=true.
	nonSMTA := `(module "nsmt")
(memory m_str
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (tag (str 1 20)))
  (invariant (= (trim tag) "ALPHA") "is_alpha"))`
	nonSMTB := `(module "nsmt")
(memory m_str
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (tag (str 1 20)))
  (invariant (= (trim tag) "BETA") "is_beta"))`

	if repBad, errBad := MergeMemoriesSemilattice(nonSMTA, nonSMTB, "m_str"); errBad == nil || repBad.Ok {
		t.Fatalf("expected fail-closed error on non-SMT merge clauses, got err=%v rep=%+v", errBad, repBad)
	}
}

func TestPhaseA_Crypto2_EmptyModuleMemoryLaunderingBlocked(t *testing.T) {
	store, err := OpenCASStore(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}

	v1 := `(module "corp_policy")
(memory deal_floor
  (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (price (int 100 20000)))
  (invariant (<= price 8000) "E_PRICE_CAP"))`

	if rec, err := store.CommitModule(v1, false, "director", ""); err != nil || !rec.Ok {
		t.Fatalf("commit v1 failed: err=%v rec=%+v", err, rec)
	}

	// Step 1 attempts to omit (module "...") to launder memory owned by corp_policy into an empty module name.
	blankMod := `(memory deal_floor
  (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (price (int 100 20000)))
  (invariant (<= price 8000) "E_PRICE_CAP"))`

	recBlank, err := store.CommitModule(blankMod, false, "attacker", "")
	if err != nil {
		t.Fatalf("unexpected io err: %v", err)
	}
	if recBlank.Ok || recBlank.ErrorCode != "E_MEMORY_ILLEGAL_DELETION" {
		t.Fatalf("expected E_MEMORY_ILLEGAL_DELETION when clearing module name, got %+v", recBlank)
	}

	// Also verify anonymous genesis memory cannot be dropped by committing another anonymous spec.
	storeAnon, err := OpenCASStore(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	anonV1 := `(memory anon_cap
  (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (x (int 0 100)))
  (invariant (<= x 50) "E_X"))`
	if rec, err := storeAnon.CommitModule(anonV1, false, "u1", ""); err != nil || !rec.Ok {
		t.Fatalf("commit anon v1 failed: %v %+v", err, rec)
	}
	anonDrop := `(rule dummy (inputs (y (int 0 10))) (require (>= y 1) "E_Y"))`
	recDrop, err := storeAnon.CommitModule(anonDrop, false, "attacker", "")
	if err != nil {
		t.Fatalf("unexpected err: %v", err)
	}
	if recDrop.Ok || recDrop.ErrorCode != "E_MEMORY_ILLEGAL_DELETION" {
		t.Fatalf("expected E_MEMORY_ILLEGAL_DELETION when omitting anonymous memory, got %+v", recDrop)
	}
}

func TestPhaseA_Crypto6_DaemonRejectsUntrustedClientBaseDir(t *testing.T) {
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	externalDir := t.TempDir()
	sharedPath := filepath.Join(externalDir, "secret_shared.alang")
	if err := os.WriteFile(sharedPath, []byte(`(module "sec")(type Price (int 1 1000))`), 0o644); err != nil {
		t.Fatal(err)
	}
	specWithImport := `(module "imp_test")
(import "secret_shared.alang")
(rule r (inputs (p Price)) (require (>= p 10) "E_MIN"))
(protocol p (roles a b) (step s1 (from a) (to b) (msg PROPOSE Price)))`

	// 1. POST /v1/cas/commit with unauthorized base_dir -> 403 E_FORBIDDEN_BASE_DIR
	var casResp CASCommitReceipt
	if st := busPostJSON(t, srv.URL, "/v1/cas/commit", map[string]any{
		"source":   specWithImport,
		"base_dir": externalDir,
		"author":   "attacker",
	}, &casResp); st != http.StatusForbidden || casResp.ErrorCode != "E_FORBIDDEN_BASE_DIR" {
		t.Fatalf("expected 403 E_FORBIDDEN_BASE_DIR on /v1/cas/commit, got status=%d resp=%+v", st, casResp)
	}

	// 2. POST /v1/a2a/session/open with unauthorized base_dir -> 403 E_FORBIDDEN_BASE_DIR
	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":        specWithImport,
		"base_dir":      externalDir,
		"protocol_name": "p",
	}, &openResp); st != http.StatusForbidden || openResp.ErrorCode != "E_FORBIDDEN_BASE_DIR" {
		t.Fatalf("expected 403 E_FORBIDDEN_BASE_DIR on /v1/a2a/session/open, got status=%d resp=%+v", st, openResp)
	}

	// 3. Allowed only after server explicitly registers AllowImportRoot
	daemon.AllowImportRoot(externalDir)
	var casOk CASCommitReceipt
	if st := busPostJSON(t, srv.URL, "/v1/cas/commit", map[string]any{
		"source":   specWithImport,
		"base_dir": externalDir,
		"author":   "legit",
	}, &casOk); st != http.StatusOK || !casOk.Ok {
		t.Fatalf("expected 200 OK after AllowImportRoot, got status=%d resp=%+v", st, casOk)
	}
}

func TestPhaseA_Crypto7_AL2ASessionBranchTurnReplayAndOverflowScrub(t *testing.T) {
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	spec := `(module "strict_bus")
(type Bid (record (price (int 100 10000))))
(protocol neg
  (roles buyer seller)
  (budget max_turns 4)
  (deadline_ms 60000)
  (step s1 (from buyer) (to seller) (msg PROPOSE Bid))
  (choice (at seller)
    (branch accept (step s2a (from seller) (to buyer) (msg ACCEPT_WITNESS Bid)))
    (branch reject (step s2r (from seller) (to buyer) (msg REFUTE_FARKAS (str 1 64))))))`

	buyer := newBusTestAgent(t, "buyer")
	seller := newBusTestAgent(t, "seller")

	openSess := func() a2aSessionOpenResponse {
		var r a2aSessionOpenResponse
		if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
			"source":              spec,
			"protocol_name":       "neg",
			"require_signed_al2a": true,
			"role_pub_keys":       map[string]string{"buyer": buyer.pubHex, "seller": seller.pubHex},
		}, &r); st != http.StatusOK || !r.Ok {
			t.Fatalf("open failed: status=%d resp=%+v", st, r)
		}
		return r
	}

	sessA := openSess()
	sessB := openSess()
	protoHash := mustDecodeHash32(t, sessA.ProtocolHash)

	// 1. Header SessionHash mismatch -> 409 E_SESSION_MISMATCH
	rawBundle, _ := json.Marshal(map[string]any{
		"_al2a_bundle": true,
		"performative": "PROPOSE",
		"payload":      map[string]any{"price": 500},
	})
	wrongSessWire, err := EncodeA2AEnvelope(A2AEnvelope{
		FencingToken:   1,
		ProtocolHash:   protoHash,
		StateID:        0,
		TurnCounter:    1,
		DeadlineMicros: 30_000_000,
		SessionHash:    ComputeSessionHash16(sessB.SessionID),
		Payload:        rawBundle,
	}, buyer.priv)
	if err != nil {
		t.Fatal(err)
	}
	var badSessHdr a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       sessA.SessionID,
		"role":             "buyer",
		"al2a_wire_base64": base64.StdEncoding.EncodeToString(wrongSessWire),
	}, &badSessHdr); st != http.StatusConflict || badSessHdr.Code != "E_SESSION_MISMATCH" {
		t.Fatalf("expected 409 E_SESSION_MISMATCH on header SessionHash mismatch, got status=%d resp=%+v", st, badSessHdr)
	}

	// 2. Skipped TurnCounter -> 409 E_TURN_MISMATCH
	var badTurn a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": sessA.SessionID,
		"role":       "buyer",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 5, map[string]any{
			"session_id":   sessA.SessionID,
			"performative": "PROPOSE",
			"payload":      map[string]any{"price": 500},
		}),
	}, &badTurn); st != http.StatusConflict || badTurn.Code != "E_TURN_MISMATCH" {
		t.Fatalf("expected 409 E_TURN_MISMATCH, got status=%d resp=%+v", st, badTurn)
	}

	// 3. Non-bundle empty payload must not fall back to unsigned HTTP payload/residual -> 400 E_INVALID_A2A_SIGNATURE
	emptyWire, _ := EncodeA2AEnvelope(A2AEnvelope{
		FencingToken:   1,
		ProtocolHash:   protoHash,
		TurnCounter:    1,
		DeadlineMicros: 30_000_000,
		Payload:        nil,
	}, buyer.priv)
	var emptyResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       sessA.SessionID,
		"role":             "buyer",
		"payload":          map[string]any{"price": 999},
		"al2a_wire_base64": base64.StdEncoding.EncodeToString(emptyWire),
	}, &emptyResp); st != http.StatusBadRequest || emptyResp.Code != "E_INVALID_A2A_SIGNATURE" {
		t.Fatalf("expected 400 E_INVALID_A2A_SIGNATURE on empty strict payload, got status=%d resp=%+v", st, emptyResp)
	}

	// 4. Valid s1 on sessA also verifies unsigned spillover fields (peer_source/objective/residual) are scrubbed.
	//    Uses legacy bundle without session_id to also test global spent-envelope replay blocking across sessions.
	wireS1 := buyer.signBundle(t, protoHash, 1, 1, map[string]any{
		"performative": "PROPOSE",
		"payload":      map[string]any{"price": 500},
	})
	var okS1 a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       sessA.SessionID,
		"role":             "buyer",
		"peer_source":      `(module "evil")(rule x (inputs (price (int 1 10))) (require (= price 1) "e"))`,
		"peer_unit":        "x",
		"objective":        map[string]string{"price": "minimize"},
		"al2a_wire_base64": wireS1,
	}, &okS1); st != http.StatusOK || !okS1.Ok || okS1.ResidualResult != nil {
		t.Fatalf("expected s1 OK with scrubbed overflow fields, got status=%d resp=%+v", st, okS1)
	}

	// 5. Cross-session replay: replaying wireS1 spent in sessA onto sessB -> 409 E_STALE_FENCING_TOKEN
	var crossReplay a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       sessB.SessionID,
		"role":             "buyer",
		"al2a_wire_base64": wireS1,
	}, &crossReplay); st != http.StatusConflict || crossReplay.Code != "E_STALE_FENCING_TOKEN" {
		t.Fatalf("expected 409 E_STALE_FENCING_TOKEN on cross-session replay, got status=%d resp=%+v", st, crossReplay)
	}

	// 6. Strict mode choice omitting signed branch (HTTP branch only) -> 409 E_PROTOCOL_BRANCH_REQUIRED
	var unsignedBranch a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": sessA.SessionID,
		"role":       "seller",
		"branch":     "accept",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"session_id":   sessA.SessionID,
			"performative": "ACCEPT_WITNESS",
			"payload":      map[string]any{"price": 500},
		}),
	}, &unsignedBranch); st != http.StatusConflict || unsignedBranch.Code != "E_PROTOCOL_BRANCH_REQUIRED" {
		t.Fatalf("expected 409 E_PROTOCOL_BRANCH_REQUIRED for unsigned choice branch, got status=%d resp=%+v", st, unsignedBranch)
	}

	// 7. HTTP branch conflicts with signed branch (attempting to flip reject into accept) -> 409 E_SIGNED_FIELD_MISMATCH
	var flipBranch a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": sessA.SessionID,
		"role":       "seller",
		"branch":     "accept",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"session_id":   sessA.SessionID,
			"branch":       "reject",
			"performative": "REFUTE_FARKAS",
			"payload":      "no deal",
		}),
	}, &flipBranch); st != http.StatusConflict || flipBranch.Code != "E_SIGNED_FIELD_MISMATCH" {
		t.Fatalf("expected 409 E_SIGNED_FIELD_MISMATCH on branch flip, got status=%d resp=%+v", st, flipBranch)
	}
}

func TestPhaseA_Crypto8_DaemonVMRunHardening(t *testing.T) {
	storeDir := t.TempDir()
	daemon, err := NewOmegaDaemon(storeDir)
	if err != nil {
		t.Fatal(err)
	}
	pinnedPub, pinnedPriv, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	_, roguePriv, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	if err := daemon.Store().InitHumanTrust(pinnedPub); err != nil {
		t.Fatal(err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	flowSpec := `(module "vm_hard")
(flow approval
  (states draft approved done)
  (start draft)
  (ends done)
  (effects payout)
  (gates (cfo_ok human))
  (require_gate payout cfo_ok)
  (edge draft approved (action "approve") (passes cfo_ok) (max_loops 1))
  (edge approved done (action "pay") (effects payout) (max_loops 1)))`

	futureExp := time.Now().Add(time.Hour).UnixMicro()

	// 1. Stateless ctx teleporting to non-start state "approved" -> 403 E_FORBIDDEN_CTX_OVERRIDE
	var teleportResp vmRunResponse
	if st := busPostJSON(t, srv.URL, "/v1/vm/run", map[string]any{
		"source": flowSpec,
		"unit":   "approval",
		"action": "pay",
		"ctx":    map[string]any{"state": "approved"},
	}, &teleportResp); st != http.StatusForbidden || !strings.Contains(teleportResp.Error, "E_FORBIDDEN_CTX_OVERRIDE") {
		t.Fatalf("expected 403 E_FORBIDDEN_CTX_OVERRIDE on stateless state teleport, got status=%d resp=%+v", st, teleportResp)
	}

	// 2. Self-signed fake human token (not pinned human.pub) must be rejected
	rogueTok, _ := SignCapabilityToken(CapabilityToken{
		PrincipalKind:    "human",
		PrincipalID:      "fake-cfo",
		AllowedGates:     []string{"cfo_ok"},
		FencingToken:     1,
		ExpiresUnixMicro: futureExp,
	}, roguePriv)
	var rogueResp vmRunResponse
	if st := busPostJSON(t, srv.URL, "/v1/vm/run", map[string]any{
		"source":     flowSpec,
		"unit":       "approval",
		"session_id": "s-rogue",
		"action":     "approve",
		"token":      rogueTok,
	}, &rogueResp); st != http.StatusOK || rogueResp.Ok || !strings.Contains(rogueResp.Error, "E_PRINCIPAL_UNAUTHORIZED") {
		t.Fatalf("expected E_PRINCIPAL_UNAUTHORIZED for unpinned human key, got status=%d resp=%+v", st, rogueResp)
	}

	// 3. Per-session fencing: Session A using MaxUint64 must not DoS Session B
	maxTok, _ := SignCapabilityToken(CapabilityToken{
		PrincipalKind:    "human",
		PrincipalID:      "cfo",
		AllowedGates:     []string{"cfo_ok"},
		FencingToken:     math.MaxUint64,
		ExpiresUnixMicro: futureExp,
	}, pinnedPriv)
	var sessAResp vmRunResponse
	if st := busPostJSON(t, srv.URL, "/v1/vm/run", map[string]any{
		"source":     flowSpec,
		"unit":       "approval",
		"session_id": "s-dos-a",
		"action":     "approve",
		"token":      maxTok,
	}, &sessAResp); st != http.StatusOK || !sessAResp.Ok {
		t.Fatalf("session A with pinned key failed: %+v", sessAResp)
	}
	normalTok, _ := SignCapabilityToken(CapabilityToken{
		PrincipalKind:    "human",
		PrincipalID:      "cfo",
		AllowedGates:     []string{"cfo_ok"},
		FencingToken:     1,
		ExpiresUnixMicro: futureExp,
	}, pinnedPriv)
	var sessBResp vmRunResponse
	if st := busPostJSON(t, srv.URL, "/v1/vm/run", map[string]any{
		"source":     flowSpec,
		"unit":       "approval",
		"session_id": "s-victim-b",
		"action":     "approve",
		"token":      normalTok,
	}, &sessBResp); st != http.StatusOK || !sessBResp.Ok {
		t.Fatalf("session B should not be bricked by session A MaxUint64 fencing, got %+v", sessBResp)
	}

	// 4. Concurrent TOCTOU race: 10 goroutines racing to trigger max_loops=1 pay effect; at most 1 may succeed
	var okCount int32
	var wg sync.WaitGroup
	for g := 0; g < 10; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var r vmRunResponse
			if st := busPostJSON(t, srv.URL, "/v1/vm/run", map[string]any{
				"source":     flowSpec,
				"unit":       "approval",
				"session_id": "s-victim-b",
				"action":     "pay",
			}, &r); st == http.StatusOK && r.Ok {
				atomic.AddInt32(&okCount, 1)
			}
		}()
	}
	wg.Wait()
	if okCount != 1 {
		t.Fatalf("expected exactly 1 payout effect under concurrent max_loops=1 race, got %d", okCount)
	}
}

func TestPhaseA_Crypto9_And_F25_EvolveMemoryVecAndInputRefactor(t *testing.T) {
	// 1. CRYPTO-9: Relaxing TyVec element domain must report E_MEMORY_ILLEGAL_RELAXATION (not EQUIVALENT_NOOP)
	vecOld := `(module "vec_mem")
(memory m_vec
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (scores (vec (int 10 50) 1 3)))
  (invariant (forall_vec s scores (>= s 10)) "E_MIN10"))`
	vecWiden := `(module "vec_mem")
(memory m_vec
  (epoch 2) (parent_hash "e1") (evolution tighten)
  (inputs (scores (vec (int 0 50) 1 3)))
  (invariant (forall_vec s scores (>= s 0)) "E_MIN0"))`
	repWiden, err := EvolveMemory(vecOld, vecWiden, "m_vec", false)
	if err != nil {
		t.Fatalf("EvolveMemory vec widen err: %v", err)
	}
	if repWiden.Ok || repWiden.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
		t.Fatalf("expected E_MEMORY_ILLEGAL_RELAXATION on vec element widening, got %+v", repWiden)
	}

	// 2. CRYPTO-9: Strict tightening of forall_vec must not hit Z3 error or false failure due to missing elem decl
	vecTight := `(module "vec_mem")
(memory m_vec
  (epoch 2) (parent_hash "e1") (evolution tighten)
  (inputs (scores (vec (int 10 50) 1 3)))
  (invariant (forall_vec s scores (>= s 20)) "E_MIN20"))`
	repTight, err := EvolveMemory(vecOld, vecTight, "m_vec", false)
	if err != nil || !repTight.Ok || repTight.Status != MemEvoTighten {
		t.Fatalf("expected STRICT_TIGHTENING for forall_vec tightening, got err=%v rep=%+v", err, repTight)
	}

	// 3. F25(a): Legitimately adding an input field + invariant must not falsely warn W_OVERCONSTRAINED_COLLAPSE (0.0000)
	baseMem := `(module "f25_add")
(memory bid
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (price (int 1000 50000)))
  (invariant (<= price 28000) "E_CAP"))`
	addInputMem := `(module "f25_add")
(memory bid
  (epoch 2) (parent_hash "e1") (evolution tighten)
  (inputs (price (int 1000 50000)) (weld_cert_score (int 0 100)))
  (invariant (<= price 28000) "E_CAP")
  (invariant (>= weld_cert_score 80) "E_WELD"))`
	repAdd, err := EvolveMemory(baseMem, addInputMem, "bid", false)
	if err != nil || !repAdd.Ok || repAdd.Status != MemEvoTighten {
		t.Fatalf("expected STRICT_TIGHTENING when adding new input, got err=%v rep=%+v", err, repAdd)
	}
	if repAdd.DomainSurvivalRatio < 0.10 || len(repAdd.Warnings) > 0 {
		t.Fatalf("expected healthy DomainSurvivalRatio (>=0.10) and no W_OVERCONSTRAINED_COLLAPSE, got %+v", repAdd)
	}

	// 4. F25(b): Removing an unused legacy input referenced by no old invariant -> EQUIVALENT_NOOP (not relaxation)
	withUnused := `(module "f25_drop")
(memory bid
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (price (int 1000 50000)) (legacy_code (int 0 99)))
  (invariant (<= price 28000) "E_CAP"))`
	repDropUnused, err := EvolveMemory(withUnused, baseMem, "bid", false)
	if err != nil || !repDropUnused.Ok || repDropUnused.Status != MemEvoNoop {
		t.Fatalf("expected EQUIVALENT_NOOP when dropping unused legacy input, got err=%v rep=%+v", err, repDropUnused)
	}
	// If the old field was constrained by an old invariant, removing it must still report E_MEMORY_ILLEGAL_RELAXATION.
	withUsed := `(module "f25_drop")
(memory bid
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (price (int 1000 50000)) (legacy_code (int 0 99)))
  (invariant (<= price 28000) "E_CAP")
  (invariant (<= legacy_code 50) "E_LEG"))`
	repDropUsed, err := EvolveMemory(withUsed, baseMem, "bid", false)
	if err != nil || repDropUsed.Ok || repDropUsed.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
		t.Fatalf("expected E_MEMORY_ILLEGAL_RELAXATION when dropping constrained input, got err=%v rep=%+v", err, repDropUsed)
	}
}

func TestPhaseA_Crypto10_LinearFoldingAndDaemonSanitizeResidual(t *testing.T) {
	// 1. Subtraction form (>= (- unit_price cost_floor) min_margin) must fold constants without leaking raw 22000 / 2500.
	subSpec := `(module "sub_fold")
(rule seller_floor
  (inputs
    (unit_price (int 1000 50000))
    (cost_floor (int 5000 40000))
    (min_margin (int 0 10000)))
  (require (>= (- unit_price cost_floor) min_margin) "E_MARGIN"))`

	pkt, err := PartialEvalResidual(subSpec, "seller_floor", map[string]any{
		"cost_floor": int64(22000),
		"min_margin": int64(2500),
	})
	if err != nil {
		t.Fatalf("PartialEvalResidual: %v", err)
	}
	if strings.Contains(pkt.ResidualAlang, "22000") || strings.Contains(pkt.ResidualAlang, "2500") ||
		strings.Contains(pkt.ResidualAlir, "22000") || strings.Contains(pkt.ResidualAlir, "2500") {
		t.Fatalf("raw secret constants leaked in residual:\nALANG:\n%s\nALIR:\n%s", pkt.ResidualAlang, pkt.ResidualAlir)
	}
	if !strings.Contains(pkt.ResidualAlang, "24500") {
		t.Fatalf("expected folded threshold 24500 in ResidualAlang:\n%s", pkt.ResidualAlang)
	}

	// 2. Daemon bus receiving ResidualPacket with KeepKnown=true must scrub Known before persisting.
	pktWithSecret, err := PartialEvalResidualWithOptions(subSpec, "seller_floor", map[string]any{
		"cost_floor": int64(22000),
		"min_margin": int64(2500),
	}, PartialEvalOptions{KeepKnown: true})
	if err != nil {
		t.Fatal(err)
	}
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	busSpec := `(module "res_bus")
(rule buyer_cap (inputs (unit_price (int 1000 50000))) (require (<= unit_price 26500) "E_CAP"))
(protocol p (roles seller buyer) (step s1 (from seller) (to buyer) (msg PROPOSE (int 1000 50000))))`
	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":        busSpec,
		"protocol_name": "p",
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open failed: %+v", openResp)
	}
	var stepResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller",
		"payload":    25000,
		"residual":   pktWithSecret,
		"peer_unit":  "buyer_cap",
	}, &stepResp); st != http.StatusOK || !stepResp.Ok {
		t.Fatalf("step failed: status=%d resp=%+v", st, stepResp)
	}
	var tr a2aSessionTranscriptResponse
	if st := busGetJSON(t, srv.URL+"/v1/a2a/session/transcript?session_id="+openResp.SessionID, &tr); st != http.StatusOK || len(tr.Messages) != 1 {
		t.Fatalf("transcript failed: %+v", tr)
	}
	if tr.Messages[0].Residual == nil || len(tr.Messages[0].Residual.Known) != 0 {
		t.Fatalf("expected daemon to sanitize residual.Known before storing in transcript, got %+v", tr.Messages[0].Residual)
	}
}

func TestPhaseA_Crypto11_AncestryMaskUnconditionalOR(t *testing.T) {
	opType := RType{Kind: TyOpinion}
	// Attacker pre-populates non-zero ancestry=0x80 to try to evade sender roleBit=0x01.
	inMap := map[string]any{"b": int64(600000), "d": int64(200000), "u": int64(200000), "a": int64(500000), "ancestry": uint64(0x80)}
	outVal, mask := propagatePayloadOpinionAncestry(inMap, opType, 0x01, 0x04)
	if mask != (0x80 | 0x01 | 0x04) {
		t.Fatalf("expected ancestry mask 0x85 (pre-set | roleBit | header), got 0x%x", mask)
	}
	if om := outVal.(map[string]any); om["ancestry"] != uint64(0x85) {
		t.Fatalf("expected stamped map ancestry=0x85, got %#v", om["ancestry"])
	}

	ov := OpinionVal{B: 600000, D: 200000, U: 200000, A: 500000, Ancestry: 0x40}
	outOV, mask2 := propagatePayloadOpinionAncestry(ov, opType, 0x02, 0)
	if mask2 != 0x42 || outOV.(OpinionVal).Ancestry != 0x42 {
		t.Fatalf("expected OpinionVal ancestry=0x42, got mask=0x%x val=%+v", mask2, outOV)
	}
}

func TestPhaseA_Crypto14_NewlineSanitizeLocalBusAuthAndNonStrictRules(t *testing.T) {
	// 1. FormatHistoryCompact newline injection sanitization
	histRep := CASHistoryReport{
		Ok:       true,
		StoreDir: "store\n# FAKE",
		Entries: []CASHistoryEntry{{
			AuditIndex:      0,
			Unit:            "mem\nfake",
			Epoch:           1,
			ObjectHash:      "abcdef1234567890",
			Author:          "alice\n[#99] fake_entry",
			EvolutionStatus: "GENESIS",
			Changes:         []CASInvariantDiff{{Code: "E1", Change: "ADDED", NewExpr: "x <= 10", Note: "ok\n# INJECTED"}},
		}},
		RejectedEvents: []CASRejectedEvent{{
			Unit: "mem", Author: "bob\r\nevil", ErrorCode: "E_TEST", Classification: "BAD", Message: "line1\nline2",
		}},
	}
	compact := FormatHistoryCompact(histRep)
	for _, forbidden := range []string{"\n# FAKE", "\n[#99]", "\n# INJECTED", "\nevil", "\nline2"} {
		if strings.Contains(compact, forbidden) {
			t.Fatalf("FormatHistoryCompact leaked unsanitized newline %q:\n%s", forbidden, compact)
		}
	}

	// 2. ExecuteLocalBus must not return 401 when ALANG_DAEMON_TOKEN is set
	t.Setenv("ALANG_DAEMON_TOKEN", "prod-secret-token-xyz")
	storeDir := t.TempDir()
	spec := `(module "local_auth")
(type Quote (record (price (int 10 1000))))
(rule quote_guard (inputs (q Quote)) (require (<= (get q price) 500) "E_OVER_500"))
(protocol p (roles a b) (step s1 (from a) (to b) (msg PROPOSE Quote) (requires_rule quote_guard)))`
	st, raw, err := ExecuteLocalBus(storeDir, http.MethodPost, "/v1/a2a/session/open", map[string]any{
		"source":        spec,
		"protocol_name": "p",
	}, 0)
	if err != nil || st != http.StatusOK {
		t.Fatalf("ExecuteLocalBus failed when ALANG_DAEMON_TOKEN set: err=%v status=%d raw=%s", err, st, string(raw))
	}
	var openResp a2aSessionOpenResponse
	_ = json.Unmarshal(raw, &openResp)

	// 3. Non-strict mode must still enforce requires_rule (including single-record auto-binding from payload and E_PROTOCOL_RULE_MISSING on missing input).
	stBad, rawBad, _ := ExecuteLocalBus(storeDir, http.MethodPost, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "a",
		"payload":    map[string]any{"price": 900}, // Exceeds 500; must be rejected by quote_guard
	}, 0)
	var stepBad a2aSessionStepResponse
	_ = json.Unmarshal(rawBad, &stepBad)
	if stBad != http.StatusConflict || stepBad.Code != "E_PROTOCOL_RULE_VIOLATED" {
		t.Fatalf("expected non-strict requires_rule on record payload to return 409 E_PROTOCOL_RULE_VIOLATED, got status=%d resp=%+v", stBad, stepBad)
	}
	stMiss, rawMiss, _ := ExecuteLocalBus(storeDir, http.MethodPost, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "a",
	}, 0)
	var stepMiss a2aSessionStepResponse
	_ = json.Unmarshal(rawMiss, &stepMiss)
	if stMiss != http.StatusConflict || stepMiss.Code != "E_PROTOCOL_RULE_MISSING" {
		t.Fatalf("expected non-strict missing rule input to return 409 E_PROTOCOL_RULE_MISSING, got status=%d resp=%+v", stMiss, stepMiss)
	}
}

func TestPhaseA_R2Crypto1_And_R2Crypto4_CASConcurrencySourceIntegrityAndAtomicAudit(t *testing.T) {
	storeDir := t.TempDir()
	s1, err := OpenCASStore(storeDir)
	if err != nil {
		t.Fatal(err)
	}
	s2, err := OpenCASStore(storeDir)
	if err != nil {
		t.Fatal(err)
	}

	e1 := `(module "conc_pol")
(memory cap_mem
  (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (price (int 100 20000)))
  (invariant (<= price 8000) "E_CAP"))`
	rec1, err := s1.CommitModule(e1, false, "p1", "")
	if err != nil || !rec1.Ok {
		t.Fatalf("commit e1 failed: %v %+v", err, rec1)
	}

	// Concurrent tightening and illegal relaxation commits through a second independent handle (simulating another process).
	e2Tight := `(module "conc_pol")
(memory cap_mem
  (epoch 2) (parent_hash "e1") (evolution tighten)
  (inputs (price (int 100 20000)))
  (invariant (<= price 6000) "E_CAP"))`
	e2Relax := `(module "conc_pol")
(memory cap_mem
  (epoch 2) (parent_hash "e1") (evolution tighten)
  (inputs (price (int 100 20000)))
  (invariant (<= price 12000) "E_CAP"))`

	var wg sync.WaitGroup
	var tightRec, relaxRec CASCommitReceipt
	var tightErr, relaxErr error
	wg.Add(2)
	go func() {
		defer wg.Done()
		tightRec, tightErr = s2.CommitModule(e2Tight, false, "p2", "")
	}()
	go func() {
		defer wg.Done()
		relaxRec, relaxErr = s1.CommitModule(e2Relax, false, "p1-rogue", "")
	}()
	wg.Wait()
	if tightErr != nil || !tightRec.Ok || tightRec.AuditIndex != 1 {
		t.Fatalf("expected cross-handle tight commit to succeed at AuditIndex=1, got err=%v rec=%+v", tightErr, tightRec)
	}
	if relaxErr != nil || relaxRec.Ok {
		t.Fatalf("expected cross-handle relax commit to be rejected, got err=%v rec=%+v", relaxErr, relaxRec)
	}

	// SnapshotAudit atomic consistency
	leaves, root := s1.SnapshotAudit()
	st, err := s1.Status()
	if err != nil || !st.IntegrityOk || st.TreeSize != 2 || len(leaves) < 1 || root == "" {
		t.Fatalf("expected healthy cross-process status: err=%v st=%+v", err, st)
	}

	// R2-CRYPTO-4: Tampering sources/<hash>.alang must trigger E_CAS_SOURCE_TAMPERED in GetSource and Status().IntegrityOk == false.
	tamperPath := s1.sourcePath(tightRec.ObjectHash)
	origBytes, err := os.ReadFile(tamperPath)
	if err != nil {
		t.Fatal(err)
	}
	tamperedBytes := bytes.ReplaceAll(origBytes, []byte("6000"), []byte("19000"))
	if err := os.WriteFile(tamperPath, tamperedBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := s1.GetSource(tightRec.ObjectHash); err == nil || !strings.Contains(err.Error(), "E_CAS_SOURCE_TAMPERED") {
		t.Fatalf("expected E_CAS_SOURCE_TAMPERED from GetSource, got %v", err)
	}
	// Even if .sha256 sidecar is deleted, ALBC recomputed hash must still catch tampering.
	_ = os.Remove(s1.sourceHashPath(tightRec.ObjectHash))
	if _, err := s1.GetSource(tightRec.ObjectHash); err == nil || !strings.Contains(err.Error(), "E_CAS_SOURCE_TAMPERED") {
		t.Fatalf("expected E_CAS_SOURCE_TAMPERED even without .sha256 sidecar, got %v", err)
	}
	stTampered, err := s1.Status()
	if err != nil || stTampered.IntegrityOk {
		t.Fatalf("expected Status().IntegrityOk == false after source tampering, got err=%v st=%+v", err, stTampered)
	}

	// R2-CRYPTO-1: Duplicate AuditIndex entries must be detected by loadAuditLogLocked / Status.
	_ = os.WriteFile(tamperPath, origBytes, 0o644)
	f, err := os.OpenFile(s1.auditLogPath(), os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		t.Fatal(err)
	}
	dupLeaf, _ := json.Marshal(AuditLeaf{Index: 1, Kind: "memory_evolve", Module: "conc_pol", ObjectHash: tightRec.ObjectHash, Author: "fork"})
	_, _ = f.Write(append(dupLeaf, '\n'))
	_ = f.Close()
	if _, err := OpenCASStore(storeDir); err == nil {
		t.Fatalf("expected OpenCASStore to reject duplicate leaf.Index in audit/log.jsonl")
	}
	stDup, err := s1.Status()
	if err != nil || stDup.IntegrityOk {
		t.Fatalf("expected Status().IntegrityOk == false on duplicate audit index, got err=%v st=%+v", err, stDup)
	}
}

func TestPhaseA_R2Crypto2_AtomicDirLockOwnerTokenAndSaveErrorPropagation(t *testing.T) {
	// 1. Deterministic stale-lock cascade test: after Holder A expires and B takes over, A's exit must not delete B's live lock (C must wait for B).
	prevStale := localBusLockStaleAge
	localBusLockStaleAge = 500 * time.Millisecond
	defer func() { localBusLockStaleAge = prevStale }()

	storeDir := t.TempDir()
	lockDir := filepath.Join(storeDir, "bus", ".lock")

	aEntered := make(chan struct{})
	bEntered := make(chan struct{})
	aCanExit := make(chan struct{})
	bCanExit := make(chan struct{})
	var cEnteredWhileBHeld atomic.Bool

	go func() {
		_ = withLocalBusLock(storeDir, func() error {
			close(aEntered)
			<-aCanExit
			return nil
		})
	}()
	<-aEntered
	// Backdate A's owner.json timestamp past staleAge.
	oldTime := time.Now().Add(-2 * time.Second)
	_ = os.Chtimes(filepath.Join(lockDir, "owner.json"), oldTime, oldTime)
	_ = os.Chtimes(lockDir, oldTime, oldTime)

	bDone := make(chan struct{})
	go func() {
		defer close(bDone)
		_ = withLocalBusLock(storeDir, func() error {
			close(bEntered)
			<-bCanExit
			return nil
		})
	}()
	<-bEntered
	// A exits; old implementation called defer os.RemoveAll(lockDir) and mistakenly deleted B's live lock.
	close(aCanExit)
	time.Sleep(40 * time.Millisecond)

	// Attempt to start C: C must not acquire the lock while B still holds it.
	cDone := make(chan struct{})
	go func() {
		defer close(cDone)
		_ = withLocalBusLock(storeDir, func() error {
			select {
			case <-bCanExit:
				// B is ready to release; proceed normally.
			default:
				cEnteredWhileBHeld.Store(true)
			}
			return nil
		})
	}()
	time.Sleep(50 * time.Millisecond)
	close(bCanExit)
	<-bDone
	<-cDone
	if cEnteredWhileBHeld.Load() {
		t.Fatalf("holder A's defer deleted holder B's live lock, allowing C to enter concurrently!")
	}

	// 2. saveSessionLocked write failure must not be swallowed: return HTTP 500 E_SESSION_PERSIST_FAILED and roll back in-memory state and FencingToken.
	d2, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	srv := httptest.NewServer(d2.Handler())
	defer srv.Close()
	spec := `(module "persist_fail")
(protocol p (roles a b) (step s1 (from a) (to b) (msg PROPOSE (int 1 100))))`
	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":        spec,
		"protocol_name": "p",
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open failed: %+v", openResp)
	}
	// Replace session file path with a directory of the same name to force os.Rename failure.
	sessPath := d2.sessionFilePath(openResp.SessionID)
	_ = os.Remove(sessPath)
	if err := os.MkdirAll(sessPath, 0o755); err != nil {
		t.Fatal(err)
	}
	var failStep a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "a",
		"payload":    42,
	}, &failStep); st != http.StatusInternalServerError || failStep.Code != "E_SESSION_PERSIST_FAILED" {
		t.Fatalf("expected 500 E_SESSION_PERSIST_FAILED on persist failure, got status=%d resp=%+v", st, failStep)
	}
	// Confirm session state was rolled back (turn_count == 0).
	var tr a2aSessionTranscriptResponse
	if st := busGetJSON(t, srv.URL+"/v1/a2a/session/transcript?session_id="+openResp.SessionID, &tr); st != http.StatusOK || tr.TotalTurns != 0 {
		t.Fatalf("expected session state rollback to turn 0 after persist error, got %+v", tr)
	}
}

func TestPhaseA_R2Crypto3_ResidualWorldHashCoversAlangAndVerified(t *testing.T) {
	sellerSrc := `(module "wh_s")
(rule s_rule (inputs (price (int 100 20000)) (cost (int 100 20000)))
  (require (>= price (+ cost 1500)) "E_FLOOR"))`
	buyerSrc := `(module "wh_b")
(rule b_rule (inputs (price (int 100 20000)))
  (require (<= price 12000) "E_CAP"))`

	pkt, err := PartialEvalResidual(sellerSrc, "s_rule", map[string]any{"cost": int64(6900)})
	if err != nil {
		t.Fatal(err)
	}
	// Tamper ResidualAlang (8400 -> 100) while keeping old ResidualAlir and WorldHash.
	tampered := pkt
	tampered.ResidualAlang = strings.ReplaceAll(pkt.ResidualAlang, "8400", "100")

	if _, err := SolveResidualA2A(buyerSrc, "b_rule", tampered, map[string]string{"price": "minimize"}); err == nil || !strings.Contains(err.Error(), "E_RESIDUAL_HASH_MISMATCH") {
		t.Fatalf("expected E_RESIDUAL_HASH_MISMATCH on tampered ResidualAlang, got %v", err)
	}
	// Stripping WorldHash must still be caught by ALANG/ALIR divergence check.
	stripped := tampered
	stripped.WorldHash = ""
	if _, err := SolveResidualA2A(buyerSrc, "b_rule", stripped, nil); err == nil {
		t.Fatalf("expected tampered residual with stripped WorldHash to be rejected")
	}

	// Farkas verifier must also reject tampered residuals.
	fp, ok := ExtractFarkasProof("t", []LinearConstraint{
		{Label: "c1", Coeffs: map[string]int64{"price": 1}, RHS: 100},
		{Label: "c2", Coeffs: map[string]int64{"price": -1}, RHS: -200},
	})
	if !ok || fp == nil {
		t.Fatal("ExtractFarkasProof failed")
	}
	if err := ValidateFarkasConstraintsAgainstStep(ProgramAst{}, ProtoNode{}, false, &tampered, nil, *fp); err == nil {
		t.Fatalf("expected ValidateFarkasConstraintsAgainstStep to reject tampered residual")
	}
}

func TestPhaseA_R2Crypto5bc_And_R2Surf4_MerkleFarkasCapToken(t *testing.T) {
	// 1. R2-CRYPTO-5(b): VerifyMerkleConsistency(0 -> 5) must reject emptyRoot as NewRoot.
	empty := merkleEmptyRoot()
	emptyHex := hex.EncodeToString(empty[:])
	if VerifyMerkleConsistency(MerkleConsistencyProof{
		OldSize: 0,
		NewSize: 5,
		OldRoot: emptyHex,
		NewRoot: emptyHex,
	}) {
		t.Fatalf("VerifyMerkleConsistency(0 -> 5) must reject emptyRoot as NewRoot")
	}
	// 0 -> 0 with emptyRoot remains valid.
	if !VerifyMerkleConsistency(MerkleConsistencyProof{
		OldSize: 0,
		NewSize: 0,
		OldRoot: emptyHex,
		NewRoot: emptyHex,
	}) {
		t.Fatalf("VerifyMerkleConsistency(0 -> 0) with emptyRoot should succeed")
	}

	// 2. R2-CRYPTO-5(c): Oversized big.Int multipliers must be rejected immediately (CPU/RAM DoS protection).
	hugeMul := "1" + strings.Repeat("0", 500)
	hugeFP := FarkasProof{
		Theorem:   "dos",
		Variables: []string{"x"},
		Constraints: []LinearConstraint{
			{Label: "a", Coeffs: map[string]int64{"x": 1}, RHS: 0},
			{Label: "b", Coeffs: map[string]int64{"x": -1}, RHS: -1},
		},
		Multipliers:      []string{hugeMul, hugeMul},
		ContradictionRHS: "-" + hugeMul,
	}
	if err := VerifyFarkasProof(hugeFP); err == nil {
		t.Fatalf("expected VerifyFarkasProof to reject oversized 500-digit multiplier")
	}

	// 3. R2-SURF-4: Negative ExpiresUnixMicro must be rejected by VerifyCapabilityToken.
	_, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	negTok, err := SignCapabilityToken(CapabilityToken{
		PrincipalKind:    "human",
		PrincipalID:      "u1",
		AllowedGates:     []string{"g1"},
		FencingToken:     1,
		ExpiresUnixMicro: -100,
	}, privHex)
	if err != nil {
		t.Fatal(err)
	}
	if err := VerifyCapabilityToken(negTok, "human", "g1", ""); err == nil || !strings.Contains(err.Error(), "E_EXPIRED_CAPABILITY") {
		t.Fatalf("expected E_EXPIRED_CAPABILITY for negative ExpiresUnixMicro, got %v", err)
	}
}

func TestPhaseA_Func_F2_F19_F22_F23_F24(t *testing.T) {
	// ---- F2: Propagate BaseDir to EvolveMemory / MergeMemoriesSemilattice / PartialEvalResidual / SolveResidualA2A ----
	impDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(impDir, "types.alang"), []byte(`(module "t")(type Money (int 100 50000))`), 0o644); err != nil {
		t.Fatal(err)
	}
	oldImp := `(module "m")(import "types.alang")
(memory m (epoch 1) (parent_hash "g") (evolution tighten) (inputs (p Money)) (invariant (<= p 20000) "E_CAP"))`
	newImp := `(module "m")(import "types.alang")
(memory m (epoch 2) (parent_hash "e1") (evolution tighten) (inputs (p Money)) (invariant (<= p 15000) "E_CAP"))`
	if rep, err := EvolveMemoryWithBaseDir(oldImp, impDir, newImp, impDir, "m", false); err != nil || !rep.Ok || rep.Status != MemEvoTighten {
		t.Fatalf("F2 EvolveMemoryWithBaseDir failed: err=%v rep=%+v", err, rep)
	}
	if repM, err := MergeMemoriesSemilatticeWithBaseDir(oldImp, impDir, newImp, impDir, "m"); err != nil || !repM.Ok {
		t.Fatalf("F2 MergeMemoriesSemilatticeWithBaseDir failed: err=%v rep=%+v", err, repM)
	}
	peImp := `(module "s")(import "types.alang")
(rule s (inputs (p Money) (cost Money)) (require (>= p (+ cost 1000)) "E_MIN"))`
	pktImp, err := PartialEvalResidualWithOptions(peImp, "s", map[string]any{"cost": int64(5000)}, PartialEvalOptions{BaseDir: impDir})
	if err != nil {
		t.Fatalf("F2 PartialEvalResidualWithOptions(BaseDir) failed: %v", err)
	}
	peerImp := `(module "b")(import "types.alang")
(rule b (inputs (p Money) (secret_cap Money)) (require (<= p secret_cap) "E_BUDGET"))`
	solImp, err := SolveResidualA2AWithBaseDir(peerImp, impDir, "b", map[string]any{"secret_cap": int64(9000)}, pktImp, map[string]string{"p": "minimize"}, nil)
	if err != nil || !solImp.Ok || solImp.Witness["p"] != int64(6000) {
		t.Fatalf("F2 SolveResidualA2AWithBaseDir failed: err=%v sol=%+v", err, solImp)
	}

	// ---- F24: PublicProposal excludes caller's private secret_cap while preserving public quote p ----
	if _, leaked := solImp.PublicProposal["secret_cap"]; leaked {
		t.Fatalf("F24 PublicProposal leaked private peerKnown key secret_cap: %+v", solImp.PublicProposal)
	}
	if solImp.PublicProposal["p"] != int64(6000) {
		t.Fatalf("F24 expected PublicProposal[p]=6000, got %+v", solImp.PublicProposal)
	}

	// ---- F19: World Lens --compact includes FACTS/RELATIONS/HANDOFF entities and omits empty EPISTEMIC_LENS ----
	worldSpec := `(module "w_f19")
(world site
  (epoch 1) (parent "e0")
  (entity site_lead (kind Role) (attr shift "day"))
  (entity crane_b (kind Equipment) (attr status "locked_out"))
  (fact owner_cap "Owner reserve cap 26500" (keywords "26500"))
  (rel Supervises site_lead crane_b (note "Confirm lockout tag"))
  (lens crane_b (blind_to owner_cap))
  (handoff h1 (goal "Maintain lockout") (must_keep crane_b.status "locked_out")))`
	wComp := Compile(worldSpec, CompileOptions{Z3: false, Strict: true})
	if !wComp.Ok {
		t.Fatalf("world compile failed: %+v", wComp.Diagnostics)
	}
	card := FormatWorldLens(wComp.Ast.Worlds[0], "site_lead", true)
	for _, want := range []string{"FACTS:", "owner_cap: Owner reserve cap 26500", "RELATIONS:", "Supervises: site_lead -> crane_b", "crane_b(Equipment): status=locked_out"} {
		if !strings.Contains(card, want) {
			t.Fatalf("F19 FormatWorldLens compact missing %q:\n%s", want, card)
		}
	}
	if strings.Contains(card, "EPISTEMIC_LENS:") {
		t.Fatalf("F19 FormatWorldLens emitted empty EPISTEMIC_LENS section for site_lead:\n%s", card)
	}

	// ---- F19 + F22 + F23: Bus Inbox schema/fencing/hash + E_INVALID_PERFORMATIVE + CAS history World diff & E_SYNTAX filter ----
	storeDir := t.TempDir()
	st, err := OpenCASStore(storeDir)
	if err != nil {
		t.Fatal(err)
	}
	// F23: Pure E_SYNTAX typos must not be appended to audit/rejected.jsonl.
	badSyntaxRec, err := st.CommitModule(`(module "bad"`, false, "dev", "")
	if err != nil || badSyntaxRec.Ok {
		t.Fatalf("expected syntax failure, got %v %+v", err, badSyntaxRec)
	}
	hist0, _ := st.HistoryDiff("")
	if len(hist0.RejectedEvents) != 0 {
		t.Fatalf("F23 expected pure E_SYNTAX typo not to pollute audit/rejected.jsonl, got %+v", hist0.RejectedEvents)
	}

	// Commit Epoch 1 and Epoch 2 containing protocol + world.
	fullE1 := `(module "site_full")
(type Bid (record (price (int 100 50000))))
(protocol deal (roles buyer seller) (step s1 (from buyer) (to seller) (msg PROPOSE Bid)))
(world site
  (epoch 1) (parent "e0")
  (entity crane_b (kind Equipment) (attr status "locked_out"))
  (thread repair (status active) (must_resolve_by 3))
  (forbid "Do not start crane" "E_CRANE" (keywords "start_crane")))`
	fullE2 := `(module "site_full")
(type Bid (record (price (int 100 50000))))
(protocol deal (roles buyer seller) (step s1 (from buyer) (to seller) (msg PROPOSE Bid)))
(world site
  (epoch 2) (parent "e1")
  (entity crane_b (kind Equipment) (attr status "repaired"))
  (thread repair (status resolved) (must_resolve_by 3))
  (forbid "Do not start crane" "E_CRANE" (keywords "start_crane")))`
	if r1, err := st.CommitModule(fullE1, false, "day", ""); err != nil || !r1.Ok {
		t.Fatalf("commit fullE1: %v %+v", err, r1)
	}
	if r2, err := st.CommitModule(fullE2, true, "night", ""); err != nil || !r2.Ok {
		t.Fatalf("commit fullE2: %v %+v", err, r2)
	}
	histW, err := st.HistoryDiff("")
	if err != nil {
		t.Fatal(err)
	}
	histCompact := FormatHistoryCompact(histW)
	if !strings.Contains(histCompact, "WORLD_GENESIS") || !strings.Contains(histCompact, "WORLD_EVOLVED") || !strings.Contains(histCompact, "attr:crane_b.status") || !strings.Contains(histCompact, "thread:repair") {
		t.Fatalf("F23 expected World evolution diff in cas history:\n%s", histCompact)
	}

	// Open Bus session -> verify cas status --compact includes @protocol and @bus, and inbox includes protocol_hash/next_fencing_by_role/next_step_schema.
	d, err := NewOmegaDaemon(storeDir)
	if err != nil {
		t.Fatal(err)
	}
	srv := httptest.NewServer(d.Handler())
	defer srv.Close()
	var openBus a2aSessionOpenResponse
	if code := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              fullE1,
		"protocol_name":       "deal",
		"require_signed_al2a": true,
	}, &openBus); code != http.StatusOK || !openBus.Ok {
		t.Fatalf("open bus failed: %+v", openBus)
	}

	compactStatus, err := st.CompactStatus()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(compactStatus, "@protocol deal roles=[buyer,seller]") || !strings.Contains(compactStatus, "@bus "+openBus.SessionID) {
		t.Fatalf("F19 expected @protocol and @bus in CompactStatus:\n%s", compactStatus)
	}

	var inbox a2aSessionInboxResponse
	if code := busGetJSON(t, srv.URL+"/v1/a2a/session/inbox?session_id="+openBus.SessionID+"&role=buyer", &inbox); code != http.StatusOK || !inbox.Ok {
		t.Fatalf("inbox failed: %+v", inbox)
	}
	if inbox.ProtocolHash != openBus.ProtocolHash || inbox.NextFencingByRole["buyer"] != 1 || inbox.NextStepSchema == nil || inbox.NextStepSchema["step_id"] != "s1" {
		t.Fatalf("F19 inbox missing protocol_hash / next_fencing_by_role / next_step_schema: %+v", inbox)
	}

	// F22: E_INVALID_PERFORMATIVE must list valid performatives.
	var badPerf a2aSessionStepResponse
	if code := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":   openBus.SessionID,
		"role":         "buyer",
		"performative": "COUNTER",
	}, &badPerf); code != http.StatusBadRequest || badPerf.Code != "E_INVALID_PERFORMATIVE" || !strings.Contains(badPerf.Error, "PROPOSE") || !strings.Contains(badPerf.Error, "COMMIT_RECEIPT") {
		t.Fatalf("F22 expected E_INVALID_PERFORMATIVE to list valid performatives, got status=%d resp=%+v", code, badPerf)
	}

	// Keep ed25519 and fmt imports referenced even if tests are trimmed later.
	_ = ed25519.PublicKeySize
	_ = fmt.Sprintf("%s", openBus.SessionID)
}
