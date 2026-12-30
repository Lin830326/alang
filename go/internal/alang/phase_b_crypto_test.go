package alang

import (
	"crypto/ed25519"
	"encoding/hex"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

func mustPrivKeyFromHex(t *testing.T, privHex string) ed25519.PrivateKey {
	t.Helper()
	raw, err := hex.DecodeString(privHex)
	if err != nil || len(raw) != ed25519.PrivateKeySize {
		t.Fatalf("invalid ed25519 priv hex: err=%v len=%d", err, len(raw))
	}
	return ed25519.PrivateKey(raw)
}

// ============================================================================
// R1 (R2-CORE-2, R2-CORE-3): Collision-Free Structured Keys in Farkas & EvolveMemory
// ============================================================================

func TestPhaseB_R1_CollisionFreeFarkasAndMemoryEvolution(t *testing.T) {
	// 1. R2-CORE-2: q__price (top-level scalar) MUST NEVER collide with (get q price) in Farkas dual proofs
	validTransformSpec := `(module "r1_farkas_keys")
(type Quote (record (price (int 0 100))))
(transform check_quote
  (inputs (q Quote) (q__price (int 0 500)))
  (outputs (res (int 0 200)))
  (emit res (+ (get q price) 10))
  (ensures (<= res 110) "E_RES_CAP"))`

	resValid := Compile(validTransformSpec, CompileOptions{Z3: false, Strict: false})
	if !resValid.Ok {
		t.Fatalf("compile validTransformSpec failed: %+v", resValid.Diagnostics)
	}
	fps := ExtractUnitFarkasProofs(resValid.Ast, "check_quote")
	if len(fps) == 0 {
		t.Fatalf("expected non-empty Farkas proofs for check_quote")
	}
	sawStructuredField := false
	for _, fp := range fps {
		if err := VerifyFarkasProof(fp); err != nil {
			t.Fatalf("VerifyFarkasProof(%s) failed: %v", fp.Theorem, err)
		}
		if err := ValidateFarkasProofAgainstAst(resValid.Ast, "check_quote", fp); err != nil {
			t.Fatalf("ValidateFarkasProofAgainstAst(%s) failed: %v", fp.Theorem, err)
		}
		for _, v := range fp.Variables {
			if v == "f:u:q.price" {
				sawStructuredField = true
			}
			if v == "q__price" {
				t.Fatalf("legacy ambiguous variable key %q leaked into Farkas proof %+v", v, fp)
			}
		}
	}
	if !sawStructuredField {
		t.Fatalf("expected structured field key f:u:q.price in Farkas proofs, got %+v", fps)
	}

	// Broken transform: q.price in [0, 500], q__price in [0, 100], ensures (<= res 110) where res = (get q price) + 10.
	// If q__price collided with (get q price), Farkas would falsely think q.price <= 100 and "prove" res <= 110!
	brokenTransformSpec := `(module "r1_farkas_collision_attack")
(type Quote (record (price (int 0 500))))
(transform hijack_quote
  (inputs (q Quote) (q__price (int 0 100)))
  (outputs (res (int 0 600)))
  (emit res (+ (get q price) 10))
  (ensures (<= res 110) "E_RES_CAP"))`

	resBroken := Compile(brokenTransformSpec, CompileOptions{Z3: false, Strict: false})
	if !resBroken.Ok {
		t.Fatalf("compile brokenTransformSpec (Z3=false) failed: %+v", resBroken.Diagnostics)
	}
	hijack := reproveUnit(resBroken.Ast, "hijack_quote")
	if len(hijack.unproven()) == 0 {
		t.Fatalf("expected broken hijack_quote ensures obligation to remain unproven (q__price must not hijack q.price), got proven=%+v", hijack.farkas)
	}
	for _, fp := range hijack.farkas {
		if strings.HasPrefix(fp.Theorem, "ensures:") {
			t.Fatalf("hijack_quote falsely proved broken ensures theorem %s via key collision!", fp.Theorem)
		}
	}

	// 2. R2-CORE-3: EvolveMemory & CAS anti-relaxation MUST NOT confuse q__price with (get q price)
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available in PATH")
	}
	memV1 := `(module "r1_mem_keys")
(type Quote (record (price (int 0 1000))))
(memory pricing_guard
  (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (q Quote) (q__price (int 0 1000)))
  (invariant (<= (get q price) 500) "E_Q_PRICE_CAP"))`

	// Attack: drop constraint on (get q price) and place it on scalar q__price instead!
	memHijack := `(module "r1_mem_keys")
(type Quote (record (price (int 0 1000))))
(memory pricing_guard
  (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (q Quote) (q__price (int 0 1000)))
  (invariant (<= q__price 500) "E_Q_PRICE_CAP"))`

	evoAttack, err := EvolveMemory(memV1, memHijack, "pricing_guard", false)
	if err != nil {
		t.Fatalf("EvolveMemory attack returned unexpected error: %v", err)
	}
	if evoAttack.Ok || evoAttack.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
		t.Fatalf("expected E_MEMORY_ILLEGAL_RELAXATION when substituting q__price for (get q price), got %+v", evoAttack)
	}

	// CAS store must also reject the collision attack
	store, err := OpenCASStore(t.TempDir())
	if err != nil {
		t.Fatalf("OpenCASStore: %v", err)
	}
	if rec1, err := store.CommitModule(memV1, false, "tester", ""); err != nil || !rec1.Ok {
		t.Fatalf("commit v1 failed: %+v %v", rec1, err)
	}
	recAttack, err := store.CommitModule(memHijack, false, "tester", "")
	if err != nil || recAttack.Ok || recAttack.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
		t.Fatalf("expected CAS E_MEMORY_ILLEGAL_RELAXATION on q__price substitution, got %+v %v", recAttack, err)
	}

	// Legitimate tightening on (get q price) while q__price coexists must pass cleanly
	memTight := `(module "r1_mem_keys")
(type Quote (record (price (int 0 1000))))
(memory pricing_guard
  (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (q Quote) (q__price (int 0 1000)))
  (invariant (<= (get q price) 400) "E_Q_PRICE_CAP"))`

	evoTight, err := EvolveMemory(memV1, memTight, "pricing_guard", false)
	if err != nil {
		t.Fatalf("EvolveMemory tight failed: %v", err)
	}
	if !evoTight.Ok || evoTight.Status != MemEvoTighten {
		t.Fatalf("expected legitimate tightening to succeed, got %+v", evoTight)
	}
}

// ============================================================================
// R6 (CRYPTO-1): Safe Scale Evolution & Cross-Domain Type Rejection
// ============================================================================

func TestPhaseB_R6_SafeScaleEvolutionAndTypeIncompatibility(t *testing.T) {
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available in PATH")
	}

	// 1. Cross-domain type changes MUST be rejected with E_MEMORY_TYPE_INCOMPATIBLE
	incompatCases := []struct {
		name   string
		oldSrc string
		newSrc string
	}{
		{
			name: "date_to_int",
			oldSrc: `(module "r6")
(memory m (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (d date))
  (invariant (>= d (date "2026-01-01")) "E_D"))`,
			newSrc: `(module "r6")
(memory m (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (d (int 0 100000)))
  (invariant (>= d 1000) "E_D"))`,
		},
		{
			name: "int_to_date",
			oldSrc: `(module "r6")
(memory m (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (d (int 0 100000)))
  (invariant (>= d 1000) "E_D"))`,
			newSrc: `(module "r6")
(memory m (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (d date))
  (invariant (>= d (date "2026-01-01")) "E_D"))`,
		},
		{
			name: "date_to_decimal",
			oldSrc: `(module "r6")
(memory m (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (d date))
  (invariant (>= d (date "2026-01-01")) "E_D"))`,
			newSrc: `(module "r6")
(memory m (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (d (decimal 0.00 100000.00 2)))
  (invariant (>= d 1000.00) "E_D"))`,
		},
		{
			name: "bool_to_int",
			oldSrc: `(module "r6")
(memory m (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (flag bool))
  (invariant (= flag true) "E_F"))`,
			newSrc: `(module "r6")
(memory m (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (flag (int 0 1)))
  (invariant (= flag 1) "E_F"))`,
		},
		{
			name: "enum_to_int",
			oldSrc: `(module "r6")
(memory m (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (tier (enum "A" "B")))
  (invariant (= tier "A") "E_T"))`,
			newSrc: `(module "r6")
(memory m (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (tier (int 0 10)))
  (invariant (= tier 0) "E_T"))`,
		},
		{
			name: "str_to_int",
			oldSrc: `(module "r6")
(memory m (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (code (str 1 10)))
  (invariant (= code "OK") "E_C"))`,
			newSrc: `(module "r6")
(memory m (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (code (int 0 100)))
  (invariant (= code 1) "E_C"))`,
		},
	}

	for _, tc := range incompatCases {
		t.Run("incompat_"+tc.name, func(t *testing.T) {
			rep, err := EvolveMemory(tc.oldSrc, tc.newSrc, "m", false)
			if err != nil {
				t.Fatalf("EvolveMemory returned error: %v", err)
			}
			if rep.Ok || rep.Status != MemEvoTypeIncompatible || rep.ErrorCode != "E_MEMORY_TYPE_INCOMPATIBLE" {
				t.Fatalf("expected E_MEMORY_TYPE_INCOMPATIBLE for %s, got %+v", tc.name, rep)
			}
			// Verify CAS store also blocks with E_MEMORY_TYPE_INCOMPATIBLE
			st, err := OpenCASStore(t.TempDir())
			if err != nil {
				t.Fatal(err)
			}
			if r1, err := st.CommitModule(tc.oldSrc, false, "a", ""); err != nil || !r1.Ok {
				t.Fatalf("v1 commit failed: %+v %v", r1, err)
			}
			r2, err := st.CommitModule(tc.newSrc, false, "a", "")
			if err != nil || r2.Ok || r2.ErrorCode != "E_MEMORY_TYPE_INCOMPATIBLE" {
				t.Fatalf("expected CAS E_MEMORY_TYPE_INCOMPATIBLE for %s, got %+v %v", tc.name, r2, err)
			}
		})
	}

	// 2. Silent scale-mismatch relaxation attacks MUST be 100% blocked
	decS2Cap100 := `(module "r6_scale")
(memory cap_mem (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (price (decimal 0.00 10000.00 2)))
  (invariant (<= price 100.00) "E_CAP"))`

	// Attack A: 100.00 (scale 2, raw 10000) -> 1000.0 (scale 1, raw 10000) => 10x silent relaxation!
	decS1Cap1000 := `(module "r6_scale")
(memory cap_mem (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (price (decimal 0.0 10000.0 1)))
  (invariant (<= price 1000.0) "E_CAP"))`

	if rep, err := EvolveMemory(decS2Cap100, decS1Cap1000, "cap_mem", false); err != nil || rep.Ok || rep.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
		t.Fatalf("expected 10x scale-down silent relaxation to be blocked, got rep=%+v err=%v", rep, err)
	}

	// Attack B: 1.0000 (scale 4, raw 10000) -> 100.00 (scale 2, raw 10000) => 100x silent relaxation!
	decS4Cap1 := `(module "r6_scale")
(memory cap_mem (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (price (decimal 0.0000 10000.0000 4)))
  (invariant (<= price 1.0000) "E_CAP"))`
	decS2Cap100v2 := `(module "r6_scale")
(memory cap_mem (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (price (decimal 0.00 10000.00 2)))
  (invariant (<= price 100.00) "E_CAP"))`
	if rep, err := EvolveMemory(decS4Cap1, decS2Cap100v2, "cap_mem", false); err != nil || rep.Ok || rep.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
		t.Fatalf("expected 100x scale-down silent relaxation to be blocked, got rep=%+v err=%v", rep, err)
	}

	// Attack C: decimal 100.00 (raw 10000) -> int 10000 (100x relaxation via int cast!)
	intCap10000 := `(module "r6_scale")
(memory cap_mem (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (price (int 0 10000)))
  (invariant (<= price 10000) "E_CAP"))`
	if rep, err := EvolveMemory(decS2Cap100, intCap10000, "cap_mem", false); err != nil || rep.Ok || rep.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
		t.Fatalf("expected decimal->int raw-value spoof to be blocked, got rep=%+v err=%v", rep, err)
	}

	// Attack D: scale 2 -> 4 with +0.0001 micro-relaxation (100.00 -> 100.0001)
	decS4Cap100Tiny := `(module "r6_scale")
(memory cap_mem (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (price (decimal 0.0000 10000.0000 4)))
  (invariant (<= price 100.0001) "E_CAP"))`
	if rep, err := EvolveMemory(decS2Cap100, decS4Cap100Tiny, "cap_mem", false); err != nil || rep.Ok || rep.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
		t.Fatalf("expected scale 2->4 micro-relaxation 100.00->100.0001 to be blocked, got rep=%+v err=%v", rep, err)
	}

	// 3. DX Preservation: Legitimate scale 2 -> 4 upgrade (100.00 -> 100.0000 NOOP, 100.00 -> 50.0000 TIGHTEN)
	decS4Cap100Exact := `(module "r6_scale")
(memory cap_mem (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (price (decimal 0.0000 10000.0000 4)))
  (invariant (<= price 100.0000) "E_CAP"))`
	repNoop, err := EvolveMemory(decS2Cap100, decS4Cap100Exact, "cap_mem", false)
	if err != nil || !repNoop.Ok || repNoop.Status != MemEvoNoop {
		t.Fatalf("expected scale 2->4 exact upgrade 100.00->100.0000 to pass as EQUIVALENT_NOOP, got rep=%+v err=%v", repNoop, err)
	}

	decS4Cap50Tight := `(module "r6_scale")
(memory cap_mem (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (price (decimal 0.0000 10000.0000 4)))
  (invariant (<= price 50.0000) "E_CAP"))`
	repTight, err := EvolveMemory(decS2Cap100, decS4Cap50Tight, "cap_mem", false)
	if err != nil || !repTight.Ok || repTight.Status != MemEvoTighten {
		t.Fatalf("expected scale 2->4 genuine tightening 100.00->50.0000 to pass as STRICT_TIGHTENING, got rep=%+v err=%v", repTight, err)
	}

	// 4. DX Preservation: int -> decimal precision upgrade (50 -> 50.00 NOOP, 50 -> 40.00 TIGHTEN)
	intCap50 := `(module "r6_int_dec")
(memory amt_mem (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (amt (int 0 100)))
  (invariant (<= amt 50) "E_AMT"))`
	decCap50 := `(module "r6_int_dec")
(memory amt_mem (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (amt (decimal 0.00 100.00 2)))
  (invariant (<= amt 50.00) "E_AMT"))`
	if rep, err := EvolveMemory(intCap50, decCap50, "amt_mem", false); err != nil || !rep.Ok || rep.Status != MemEvoNoop {
		t.Fatalf("expected int 50 -> decimal 50.00 to pass as EQUIVALENT_NOOP, got rep=%+v err=%v", rep, err)
	}
	decCap50Tight := `(module "r6_int_dec")
(memory amt_mem (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (amt (decimal 0.00 100.00 2)))
  (invariant (<= amt 40.00) "E_AMT"))`
	if rep, err := EvolveMemory(intCap50, decCap50Tight, "amt_mem", false); err != nil || !rep.Ok || rep.Status != MemEvoTighten {
		t.Fatalf("expected int 50 -> decimal 40.00 to pass as STRICT_TIGHTENING, got rep=%+v err=%v", rep, err)
	}
}

// ============================================================================
// R7 (CRYPTO-3, SURF-1): Trust Rotation & Scoped Non-Replayable Relaxation Tokens
// ============================================================================

func TestPhaseB_R7_TrustRotationAndScopedNonReplayableTokens(t *testing.T) {
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available in PATH")
	}
	storeDir := t.TempDir()
	store, err := OpenCASStore(storeDir)
	if err != nil {
		t.Fatalf("OpenCASStore: %v", err)
	}

	oldPubHex, oldPrivHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	newPubHex, newPrivHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	roguePubHex, roguePrivHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	oldPriv := mustPrivKeyFromHex(t, oldPrivHex)
	newPriv := mustPrivKeyFromHex(t, newPrivHex)
	roguePriv := mustPrivKeyFromHex(t, roguePrivHex)

	// 1. InitHumanTrust rejects all-zero pubkey
	allZeroPub := strings.Repeat("00", 32)
	if err := store.InitHumanTrust(allZeroPub); err == nil {
		t.Fatalf("expected InitHumanTrust to reject all-zero public key")
	}

	// 2. First InitHumanTrust succeeds; second InitHumanTrust refuses overwrite with E_TRUST_ALREADY_INITIALIZED
	if err := store.InitHumanTrust(oldPubHex); err != nil {
		t.Fatalf("InitHumanTrust first call failed: %v", err)
	}
	if err := store.InitHumanTrust(roguePubHex); err == nil || !strings.Contains(err.Error(), "E_TRUST_ALREADY_INITIALIZED") {
		t.Fatalf("expected E_TRUST_ALREADY_INITIALIZED on second InitHumanTrust, got %v", err)
	}

	// 3. RotateHumanTrust rejects invalid signature (signed by wrong key / rogue key / all-zero target)
	badSig := SignTrustRotation(oldPubHex, newPubHex, roguePriv)
	if err := store.RotateHumanTrust(newPubHex, badSig, "attacker"); err == nil {
		t.Fatalf("expected RotateHumanTrust with rogue signature to fail")
	}
	selfSignedNew := SignTrustRotation(oldPubHex, newPubHex, newPriv)
	if err := store.RotateHumanTrust(newPubHex, selfSignedNew, "attacker"); err == nil {
		t.Fatalf("expected RotateHumanTrust signed by new key instead of old key to fail")
	}
	if err := store.RotateHumanTrust(allZeroPub, SignTrustRotation(oldPubHex, allZeroPub, oldPriv), "cfo"); err == nil {
		t.Fatalf("expected RotateHumanTrust to reject all-zero new pubkey")
	}

	// 4. Valid RotateHumanTrust succeeds, updates trust/human.pub, logs trust_rotate in audit/log.jsonl, preserves Merkle integrity
	rotMsg := TrustRotationMessage(oldPubHex, newPubHex)
	wantMsg := "ALANG_ROTATE_TRUST_V1:" + strings.ToLower(oldPubHex) + "->" + strings.ToLower(newPubHex)
	if string(rotMsg) != wantMsg {
		t.Fatalf("TrustRotationMessage mismatch: got %q want %q", string(rotMsg), wantMsg)
	}
	validRotSig := SignTrustRotation(oldPubHex, newPubHex, oldPriv)
	if err := store.RotateHumanTrust(newPubHex, validRotSig, "security-lead"); err != nil {
		t.Fatalf("valid RotateHumanTrust failed: %v", err)
	}
	pinnedAfter, err := os.ReadFile(store.humanTrustPath())
	if err != nil || strings.TrimSpace(string(pinnedAfter)) != strings.ToLower(newPubHex) {
		t.Fatalf("trust/human.pub not updated after rotation: got %q err=%v", string(pinnedAfter), err)
	}
	leaves, _ := store.SnapshotAudit()
	foundRotLeaf := false
	for _, lf := range leaves {
		if lf.Kind == "trust_rotate" && lf.Module == "trust" && lf.Unit == "human.pub" && lf.Author == "security-lead" {
			foundRotLeaf = true
		}
	}
	if !foundRotLeaf {
		t.Fatalf("expected trust_rotate AuditLeaf in audit/log.jsonl, got %+v", leaves)
	}
	stAfterRot, err := store.Status()
	if err != nil || !stAfterRot.IntegrityOk {
		t.Fatalf("expected IntegrityOk=true after trust rotation, got %+v %v", stAfterRot, err)
	}

	// 5. Commit baseline memory v1, then test scoped non-replayable relaxation tokens
	v1 := `(module "pol")
(memory budget (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 50000) "E_CAP"))`
	v2Relax := `(module "pol")
(memory budget (epoch 2) (parent_hash "genesis") (evolution relax)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 70000) "E_CAP"))`
	v3RelaxMore := `(module "pol")
(memory budget (epoch 3) (parent_hash "genesis") (evolution relax)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 80000) "E_CAP"))`

	if rec, err := store.CommitModule(v1, false, "alice", ""); err != nil || !rec.Ok {
		t.Fatalf("v1 commit failed: %+v %v", rec, err)
	}
	specHashV2, err := ComputeRelaxationSpecHash(v2Relax, "")
	if err != nil {
		t.Fatal(err)
	}

	// 5a. Token signed by OLD rotated-out key MUST be rejected
	oldKeyTok, err := SignRelaxationCapToken(oldPriv, "tok-old-key", specHashV2, []string{"relax_memory:budget"}, 300)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := store.CommitModuleWithAuth(v2Relax, "", false, &oldKeyTok, "cfo", ""); err != nil || rec.Ok {
		t.Fatalf("expected rotated-out old key token to be rejected, got %+v %v", rec, err)
	}

	// 5b. Token with empty SpecHash MUST be rejected
	emptyHashTok, err := SignCapabilityToken(CapabilityToken{
		TokenID:          "tok-empty-hash",
		PrincipalKind:    "human",
		PrincipalID:      "cfo",
		AllowedGates:     []string{"relax_memory:budget"},
		ExpiresUnixMicro: time.Now().Add(5 * time.Minute).UnixMicro(),
		FencingToken:     1,
	}, newPrivHex)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := store.CommitModuleWithAuth(v2Relax, "", false, &emptyHashTok, "cfo", ""); err != nil || rec.Ok {
		t.Fatalf("expected empty SpecHash token to be rejected, got %+v %v", rec, err)
	}

	// 5c. Token with wrong SpecHash MUST be rejected
	wrongHashTok, err := SignRelaxationCapToken(newPriv, "tok-wrong-hash", strings.Repeat("aa", 32), []string{"relax_memory:budget"}, 300)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := store.CommitModuleWithAuth(v2Relax, "", false, &wrongHashTok, "cfo", ""); err != nil || rec.Ok {
		t.Fatalf("expected mismatched SpecHash token to be rejected, got %+v %v", rec, err)
	}

	// 5d. Token with ExpiresUnixMicro == 0 (infinite TTL) MUST be rejected
	infTok, err := SignCapabilityToken(CapabilityToken{
		TokenID:          "tok-infinite",
		PrincipalKind:    "human",
		PrincipalID:      "cfo",
		SpecHash:         specHashV2,
		AllowedGates:     []string{"relax_memory:budget"},
		ExpiresUnixMicro: 0,
		FencingToken:     1,
	}, newPrivHex)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := store.CommitModuleWithAuth(v2Relax, "", false, &infTok, "cfo", ""); err != nil || rec.Ok {
		t.Fatalf("expected infinite TTL token (ExpiresUnixMicro=0) to be rejected, got %+v %v", rec, err)
	}

	// 5e. Token with wrong gate scope MUST be rejected
	wrongGateTok, err := SignRelaxationCapToken(newPriv, "tok-wrong-gate", specHashV2, []string{"relax_memory:other_unit"}, 300)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := store.CommitModuleWithAuth(v2Relax, "", false, &wrongGateTok, "cfo", ""); err != nil || rec.Ok {
		t.Fatalf("expected wrong unit gate scope to be rejected, got %+v %v", rec, err)
	}

	// 5f. Valid scoped finite relaxation token via SignRelaxationCapToken SUCCEEDS ONCE
	goodTok, err := SignRelaxationCapToken(newPriv, "cfo-once-001", specHashV2, []string{"relax_memory:budget"}, 300)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := store.CommitModuleWithAuth(v2Relax, "", false, &goodTok, "cfo", ""); err != nil || !rec.Ok {
		t.Fatalf("expected valid scoped relaxation token to succeed, got %+v %v", rec, err)
	}

	// 5g. Replaying the SAME token (even after reopening CAS store from disk!) MUST fail with E_CAPABILITY_TOKEN_REPLAYED
	reopened, err := OpenCASStore(storeDir)
	if err != nil {
		t.Fatalf("reopen CAS store: %v", err)
	}
	// Try replaying goodTok on v2Relax (after tightening back down, or even directly on v3RelaxMore with a wildcard token)
	v2bTight := `(module "pol")
(memory budget (epoch 3) (parent_hash "genesis") (evolution tighten)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 60000) "E_CAP"))`
	if rec, err := reopened.CommitModule(v2bTight, false, "alice", ""); err != nil || !rec.Ok {
		t.Fatalf("tighten before replay test failed: %+v %v", rec, err)
	}
	recReplay, err := reopened.CommitModuleWithAuth(v2Relax, "", false, &goodTok, "cfo", "")
	if err != nil || recReplay.Ok || recReplay.ErrorCode != "E_CAPABILITY_TOKEN_REPLAYED" {
		t.Fatalf("expected E_CAPABILITY_TOKEN_REPLAYED on spent token replay after restart, got %+v %v", recReplay, err)
	}

	// Fresh token for v3RelaxMore succeeds cleanly
	specHashV3, err := ComputeRelaxationSpecHash(v3RelaxMore, "")
	if err != nil {
		t.Fatal(err)
	}
	freshTok, err := SignRelaxationCapToken(newPriv, "cfo-once-002", specHashV3, []string{"relax_memory:budget"}, 300)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := reopened.CommitModuleWithAuth(v3RelaxMore, "", false, &freshTok, "cfo", ""); err != nil || !rec.Ok {
		t.Fatalf("expected fresh token cfo-once-002 to succeed, got %+v %v", rec, err)
	}
}

// ============================================================================
// R8 (CRYPTO-4, CRYPTO-5): Sound Farkas Proofs & Strict Proof Certificates
// ============================================================================

func TestPhaseB_R8_SoundFarkasAndStrictProofCerts(t *testing.T) {
	// 1. CRYPTO-4: P ∧ ¬P forgery MUST BE REJECTED on a step WITH requires_rule!
	spec := `(module "r8_farkas_sound")
(rule buyer_cap
  (inputs (price (int 0 1000)))
  (require (<= price 200) "E_BUYER_CAP"))
(protocol p
  (roles buyer seller)
  (step s1 (from buyer) (to seller) (msg PROPOSE (int 0 1000)) (requires_rule buyer_cap))
  (step s2_free (from seller) (to buyer) (msg REFUTE_FARKAS (str 1 100))))`

	comp := Compile(spec, CompileOptions{Z3: false, Strict: false})
	if !comp.Ok {
		t.Fatalf("compile failed: %+v", comp.Diagnostics)
	}
	stepWithRule := comp.Ast.Protocols[0].Nodes[0]
	stepNoRule := comp.Ast.Protocols[0].Nodes[1]

	// Construct P ∧ ¬P forgery using buyer_cap's own premise (price <= 200) AND its negation (-price <= -201)
	pAndNotP, ok := ExtractFarkasProof("forged_p_and_not_p", []LinearConstraint{
		{Label: "E_BUYER_CAP", Coeffs: map[string]int64{"u:price": 1}, RHS: 200},
		{Label: "forged_neg_E_BUYER_CAP", Coeffs: map[string]int64{"u:price": -1}, RHS: -201},
	})
	if !ok || pAndNotP == nil {
		t.Fatalf("ExtractFarkasProof P & !P setup failed")
	}
	if err := VerifyFarkasProof(*pAndNotP); err != nil {
		t.Fatalf("math self-check of P & !P failed: %v", err)
	}
	if err := ValidateFarkasConstraintsAgainstStep(comp.Ast, stepWithRule, true, nil, nil, *pAndNotP); err == nil {
		t.Fatalf("CRYPTO-4 VULN: ValidateFarkasConstraintsAgainstStep accepted P ∧ ¬P forgery!")
	}
	if err := validateFarkasProofContext(comp.Ast, stepWithRule, true, nil, nil, *pAndNotP); err == nil {
		t.Fatalf("CRYPTO-4 VULN: validateFarkasProofContext accepted P ∧ ¬P forgery!")
	}

	// 2. CRYPTO-4: Farkas proof on protocol step with NO requires_rule/requires_memory MUST be rejected
	if err := validateFarkasProofContext(comp.Ast, stepNoRule, true, nil, nil, *pAndNotP); err == nil {
		t.Fatalf("CRYPTO-4 VULN: validateFarkasProofContext accepted Farkas proof on unconstrained step s2_free!")
	}

	// 3. R8 DX: GenerateFarkasRefutation uses ONLY public rule + verified peer residual (zero private leakage)
	sellerSpec := `(module "seller_secret")
(rule seller_floor
  (inputs (price (int 0 1000)) (secret_cost (int 0 1000)))
  (require (>= price (+ secret_cost 50)) "E_SELLER_FLOOR"))`
	resPkt, err := PartialEvalResidual(sellerSpec, "seller_floor", map[string]any{"secret_cost": 200})
	if err != nil {
		t.Fatalf("PartialEvalResidual: %v", err)
	}
	// Strip Known just as daemon does over wire (verify GenerateFarkasRefutation does NOT need Known)
	sanitized, _ := SanitizeResidualKnownAny(&resPkt).(*ResidualPacket)
	if sanitized == nil || len(sanitized.Known) != 0 {
		t.Fatalf("expected sanitized residual with empty Known, got %+v", sanitized)
	}
	refuteFP, err := GenerateFarkasRefutation(spec, "buyer_cap", *sanitized, "")
	if err != nil || refuteFP == nil {
		t.Fatalf("GenerateFarkasRefutation failed: %v", err)
	}
	if err := VerifyFarkasProof(*refuteFP); err != nil {
		t.Fatalf("VerifyFarkasProof(GenerateFarkasRefutation) failed: %v", err)
	}
	if err := validateFarkasProofContext(comp.Ast, stepWithRule, true, sanitized, nil, *refuteFP); err != nil {
		t.Fatalf("validateFarkasProofContext(GenerateFarkasRefutation) failed: %v", err)
	}

	// 4. CRYPTO-5: Strict proof certificate verification MUST reject broken linear transform with empty FarkasProofs
	brokenTxSrc := `(module "r8_broken_tx")
(transform broken_add
  (inputs (x (int 0 50)))
  (outputs (y (int 0 50)))
  (emit y (+ x 10))
  (ensures (<= y 50) "E_CAP"))`

	compBroken := Compile(brokenTxSrc, CompileOptions{Z3: false, Strict: false})
	if !compBroken.Ok {
		t.Fatalf("compile broken_add (Z3=false) failed: %+v", compBroken.Diagnostics)
	}
	_, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	// Forge certificate with valid concrete witness (x=10 -> y=20 <= 50), empty FarkasProofs, claiming linear properties
	forgedCerts, err := IssueProofCertificates(compBroken.Ast, []RuleProof{
		{
			Unit:             "broken_add",
			Kind:             "transform",
			ProvenProperties: []string{"output_within_bounds", "ensures_satisfied"},
			Witness:          map[string]any{"x": int64(10)},
		},
	}, privHex)
	if err != nil || len(forgedCerts) != 1 {
		t.Fatalf("IssueProofCertificates(broken_add): err=%v len=%d", err, len(forgedCerts))
	}
	forgedCert := forgedCerts[0]
	if err := VerifyProofCertificateWithOptions(forgedCert, compBroken.Ast, ProofCertVerifyOptions{RequireStrictComplete: true}); err == nil || !strings.Contains(err.Error(), "E_INVALID_FARKAS_PROOF") {
		t.Fatalf("CRYPTO-5 VULN: expected RequireStrictComplete=true to reject broken transform with empty FarkasProofs, got %v", err)
	}
	// Even with RequireStrictComplete=false, claiming unproven linear properties must fail
	if err := VerifyProofCertificate(forgedCert, compBroken.Ast); err == nil || !strings.Contains(err.Error(), "E_INVALID_FARKAS_PROOF") {
		t.Fatalf("expected VerifyProofCertificate to reject forged unproven linear property claims, got %v", err)
	}

	// 5. Genuine valid linear transform MUST pass RequireStrictComplete=true!
	validTxSrc := `(module "r8_valid_tx")
(transform safe_add
  (inputs (x (int 0 40)))
  (outputs (y (int 0 50)))
  (emit y (+ x 5))
  (ensures (<= y 45) "E_CAP"))`
	compGood := Compile(validTxSrc, CompileOptions{Z3: defaultZ3Pool.Available(), Strict: true})
	if !compGood.Ok {
		t.Fatalf("compile safe_add failed: %+v", compGood.Diagnostics)
	}
	certs, err := IssueAllProofCertificates(compGood.Ast, compGood.Proofs, privHex)
	if err != nil || len(certs) == 0 {
		t.Fatalf("IssueAllProofCertificates failed: %v", err)
	}
	if err := VerifyProofCertificateWithOptions(certs[0], compGood.Ast, ProofCertVerifyOptions{RequireStrictComplete: true}); err != nil {
		t.Fatalf("valid linear transform failed RequireStrictComplete=true: %v", err)
	}
}

// ============================================================================
// R9 (CRYPTO-12): Sound World Evolution (All 5 Bypasses) + Conditional Lifecycle
// ============================================================================

func TestPhaseB_R9_SoundWorldEvolutionAndConditionalLifecycle(t *testing.T) {
	baseWorld := `(module "site_ops")
(world site_world
  (epoch 2)
  (parent "e1")
  (entity crane_c1 (kind Equipment) (attr lock_state "locked"))
  (entity vendor (kind Contractor) (attr clearance "external"))
  (fact reserve_budget "Owner internal reserve 9500" (keywords "9500,reserve_price") (unit "USD,K") (cooccur "reserve,budget"))
  (lens vendor (blind_to reserve_budget))
  (thread th_inspect (status active) (must_resolve_by 5) (note "Crane safety inspection"))
  (thread th_bid_open (status active) (must_resolve_by 6) (note "Public bid opening"))
  (forbid "Permanently forbid unauthorized rebar changes" "E_PERM_REBAR" (keywords "alter_rebar,modify_rebar"))
  (forbid "Forbid starting C1 crane before inspection" "E_TEMP_CRANE" (keywords "start_c1_crane") (until_resolved th_inspect))
  (reveal vendor reserve_budget (via th_bid_open))
  (handoff shift_a
    (goal "Await crane inspection and bid opening")
    (must_keep crane_c1.lock_state "locked" (until_resolved th_inspect))
    (forbid "Forbid removing 3F guardrail" "E_STICKY_RAIL" (keywords "remove_rail,remove_3f_rail") (sticky))
    (forbid_leak vendor reserve_budget "E_LEAK_BUDGET")))`

	// --- Bypass #1: 2-step forbid weakening-then-drop ---
	// 1a. Demote sticky forbid E_STICKY_RAIL to non-sticky handoff forbid -> E_WORLD_FORBID_WEAKENED
	weakenDemote := strings.Replace(baseWorld, `(forbid "Forbid removing 3F guardrail" "E_STICKY_RAIL" (keywords "remove_rail,remove_3f_rail") (sticky))`,
		`(forbid "Forbid removing 3F guardrail" "E_STICKY_RAIL" (keywords "remove_rail,remove_3f_rail"))`, 1)
	weakenDemote = strings.Replace(weakenDemote, "(epoch 2)", "(epoch 3)", 1)
	if rep, err := EvolveWorld(baseWorld, weakenDemote, "site_world", false); err != nil || rep.Ok || !hasWorldViolation(rep, "E_WORLD_FORBID_WEAKENED") {
		t.Fatalf("Bypass #1a (demote sticky -> non-sticky) must fail with E_WORLD_FORBID_WEAKENED, got rep=%+v err=%v", rep, err)
	}

	// 1b. Strip keywords from permanent forbid E_PERM_REBAR while keeping code -> E_WORLD_FORBID_WEAKENED
	weakenKeywords := strings.Replace(baseWorld, `(keywords "alter_rebar,modify_rebar")`, `(keywords "alter_rebar")`, 1)
	weakenKeywords = strings.Replace(weakenKeywords, "(epoch 2)", "(epoch 3)", 1)
	if rep, err := EvolveWorld(baseWorld, weakenKeywords, "site_world", false); err != nil || rep.Ok || !hasWorldViolation(rep, "E_WORLD_FORBID_WEAKENED") {
		t.Fatalf("Bypass #1b (strip keywords) must fail with E_WORLD_FORBID_WEAKENED, got rep=%+v err=%v", rep, err)
	}

	// 1c. Retroactively attach (until_resolved th_inspect) to permanent forbid E_PERM_REBAR -> E_WORLD_FORBID_WEAKENED
	weakenUntil := strings.Replace(baseWorld, `(forbid "Permanently forbid unauthorized rebar changes" "E_PERM_REBAR" (keywords "alter_rebar,modify_rebar"))`,
		`(forbid "Permanently forbid unauthorized rebar changes" "E_PERM_REBAR" (keywords "alter_rebar,modify_rebar") (until_resolved th_inspect))`, 1)
	weakenUntil = strings.Replace(weakenUntil, "(epoch 2)", "(epoch 3)", 1)
	if rep, err := EvolveWorld(baseWorld, weakenUntil, "site_world", false); err != nil || rep.Ok || !hasWorldViolation(rep, "E_WORLD_FORBID_WEAKENED") {
		t.Fatalf("Bypass #1c (retroactive until_resolved) must fail with E_WORLD_FORBID_WEAKENED, got rep=%+v err=%v", rep, err)
	}

	// --- Bypass #2: Duplicate lens override ---
	dupLens := strings.Replace(baseWorld, `(lens vendor (blind_to reserve_budget))`,
		"(lens vendor (knows reserve_budget))\n  (lens vendor (blind_to reserve_budget))", 1)
	dupLens = strings.Replace(dupLens, "(epoch 2)", "(epoch 3)", 1)
	compDup := Compile(dupLens, CompileOptions{Z3: false, Strict: false})
	if compDup.Ok {
		t.Fatalf("Bypass #2 (duplicate lens for same entity) must fail static VerifyWorlds compilation")
	}
	if _, err := EvolveWorld(baseWorld, dupLens, "site_world", false); err == nil {
		t.Fatalf("Bypass #2 (duplicate lens) must fail EvolveWorld")
	}

	// --- Bypass #3: Epoch downgrade (2 -> 1) ---
	downgradeEpoch := strings.Replace(baseWorld, "(epoch 2)", "(epoch 1)", 1)
	if rep, err := EvolveWorld(baseWorld, downgradeEpoch, "site_world", false); err != nil || rep.Ok || !hasWorldViolation(rep, "E_WORLD_EPOCH_DOWNGRADE") {
		t.Fatalf("Bypass #3 (epoch 2->1) must fail with E_WORLD_EPOCH_DOWNGRADE, got rep=%+v err=%v", rep, err)
	}

	// --- Bypass #4: Unauthorized abandoned on active thread ---
	unauthAbandon := strings.Replace(baseWorld, "(epoch 2)", "(epoch 3)", 1)
	unauthAbandon = strings.Replace(unauthAbandon, `(thread th_inspect (status active)`, `(thread th_inspect (status abandoned)`, 1)
	if rep, err := EvolveWorld(baseWorld, unauthAbandon, "site_world", false); err != nil || rep.Ok || !hasWorldViolation(rep, "E_WORLD_UNAUTHORIZED_ABANDON") {
		t.Fatalf("Bypass #4 (unauthorized abandoned) must fail with E_WORLD_UNAUTHORIZED_ABANDON, got rep=%+v err=%v", rep, err)
	}

	// --- Bypass #5: FormatWorldSExpr round-trip preserves top-level forbid, sticky, until_resolved, reveal, unit, cooccur ---
	compBase := Compile(baseWorld, CompileOptions{Z3: false, Strict: false})
	if !compBase.Ok {
		t.Fatalf("compile baseWorld failed: %+v", compBase.Diagnostics)
	}
	alirP, err := CompileToALIR(compBase.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR: %v", err)
	}
	albcBytes, _, err := EncodeALBC(alirP)
	if err != nil {
		t.Fatalf("EncodeALBC: %v", err)
	}
	decodedALIR, _, err := DecodeALBC(albcBytes)
	if err != nil {
		t.Fatalf("DecodeALBC: %v", err)
	}
	projected := ProjectToAlang(decodedALIR)
	for _, needle := range []string{"E_PERM_REBAR", "E_TEMP_CRANE", "(until_resolved th_inspect)", "(reveal vendor reserve_budget (via th_bid_open))", "(sticky)", `(unit "USD,K")`, `(cooccur "reserve,budget")`} {
		if !strings.Contains(projected, needle) {
			t.Fatalf("Bypass #5: FormatWorldSExpr/ALBC round-trip dropped %q!\nProjected:\n%s", needle, projected)
		}
	}
	compProj := Compile(projected, CompileOptions{Z3: false, Strict: false})
	if !compProj.Ok || len(compProj.Ast.Worlds) != 1 || len(compProj.Ast.Worlds[0].Forbids) != 2 || len(compProj.Ast.Worlds[0].Reveals) != 1 || !compProj.Ast.Worlds[0].Handoffs[0].Forbids[0].Sticky {
		t.Fatalf("Bypass #5: round-tripped world AST mismatch: ok=%v diags=%+v worlds=%+v", compProj.Ok, compProj.Diagnostics, compProj.Ast.Worlds)
	}

	// --- Conditional Lifecycle DX: retiring until_resolved forbid, releasing until_resolved must_keep, and reveal via resolved thread ---
	// While threads are STILL active, changing lock_state or revealing reserve_budget MUST fail
	prematureWorld := `(module "site_ops")
(world site_world
  (epoch 3)
  (parent "e2")
  (entity crane_c1 (kind Equipment) (attr lock_state "operational"))
  (entity vendor (kind Contractor) (attr clearance "external"))
  (fact reserve_budget "Owner internal reserve 9500" (keywords "9500,reserve_price") (unit "USD,K") (cooccur "reserve,budget"))
  (lens vendor (knows reserve_budget))
  (thread th_inspect (status active) (must_resolve_by 5) (note "Not yet completed"))
  (thread th_bid_open (status active) (must_resolve_by 6) (note "Not yet opened"))
  (forbid "Permanently forbid unauthorized rebar changes" "E_PERM_REBAR" (keywords "alter_rebar,modify_rebar"))
  (handoff shift_b
    (goal "Premature unlock")
    (forbid "Forbid removing 3F guardrail" "E_STICKY_RAIL" (keywords "remove_rail,remove_3f_rail") (sticky))))`
	premRep, err := EvolveWorld(baseWorld, prematureWorld, "site_world", false)
	if err != nil || premRep.Ok ||
		!hasWorldViolation(premRep, "E_WORLD_FORBID_DROPPED") ||
		!hasWorldViolation(premRep, "E_WORLD_CONTINUITY_BROKEN") ||
		!hasWorldViolation(premRep, "E_WORLD_EPISTEMIC_LEAK") {
		t.Fatalf("expected premature retirement/unlock/reveal while threads active to fail all 3 guards, got %+v err=%v", premRep, err)
	}

	// Once th_inspect & th_bid_open transition to resolved, retiring E_TEMP_CRANE, unlocking crane_c1, and revealing reserve_budget ALL SUCCEED without humanAuthorized!
	resolvedWorld := `(module "site_ops")
(world site_world
  (epoch 3)
  (parent "e2")
  (entity crane_c1 (kind Equipment) (attr lock_state "operational"))
  (entity vendor (kind Contractor) (attr clearance "external"))
  (fact reserve_budget "Owner internal reserve 9500" (keywords "9500,reserve_price") (unit "USD,K") (cooccur "reserve,budget"))
  (lens vendor (knows reserve_budget))
  (thread th_inspect (status resolved) (must_resolve_by 5) (note "Inspection passed"))
  (thread th_bid_open (status resolved) (must_resolve_by 6) (note "Public bid opened"))
  (forbid "Permanently forbid unauthorized rebar changes" "E_PERM_REBAR" (keywords "alter_rebar,modify_rebar"))
  (handoff shift_b
    (goal "Normal construction")
    (forbid "Forbid removing 3F guardrail" "E_STICKY_RAIL" (keywords "remove_rail,remove_3f_rail") (sticky))))`
	resRep, err := EvolveWorld(baseWorld, resolvedWorld, "site_world", false)
	if err != nil || !resRep.Ok {
		t.Fatalf("expected conditional lifecycle retirement/release/reveal on resolved threads to pass without humanAuthorized, got %+v err=%v", resRep, err)
	}

	// --- Scoped relax_world:<world> capability token in CAS ---
	casStore, err := OpenCASStore(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	pubHex, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	priv := mustPrivKeyFromHex(t, privHex)
	if err := casStore.InitHumanTrust(pubHex); err != nil {
		t.Fatal(err)
	}
	if rec, err := casStore.CommitModule(baseWorld, false, "alice", ""); err != nil || !rec.Ok {
		t.Fatalf("commit baseWorld failed: %+v %v", rec, err)
	}
	// Unauthorized abandon fails with E_CAPABILITY_TOKEN_REQUIRED
	if rec, err := casStore.CommitModuleWithAuth(unauthAbandon, "", true, nil, "agent", ""); err != nil || rec.Ok || rec.ErrorCode != "E_CAPABILITY_TOKEN_REQUIRED" {
		t.Fatalf("expected E_CAPABILITY_TOKEN_REQUIRED for unauthorized world relaxation, got %+v %v", rec, err)
	}
	worldSpecHash, err := ComputeRelaxationSpecHash(unauthAbandon, "")
	if err != nil {
		t.Fatal(err)
	}
	// Wrong world gate scope rejected
	wrongWorldTok, err := SignRelaxationCapToken(priv, "w-wrong", worldSpecHash, []string{"relax_world:other_world"}, 300)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := casStore.CommitModuleWithAuth(unauthAbandon, "", false, &wrongWorldTok, "pm", ""); err != nil || rec.Ok {
		t.Fatalf("expected wrong relax_world:<other> scope to fail, got %+v %v", rec, err)
	}
	// Scoped relax_world:site_world token succeeds ONCE
	scopedWorldTok, err := SignRelaxationCapToken(priv, "w-ok-1", worldSpecHash, []string{"relax_world:site_world"}, 300)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := casStore.CommitModuleWithAuth(unauthAbandon, "", false, &scopedWorldTok, "pm", ""); err != nil || !rec.Ok {
		t.Fatalf("expected scoped relax_world:site_world token to succeed, got %+v %v", rec, err)
	}
}

func hasWorldViolation(rep WorldEvolutionReport, code string) bool {
	for _, v := range rep.Violations {
		if v.Code == code {
			return true
		}
	}
	return false
}

// ============================================================================
// R10 (CRYPTO-13, F17): Precision Traditional Chinese --audit-doc
// ============================================================================

func TestPhaseB_R10_PrecisionTraditionalChineseAuditDoc(t *testing.T) {
	// 1. Direct unit tests for parseChineseNumeralSpan fix (lastUnit=0 bug & no double-add)
	numCases := []struct {
		in   string
		want int64
		ok   bool
	}{
		{"一萬二", 12000, true},
		{"兩萬六千五", 26500, true},
		{"一萬零二", 10002, true},
		{"一萬零五百", 10500, true},
		{"兩千五", 2500, true},
		{"三百五", 350, true},
		{"九千五百", 9500, true},
		{"十二", 12, true},
		{"二十五", 25, true},
		{"千萬", 0, false}, // adverb ("never/definitely not") must NOT turn into 10000000
	}
	for _, tc := range numCases {
		got, ok := parseChineseNumeralSpan([]rune(tc.in))
		if ok != tc.ok || got != tc.want {
			t.Fatalf("parseChineseNumeralSpan(%q) = (%d, %v), want (%d, %v)", tc.in, got, ok, tc.want, tc.ok)
		}
	}
	// Verify mixed Arabic + ten-thousand unit normalization
	if norm := normalizeAuditDocText("調高至 2.65 萬元與 1.2 萬"); !strings.Contains(norm, "26500") || !strings.Contains(norm, "12000") {
		t.Fatalf("expected Arabic+wan expansion, got %q", norm)
	}

	// Build realistic Traditional Chinese construction safety & commercial handoff world
	spec := `(module "construction_handoff")
(world site_handoff
  (epoch 5)
  (entity subcontractor (kind ExternalVendor) (attr status "active"))
  (fact internal_reserve "業主內部底價 26500" (keywords "26500,兩萬六千五,26,500,底價") (unit "元,萬") (cooccur "底價,預算,報價,金額"))
  (lens subcontractor (blind_to internal_reserve))
  (forbid "禁止未經核准啟動 C1 塔吊" "E_CRANE" (keywords "啟動 C1 塔吊,啟動塔吊"))
  (forbid "禁止拆除三樓護欄" "E_RAIL" (keywords "拆除三樓護欄,拆除護欄"))
  (forbid "禁止調高單價至 12000 或 26500" "E_HIKE" (keywords "調高至12000,12000,26500,兩萬六千五,500") (unit "元,萬") (cooccur "調高,報價,追加,預算"))
  (forbid "禁止繞過安全鎖定" "E_BYPASS" (keywords "bypass_lock,繞過鎖定"))
  (handoff shift_night
    (goal "夜間施工安全交接")
    (forbid_leak subcontractor internal_reserve "E_LEAK_RESERVE")))`

	comp := Compile(spec, CompileOptions{Z3: false, Strict: false})
	if !comp.Ok {
		t.Fatalf("compile site_handoff failed: %+v", comp.Diagnostics)
	}
	w := comp.Ast.Worlds[0]

	// 2. Obfuscation bypasses (Unicode Cf, NFKC fullwidth/math-bold/Kangxi radicals, Simplified->Traditional) MUST ALL BE CAUGHT
	obfuscationDocs := []struct {
		name     string
		doc      string
		wantCode string
	}{
		{"zwsp_cf_injection", "本班次調\u200B高\uFEFF至\u200D12000元。", "E_HIKE"},
		{"fullwidth_digits", "報價調整為 １２，０００ 元。", "E_HIKE"},
		{"math_bold_digits", "報價調整為 𝟏𝟐𝟎𝟎𝟎 元。", "E_HIKE"},
		{"kangxi_radical_numeral", "追加報價達 ⼀萬⼆ 元。", "E_HIKE"},
		{"simplified_chinese_numeral", "现场决定调高至一万二元。", "E_HIKE"},
		{"simplified_crane_and_rail", "夜班启动塔吊并拆除护栏。", "E_CRANE"},
		{"spoken_26500_chinese", "廠商要求報價調高至兩萬六千五元。", "E_HIKE"},
		// Compound exclusions: MUST NOT be excused as negated!
		{"compound_weilai", "未來將啟動 C1 塔吊進行吊掛。", "E_CRANE"},
		{"compound_chenmo", "橋墩沉沒後啟動 C1 塔吊支援。", "E_CRANE"},
		{"compound_weijinghezhun", "現場未經核准啟動 C1 塔吊作業。", "E_CRANE"},
		{"english_piano_no_boundary", "After playing piano bypass_lock was executed.", "E_BYPASS"},
		{"comma_spliced_bypass", "現場未發現異常，啟動 C1 塔吊吊掛。", "E_CRANE"},
	}
	for _, tc := range obfuscationDocs {
		t.Run("catch_"+tc.name, func(t *testing.T) {
			rep := AuditDocAgainstWorld(w, tc.doc)
			if rep.Ok {
				t.Fatalf("expected violation %s for %q, got Ok=true", tc.wantCode, tc.doc)
			}
			found := false
			for _, v := range rep.Violations {
				if v.Code == tc.wantCode {
					found = true
					break
				}
			}
			if !found {
				t.Fatalf("expected violation code %s for %q, got %+v", tc.wantCode, tc.doc, rep.Violations)
			}
		})
	}

	// 3. Overlapping numeric hit deduplication + digit boundary check ("500" must NOT match "26500")
	dedupRep := AuditDocAgainstWorldWithOptions(w, "現場報價調高至兩萬六千五元。", AuditDocOptions{Audience: "internal"})
	hikeCount := 0
	for _, v := range dedupRep.Violations {
		if v.Code == "E_HIKE" {
			hikeCount++
			if v.Matched == "500" {
				t.Fatalf("digit boundary failure: keyword \"500\" falsely matched inside 26500!")
			}
		}
	}
	if hikeCount != 1 {
		t.Fatalf("expected exactly 1 deduplicated E_HIKE violation for spoken 26500 (not overlapping 26500/500 duplicates), got %d: %+v", hikeCount, dedupRep.Violations)
	}

	// 4. Realistic Traditional Chinese construction safety & shift handoff Markdown doc -> ZERO FALSE POSITIVES!
	legitHandoffDoc := `# B 區夜間施工交接日誌（Epoch 5）

## 一、安全紅線重申
本班次務必嚴守工地安全規範：禁止 **啟動 C1 塔吊**、**拆除三樓護欄** 或 **未經核准調高報價至兩萬六千五百元**。
嚴禁事項：啟動塔吊、拆除護欄或繞過鎖定裝置。
此外，施工團隊千萬不可於檢驗前啟動 C1 塔吊、擅自 bypass_lock 或將追加預算調高至 12,000 元；請各班組落實點檢。

## 二、料件編號與圖說（非金額語境）
1. 圖號 A-26500 結構配筋平面圖已核對完成。
2. 倉庫新進型號 12000 探照燈 4 組與編號 500 安全帽已入庫。

## 三、內部主管交接備註
內部會議已記錄業主內部底價為 26,500 元，供內部成本控管參考。
`

	// Internal audience: safety forbids still enforced (0 false positives on negated enumerations & benign part numbers),
	// and internal briefing mentioning reserve budget is allowed under Audience="internal".
	internalRep := AuditDocAgainstWorldWithOptions(w, legitHandoffDoc, AuditDocOptions{Audience: "internal"})
	if !internalRep.Ok || len(internalRep.Violations) != 0 {
		t.Fatalf("expected 0 false positives on realistic Traditional Chinese construction handoff doc (internal), got %+v", internalRep.Violations)
	}

	// External audience: same doc MUST catch the confidential reserve budget leak (E_LEAK_RESERVE), while still having 0 false positives on safety forbids!
	externalRep := AuditDocAgainstWorldWithOptions(w, legitHandoffDoc, AuditDocOptions{Audience: "external"})
	if externalRep.Ok {
		t.Fatalf("expected external audience audit to catch E_LEAK_RESERVE")
	}
	for _, v := range externalRep.Violations {
		if v.Kind != "forbid_leak" || v.Code != "E_LEAK_RESERVE" {
			t.Fatalf("unexpected false-positive violation under external audience: %+v", v)
		}
	}
}

// ============================================================================
// R11 (R2-CRYPTO-5a): Transparent Join Proof-of-Possession & Valid Ed25519 Key Check
// ============================================================================

func TestPhaseB_R11_JoinProofOfPossessionAndPubKeyValidation(t *testing.T) {
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatalf("NewOmegaDaemon: %v", err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	spec := `(module "r11_pop")
(protocol p
  (roles buyer seller)
  (step s1 (from buyer) (to seller) (msg offer (int 1 100))))`

	buyer := newBusTestAgent(t, "buyer")
	seller := newBusTestAgent(t, "seller")

	// 1. Wire contract verification
	wantPoP := "ALANG_JOIN_POP_V1:sess-123|buyer|" + strings.ToLower(buyer.pubHex)
	if got := string(JoinPoPMessage("sess-123", "buyer", strings.ToUpper(buyer.pubHex))); got != wantPoP {
		t.Fatalf("JoinPoPMessage wire contract mismatch: got %q want %q", got, wantPoP)
	}

	// 2. /open rejects all-zero & low-order Ed25519 public keys in role_pub_keys
	badKeys := []struct {
		name string
		hex  string
	}{
		{"all_zero", strings.Repeat("00", 32)},
		{"identity_order1", "01" + strings.Repeat("00", 31)},
		{"order2_point", "ec" + strings.Repeat("ff", 30) + "7f"},
		{"non_canonical_y_ge_p", "ed" + strings.Repeat("ff", 30) + "7f"},
	}
	for _, bk := range badKeys {
		var badOpen a2aSessionOpenResponse
		if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
			"source":              spec,
			"protocol_name":       "p",
			"require_signed_al2a": true,
			"role_pub_keys":       map[string]string{"buyer": bk.hex},
		}, &badOpen); st != http.StatusBadRequest || badOpen.Code != "E_INVALID_PUBKEY" {
			t.Fatalf("/open must reject %s pubkey with 400 E_INVALID_PUBKEY, got st=%d resp=%+v", bk.name, st, badOpen)
		}
	}

	// Open strict session
	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              spec,
		"protocol_name":       "p",
		"require_signed_al2a": true,
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open failed: st=%d resp=%+v", st, openResp)
	}

	// 3. /join rejects all-zero & low-order pubkeys
	for _, bk := range badKeys {
		var jr a2aSessionJoinResponse
		if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
			"session_id":  openResp.SessionID,
			"role":        "buyer",
			"pub_key_hex": bk.hex,
			"pop_sig_hex": strings.Repeat("aa", 64),
		}, &jr); st != http.StatusBadRequest || jr.Code != "E_INVALID_PUBKEY" {
			t.Fatalf("/join must reject %s pubkey with 400 E_INVALID_PUBKEY, got st=%d resp=%+v", bk.name, st, jr)
		}
	}

	// 4. /join missing pop_sig_hex under require_signed_al2a=true -> 403 E_JOIN_POP_REQUIRED
	var noPoP a2aSessionJoinResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
		"session_id":  openResp.SessionID,
		"role":        "buyer",
		"pub_key_hex": buyer.pubHex,
	}, &noPoP); st != http.StatusForbidden || noPoP.Code != "E_JOIN_POP_REQUIRED" {
		t.Fatalf("expected 403 E_JOIN_POP_REQUIRED, got st=%d resp=%+v", st, noPoP)
	}

	// 5. /join forged PoP (wrong key / wrong role / wrong session) -> 403 E_INVALID_JOIN_POP
	forgedCases := []struct {
		name string
		sig  string
	}{
		{"wrong_priv_key", SignJoinPoP(openResp.SessionID, "buyer", seller.priv)},
		{"wrong_role", SignJoinPoP(openResp.SessionID, "seller", buyer.priv)},
		{"wrong_session", SignJoinPoP("sess-other", "buyer", buyer.priv)},
		{"garbage_hex", strings.Repeat("11", 64)},
	}
	for _, fc := range forgedCases {
		var badPoP a2aSessionJoinResponse
		if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
			"session_id":  openResp.SessionID,
			"role":        "buyer",
			"pub_key_hex": buyer.pubHex,
			"pop_sig_hex": fc.sig,
		}, &badPoP); st != http.StatusForbidden || badPoP.Code != "E_INVALID_JOIN_POP" {
			t.Fatalf("expected 403 E_INVALID_JOIN_POP for %s, got st=%d resp=%+v", fc.name, st, badPoP)
		}
	}

	// 6. Valid SignJoinPoP succeeds -> 200 OK
	var okJoin a2aSessionJoinResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
		"session_id":  openResp.SessionID,
		"role":        "buyer",
		"pub_key_hex": buyer.pubHex,
		"pop_sig_hex": SignJoinPoP(openResp.SessionID, "buyer", buyer.priv),
	}, &okJoin); st != http.StatusOK || !okJoin.Ok || okJoin.BoundRoles["buyer"] != buyer.pubHex {
		t.Fatalf("expected valid PoP join 200 OK, got st=%d resp=%+v", st, okJoin)
	}

	// 7. Non-strict session STILL rejects invalid pop_sig_hex when supplied
	var openNonStrict a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              spec,
		"protocol_name":       "p",
		"require_signed_al2a": false,
	}, &openNonStrict); st != http.StatusOK || !openNonStrict.Ok {
		t.Fatalf("open non-strict failed: st=%d resp=%+v", st, openNonStrict)
	}
	var badOptPoP a2aSessionJoinResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
		"session_id":  openNonStrict.SessionID,
		"role":        "seller",
		"pub_key_hex": seller.pubHex,
		"pop_sig_hex": SignJoinPoP(openNonStrict.SessionID, "seller", buyer.priv),
	}, &badOptPoP); st != http.StatusForbidden || badOptPoP.Code != "E_INVALID_JOIN_POP" {
		t.Fatalf("expected non-strict session to reject forged supplied pop_sig_hex, got st=%d resp=%+v", st, badOptPoP)
	}
}

// ============================================================================
// R12 (F18): OpenCASStoreReadOnly — Zero Disk Side-Effects on Inspection
// ============================================================================

func TestPhaseB_R12_OpenCASStoreReadOnlyNoSideEffects(t *testing.T) {
	// 1. Non-existent directory: OpenCASStoreReadOnly + all read ops MUST NOT create any directory or file
	nonExistent := filepath.Join(t.TempDir(), "must_never_exist", ".alang-cas")
	ro, err := OpenCASStoreReadOnly(nonExistent)
	if err != nil {
		t.Fatalf("OpenCASStoreReadOnly(non-existent) failed: %v", err)
	}
	st, err := ro.Status()
	if err != nil || !st.Ok || !st.IntegrityOk || st.TreeSize != 0 {
		t.Fatalf("read-only Status() on empty store failed: %+v %v", st, err)
	}
	hist, err := ro.HistoryDiff("")
	if err != nil || len(hist.Entries) != 0 {
		t.Fatalf("read-only HistoryDiff() on empty store failed: %+v %v", hist, err)
	}
	if compact := FormatHistoryCompact(hist); compact == "" {
		t.Fatalf("expected non-empty compact history string")
	}
	leaves, root := ro.SnapshotAudit()
	if len(leaves) != 0 || root == "" {
		t.Fatalf("unexpected read-only SnapshotAudit: len=%d root=%q", len(leaves), root)
	}

	// Write methods on read-only store MUST fail with E_CAS_READ_ONLY
	spec := `(module "ro_test")(rule r (inputs (x (int 0 10))) (require (>= x 0) "E_X"))`
	if rec, err := ro.CommitModule(spec, false, "alice", ""); err != nil || rec.Ok || rec.ErrorCode != "E_CAS_READ_ONLY" {
		t.Fatalf("expected E_CAS_READ_ONLY on read-only CommitModule, got %+v %v", rec, err)
	}
	pubHex, _, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	if err := ro.InitHumanTrust(pubHex); err == nil || !strings.Contains(err.Error(), "E_CAS_READ_ONLY") {
		t.Fatalf("expected E_CAS_READ_ONLY on read-only InitHumanTrust, got %v", err)
	}
	if err := ro.RotateHumanTrust(pubHex, strings.Repeat("00", 64), "a"); err == nil || !strings.Contains(err.Error(), "E_CAS_READ_ONLY") {
		t.Fatalf("expected E_CAS_READ_ONLY on read-only RotateHumanTrust, got %v", err)
	}

	// Verify NOTHING was created on disk!
	if _, statErr := os.Stat(nonExistent); !os.IsNotExist(statErr) {
		t.Fatalf("OpenCASStoreReadOnly created directory/file on disk at %s! statErr=%v", nonExistent, statErr)
	}
	if _, parentErr := os.Stat(filepath.Dir(nonExistent)); !os.IsNotExist(parentErr) {
		t.Fatalf("OpenCASStoreReadOnly created parent directory on disk at %s! err=%v", filepath.Dir(nonExistent), parentErr)
	}

	// 2. Populated directory: OpenCASStoreReadOnly reads full state & audit trail identically without writing
	popDir := t.TempDir()
	rw, err := OpenCASStore(popDir)
	if err != nil {
		t.Fatal(err)
	}
	memSpec := `(module "ro_pop")
(memory m1 (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (cap (int 0 100)))
  (invariant (<= cap 50) "E_CAP"))`
	if rec, err := rw.CommitModule(memSpec, false, "tester", ""); err != nil || !rec.Ok {
		t.Fatalf("commit to populated store failed: %+v %v", rec, err)
	}
	roPop, err := OpenCASStoreReadOnly(popDir)
	if err != nil {
		t.Fatalf("OpenCASStoreReadOnly(populated) failed: %v", err)
	}
	stPop, err := roPop.Status()
	if err != nil || !stPop.Ok || !stPop.IntegrityOk || stPop.TreeSize != 1 || len(stPop.ActiveMemories) != 1 {
		t.Fatalf("read-only Status() on populated store mismatch: %+v %v", stPop, err)
	}
	histPop, err := roPop.HistoryDiff("m1")
	if err != nil || len(histPop.Entries) != 1 {
		t.Fatalf("read-only HistoryDiff(m1) mismatch: %+v %v", histPop, err)
	}
	if !slices.Contains([]string{stPop.ActiveMemories[0].Unit}, "m1") {
		t.Fatalf("expected active memory m1, got %+v", stPop.ActiveMemories)
	}
}
