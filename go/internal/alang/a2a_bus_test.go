package alang

import (
	"bytes"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

// ---------- Shared test helpers ----------

type busTestAgent struct {
	role    string
	pubHex  string
	privHex string
	priv    ed25519.PrivateKey
}

func newBusTestAgent(t *testing.T, role string) busTestAgent {
	t.Helper()
	pubHex, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatalf("GenerateEd25519KeyPair(%s): %v", role, err)
	}
	privRaw, err := hex.DecodeString(privHex)
	if err != nil {
		t.Fatalf("decode priv hex: %v", err)
	}
	return busTestAgent{
		role:    role,
		pubHex:  pubHex,
		privHex: privHex,
		priv:    ed25519.PrivateKey(privRaw),
	}
}

func (a busTestAgent) signEnvelope(t *testing.T, protoHash [32]byte, fencing uint64, turn uint16, payloadBytes []byte) string {
	t.Helper()
	wire, err := EncodeA2AEnvelope(A2AEnvelope{
		FencingToken:   fencing,
		ProtocolHash:   protoHash,
		StateID:        turn,
		TurnCounter:    turn,
		DeadlineMicros: 30_000_000,
		Payload:        payloadBytes,
	}, a.priv)
	if err != nil {
		t.Fatalf("EncodeA2AEnvelope(%s): %v", a.role, err)
	}
	return base64.StdEncoding.EncodeToString(wire)
}

func (a busTestAgent) signBundle(t *testing.T, protoHash [32]byte, fencing uint64, turn uint16, fields map[string]any) string {
	t.Helper()
	bundle := map[string]any{"_al2a_bundle": true}
	for k, v := range fields {
		bundle[k] = v
	}
	raw, err := json.Marshal(bundle)
	if err != nil {
		t.Fatalf("marshal bundle: %v", err)
	}
	return a.signEnvelope(t, protoHash, fencing, turn, raw)
}

func busPostJSON(t *testing.T, baseURL, path string, body any, dst any) int {
	t.Helper()
	raw, err := json.Marshal(body)
	if err != nil {
		t.Fatalf("marshal %s: %v", path, err)
	}
	resp, err := http.Post(baseURL+path, "application/json", bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("POST %s: %v", path, err)
	}
	defer resp.Body.Close()
	if err := json.NewDecoder(resp.Body).Decode(dst); err != nil {
		t.Fatalf("decode %s (status=%d): %v", path, resp.StatusCode, err)
	}
	return resp.StatusCode
}

func busGetJSON(t *testing.T, fullURL string, dst any) int {
	t.Helper()
	resp, err := http.Get(fullURL)
	if err != nil {
		t.Fatalf("GET %s: %v", fullURL, err)
	}
	defer resp.Body.Close()
	if err := json.NewDecoder(resp.Body).Decode(dst); err != nil {
		t.Fatalf("decode GET %s (status=%d): %v", fullURL, resp.StatusCode, err)
	}
	return resp.StatusCode
}

func busSupplyChainSpec(t *testing.T) string {
	t.Helper()
	src := readRel(t, "examples/omega_supply_chain.alang")
	return strings.Replace(src, "(deadline_ms 1500)", "(deadline_ms 30000)", 1)
}

func mustDecodeHash32(t *testing.T, h string) [32]byte {
	t.Helper()
	raw, err := hex.DecodeString(h)
	if err != nil || len(raw) != 32 {
		t.Fatalf("invalid 32-byte hex hash %q: err=%v len=%d", h, err, len(raw))
	}
	var out [32]byte
	copy(out[:], raw)
	return out
}

// ============================================================================
// 1. Unit tests for ComputeProtocolHash & ValidatePayloadValue
// ============================================================================

func TestA2ABusProtocolHashAndPayloadValidation(t *testing.T) {
	t.Run("compute_protocol_hash_deterministic_and_crlf_invariant", func(t *testing.T) {
		srcLF := "(module \"m\")\n(protocol p (roles a b) (step s1 (from a) (to b) (msg m (int 0 10))))\n"
		srcCRLF := "  \r\n" + strings.ReplaceAll(srcLF, "\n", "\r\n") + "  "

		h1, err := ComputeProtocolHash(srcLF, "p")
		if err != nil {
			t.Fatalf("ComputeProtocolHash(LF): %v", err)
		}
		h2, err := ComputeProtocolHash(srcCRLF, "p")
		if err != nil {
			t.Fatalf("ComputeProtocolHash(CRLF): %v", err)
		}
		if h1 != h2 {
			t.Fatalf("expected identical protocol hash across LF/CRLF & surrounding whitespace: %x != %x", h1, h2)
		}
		hOther, err := ComputeProtocolHash(srcLF, "other_proto")
		if err != nil {
			t.Fatalf("ComputeProtocolHash(other): %v", err)
		}
		if h1 == hOther {
			t.Fatalf("expected different protocol name to yield different hash")
		}
		if _, err := ComputeProtocolHash("   ", "p"); err == nil {
			t.Fatalf("expected error for empty source")
		}
		if _, err := ComputeProtocolHash(srcLF, "  "); err == nil {
			t.Fatalf("expected error for empty protocol name")
		}
	})

	t.Run("validate_payload_value_all_rtypes", func(t *testing.T) {
		// int
		intTy := RType{Kind: TyInt, Min: 1, Max: 100}
		if errs := ValidatePayloadValue(float64(50), intTy, "qty"); len(errs) != 0 {
			t.Fatalf("valid int failed: %v", errs)
		}
		if errs := ValidatePayloadValue(json.Number("100"), intTy, "qty"); len(errs) != 0 {
			t.Fatalf("valid json.Number int failed: %v", errs)
		}
		if errs := ValidatePayloadValue(float64(12.5), intTy, "qty"); len(errs) == 0 {
			t.Fatalf("expected fractional float to fail TyInt")
		}
		if errs := ValidatePayloadValue(int64(101), intTy, "qty"); len(errs) == 0 {
			t.Fatalf("expected out-of-range int to fail TyInt")
		}

		// decimal (scale=2, [0.00, 1000.00])
		decTy := RType{Kind: TyDecimal, Min: 0, Max: 100000, Scale: 2}
		for _, okVal := range []any{float64(125.50), int64(100), "999.99", json.Number("42.10")} {
			if errs := ValidatePayloadValue(okVal, decTy, "price"); len(errs) != 0 {
				t.Fatalf("valid decimal %#v failed: %v", okVal, errs)
			}
		}
		for _, badVal := range []any{"-1.00", "1000.01", "10.123", "not-a-num", true} {
			if errs := ValidatePayloadValue(badVal, decTy, "price"); len(errs) == 0 {
				t.Fatalf("expected invalid decimal %#v to fail", badVal)
			}
		}

		// str / bool / date / enum
		if errs := ValidatePayloadValue("SKU-1", RType{Kind: TyStr, Min: 3, Max: 10}, "sku"); len(errs) != 0 {
			t.Fatalf("valid str failed: %v", errs)
		}
		if errs := ValidatePayloadValue("AB", RType{Kind: TyStr, Min: 3, Max: 10}, "sku"); len(errs) == 0 {
			t.Fatalf("expected short str to fail")
		}
		if errs := ValidatePayloadValue(true, RType{Kind: TyBool}, "flag"); len(errs) != 0 {
			t.Fatalf("valid bool failed: %v", errs)
		}
		if errs := ValidatePayloadValue("true", RType{Kind: TyBool}, "flag"); len(errs) == 0 {
			t.Fatalf("expected string to fail TyBool")
		}
		if errs := ValidatePayloadValue("2026-12-08", RType{Kind: TyDate}, "d"); len(errs) != 0 {
			t.Fatalf("valid date failed: %v", errs)
		}
		if errs := ValidatePayloadValue("2026-02-30", RType{Kind: TyDate}, "d"); len(errs) == 0 {
			t.Fatalf("expected invalid calendar date 2026-02-30 to fail")
		}
		enumTy := RType{Kind: TyEnum, Values: []string{"USD", "TWD"}}
		if errs := ValidatePayloadValue("USD", enumTy, "ccy"); len(errs) != 0 {
			t.Fatalf("valid enum failed: %v", errs)
		}
		if errs := ValidatePayloadValue("EUR", enumTy, "ccy"); len(errs) == 0 {
			t.Fatalf("expected unknown enum value to fail")
		}

		// record & vec
		recTy := RType{
			Kind: TyRecord,
			Fields: []ResolvedField{
				{Name: "sku", Ty: RType{Kind: TyStr, Min: 3, Max: 16}},
				{Name: "tags", Ty: RType{Kind: TyVec, Min: 1, Max: 3, Elem: &RType{Kind: TyStr, Min: 1, Max: 8}}},
			},
		}
		if errs := ValidatePayloadValue(map[string]any{"sku": "ABC", "tags": []any{"a", "b"}}, recTy, "payload"); len(errs) != 0 {
			t.Fatalf("valid record+vec failed: %v", errs)
		}
		if errs := ValidatePayloadValue(map[string]any{"sku": "ABC"}, recTy, "payload"); len(errs) == 0 {
			t.Fatalf("expected missing required record field to fail")
		}
		if errs := ValidatePayloadValue(map[string]any{"sku": "ABC", "tags": []any{"1", "2", "3", "4"}}, recTy, "payload"); len(errs) == 0 {
			t.Fatalf("expected vec exceeding max length to fail")
		}

		// opinion ([0,1] float simplex AND PPM [0..1_000_000] simplex)
		opTy := RType{Kind: TyOpinion}
		if errs := ValidatePayloadValue(map[string]any{"b": 0.7, "d": 0.2, "u": 0.1, "a": 0.5}, opTy, "conf"); len(errs) != 0 {
			t.Fatalf("valid [0,1] opinion failed: %v", errs)
		}
		if errs := ValidatePayloadValue(map[string]any{"b": int64(800000), "d": int64(100000), "u": int64(100000), "a": int64(500000)}, opTy, "conf"); len(errs) != 0 {
			t.Fatalf("valid PPM opinion failed: %v", errs)
		}
		if errs := ValidatePayloadValue(map[string]any{"b": 0.7, "d": 0.5, "u": 0.1, "a": 0.5}, opTy, "conf"); len(errs) == 0 {
			t.Fatalf("expected broken opinion simplex to fail")
		}
	})
}

// ============================================================================
// 2. Role Key Pinning (/open base_dir + role_pub_keys + /join)
// ============================================================================

func TestA2ABusRoleKeyPinningAndJoin(t *testing.T) {
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatalf("NewOmegaDaemon: %v", err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	// Test /open supporting base_dir to resolve (import ...) modules
	importDir := t.TempDir()
	sharedSrc := `(module "shared_bus_types")
(type OfferRec (record (sku (str 3 16)) (price (int 10 1000))))
`
	if err := os.WriteFile(filepath.Join(importDir, "shared.alang"), []byte(sharedSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	importedProtoSrc := `(module "imported_proto")
(import "shared.alang")
(protocol trade_proto
  (roles buyer seller)
  (step s1 (from buyer) (to seller) (msg offer OfferRec))
  (step s2 (from seller) (to buyer) (msg ack (str 1 32))))
`
	buyer := newBusTestAgent(t, "buyer")
	seller := newBusTestAgent(t, "seller")
	rogue := newBusTestAgent(t, "rogue")

	// CRYPTO-6: client base_dir not registered via server AllowImportRoot must return 403 E_FORBIDDEN_BASE_DIR
	var untrustedBaseOpen a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              importedProtoSrc,
		"base_dir":            importDir,
		"protocol_name":       "trade_proto",
		"require_signed_al2a": true,
		"role_pub_keys":       map[string]string{"buyer": buyer.pubHex},
	}, &untrustedBaseOpen); st != http.StatusForbidden || untrustedBaseOpen.Code != "E_FORBIDDEN_BASE_DIR" {
		t.Fatalf("expected 403 E_FORBIDDEN_BASE_DIR for unregistered client base_dir, got status=%d resp=%+v", st, untrustedBaseOpen)
	}

	// After registering a trusted import root on the server, expanding (import ...) modules is allowed
	daemon.AllowImportRoot(importDir)

	// /open pre-binding an unknown role -> 400 E_PROTOCOL_UNKNOWN_ROLE
	var badOpen a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              importedProtoSrc,
		"base_dir":            importDir,
		"protocol_name":       "trade_proto",
		"require_signed_al2a": true,
		"role_pub_keys":       map[string]string{"ghost_role": buyer.pubHex},
	}, &badOpen); st != http.StatusBadRequest || badOpen.Code != "E_PROTOCOL_UNKNOWN_ROLE" {
		t.Fatalf("expected 400 E_PROTOCOL_UNKNOWN_ROLE, got status=%d resp=%+v", st, badOpen)
	}

	// /open pre-binding the same public key to two roles -> 403 E_KEY_ALREADY_BOUND
	var dupOpen a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              importedProtoSrc,
		"base_dir":            importDir,
		"protocol_name":       "trade_proto",
		"require_signed_al2a": true,
		"role_pub_keys":       map[string]string{"buyer": buyer.pubHex, "seller": buyer.pubHex},
	}, &dupOpen); st != http.StatusForbidden || dupOpen.Code != "E_KEY_ALREADY_BOUND" {
		t.Fatalf("expected 403 E_KEY_ALREADY_BOUND, got status=%d resp=%+v", st, dupOpen)
	}

	// Normal open (with base_dir and pre-bound buyer public key)
	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              importedProtoSrc,
		"base_dir":            importDir,
		"protocol_name":       "trade_proto",
		"require_signed_al2a": true,
		"role_pub_keys":       map[string]string{"buyer": buyer.pubHex},
	}, &openResp); st != http.StatusOK || !openResp.Ok || openResp.ProtocolHash == "" || openResp.BoundRoles["buyer"] != buyer.pubHex {
		t.Fatalf("expected 200 OK open with base_dir & pre-bound buyer, got status=%d resp=%+v", st, openResp)
	}

	// /join unknown role -> 400 E_PROTOCOL_UNKNOWN_ROLE
	var joinBadRole a2aSessionJoinResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
		"session_id":  openResp.SessionID,
		"role":        "intruder",
		"pub_key_hex": rogue.pubHex,
	}, &joinBadRole); st != http.StatusBadRequest || joinBadRole.Code != "E_PROTOCOL_UNKNOWN_ROLE" {
		t.Fatalf("expected 400 E_PROTOCOL_UNKNOWN_ROLE, got status=%d resp=%+v", st, joinBadRole)
	}

	// /join invalid public key -> 400 E_INVALID_PUBKEY
	var joinBadKey a2aSessionJoinResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
		"session_id":  openResp.SessionID,
		"role":        "seller",
		"pub_key_hex": "deadbeef",
	}, &joinBadKey); st != http.StatusBadRequest || joinBadKey.Code != "E_INVALID_PUBKEY" {
		t.Fatalf("expected 400 E_INVALID_PUBKEY, got status=%d resp=%+v", st, joinBadKey)
	}

	// /join idempotent re-entry (buyer re-joins with uppercase pubkey + PoP signature) -> 200 OK
	var joinIdem a2aSessionJoinResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
		"session_id":  openResp.SessionID,
		"role":        "buyer",
		"pub_key_hex": strings.ToUpper(buyer.pubHex),
		"pop_sig_hex": SignJoinPoP(openResp.SessionID, "buyer", buyer.priv),
	}, &joinIdem); st != http.StatusOK || !joinIdem.Ok || joinIdem.PubKeyHex != buyer.pubHex {
		t.Fatalf("expected idempotent 200 OK rejoin, got status=%d resp=%+v", st, joinIdem)
	}

	// /join hijacking an already-bound role (different pubkey for buyer, even with valid PoP) -> 403 E_ROLE_ALREADY_BOUND
	var joinHijackRole a2aSessionJoinResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
		"session_id":  openResp.SessionID,
		"role":        "buyer",
		"pub_key_hex": rogue.pubHex,
		"pop_sig_hex": SignJoinPoP(openResp.SessionID, "buyer", rogue.priv),
	}, &joinHijackRole); st != http.StatusForbidden || joinHijackRole.Code != "E_ROLE_ALREADY_BOUND" {
		t.Fatalf("expected 403 E_ROLE_ALREADY_BOUND, got status=%d resp=%+v", st, joinHijackRole)
	}

	// /join reusing buyer public key to bind seller -> 403 E_KEY_ALREADY_BOUND
	var joinDupKey a2aSessionJoinResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
		"session_id":  openResp.SessionID,
		"role":        "seller",
		"pub_key_hex": buyer.pubHex,
		"pop_sig_hex": SignJoinPoP(openResp.SessionID, "seller", buyer.priv),
	}, &joinDupKey); st != http.StatusForbidden || joinDupKey.Code != "E_KEY_ALREADY_BOUND" {
		t.Fatalf("expected 403 E_KEY_ALREADY_BOUND, got status=%d resp=%+v", st, joinDupKey)
	}

	// /join valid seller binding (with Ed25519 PoP signature) -> 200 OK
	var joinSeller a2aSessionJoinResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
		"session_id":  openResp.SessionID,
		"role":        "seller",
		"pub_key_hex": seller.pubHex,
		"pop_sig_hex": SignJoinPoP(openResp.SessionID, "seller", seller.priv),
	}, &joinSeller); st != http.StatusOK || !joinSeller.Ok || joinSeller.BoundRoles["seller"] != seller.pubHex || joinSeller.ProtocolHash != openResp.ProtocolHash {
		t.Fatalf("expected 200 OK seller join, got status=%d resp=%+v", st, joinSeller)
	}
}

// ============================================================================
// 3. Impersonation Rejection, ProtocolHash Binding & Per-Role Fencing
// ============================================================================

func TestA2ABusImpersonationHashBindingAndPerRoleFencing(t *testing.T) {
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatalf("NewOmegaDaemon: %v", err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	spec := busSupplyChainSpec(t)
	buyer := newBusTestAgent(t, "buyer_agent")
	seller := newBusTestAgent(t, "seller_agent")
	escrow := newBusTestAgent(t, "escrow_verifier")

	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              spec,
		"protocol_name":       "buyer_seller_negotiation",
		"require_signed_al2a": true,
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open failed: status=%d resp=%+v", st, openResp)
	}
	protoHash := mustDecodeHash32(t, openResp.ProtocolHash)

	validQuote := map[string]any{"sku": "SKU-001", "qty": 10, "unit_price": 150.00}

	// Sending a signed envelope before binding role public key via /join -> 403 E_PROTOCOL_ROLE_UNBOUND
	var unboundResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       openResp.SessionID,
		"role":             "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{"payload": validQuote}),
	}, &unboundResp); st != http.StatusForbidden || unboundResp.Code != "E_PROTOCOL_ROLE_UNBOUND" {
		t.Fatalf("expected 403 E_PROTOCOL_ROLE_UNBOUND, got status=%d resp=%+v", st, unboundResp)
	}

	// Bind all three role public keys (with R11 Proof-of-Possession signatures)
	for _, ag := range []busTestAgent{buyer, seller, escrow} {
		var jr a2aSessionJoinResponse
		if st := busPostJSON(t, srv.URL, "/v1/a2a/session/join", map[string]any{
			"session_id":  openResp.SessionID,
			"role":        ag.role,
			"pub_key_hex": ag.pubHex,
			"pop_sig_hex": SignJoinPoP(openResp.SessionID, ag.role, ag.priv),
		}, &jr); st != http.StatusOK || !jr.Ok {
			t.Fatalf("join %s failed: status=%d resp=%+v", ag.role, st, jr)
		}
	}

	// 1) Missing AL2A signature in strict mode -> 403 E_PROTOCOL_ROLE_IMPERSONATION
	var unsignedResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer_agent",
		"payload":    validQuote,
	}, &unsignedResp); st != http.StatusForbidden || unsignedResp.Code != "E_PROTOCOL_ROLE_IMPERSONATION" {
		t.Fatalf("expected 403 E_PROTOCOL_ROLE_IMPERSONATION for unsigned step, got status=%d resp=%+v", st, unsignedResp)
	}

	// 2) Impersonating buyer_agent with seller private key -> 403 E_PROTOCOL_ROLE_IMPERSONATION
	var spoofResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       openResp.SessionID,
		"role":             "buyer_agent",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 1, map[string]any{"payload": validQuote}),
	}, &spoofResp); st != http.StatusForbidden || spoofResp.Code != "E_PROTOCOL_ROLE_IMPERSONATION" {
		t.Fatalf("expected 403 E_PROTOCOL_ROLE_IMPERSONATION for wrong key, got status=%d resp=%+v", st, spoofResp)
	}

	// 3) Zero ProtocolHash in strict mode -> 409 E_PROTOCOL_HASH_MISMATCH
	var zeroHashResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       openResp.SessionID,
		"role":             "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, [32]byte{}, 1, 1, map[string]any{"payload": validQuote}),
	}, &zeroHashResp); st != http.StatusConflict || zeroHashResp.Code != "E_PROTOCOL_HASH_MISMATCH" {
		t.Fatalf("expected 409 E_PROTOCOL_HASH_MISMATCH for zero hash, got status=%d resp=%+v", st, zeroHashResp)
	}

	// 4) Wrong ProtocolHash (including legacy name-only hash) -> 409 E_PROTOCOL_HASH_MISMATCH
	var wrongHashResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       openResp.SessionID,
		"role":             "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, sha256.Sum256([]byte("buyer_seller_negotiation")), 1, 1, map[string]any{"payload": validQuote}),
	}, &wrongHashResp); st != http.StatusConflict || wrongHashResp.Code != "E_PROTOCOL_HASH_MISMATCH" {
		t.Fatalf("expected 409 E_PROTOCOL_HASH_MISMATCH for wrong hash, got status=%d resp=%+v", st, wrongHashResp)
	}

	// 5) Invalid performative -> 400 E_INVALID_PERFORMATIVE
	var badPerfResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       openResp.SessionID,
		"role":             "buyer_agent",
		"performative":     "HACK_ME",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{"payload": validQuote}),
	}, &badPerfResp); st != http.StatusBadRequest || badPerfResp.Code != "E_INVALID_PERFORMATIVE" {
		t.Fatalf("expected 400 E_INVALID_PERFORMATIVE, got status=%d resp=%+v", st, badPerfResp)
	}

	// 6) Verify session state remains unpolluted after 5 rejections (turn_count == 0, expected_role == buyer_agent)
	var trBefore a2aSessionTranscriptResponse
	if st := busGetJSON(t, srv.URL+"/v1/a2a/session/transcript?session_id="+openResp.SessionID, &trBefore); st != http.StatusOK || trBefore.TotalTurns != 0 || len(trBefore.Messages) != 0 {
		t.Fatalf("expected untouched session state after rejections, got status=%d resp=%+v", st, trBefore)
	}

	// 7) Valid buyer_agent sends FencingToken=1 (HTTP payload intentionally wrong while signed bundle has valid QuoteReq, verifying signed payload authority)
	wireBuyer1 := buyer.signBundle(t, protoHash, 1, 1, map[string]any{
		"performative": "PROPOSE",
		"payload":      validQuote,
	})
	var step1 a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       openResp.SessionID,
		"role":             "buyer_agent",
		"payload":          map[string]any{"sku": "X", "qty": -999, "unit_price": -1}, // untrusted HTTP field must be overridden by signed bundle
		"al2a_wire_base64": wireBuyer1,
	}, &step1); st != http.StatusOK || !step1.Ok || step1.Seq != 1 || step1.ExpectedRole != "seller_agent" {
		t.Fatalf("expected buyer_agent s1 with signed bundle override to succeed, got status=%d resp=%+v", st, step1)
	}

	// 8) Independent per-role FencingToken: seller_agent can also send FencingToken=1 on counter branch (auto loop_to s1; CRYPTO-7 binds session_id and branch)
	wireSeller1 := seller.signBundle(t, protoHash, 1, 2, map[string]any{
		"session_id":   openResp.SessionID,
		"branch":       "counter",
		"performative": "PROPOSE",
		"payload":      175.50,
	})
	var step2 a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       openResp.SessionID,
		"role":             "seller_agent",
		"branch":           "counter",
		"al2a_wire_base64": wireSeller1,
	}, &step2); st != http.StatusOK || !step2.Ok || step2.ExpectedRole != "buyer_agent" || step2.CurrentStepID != "s1" {
		t.Fatalf("expected seller_agent independent FencingToken=1 counter loop to succeed, got status=%d resp=%+v", st, step2)
	}

	// 9) buyer_agent replays stale FencingToken=1 -> 409 E_STALE_FENCING_TOKEN
	var replayBuyer a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       openResp.SessionID,
		"role":             "buyer_agent",
		"al2a_wire_base64": wireBuyer1,
	}, &replayBuyer); st != http.StatusConflict || replayBuyer.Code != "E_STALE_FENCING_TOKEN" {
		t.Fatalf("expected 409 E_STALE_FENCING_TOKEN on buyer replay, got status=%d resp=%+v", st, replayBuyer)
	}

	// 10) buyer_agent advances to FencingToken=2 -> 200 OK
	wireBuyer2 := buyer.signBundle(t, protoHash, 2, 3, map[string]any{
		"performative": "PROPOSE",
		"payload":      map[string]any{"sku": "SKU-001", "qty": 12, "unit_price": 175.50},
	})
	var step3 a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       openResp.SessionID,
		"role":             "buyer_agent",
		"al2a_wire_base64": wireBuyer2,
	}, &step3); st != http.StatusOK || !step3.Ok || step3.Seq != 3 {
		t.Fatalf("expected buyer_agent FencingToken=2 to succeed, got status=%d resp=%+v", st, step3)
	}
}

// ============================================================================
// 4. Typed Wire Payload Validation (422 E_PROTOCOL_PAYLOAD_INVALID)
// ============================================================================

func TestA2ABusTypedWirePayloadValidation(t *testing.T) {
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatalf("NewOmegaDaemon: %v", err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	spec := busSupplyChainSpec(t)
	buyer := newBusTestAgent(t, "buyer_agent")

	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              spec,
		"protocol_name":       "buyer_seller_negotiation",
		"require_signed_al2a": true,
		"role_pub_keys":       map[string]string{"buyer_agent": buyer.pubHex},
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open failed: status=%d resp=%+v", st, openResp)
	}
	protoHash := mustDecodeHash32(t, openResp.ProtocolHash)

	// 1) Missing payload (and no residual) in strict mode -> 422 E_PROTOCOL_PAYLOAD_INVALID
	var missingPayload a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id":       openResp.SessionID,
		"role":             "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{"performative": "PROPOSE"}),
	}, &missingPayload); st != http.StatusUnprocessableEntity || missingPayload.Code != "E_PROTOCOL_PAYLOAD_INVALID" {
		t.Fatalf("expected 422 E_PROTOCOL_PAYLOAD_INVALID for missing payload, got status=%d resp=%+v", st, missingPayload)
	}

	// 2) Out-of-range int, too-short string, and missing field -> 422 E_PROTOCOL_PAYLOAD_INVALID + details
	var badPayload a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      map[string]any{"sku": "AB", "qty": 0}, // sku too short, qty < 1, unit_price missing
		}),
	}, &badPayload); st != http.StatusUnprocessableEntity || badPayload.Code != "E_PROTOCOL_PAYLOAD_INVALID" || len(badPayload.Details) < 3 {
		t.Fatalf("expected 422 E_PROTOCOL_PAYLOAD_INVALID with >=3 details, got status=%d resp=%+v", st, badPayload)
	}

	// 3) Valid payload -> 200 OK (prior failures did not advance FencingToken=1, so it remains usable)
	var goodPayload a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      map[string]any{"sku": "SKU-OK", "qty": 25, "unit_price": "199.95"},
		}),
	}, &goodPayload); st != http.StatusOK || !goodPayload.Ok {
		t.Fatalf("expected 200 OK for valid payload, got status=%d resp=%+v", st, goodPayload)
	}
}

// ============================================================================
// 5. Mandatory RequiresRules / RequiresMemories Enforcement
// ============================================================================

func TestA2ABusMandatoryRequiresRulesEnforcement(t *testing.T) {
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatalf("NewOmegaDaemon: %v", err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	spec := busSupplyChainSpec(t)
	buyer := newBusTestAgent(t, "buyer_agent")
	seller := newBusTestAgent(t, "seller_agent")
	escrow := newBusTestAgent(t, "escrow_verifier")

	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              spec,
		"protocol_name":       "buyer_seller_negotiation",
		"require_signed_al2a": true,
		"role_pub_keys": map[string]string{
			"buyer_agent":     buyer.pubHex,
			"seller_agent":    seller.pubHex,
			"escrow_verifier": escrow.pubHex,
		},
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open failed: status=%d resp=%+v", st, openResp)
	}
	protoHash := mustDecodeHash32(t, openResp.ProtocolHash)

	validQuote := map[string]any{"sku": "SKU-R1", "qty": 20, "unit_price": 150.00}

	// s1: buyer_agent
	var s1Resp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      validQuote,
		}),
	}, &s1Resp); st != http.StatusOK || !s1Resp.Ok {
		t.Fatalf("s1 failed: status=%d resp=%+v", st, s1Resp)
	}

	// s2_accept (requires_memory procurement_invariants):
	// 1) Omitting rule_inputs in strict mode -> 409 E_PROTOCOL_RULE_MISSING
	var missingRule a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller_agent",
		"branch":     "accept",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"session_id":   openResp.SessionID,
			"branch":       "accept",
			"performative": "ACCEPT_WITNESS",
			"payload":      validQuote,
		}),
	}, &missingRule); st != http.StatusConflict || missingRule.Code != "E_PROTOCOL_RULE_MISSING" {
		t.Fatalf("expected 409 E_PROTOCOL_RULE_MISSING, got status=%d resp=%+v", st, missingRule)
	}

	// 2) rule_inputs violating procurement_invariants (price below cost + excessive discount) -> 409 E_PROTOCOL_RULE_VIOLATED
	var violatedRule a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller_agent",
		"branch":     "accept",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"session_id":   openResp.SessionID,
			"branch":       "accept",
			"performative": "ACCEPT_WITNESS",
			"payload":      validQuote,
			"rule_inputs": map[string]any{
				"procurement_invariants": map[string]any{
					"req":          map[string]any{"sku": "SKU-R1", "qty": 20, "unit_price": 80.00},
					"cost":         120.00,
					"discount_bps": 4000,
				},
			},
		}),
	}, &violatedRule); st != http.StatusConflict || violatedRule.Code != "E_PROTOCOL_RULE_VIOLATED" {
		t.Fatalf("expected 409 E_PROTOCOL_RULE_VIOLATED, got status=%d resp=%+v", st, violatedRule)
	}

	// 3) Compliant signed rule_inputs -> 200 OK
	var passedRule a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller_agent",
		"branch":     "accept",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"session_id":   openResp.SessionID,
			"branch":       "accept",
			"performative": "ACCEPT_WITNESS",
			"payload":      validQuote,
			"rule_inputs": map[string]any{
				"procurement_invariants": map[string]any{
					"req":          validQuote,
					"cost":         100.00,
					"discount_bps": 1500,
				},
			},
		}),
	}, &passedRule); st != http.StatusOK || !passedRule.Ok || passedRule.ExpectedRole != "escrow_verifier" {
		t.Fatalf("expected 200 OK on compliant rule_inputs, got status=%d resp=%+v", st, passedRule)
	}

	// 4) Verify automatic fallback when payload fields directly match requires_rule inputs
	directRuleSpec := `(module "direct_rule_fallback")
(type Bid (record (price (int 1 1000)) (qty (int 1 100))))
(rule bid_floor
  (inputs (price (int 1 1000)) (qty (int 1 100)))
  (require (>= price 200) "bid_too_low"))
(protocol bid_proto
  (roles bidder host)
  (step s1 (from bidder) (to host) (msg submit_bid Bid) (requires_rule bid_floor)))
`
	bidder := newBusTestAgent(t, "bidder")
	var openDirect a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              directRuleSpec,
		"protocol_name":       "bid_proto",
		"require_signed_al2a": true,
		"role_pub_keys":       map[string]string{"bidder": bidder.pubHex},
	}, &openDirect); st != http.StatusOK || !openDirect.Ok {
		t.Fatalf("open direct_rule_fallback failed: status=%d resp=%+v", st, openDirect)
	}
	directHash := mustDecodeHash32(t, openDirect.ProtocolHash)

	var fallbackDeny a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openDirect.SessionID,
		"role":       "bidder",
		"al2a_wire_base64": bidder.signBundle(t, directHash, 1, 1, map[string]any{
			"payload": map[string]any{"price": 100, "qty": 5},
		}),
	}, &fallbackDeny); st != http.StatusConflict || fallbackDeny.Code != "E_PROTOCOL_RULE_VIOLATED" {
		t.Fatalf("expected 409 E_PROTOCOL_RULE_VIOLATED via payload fallback, got status=%d resp=%+v", st, fallbackDeny)
	}

	var fallbackOK a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openDirect.SessionID,
		"role":       "bidder",
		"al2a_wire_base64": bidder.signBundle(t, directHash, 1, 1, map[string]any{
			"payload": map[string]any{"price": 250, "qty": 5},
		}),
	}, &fallbackOK); st != http.StatusOK || !fallbackOK.Ok || !fallbackOK.Completed {
		t.Fatalf("expected 200 OK via payload fallback, got status=%d resp=%+v", st, fallbackOK)
	}
}

// ============================================================================
// 6. Farkas Proof Verification (422 E_INVALID_FARKAS_PROOF vs 200 verified)
// ============================================================================

func TestA2ABusFarkasProofVerification(t *testing.T) {
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatalf("NewOmegaDaemon: %v", err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	spec := busSupplyChainSpec(t)
	buyer := newBusTestAgent(t, "buyer_agent")
	seller := newBusTestAgent(t, "seller_agent")

	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              spec,
		"protocol_name":       "buyer_seller_negotiation",
		"require_signed_al2a": true,
		"role_pub_keys": map[string]string{
			"buyer_agent":  buyer.pubHex,
			"seller_agent": seller.pubHex,
		},
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open failed: status=%d resp=%+v", st, openResp)
	}
	protoHash := mustDecodeHash32(t, openResp.ProtocolHash)

	// Extract a real linear UNSAT Farkas proof
	fp, ok := ExtractFarkasProof("negotiation_price_infeasible", []LinearConstraint{
		{Label: "buyer_cap", Coeffs: map[string]int64{"price": 2}, RHS: 200},
		{Label: "seller_floor", Coeffs: map[string]int64{"price": -2}, RHS: -250},
	})
	if !ok || fp == nil {
		t.Fatalf("ExtractFarkasProof failed")
	}

	// s1: buyer submits quote
	var s1 a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      map[string]any{"sku": "SKU-FP", "qty": 10, "unit_price": 100.00},
		}),
	}, &s1); st != http.StatusOK || !s1.Ok {
		t.Fatalf("s1 failed: status=%d resp=%+v", st, s1)
	}

	// s2_abort has no requires_rule / requires_memory (R8 / CRYPTO-4): reject any freeform Farkas proof -> 422 E_INVALID_FARKAS_PROOF
	var unconstrainedFPResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller_agent",
		"branch":     "abort",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"session_id":   openResp.SessionID,
			"branch":       "abort",
			"performative": "REFUTE_FARKAS",
			"payload":      "unconstrained abort should reject Farkas proof",
			"farkas_proof": *fp,
		}),
	}, &unconstrainedFPResp); st != http.StatusUnprocessableEntity || unconstrainedFPResp.Code != "E_INVALID_FARKAS_PROOF" {
		t.Fatalf("expected 422 E_INVALID_FARKAS_PROOF on step with no requires_rule, got status=%d resp=%+v", st, unconstrainedFPResp)
	}

	// R8 valid loop: REFUTE_FARKAS step declaring (requires_rule buyer_cap) + peer ResidualPacket + GenerateFarkasRefutation
	refuteSpec := `(module "refute_farkas_bus")
(rule buyer_cap
  (inputs (price (int 0 1000)))
  (require (<= price 200) "E_BUYER_CAP"))
(protocol neg_proto
  (roles buyer_agent seller_agent)
  (step s1 (from buyer_agent) (to seller_agent) (msg PROPOSE (int 0 1000)))
  (choice (at seller_agent)
    (branch accept (step s2_accept (from seller_agent) (to buyer_agent) (msg ACCEPT_WITNESS (int 0 1000)) (requires_rule buyer_cap)))
    (branch refute (step s2_refute (from seller_agent) (to buyer_agent) (msg REFUTE_FARKAS (str 1 200)) (requires_rule buyer_cap)))))`
	sellerPrivateSpec := `(module "seller_private")
(rule seller_floor
  (inputs (price (int 0 1000)) (min_margin (int 0 500)))
  (require (>= price (+ 200 min_margin)) "E_SELLER_FLOOR"))`
	resPkt, err := PartialEvalResidual(sellerPrivateSpec, "seller_floor", map[string]any{"min_margin": 50})
	if err != nil {
		t.Fatalf("PartialEvalResidual: %v", err)
	}
	realFP, err := GenerateFarkasRefutation(refuteSpec, "buyer_cap", resPkt, "")
	if err != nil || realFP == nil {
		t.Fatalf("GenerateFarkasRefutation: %v", err)
	}

	var openRefute a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              refuteSpec,
		"protocol_name":       "neg_proto",
		"require_signed_al2a": true,
		"role_pub_keys": map[string]string{
			"buyer_agent":  buyer.pubHex,
			"seller_agent": seller.pubHex,
		},
	}, &openRefute); st != http.StatusOK || !openRefute.Ok {
		t.Fatalf("open refute_farkas_bus failed: status=%d resp=%+v", st, openRefute)
	}
	refuteHash := mustDecodeHash32(t, openRefute.ProtocolHash)

	var rStep1 a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openRefute.SessionID,
		"role":       "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, refuteHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      180,
		}),
	}, &rStep1); st != http.StatusOK || !rStep1.Ok {
		t.Fatalf("refute s1 failed: status=%d resp=%+v", st, rStep1)
	}

	// Tampered multipliers -> 422 E_INVALID_FARKAS_PROOF
	tampered := *realFP
	tampered.Multipliers = slices.Clone(realFP.Multipliers)
	tampered.Multipliers[0] = "999"
	var badFPResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openRefute.SessionID,
		"role":       "seller_agent",
		"branch":     "refute",
		"al2a_wire_base64": seller.signBundle(t, refuteHash, 1, 2, map[string]any{
			"session_id":   openRefute.SessionID,
			"branch":       "refute",
			"performative": "REFUTE_FARKAS",
			"payload":      "infeasible price window",
			"residual":     resPkt,
			"farkas_proof": tampered,
		}),
	}, &badFPResp); st != http.StatusUnprocessableEntity || badFPResp.Code != "E_INVALID_FARKAS_PROOF" {
		t.Fatalf("expected 422 E_INVALID_FARKAS_PROOF for tampered multiplier, got status=%d resp=%+v", st, badFPResp)
	}

	// Real GenerateFarkasRefutation + verified residual -> 200 OK with farkas_verified == true
	var goodFPResp a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openRefute.SessionID,
		"role":       "seller_agent",
		"branch":     "refute",
		"al2a_wire_base64": seller.signBundle(t, refuteHash, 1, 2, map[string]any{
			"session_id":   openRefute.SessionID,
			"branch":       "refute",
			"performative": "REFUTE_FARKAS",
			"payload":      "infeasible price window proven via Farkas",
			"residual":     resPkt,
			"farkas_proof": *realFP,
		}),
	}, &goodFPResp); st != http.StatusOK || !goodFPResp.Ok || goodFPResp.FarkasVerified == nil || !*goodFPResp.FarkasVerified || !goodFPResp.Completed {
		t.Fatalf("expected 200 OK with farkas_verified=true, got status=%d resp=%+v", st, goodFPResp)
	}
}

// ============================================================================
// 7. Concurrent Long-Poll /inbox Wakeup & /transcript RFC-6962 Merkle Root
// ============================================================================

func TestA2ABusLongPollInboxAndTranscriptMerkleRoot(t *testing.T) {
	daemon, err := NewOmegaDaemon(t.TempDir())
	if err != nil {
		t.Fatalf("NewOmegaDaemon: %v", err)
	}
	srv := httptest.NewServer(daemon.Handler())
	defer srv.Close()

	spec := busSupplyChainSpec(t)
	buyer := newBusTestAgent(t, "buyer_agent")
	seller := newBusTestAgent(t, "seller_agent")
	escrow := newBusTestAgent(t, "escrow_verifier")

	var openResp a2aSessionOpenResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/open", map[string]any{
		"source":              spec,
		"protocol_name":       "buyer_seller_negotiation",
		"require_signed_al2a": true,
		"role_pub_keys": map[string]string{
			"buyer_agent":     buyer.pubHex,
			"seller_agent":    seller.pubHex,
			"escrow_verifier": escrow.pubHex,
		},
	}, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("open failed: status=%d resp=%+v", st, openResp)
	}
	protoHash := mustDecodeHash32(t, openResp.ProtocolHash)

	// Verify short-timeout long poll returns an empty message list when no new messages exist
	tStart := time.Now()
	var timeoutInbox a2aSessionInboxResponse
	if st := busGetJSON(t, fmt.Sprintf("%s/v1/a2a/session/inbox?session_id=%s&role=seller_agent&since_seq=0&wait_ms=80", srv.URL, openResp.SessionID), &timeoutInbox); st != http.StatusOK || !timeoutInbox.Ok || len(timeoutInbox.Messages) != 0 || timeoutInbox.YourTurn {
		t.Fatalf("unexpected timeout inbox response: status=%d resp=%+v", st, timeoutInbox)
	}
	if elapsed := time.Since(tStart); elapsed < 50*time.Millisecond {
		t.Fatalf("expected long-poll to wait near 80ms, returned too early in %v", elapsed)
	}

	// Launch two concurrent long-poll goroutines: seller_agent and escrow_verifier waiting for their respective messages
	type inboxOutcome struct {
		status int
		resp   a2aSessionInboxResponse
		at     time.Time
	}
	sellerCh := make(chan inboxOutcome, 1)
	escrowCh := make(chan inboxOutcome, 1)

	go func() {
		var r a2aSessionInboxResponse
		st := busGetJSON(t, fmt.Sprintf("%s/v1/a2a/session/inbox?session_id=%s&role=seller_agent&since_seq=0&wait_ms=5000", srv.URL, openResp.SessionID), &r)
		sellerCh <- inboxOutcome{status: st, resp: r, at: time.Now()}
	}()
	go func() {
		var r a2aSessionInboxResponse
		st := busGetJSON(t, fmt.Sprintf("%s/v1/a2a/session/inbox?session_id=%s&role=escrow_verifier&since_seq=0&wait_ms=5000", srv.URL, openResp.SessionID), &r)
		escrowCh <- inboxOutcome{status: st, resp: r, at: time.Now()}
	}()

	time.Sleep(50 * time.Millisecond)

	validQuote := map[string]any{"sku": "SKU-LIVE", "qty": 30, "unit_price": 180.00}

	// Turn 1: buyer_agent -> seller_agent (s1)
	var step1 a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      validQuote,
		}),
	}, &step1); st != http.StatusOK || !step1.Ok {
		t.Fatalf("s1 failed: status=%d resp=%+v", st, step1)
	}

	// seller_agent should wake immediately with seq=1 while escrow_verifier is not spuriously woken
	select {
	case out := <-sellerCh:
		if out.status != http.StatusOK || !out.resp.Ok || !out.resp.YourTurn || len(out.resp.Messages) != 1 || out.resp.Messages[0].Seq != 1 || out.resp.Messages[0].FromRole != "buyer_agent" {
			t.Fatalf("unexpected seller wakeup payload: status=%d resp=%+v", out.status, out.resp)
		}
	case <-time.After(2 * time.Second):
		t.Fatalf("seller_agent long-poll did not wake up after buyer s1")
	}

	select {
	case premature := <-escrowCh:
		t.Fatalf("escrow_verifier woke prematurely before its message/turn: %+v", premature.resp)
	case <-time.After(40 * time.Millisecond):
		// Expected to still be waiting
	}

	// Turn 2: seller_agent -> escrow_verifier (s2_accept)
	var step2 a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller_agent",
		"branch":     "accept",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"session_id":   openResp.SessionID,
			"branch":       "accept",
			"performative": "ACCEPT_WITNESS",
			"payload":      validQuote,
			"rule_inputs": map[string]any{
				"procurement_invariants": map[string]any{
					"req":          validQuote,
					"cost":         120.00,
					"discount_bps": 1000,
				},
			},
		}),
	}, &step2); st != http.StatusOK || !step2.Ok {
		t.Fatalf("s2_accept failed: status=%d resp=%+v", st, step2)
	}

	// escrow_verifier should wake immediately and receive seq=2
	select {
	case out := <-escrowCh:
		if out.status != http.StatusOK || !out.resp.Ok || !out.resp.YourTurn || len(out.resp.Messages) != 1 || out.resp.Messages[0].Seq != 2 || out.resp.Messages[0].ExecutedBranch != "accept" {
			t.Fatalf("unexpected escrow wakeup payload: status=%d resp=%+v", out.status, out.resp)
		}
	case <-time.After(2 * time.Second):
		t.Fatalf("escrow_verifier long-poll did not wake up after seller s2_accept")
	}

	// Turn 3: escrow_verifier -> buyer_agent (s3_settle) -> complete session
	var step3 a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "escrow_verifier",
		"al2a_wire_base64": escrow.signBundle(t, protoHash, 1, 3, map[string]any{
			"performative": "COMMIT_RECEIPT",
			"payload":      5400.00,
		}),
	}, &step3); st != http.StatusOK || !step3.Ok || !step3.Completed {
		t.Fatalf("s3_settle failed: status=%d resp=%+v", st, step3)
	}

	// Fetch full /transcript and independently recompute RFC-6962 Merkle Root to cross-check
	var tr a2aSessionTranscriptResponse
	if st := busGetJSON(t, srv.URL+"/v1/a2a/session/transcript?session_id="+openResp.SessionID, &tr); st != http.StatusOK || !tr.Ok {
		t.Fatalf("GET /transcript failed: status=%d resp=%+v", st, tr)
	}
	if tr.TotalTurns != 3 || len(tr.Messages) != 3 || tr.TotalWireBytes <= 0 || !tr.State.Completed {
		t.Fatalf("unexpected transcript summary: turns=%d msgs=%d wireBytes=%d completed=%v", tr.TotalTurns, len(tr.Messages), tr.TotalWireBytes, tr.State.Completed)
	}
	if tr.ProtocolHash != openResp.ProtocolHash || len(tr.BoundRoles) != 3 || !tr.RequireSignedAL2A {
		t.Fatalf("unexpected transcript metadata: hash=%s bound=%v strict=%v", tr.ProtocolHash, tr.BoundRoles, tr.RequireSignedAL2A)
	}

	// Independently recompute MTH(D[0:3]) per RFC-6962 Section 2.1:
	// k = 2 -> interior(interior(leaf0, leaf1), leaf2)
	leafHashes := make([][32]byte, len(tr.Messages))
	sumWire := 0
	for i, m := range tr.Messages {
		sumWire += m.WireBytes
		rawLeaf, err := json.Marshal(m)
		if err != nil {
			t.Fatalf("marshal transcript message %d: %v", i, err)
		}
		leafHashes[i] = merkleHashLeafBytes(rawLeaf)
	}
	if sumWire != tr.TotalWireBytes {
		t.Fatalf("total_wire_bytes mismatch: got %d, sum=%d", tr.TotalWireBytes, sumWire)
	}
	wantRoot := merkleHashInterior(merkleHashInterior(leafHashes[0], leafHashes[1]), leafHashes[2])
	wantRootHex := hex.EncodeToString(wantRoot[:])
	if tr.TranscriptMerkleRoot != wantRootHex {
		t.Fatalf("RFC-6962 transcript_merkle_root mismatch:\ngot:  %s\nwant: %s", tr.TranscriptMerkleRoot, wantRootHex)
	}

	// Verify tampering with a single field invalidates the Merkle Root
	tamperedMsg := tr.Messages[1]
	tamperedMsg.Performative = "PROPOSE"
	tamperedRaw, _ := json.Marshal(tamperedMsg)
	tamperedRoot := merkleHashInterior(merkleHashInterior(leafHashes[0], merkleHashLeafBytes(tamperedRaw)), leafHashes[2])
	if hex.EncodeToString(tamperedRoot[:]) == tr.TranscriptMerkleRoot {
		t.Fatalf("expected tampered message to produce a different Merkle root")
	}
}

// ============================================================================
// 8. Serverless Local Bus (--store) & Crash-Resilient Restart Recovery (v2.2.0)
// ============================================================================

func TestA2ABusServerlessLocalStoreAndRestartRecovery(t *testing.T) {
	storeDir := t.TempDir()
	spec := busSupplyChainSpec(t)
	buyer := newBusTestAgent(t, "buyer_agent")
	seller := newBusTestAgent(t, "seller_agent")
	escrow := newBusTestAgent(t, "escrow_verifier")

	execLocal := func(method, pathAndQuery string, body any, waitMs int, dst any) int {
		t.Helper()
		code, raw, err := ExecuteLocalBus(storeDir, method, pathAndQuery, body, waitMs)
		if err != nil {
			t.Fatalf("ExecuteLocalBus %s %s failed: %v", method, pathAndQuery, err)
		}
		if dst != nil {
			if err := json.Unmarshal(raw, dst); err != nil {
				t.Fatalf("decode local bus response %s: %v\nraw=%s", pathAndQuery, err, string(raw))
			}
		}
		return code
	}

	// 1. Serverless open + join (zero TCP server!)
	var openResp a2aSessionOpenResponse
	if st := execLocal(http.MethodPost, "/v1/a2a/session/open", map[string]any{
		"source":              spec,
		"protocol_name":       "buyer_seller_negotiation",
		"require_signed_al2a": true,
	}, 0, &openResp); st != http.StatusOK || !openResp.Ok {
		t.Fatalf("serverless open failed: status=%d resp=%+v", st, openResp)
	}
	protoHash := mustDecodeHash32(t, openResp.ProtocolHash)

	for _, ag := range []busTestAgent{buyer, seller, escrow} {
		var jr a2aSessionJoinResponse
		if st := execLocal(http.MethodPost, "/v1/a2a/session/join", map[string]any{
			"session_id":  openResp.SessionID,
			"role":        ag.role,
			"pub_key_hex": ag.pubHex,
			"pop_sig_hex": SignJoinPoP(openResp.SessionID, ag.role, ag.priv),
		}, 0, &jr); st != http.StatusOK || !jr.Ok {
			t.Fatalf("serverless join %s failed: status=%d resp=%+v", ag.role, st, jr)
		}
	}

	// 2. Concurrent serverless long-poll inbox waiting for buyer Turn 1
	inboxCh := make(chan a2aSessionInboxResponse, 1)
	go func() {
		var r a2aSessionInboxResponse
		st := execLocal(http.MethodGet, fmt.Sprintf("/v1/a2a/session/inbox?session_id=%s&role=seller_agent&since_seq=0&wait_ms=3000", openResp.SessionID), nil, 3000, &r)
		if st != http.StatusOK {
			t.Errorf("concurrent local inbox failed: status=%d", st)
		}
		inboxCh <- r
	}()
	time.Sleep(80 * time.Millisecond)

	// Turn 1: buyer proposes (fencing=1)
	validQuote := map[string]any{"sku": "SKU-SRV", "qty": 20, "unit_price": 160.00}
	var step1 a2aSessionStepResponse
	if st := execLocal(http.MethodPost, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "buyer_agent",
		"al2a_wire_base64": buyer.signBundle(t, protoHash, 1, 1, map[string]any{
			"performative": "PROPOSE",
			"payload":      validQuote,
		}),
	}, 0, &step1); st != http.StatusOK || !step1.Ok {
		t.Fatalf("serverless s1 failed: status=%d resp=%+v", st, step1)
	}

	select {
	case inbox := <-inboxCh:
		if !inbox.Ok || !inbox.YourTurn || len(inbox.Messages) != 1 || inbox.Messages[0].Seq != 1 {
			t.Fatalf("expected seller local inbox to wake with seq=1, got %+v", inbox)
		}
	case <-time.After(4 * time.Second):
		t.Fatalf("serverless local inbox timed out waiting for file update")
	}

	// 3. Simulate crash/restart: load a brand-new OmegaDaemon from the same storeDir mid-session!
	restartedDaemon, err := NewOmegaDaemon(storeDir)
	if err != nil {
		t.Fatalf("restarted NewOmegaDaemon failed: %v", err)
	}
	srv := httptest.NewServer(restartedDaemon.Handler())
	defer srv.Close()

	// Turn 2 via restarted daemon: seller accepts with rule_inputs (fencing=1)
	var step2 a2aSessionStepResponse
	if st := busPostJSON(t, srv.URL, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "seller_agent",
		"branch":     "accept",
		"al2a_wire_base64": seller.signBundle(t, protoHash, 1, 2, map[string]any{
			"session_id":   openResp.SessionID,
			"branch":       "accept",
			"performative": "ACCEPT_WITNESS",
			"payload":      validQuote,
			"rule_inputs": map[string]any{
				"procurement_invariants": map[string]any{
					"req":          validQuote,
					"cost":         120.00,
					"discount_bps": 1000,
				},
			},
		}),
	}, &step2); st != http.StatusOK || !step2.Ok || step2.ExpectedRole != "escrow_verifier" {
		t.Fatalf("restarted daemon s2_accept failed: status=%d resp=%+v", st, step2)
	}

	// Replay check after restart: escrow tries stale fencing=0 -> rejected!
	var replayResp a2aSessionStepResponse
	if st := execLocal(http.MethodPost, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "escrow_verifier",
		"al2a_wire_base64": escrow.signBundle(t, protoHash, 0, 3, map[string]any{
			"performative": "COMMIT_RECEIPT",
			"payload":      3200.00,
		}),
	}, 0, &replayResp); st != http.StatusConflict || replayResp.Code != "E_STALE_FENCING_TOKEN" {
		t.Fatalf("expected 409 E_STALE_FENCING_TOKEN for fencing=0, got status=%d resp=%+v", st, replayResp)
	}

	// Turn 3 via serverless local bus: escrow settles (fencing=1) -> completed!
	var step3 a2aSessionStepResponse
	if st := execLocal(http.MethodPost, "/v1/a2a/session/step", map[string]any{
		"session_id": openResp.SessionID,
		"role":       "escrow_verifier",
		"al2a_wire_base64": escrow.signBundle(t, protoHash, 1, 3, map[string]any{
			"performative": "COMMIT_RECEIPT",
			"payload":      3200.00,
		}),
	}, 0, &step3); st != http.StatusOK || !step3.Ok || !step3.Completed {
		t.Fatalf("serverless s3_settle failed: status=%d resp=%+v", st, step3)
	}

	// 4. Transcript via serverless local bus
	var tr a2aSessionTranscriptResponse
	if st := execLocal(http.MethodGet, "/v1/a2a/session/transcript?session_id="+openResp.SessionID, nil, 0, &tr); st != http.StatusOK || !tr.Ok {
		t.Fatalf("serverless transcript failed: status=%d resp=%+v", st, tr)
	}
	if tr.TotalTurns != 3 || len(tr.Messages) != 3 || !tr.State.Completed || tr.TranscriptMerkleRoot == "" {
		t.Fatalf("unexpected serverless transcript: %+v", tr)
	}
}

func TestCASStoreStatusDigest(t *testing.T) {
	storeDir := t.TempDir()
	store, err := OpenCASStore(storeDir)
	if err != nil {
		t.Fatalf("OpenCASStore: %v", err)
	}

	specE1 := `(module "cog_test")
(memory left_brain_mem
  (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (discount (int 0 50)))
  (invariant (<= discount 30) "cap_30" (note "initial baseline")))
(rule check_ok
  (inputs (x (int 0 100)))
  (require (>= x 10) "min_10"))`

	rec1, err := store.CommitModule(specE1, false, "tester", "")
	if err != nil || !rec1.Ok {
		t.Fatalf("commit e1 failed: err=%v rec=%+v", err, rec1)
	}

	specE2 := fmt.Sprintf(`(module "cog_test")
(memory left_brain_mem
  (epoch 2) (parent_hash "%s") (evolution tighten)
  (inputs (discount (int 0 50)))
  (invariant (<= discount 20) "cap_20" (note "tightened after audit")))
(rule check_ok
  (inputs (x (int 0 100)))
  (require (>= x 10) "min_10"))`, rec1.ObjectHash)

	rec2, err := store.CommitModule(specE2, false, "tester", "")
	if err != nil || !rec2.Ok {
		t.Fatalf("commit e2 failed: err=%v rec=%+v", err, rec2)
	}

	st, err := store.Status()
	if err != nil {
		t.Fatalf("store.Status failed: %v", err)
	}
	if !st.Ok || !st.IntegrityOk || st.TreeSize < 2 || st.MerkleRoot == "" {
		t.Fatalf("unexpected CAS status header: %+v", st)
	}
	if len(st.ActiveMemories) != 1 || st.ActiveMemories[0].Unit != "left_brain_mem" || st.ActiveMemories[0].Epoch != 2 {
		t.Fatalf("expected active memory left_brain_mem@epoch2, got: %+v", st.ActiveMemories)
	}
	if len(st.ActiveMemories[0].Invariants) == 0 || !strings.Contains(st.ActiveMemories[0].Invariants[0], "tightened after audit") {
		t.Fatalf("expected invariant note in status digest, got: %+v", st.ActiveMemories[0].Invariants)
	}
	if len(st.LatestModules) != 1 || st.LatestModules[0].Module != "cog_test" || len(st.LatestModules[0].Rules) != 1 {
		t.Fatalf("unexpected latest modules digest: %+v", st.LatestModules)
	}
}
