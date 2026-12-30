package alang

import (
	"bytes"
	"crypto/ed25519"
	"crypto/rand"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math/big"
	"slices"
	"strings"
	"sync"
	"time"
)

// CapabilityToken represents an Ed25519-signed Principal-Bound Capability Token
// authorizing a specific principal (human / verifier / agent) to pass designated gates in a flow, using monotonic FencingToken and one-time TokenID to prevent replay and split-brain.
type CapabilityToken struct {
	Version          int      `json:"version"`
	TokenID          string   `json:"token_id,omitempty"`
	PrincipalKind    string   `json:"principal_kind"`
	PrincipalID      string   `json:"principal_id"`
	AllowedGates     []string `json:"allowed_gates"`
	SpecHash         string   `json:"spec_hash"`
	FencingToken     uint64   `json:"fencing_token"`
	AncestryMask     uint64   `json:"ancestry_mask,omitempty"`
	ExpiresUnixMicro int64    `json:"expires_unix_micro"`
	PubKeyHex        string   `json:"pub_key"`
	SigHex           string   `json:"sig"`
}

const capabilityDomainPrefix = "alang-cap-v1:"

type capabilitySignBody struct {
	Version          int      `json:"version"`
	TokenID          string   `json:"token_id,omitempty"`
	PrincipalKind    string   `json:"principal_kind"`
	PrincipalID      string   `json:"principal_id"`
	AllowedGates     []string `json:"allowed_gates"`
	SpecHash         string   `json:"spec_hash"`
	FencingToken     uint64   `json:"fencing_token"`
	AncestryMask     uint64   `json:"ancestry_mask,omitempty"`
	ExpiresUnixMicro int64    `json:"expires_unix_micro"`
	PubKeyHex        string   `json:"pub_key"`
}

func capabilityPayloadBytes(tok CapabilityToken) ([]byte, error) {
	gates := tok.AllowedGates
	if gates == nil {
		gates = []string{}
	}
	body := capabilitySignBody{
		Version:          tok.Version,
		TokenID:          tok.TokenID,
		PrincipalKind:    tok.PrincipalKind,
		PrincipalID:      tok.PrincipalID,
		AllowedGates:     gates,
		SpecHash:         tok.SpecHash,
		FencingToken:     tok.FencingToken,
		AncestryMask:     tok.AncestryMask,
		ExpiresUnixMicro: tok.ExpiresUnixMicro,
		PubKeyHex:        tok.PubKeyHex,
	}
	raw, err := json.Marshal(body)
	if err != nil {
		return nil, err
	}
	out := make([]byte, len(capabilityDomainPrefix)+len(raw))
	copy(out, capabilityDomainPrefix)
	copy(out[len(capabilityDomainPrefix):], raw)
	return out, nil
}

func parseEd25519PrivateKey(privHex string) (ed25519.PrivateKey, error) {
	raw, err := hex.DecodeString(strings.TrimSpace(privHex))
	if err != nil {
		return nil, fmt.Errorf("E_INVALID_CAPABILITY_SIG: invalid private key hex: %w", err)
	}
	switch len(raw) {
	case ed25519.PrivateKeySize:
		return ed25519.PrivateKey(raw), nil
	case ed25519.SeedSize:
		return ed25519.NewKeyFromSeed(raw), nil
	default:
		return nil, fmt.Errorf("E_INVALID_CAPABILITY_SIG: invalid Ed25519 private key size %d", len(raw))
	}
}

var (
	ed25519FieldP    = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 255), big.NewInt(19))
	ed25519FieldExp  = new(big.Int).Rsh(new(big.Int).Sub(ed25519FieldP, big.NewInt(1)), 1)
	ed25519CurveD, _ = new(big.Int).SetString("37095705934669439343138083508754565189542113879843219016388785533085940283555", 10)
	ed25519SmallPts  = [][]byte{
		// Reject all-zero and small-order (order 1/2/4/8) Edwards25519 weak points to prevent spoofing or signature verification bypasses
		mustDecodeHex32("0000000000000000000000000000000000000000000000000000000000000000"),
		mustDecodeHex32("0000000000000000000000000000000000000000000000000000000000000080"),
		mustDecodeHex32("0100000000000000000000000000000000000000000000000000000000000000"),
		mustDecodeHex32("0100000000000000000000000000000000000000000000000000000000000080"),
		mustDecodeHex32("ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"),
		mustDecodeHex32("ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"),
		mustDecodeHex32("c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a"),
		mustDecodeHex32("c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa"),
		mustDecodeHex32("26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05"),
		mustDecodeHex32("26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85"),
	}
)

func mustDecodeHex32(s string) []byte {
	b, _ := hex.DecodeString(s)
	return b
}

// validateEd25519PublicKeyBytes verifies that a 32-byte encoding is a valid, canonical, non-small-order (non-zero / non-identity) Edwards25519 curve point (R11 / R7).
func validateEd25519PublicKeyBytes(raw []byte) error {
	if len(raw) != ed25519.PublicKeySize {
		return fmt.Errorf("invalid Ed25519 public key size %d", len(raw))
	}
	for _, weak := range ed25519SmallPts {
		if bytes.Equal(raw, weak) {
			return fmt.Errorf("rejected all-zero or low-order Ed25519 public key")
		}
	}
	// RFC 8032: little-endian 255-bit y coordinate must be strictly less than p = 2^255 - 19
	var yBE [32]byte
	for i := 0; i < 32; i++ {
		yBE[31-i] = raw[i]
	}
	yBE[0] &= 0x7f
	y := new(big.Int).SetBytes(yBE[:])
	if y.Cmp(ed25519FieldP) >= 0 {
		return fmt.Errorf("non-canonical Ed25519 public key (y >= p)")
	}
	// Verify curve equation -x^2 + y^2 = 1 + d*x^2*y^2 has a non-zero solution in F_p: u = y^2 - 1, v = d*y^2 + 1, (u*v)^((p-1)/2) == 1 (mod p)
	y2 := new(big.Int).Mul(y, y)
	y2.Mod(y2, ed25519FieldP)

	one := big.NewInt(1)
	u := new(big.Int).Sub(y2, one)
	u.Mod(u, ed25519FieldP)
	if u.Sign() == 0 {
		return fmt.Errorf("rejected degenerate Ed25519 public key")
	}

	v := new(big.Int).Mul(ed25519CurveD, y2)
	v.Add(v, one)
	v.Mod(v, ed25519FieldP)
	if v.Sign() == 0 {
		return fmt.Errorf("invalid Ed25519 curve point")
	}

	uv := new(big.Int).Mul(u, v)
	uv.Mod(uv, ed25519FieldP)
	legendre := new(big.Int).Exp(uv, ed25519FieldExp, ed25519FieldP)
	if legendre.Cmp(one) != 0 {
		return fmt.Errorf("bytes do not decode to a valid Ed25519 curve point")
	}
	return nil
}

func parseEd25519PublicKey(pubHex string) (ed25519.PublicKey, error) {
	raw, err := hex.DecodeString(strings.TrimSpace(pubHex))
	if err != nil {
		return nil, fmt.Errorf("E_INVALID_CAPABILITY_SIG: invalid public key hex: %w", err)
	}
	if err := validateEd25519PublicKeyBytes(raw); err != nil {
		return nil, fmt.Errorf("E_INVALID_CAPABILITY_SIG: %w", err)
	}
	return ed25519.PublicKey(raw), nil
}

// GenerateEd25519KeyPair generates a fresh Ed25519 public/private keypair (hex-encoded).
func GenerateEd25519KeyPair() (pubHex, privHex string, err error) {
	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		return "", "", fmt.Errorf("failed to generate Ed25519 key pair: %w", err)
	}
	return hex.EncodeToString(pub), hex.EncodeToString(priv), nil
}

// SignCapabilityToken signs a capability token with an Ed25519 private key and populates its public key and version.
func SignCapabilityToken(tok CapabilityToken, privHex string) (CapabilityToken, error) {
	priv, err := parseEd25519PrivateKey(privHex)
	if err != nil {
		return CapabilityToken{}, err
	}
	pub := priv.Public().(ed25519.PublicKey)

	signed := tok
	if signed.Version == 0 {
		signed.Version = 1
	}
	if signed.AllowedGates != nil {
		signed.AllowedGates = slices.Clone(signed.AllowedGates)
	} else {
		signed.AllowedGates = []string{}
	}
	signed.PubKeyHex = hex.EncodeToString(pub)
	signed.SigHex = ""

	payload, err := capabilityPayloadBytes(signed)
	if err != nil {
		return CapabilityToken{}, fmt.Errorf("E_INVALID_CAPABILITY_SIG: failed to serialize token payload: %w", err)
	}
	sig := ed25519.Sign(priv, payload)
	signed.SigHex = hex.EncodeToString(sig)
	return signed, nil
}

// SignRelaxationCapToken issues a one-time human relaxation authorization token bound to a target SpecHash with finite TTL (ttlSec > 0) (R7),
// for use with `alang cas authorize-relax` and controlled relaxation workflows.
func SignRelaxationCapToken(priv ed25519.PrivateKey, id, specHash string, gates []string, ttlSec int64) (CapabilityToken, error) {
	if len(priv) != ed25519.PrivateKeySize {
		return CapabilityToken{}, fmt.Errorf("E_INVALID_CAPABILITY_SIG: invalid Ed25519 private key size %d", len(priv))
	}
	normSpec := strings.ToLower(strings.TrimSpace(specHash))
	if normSpec == "" {
		return CapabilityToken{}, fmt.Errorf("E_INVALID_CAPABILITY_SIG: relaxation capability token requires non-empty spec_hash")
	}
	if ttlSec <= 0 {
		return CapabilityToken{}, fmt.Errorf("E_EXPIRED_CAPABILITY: relaxation capability token requires positive ttlSec (got %d)", ttlSec)
	}
	tokID := strings.TrimSpace(id)
	if tokID == "" {
		var nonce [16]byte
		if _, err := rand.Read(nonce[:]); err != nil {
			return CapabilityToken{}, fmt.Errorf("E_INVALID_CAPABILITY_SIG: generate token nonce: %w", err)
		}
		tokID = "relax-" + hex.EncodeToString(nonce[:])
	}
	cleanGates := make([]string, 0, len(gates))
	for _, g := range gates {
		if tg := strings.TrimSpace(g); tg != "" && !slices.Contains(cleanGates, tg) {
			cleanGates = append(cleanGates, tg)
		}
	}
	if len(cleanGates) == 0 {
		cleanGates = []string{"relax_memory"}
	}
	now := time.Now()
	tok := CapabilityToken{
		Version:          1,
		TokenID:          tokID,
		PrincipalKind:    "human",
		PrincipalID:      tokID,
		AllowedGates:     cleanGates,
		SpecHash:         normSpec,
		FencingToken:     uint64(now.UnixMicro()),
		ExpiresUnixMicro: now.Add(time.Duration(ttlSec) * time.Second).UnixMicro(),
	}
	return SignCapabilityToken(tok, hex.EncodeToString(priv))
}

// VerifyCapabilityToken verifies a capability token's Ed25519 signature, expiration, spec hash, principal identity, and gate authorization.
func VerifyCapabilityToken(tok CapabilityToken, requiredPrincipal, requiredGate, expectedSpecHash string) error {
	pub, err := parseEd25519PublicKey(tok.PubKeyHex)
	if err != nil {
		return err
	}
	sig, err := hex.DecodeString(strings.TrimSpace(tok.SigHex))
	if err != nil {
		return fmt.Errorf("E_INVALID_CAPABILITY_SIG: invalid signature hex: %w", err)
	}
	if len(sig) != ed25519.SignatureSize {
		return fmt.Errorf("E_INVALID_CAPABILITY_SIG: invalid Ed25519 signature size %d", len(sig))
	}

	payload, err := capabilityPayloadBytes(tok)
	if err != nil {
		return fmt.Errorf("E_INVALID_CAPABILITY_SIG: failed to serialize token payload: %w", err)
	}
	if !ed25519.Verify(pub, payload, sig) {
		return fmt.Errorf("E_INVALID_CAPABILITY_SIG: Ed25519 signature verification failed")
	}

	if tok.ExpiresUnixMicro <= 0 {
		return fmt.Errorf("E_EXPIRED_CAPABILITY: capability token requires positive finite expires_unix_micro (got %d)", tok.ExpiresUnixMicro)
	}
	if time.Now().UnixMicro() > tok.ExpiresUnixMicro {
		return fmt.Errorf("E_EXPIRED_CAPABILITY: capability token expired at %d", tok.ExpiresUnixMicro)
	}

	if expHash := strings.TrimSpace(expectedSpecHash); expHash != "" {
		if !strings.EqualFold(strings.TrimSpace(tok.SpecHash), expHash) {
			return fmt.Errorf("E_PRINCIPAL_UNAUTHORIZED: spec_hash mismatch (got %q, expected %q)", tok.SpecHash, expHash)
		}
	}

	if reqP := strings.TrimSpace(requiredPrincipal); reqP != "" && reqP != "any" {
		if strings.TrimSpace(tok.PrincipalKind) != reqP {
			return fmt.Errorf("E_PRINCIPAL_UNAUTHORIZED: required principal %q, got %q", reqP, tok.PrincipalKind)
		}
	}

	if reqG := strings.TrimSpace(requiredGate); reqG != "" {
		if !slices.Contains(tok.AllowedGates, reqG) {
			return fmt.Errorf("E_PRINCIPAL_UNAUTHORIZED: gate %q is not permitted by capability token", reqG)
		}
	}

	return nil
}

// AttenuateCapabilityToken narrows a parent capability token to a smaller subset of gates and re-signs it (privilege escalation is strictly forbidden).
func AttenuateCapabilityToken(parent CapabilityToken, narrowerGates []string, privHex string) (CapabilityToken, error) {
	if err := VerifyCapabilityToken(parent, "", "", ""); err != nil {
		return CapabilityToken{}, err
	}
	attenuated := make([]string, 0, len(narrowerGates))
	for _, g := range narrowerGates {
		if !slices.Contains(parent.AllowedGates, g) {
			return CapabilityToken{}, fmt.Errorf("E_PRINCIPAL_UNAUTHORIZED: cannot attenuate token with gate %q not in parent allowed_gates", g)
		}
		if !slices.Contains(attenuated, g) {
			attenuated = append(attenuated, g)
		}
	}
	child := CapabilityToken{
		Version:          parent.Version,
		TokenID:          parent.TokenID,
		PrincipalKind:    parent.PrincipalKind,
		PrincipalID:      parent.PrincipalID,
		AllowedGates:     attenuated,
		SpecHash:         parent.SpecHash,
		FencingToken:     parent.FencingToken,
		AncestryMask:     parent.AncestryMask,
		ExpiresUnixMicro: parent.ExpiresUnixMicro,
	}
	return SignCapabilityToken(child, privHex)
}

// FencingTracker tracks monotonically increasing fencing tokens per session/flow in a thread-safe manner to prevent replay and stale writes.
type FencingTracker struct {
	mu   sync.Mutex
	last map[string]uint64
}

// NewFencingTracker creates a new FencingTracker instance.
func NewFencingTracker() *FencingTracker {
	return &FencingTracker{
		last: make(map[string]uint64),
	}
}

// checkStale checks read-only whether a token is stale (so state machines can reject stale tokens before mutating state).
func (f *FencingTracker) checkStale(sessionID string, token uint64) error {
	f.mu.Lock()
	defer f.mu.Unlock()
	lastSeen := f.last[sessionID]
	if token <= lastSeen {
		return fmt.Errorf("E_STALE_FENCING_TOKEN: session %q received fencing token %d <= last seen %d", sessionID, token, lastSeen)
	}
	return nil
}

// ValidateAndAdvance verifies that token is strictly greater than the last seen token for sessionID; otherwise returns E_STALE_FENCING_TOKEN.
func (f *FencingTracker) ValidateAndAdvance(sessionID string, token uint64) error {
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.last == nil {
		f.last = make(map[string]uint64)
	}
	lastSeen := f.last[sessionID]
	if token <= lastSeen {
		return fmt.Errorf("E_STALE_FENCING_TOKEN: session %q received fencing token %d <= last seen %d", sessionID, token, lastSeen)
	}
	f.last[sessionID] = token
	return nil
}

// lastSeen returns the highest fencing token seen so far for the given scope (read-only, used by inbox to hint next_fencing_by_role).
func (f *FencingTracker) lastSeen(scope string) uint64 {
	if f == nil {
		return 0
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	return f.last[scope]
}

// rollbackSessionToken reverts a single scope's fencing token to its previous value on persistence failure, preventing memory/disk split-brain.
func (f *FencingTracker) rollbackSessionToken(scope string, prev uint64, hadPrev bool) {
	if f == nil {
		return
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.last == nil {
		return
	}
	if hadPrev {
		f.last[scope] = prev
	} else {
		delete(f.last, scope)
	}
}

// exportSessionTokens exports a snapshot of fencing tokens for sessionID (including "<sessionID>:<role>" sub-scopes) for session persistence.
func (f *FencingTracker) exportSessionTokens(sessionID string) map[string]uint64 {
	f.mu.Lock()
	defer f.mu.Unlock()
	out := make(map[string]uint64)
	prefix := sessionID + ":"
	for k, v := range f.last {
		if k == sessionID || strings.HasPrefix(k, prefix) {
			out[k] = v
		}
	}
	return out
}

// importTokens restores persisted fencing tokens (taking the max to stay monotonic and prevent replay).
func (f *FencingTracker) importTokens(tokens map[string]uint64) {
	if len(tokens) == 0 {
		return
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.last == nil {
		f.last = make(map[string]uint64, len(tokens))
	}
	for k, v := range tokens {
		if v > f.last[k] {
			f.last[k] = v
		}
	}
}
