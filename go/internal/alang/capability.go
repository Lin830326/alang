package alang

import (
	"crypto/ed25519"
	"crypto/rand"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"slices"
	"strings"
	"sync"
	"time"
)

// CapabilityToken 表示經 Ed25519 簽章的主體綁定能力憑證（Principal-Bound Capability Token），
// 用於授權特定主體（human / verifier / agent）在狀態機中通過指定閘門，並以單調遞增 FencingToken 防止重放與分裂腦。
type CapabilityToken struct {
	Version          int      `json:"version"`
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

func parseEd25519PublicKey(pubHex string) (ed25519.PublicKey, error) {
	raw, err := hex.DecodeString(strings.TrimSpace(pubHex))
	if err != nil {
		return nil, fmt.Errorf("E_INVALID_CAPABILITY_SIG: invalid public key hex: %w", err)
	}
	if len(raw) != ed25519.PublicKeySize {
		return nil, fmt.Errorf("E_INVALID_CAPABILITY_SIG: invalid Ed25519 public key size %d", len(raw))
	}
	return ed25519.PublicKey(raw), nil
}

// GenerateEd25519KeyPair 產生一組全新的 Ed25519 公私鑰（十六進位編碼）。
func GenerateEd25519KeyPair() (pubHex, privHex string, err error) {
	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		return "", "", fmt.Errorf("failed to generate Ed25519 key pair: %w", err)
	}
	return hex.EncodeToString(pub), hex.EncodeToString(priv), nil
}

// SignCapabilityToken 以 Ed25519 私鑰對能力憑證進行簽章，並自動填入對應公鑰與版本號。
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

// VerifyCapabilityToken 驗證能力憑證的 Ed25519 簽章、有效期、規格雜湊、主體身分與閘門授權。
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

	if tok.ExpiresUnixMicro < 0 {
		return fmt.Errorf("E_EXPIRED_CAPABILITY: invalid negative expires_unix_micro %d", tok.ExpiresUnixMicro)
	}
	if tok.ExpiresUnixMicro > 0 && time.Now().UnixMicro() > tok.ExpiresUnixMicro {
		return fmt.Errorf("E_EXPIRED_CAPABILITY: capability token expired at %d", tok.ExpiresUnixMicro)
	}

	if expectedSpecHash != "" && tok.SpecHash != expectedSpecHash {
		return fmt.Errorf("E_PRINCIPAL_UNAUTHORIZED: spec_hash mismatch (got %q, expected %q)", tok.SpecHash, expectedSpecHash)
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

// AttenuateCapabilityToken 將父能力憑證縮限至更窄的閘門子集合並重新簽章（嚴禁提權）。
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

// FencingTracker 以執行緒安全方式追蹤各會話／流程的單調遞增隔離權杖（Fencing Token），防止重放與過期指令寫入。
type FencingTracker struct {
	mu   sync.Mutex
	last map[string]uint64
}

// NewFencingTracker 建立全新的 FencingTracker 實例。
func NewFencingTracker() *FencingTracker {
	return &FencingTracker{
		last: make(map[string]uint64),
	}
}

// checkStale 以唯讀方式檢核權杖是否過期（供狀態機在提交轉換前提前拒絕過期權杖而不汙染狀態）。
func (f *FencingTracker) checkStale(sessionID string, token uint64) error {
	f.mu.Lock()
	defer f.mu.Unlock()
	lastSeen := f.last[sessionID]
	if token <= lastSeen {
		return fmt.Errorf("E_STALE_FENCING_TOKEN: session %q received fencing token %d <= last seen %d", sessionID, token, lastSeen)
	}
	return nil
}

// ValidateAndAdvance 檢查 token 是否嚴格大於該 sessionID 最近一次見過的權杖；若否則回傳 E_STALE_FENCING_TOKEN。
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

// lastSeen 回傳指定作用域目前最新見過的隔離權杖值（唯讀，供 inbox 提示 next_fencing_by_role）。
func (f *FencingTracker) lastSeen(scope string) uint64 {
	if f == nil {
		return 0
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	return f.last[scope]
}

// rollbackSessionToken 在持久化失敗時回退單一作用域的隔離權杖至先前記錄值，防止狀態與持久化分裂。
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

// exportSessionTokens 匯出指定 sessionID（含 "<sessionID>:<role>" 子作用域）的隔離權杖快照，供持久化會話落盤。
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

// importTokens 還原持久化的隔離權杖（取最大值單調遞增，防止重放）。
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
