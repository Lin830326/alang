package alang

import (
	"bufio"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"
)

// CASRejectedEvent records a rejected commit attempt (e.g. contradictory rule, unauthorized relaxation) in audit/rejected.jsonl,
// separate from the RFC-6962 committed object log audit/log.jsonl so Merkle integrity is never disrupted.
type CASRejectedEvent struct {
	TimestampUnixMicro int64  `json:"timestamp_unix_micro"`
	Module             string `json:"module,omitempty"`
	Unit               string `json:"unit,omitempty"`
	Author             string `json:"author,omitempty"`
	ErrorCode          string `json:"error_code"`
	Classification     string `json:"classification,omitempty"`
	Message            string `json:"message"`
}

// CASInvariantDiff records the change to a single memory invariant between adjacent epochs.
type CASInvariantDiff struct {
	Code    string `json:"code"`
	Change  string `json:"change"` // ADDED | REMOVED | TIGHTENED | RELAXED | MODIFIED
	OldExpr string `json:"old_expr,omitempty"`
	NewExpr string `json:"new_expr,omitempty"`
	Note    string `json:"note,omitempty"`
}

// CASHistoryEntry records the epoch diff snapshot of a single memory unit on a commit.
type CASHistoryEntry struct {
	AuditIndex         int                `json:"audit_index"`
	TimestampUnixMicro int64              `json:"timestamp_unix_micro"`
	Module             string             `json:"module"`
	Unit               string             `json:"unit"`
	Epoch              int64              `json:"epoch"`
	ObjectHash         string             `json:"object_hash"`
	Author             string             `json:"author"`
	EvolutionStatus    string             `json:"evolution_status"` // GENESIS | STRICT_TIGHTENING | EQUIVALENT | CONTROLLED_RELAXATION | UPDATED
	Changes            []CASInvariantDiff `json:"changes,omitempty"`
}

// CASHistoryReport aggregates cross-epoch human-readable change history and rejected attempts for a CAS store.
type CASHistoryReport struct {
	Ok             bool               `json:"ok"`
	StoreDir       string             `json:"store_dir"`
	UnitFilter     string             `json:"unit_filter,omitempty"`
	Entries        []CASHistoryEntry  `json:"entries"`
	RejectedEvents []CASRejectedEvent `json:"rejected_events,omitempty"`
}

func (s *CASStore) rejectedLogPath() string {
	return filepath.Join(s.dir, "audit", "rejected.jsonl")
}

func (s *CASStore) humanTrustPath() string {
	return filepath.Join(s.dir, "trust", "human.pub")
}

func (s *CASStore) spentTokensPath() string {
	return filepath.Join(s.dir, "trust", "spent_tokens.jsonl")
}

// TrustRotationMessage returns the canonical message signed for RotateHumanTrust key rotation (R7).
func TrustRotationMessage(oldPubHex, newPubHex string) []byte {
	return []byte("ALANG_ROTATE_TRUST_V1:" + strings.ToLower(strings.TrimSpace(oldPubHex)) + "->" + strings.ToLower(strings.TrimSpace(newPubHex)))
}

// SignTrustRotation signs a trust-root rotation statement with the old human private key, returning a 128-hex Ed25519 signature (R7).
func SignTrustRotation(oldPubHex, newPubHex string, oldPriv ed25519.PrivateKey) string {
	if len(oldPriv) != ed25519.PrivateKeySize {
		return ""
	}
	return hex.EncodeToString(ed25519.Sign(oldPriv, TrustRotationMessage(oldPubHex, newPubHex)))
}

// ComputeRelaxationSpecHash computes the canonical ALIR hash of a target .alang spec (matching ProofCertificate.ModuleHash)
// for binding one-time relaxation authorization via SignRelaxationCapToken (R7).
func ComputeRelaxationSpecHash(src, baseDir string) (string, error) {
	res := Compile(src, CompileOptions{Z3: false, Strict: false, BaseDir: baseDir})
	if !res.Ok {
		return "", fmt.Errorf("compile spec for hash failed: %s", firstDiagMsg(res.Diagnostics))
	}
	flatAst := res.Ast
	flatAst.Imports = nil
	alirProg, err := CompileToALIR(flatAst)
	if err != nil {
		return "", fmt.Errorf("compile ALIR for spec hash failed: %w", err)
	}
	return hex.EncodeToString(alirProg.Digest[:]), nil
}

// InitHumanTrust pins the human authorizer's 64-hex Ed25519 public key to .alang-cas/trust/human.pub.
// Once enabled, memory/world relaxation commits require a one-time CapabilityToken signed by this key and bound to the target SpecHash; --human-authorized alone is rejected.
// If trust/human.pub already exists, overwriting is strictly refused (E_TRUST_ALREADY_INITIALIZED); use RotateHumanTrust instead (R7).
func (s *CASStore) InitHumanTrust(pubHex string) error {
	if s.readOnly {
		return errors.New("E_CAS_READ_ONLY: CAS store opened read-only")
	}
	norm := strings.ToLower(strings.TrimSpace(pubHex))
	if _, err := parseEd25519PublicKey(norm); err != nil {
		return fmt.Errorf("invalid human public key: %w", err)
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	return withAtomicDirLock(s.commitLockPath(), 15*time.Second, 120*time.Second, func() error {
		if _, err := os.Stat(s.humanTrustPath()); err == nil {
			return errors.New("E_TRUST_ALREADY_INITIALIZED: trust/human.pub already exists; use RotateHumanTrust with old key signature")
		} else if !os.IsNotExist(err) {
			return err
		}
		if err := os.MkdirAll(filepath.Dir(s.humanTrustPath()), 0o755); err != nil {
			return err
		}
		return writeFileAtomic(s.humanTrustPath(), []byte(norm+"\n"))
	})
}

// RotateHumanTrust verifies an Ed25519 signature over "ALANG_ROTATE_TRUST_V1:<oldPub>-><newPub>" using the currently pinned old key,
// atomically rotates trust/human.pub, and appends the rotation event to the tamper-evident RFC-6962 audit/log.jsonl (R7).
func (s *CASStore) RotateHumanTrust(newPubHex, oldKeySigHex, author string) error {
	if s.readOnly {
		return errors.New("E_CAS_READ_ONLY: CAS store opened read-only")
	}
	normNew := strings.ToLower(strings.TrimSpace(newPubHex))
	if _, err := parseEd25519PublicKey(normNew); err != nil {
		return fmt.Errorf("E_INVALID_PUBKEY: invalid new human public key: %w", err)
	}
	sigBytes, err := hex.DecodeString(strings.TrimSpace(oldKeySigHex))
	if err != nil || len(sigBytes) != ed25519.SignatureSize {
		return errors.New("E_TRUST_ROTATION_INVALID_SIG: invalid Ed25519 rotation signature encoding")
	}

	s.mu.Lock()
	defer s.mu.Unlock()
	return withAtomicDirLock(s.commitLockPath(), 15*time.Second, 120*time.Second, func() error {
		if err := s.loadAuditLogLocked(); err != nil {
			return fmt.Errorf("E_CAS_CORRUPT_AUDIT: %w", err)
		}
		rawOld, err := os.ReadFile(s.humanTrustPath())
		if err != nil {
			if os.IsNotExist(err) {
				return errors.New("E_TRUST_NOT_INITIALIZED: trust/human.pub is not initialized")
			}
			return err
		}
		oldPubHex := strings.ToLower(strings.TrimSpace(string(rawOld)))
		oldPub, err := parseEd25519PublicKey(oldPubHex)
		if err != nil {
			return fmt.Errorf("E_TRUST_CORRUPT: pinned trust/human.pub invalid: %w", err)
		}
		msg := TrustRotationMessage(oldPubHex, normNew)
		if !ed25519.Verify(oldPub, msg, sigBytes) {
			return errors.New("E_TRUST_ROTATION_INVALID_SIG: Ed25519 signature verification failed against pinned trust/human.pub")
		}

		if err := writeFileAtomic(s.humanTrustPath(), []byte(normNew+"\n")); err != nil {
			return err
		}

		authorName := strings.TrimSpace(author)
		if authorName == "" {
			authorName = "human"
		}
		msgSum := sha256.Sum256(msg)
		leaf := AuditLeaf{
			Index:              len(s.leaves),
			TimestampUnixMicro: time.Now().UnixMicro(),
			Kind:               "trust_rotate",
			Module:             "trust",
			Unit:               "human.pub",
			ObjectHash:         hex.EncodeToString(msgSum[:]),
			Author:             authorName,
			Detail:             oldPubHex + "->" + normNew,
		}
		leafLine, mErr := json.Marshal(leaf)
		if mErr != nil {
			return mErr
		}
		leafHash := merkleHashLeafBytes(leafLine)
		f, oErr := os.OpenFile(s.auditLogPath(), os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
		if oErr != nil {
			return oErr
		}
		if _, wErr := f.Write(append(leafLine, '\n')); wErr != nil {
			_ = f.Close()
			return wErr
		}
		if sErr := f.Sync(); sErr != nil {
			_ = f.Close()
			return sErr
		}
		if cErr := f.Close(); cErr != nil {
			return cErr
		}
		s.leaves = append(s.leaves, leaf)
		s.leafHashes = append(s.leafHashes, leafHash)
		return nil
	})
}

// HasHumanTrust checks whether a human authorization public key is pinned at .alang-cas/trust/human.pub.
func (s *CASStore) HasHumanTrust() bool {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.hasHumanTrustLocked()
}

func (s *CASStore) hasHumanTrustLocked() bool {
	b, err := os.ReadFile(s.humanTrustPath())
	return err == nil && strings.TrimSpace(string(b)) != ""
}

type casSpentTokenRecord struct {
	Keys             []string `json:"keys"`
	TokenID          string   `json:"token_id,omitempty"`
	PrincipalID      string   `json:"principal_id,omitempty"`
	SpecHash         string   `json:"spec_hash,omitempty"`
	ObjectHash       string   `json:"object_hash,omitempty"`
	Author           string   `json:"author,omitempty"`
	SpentAtUnixMicro int64    `json:"spent_at_unix_micro"`
}

func casTokenReplayKeys(tok CapabilityToken) []string {
	var keys []string
	if sigNorm := strings.ToLower(strings.TrimSpace(tok.SigHex)); sigNorm != "" {
		sum := sha256.Sum256([]byte("alang-cap-sig-v1:" + sigNorm))
		keys = append(keys, "sig:"+hex.EncodeToString(sum[:]))
	}
	if idNorm := strings.TrimSpace(tok.TokenID); idNorm != "" {
		keys = append(keys, "id:"+idNorm)
	}
	return keys
}

func (s *CASStore) isCapTokenSpentLocked(tok CapabilityToken) (bool, error) {
	wantKeys := casTokenReplayKeys(tok)
	if len(wantKeys) == 0 {
		return false, nil
	}
	f, err := os.Open(s.spentTokensPath())
	if err != nil {
		if os.IsNotExist(err) {
			return false, nil
		}
		return false, fmt.Errorf("open spent tokens ledger: %w", err)
	}
	defer f.Close()

	wantSet := make(map[string]bool, len(wantKeys))
	for _, k := range wantKeys {
		wantSet[k] = true
	}

	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 16*1024), 4*1024*1024)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var rec casSpentTokenRecord
		if err := json.Unmarshal([]byte(line), &rec); err != nil {
			return false, fmt.Errorf("corrupted spent tokens ledger: %w", err)
		}
		for _, k := range rec.Keys {
			if wantSet[k] {
				return true, nil
			}
		}
	}
	if err := sc.Err(); err != nil {
		return false, fmt.Errorf("scan spent tokens ledger: %w", err)
	}
	return false, nil
}

func (s *CASStore) recordSpentCapTokenLocked(tok CapabilityToken, objectHash, author string) error {
	if s.readOnly {
		return errors.New("E_CAS_READ_ONLY: CAS store opened read-only")
	}
	keys := casTokenReplayKeys(tok)
	if len(keys) == 0 {
		return nil
	}
	if err := os.MkdirAll(filepath.Dir(s.spentTokensPath()), 0o755); err != nil {
		return err
	}
	rec := casSpentTokenRecord{
		Keys:             keys,
		TokenID:          strings.TrimSpace(tok.TokenID),
		PrincipalID:      strings.TrimSpace(tok.PrincipalID),
		SpecHash:         strings.ToLower(strings.TrimSpace(tok.SpecHash)),
		ObjectHash:       objectHash,
		Author:           author,
		SpentAtUnixMicro: time.Now().UnixMicro(),
	}
	line, err := json.Marshal(rec)
	if err != nil {
		return err
	}
	f, err := os.OpenFile(s.spentTokensPath(), os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return err
	}
	if _, err := f.Write(append(line, '\n')); err != nil {
		_ = f.Close()
		return err
	}
	if err := f.Sync(); err != nil {
		_ = f.Close()
		return err
	}
	return f.Close()
}

func (s *CASStore) verifyHumanCapTokenLocked(tok *CapabilityToken, allowedSpecHashes, allowedGates []string) error {
	rawPub, err := os.ReadFile(s.humanTrustPath())
	if err != nil {
		return errors.New("human trust store not initialized")
	}
	pinnedPub := strings.ToLower(strings.TrimSpace(string(rawPub)))
	if tok == nil {
		return errors.New("E_CAPABILITY_TOKEN_REQUIRED: human trust key is pinned in .alang-cas/trust/human.pub; relaxation requires an Ed25519-signed CapabilityToken (--cap-token)")
	}
	if !strings.EqualFold(strings.TrimSpace(tok.PubKeyHex), pinnedPub) {
		return errors.New("E_CAPABILITY_TOKEN_REQUIRED: capability token public key does not match pinned .alang-cas/trust/human.pub")
	}
	// R7: require finite expiration > 0 and non-empty target SpecHash binding to prevent universal immortal tokens
	if tok.ExpiresUnixMicro <= 0 {
		return errors.New("E_EXPIRED_CAPABILITY: relaxation capability token requires finite positive expires_unix_micro")
	}
	tokSpec := strings.ToLower(strings.TrimSpace(tok.SpecHash))
	if tokSpec == "" {
		return errors.New("E_CAPABILITY_TOKEN_REQUIRED: relaxation capability token requires non-empty spec_hash bound to target module or unit")
	}
	matchedSpec := ""
	for _, cand := range allowedSpecHashes {
		if strings.EqualFold(strings.TrimSpace(cand), tokSpec) {
			matchedSpec = strings.TrimSpace(cand)
			break
		}
	}
	if matchedSpec == "" {
		return fmt.Errorf("E_CAPABILITY_TOKEN_REQUIRED: capability token spec_hash %q does not match target module/unit hash", tok.SpecHash)
	}
	// R7: check persisted consumed-token replay ledger
	spent, sErr := s.isCapTokenSpentLocked(*tok)
	if sErr != nil {
		return fmt.Errorf("E_CAPABILITY_TOKEN_REQUIRED: %w", sErr)
	}
	if spent {
		return errors.New("E_CAPABILITY_TOKEN_REPLAYED: capability token has already been spent (replay blocked)")
	}

	if len(allowedGates) == 0 {
		allowedGates = []string{"relax_memory", "*"}
	}
	var lastErr error
	for _, g := range allowedGates {
		if err := VerifyCapabilityToken(*tok, "human", g, matchedSpec); err == nil {
			return nil
		} else {
			lastErr = err
		}
	}
	return fmt.Errorf("E_CAPABILITY_TOKEN_REQUIRED: %w", lastErr)
}

func (s *CASStore) appendRejectedEventLocked(ev CASRejectedEvent) {
	if s.readOnly {
		return
	}
	if ev.TimestampUnixMicro == 0 {
		ev.TimestampUnixMicro = time.Now().UnixMicro()
	}
	if strings.TrimSpace(ev.Author) == "" {
		ev.Author = "anonymous"
	}
	line, err := json.Marshal(ev)
	if err != nil {
		return
	}
	f, err := os.OpenFile(s.rejectedLogPath(), os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return
	}
	_, _ = f.Write(append(line, '\n'))
	_ = f.Sync()
	_ = f.Close()
}

func (s *CASStore) loadRejectedEventsLocked(unitFilter string) []CASRejectedEvent {
	f, err := os.Open(s.rejectedLogPath())
	if err != nil {
		return nil
	}
	defer f.Close()

	var out []CASRejectedEvent
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 32*1024), 4*1024*1024)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var ev CASRejectedEvent
		if err := json.Unmarshal([]byte(line), &ev); err != nil {
			continue
		}
		if unitFilter != "" && ev.Unit != "" && ev.Unit != unitFilter {
			continue
		}
		out = append(out, ev)
	}
	return out
}

func casCompactType(t RType) string {
	switch t.Kind {
	case TyInt:
		return fmt.Sprintf("i[%d..%d]", t.Min, t.Max)
	case TyDecimal:
		div := float64(pow10(t.Scale))
		return fmt.Sprintf("d[%s..%s]s%d",
			strconv.FormatFloat(float64(t.Min)/div, 'f', -1, 64),
			strconv.FormatFloat(float64(t.Max)/div, 'f', -1, 64),
			t.Scale)
	case TyStr:
		return fmt.Sprintf("s[%d..%d]", t.Min, t.Max)
	case TyBool:
		return "bool"
	case TyDate:
		return "date"
	case TyEnum:
		return "enum(" + strings.Join(t.Values, "|") + ")"
	case TyVec:
		elem := "any"
		if t.Elem != nil {
			elem = casCompactType(*t.Elem)
		}
		return fmt.Sprintf("vec<%s>[%d..%d]", elem, t.Min, t.Max)
	case TyOpinion:
		return "opinion"
	case TyRecord:
		return "rec:" + t.Name
	default:
		return string(t.Kind)
	}
}

func casShortHash(h string) string {
	if len(h) > 8 {
		return h[:8]
	}
	return h
}

func casSanitizeLine(s string) string {
	if s == "" {
		return ""
	}
	var sb strings.Builder
	sb.Grow(len(s))
	for _, r := range s {
		switch r {
		case '\r', '\n', '\u2028', '\u2029', '\x00':
			sb.WriteByte(' ')
		default:
			sb.WriteRune(r)
		}
	}
	return strings.TrimSpace(sb.String())
}

func casCompactStorePath(storeDir string) string {
	clean := filepath.ToSlash(filepath.Clean(storeDir))
	if wd, err := os.Getwd(); err == nil {
		if rel, rErr := filepath.Rel(wd, storeDir); rErr == nil {
			relSlash := filepath.ToSlash(rel)
			if !strings.HasPrefix(relSlash, "..") && len(relSlash) < len(clean) {
				return relSlash
			}
		}
	}
	parts := strings.Split(strings.Trim(clean, "/"), "/")
	if len(parts) > 2 {
		return ".../" + parts[len(parts)-2] + "/" + parts[len(parts)-1]
	}
	return clean
}

// CompactStatus outputs a dense, minimal single-line-per-item summary (more compact than Markdown tables at 300+ rules) for low-token AI wakeup.
func (s *CASStore) CompactStatus() (string, error) {
	st, err := s.Status()
	if err != nil {
		return "", err
	}
	s.mu.RLock()
	hasTrust := s.hasHumanTrustLocked()
	s.mu.RUnlock()

	var sb strings.Builder
	trustTag := ""
	if hasTrust {
		trustTag = " trust=pinned"
	}
	fmt.Fprintf(&sb, "# CAS %s | tree=%d root=%s ok=%v%s\n", casSanitizeLine(casCompactStorePath(st.StoreDir)), st.TreeSize, casShortHash(st.MerkleRoot), st.IntegrityOk, trustTag)

	// Read compact invariants of each active memory (avoiding verbose JSON and repeated metadata fields)
	for _, mem := range st.ActiveMemories {
		fmt.Fprintf(&sb, "@mem %s e%d (%s)\n", casSanitizeLine(mem.Unit), mem.Epoch, casShortHash(mem.HeadHash))
		srcText, err := s.GetSource(mem.HeadHash)
		if err != nil {
			for _, inv := range mem.Invariants {
				fmt.Fprintf(&sb, "  %s\n", casSanitizeLine(inv))
			}
			continue
		}
		comp := Compile(srcText, CompileOptions{Z3: false, Strict: false})
		if !comp.Ok {
			for _, inv := range mem.Invariants {
				fmt.Fprintf(&sb, "  %s\n", casSanitizeLine(inv))
			}
			continue
		}
		for _, m := range comp.Ast.Memories {
			if m.Name != mem.Unit {
				continue
			}
			for _, inv := range m.Invariants {
				expr := explainFormatExpr(inv.Expr, false)
				expr = strings.ReplaceAll(expr, "≤", "<=")
				expr = strings.ReplaceAll(expr, "≥", ">=")
				expr = strings.ReplaceAll(expr, "≠", "!=")
				if inv.Note != "" {
					fmt.Fprintf(&sb, "  %s ; %s\n", casSanitizeLine(expr), casSanitizeLine(inv.Note))
				} else if inv.Code != "" {
					fmt.Fprintf(&sb, "  %s [%s]\n", casSanitizeLine(expr), casSanitizeLine(inv.Code))
				} else {
					fmt.Fprintf(&sb, "  %s\n", casSanitizeLine(expr))
				}
			}
			break
		}
	}

	for _, mod := range st.LatestModules {
		srcText, err := s.GetSource(mod.ObjectHash)
		if err != nil {
			continue
		}
		comp := Compile(srcText, CompileOptions{Z3: false, Strict: false})
		if !comp.Ok {
			continue
		}
		for _, r := range comp.Ast.Rules {
			var ins []string
			for _, f := range r.Resolved {
				ins = append(ins, f.Name+":"+casCompactType(f.Ty))
			}
			fmt.Fprintf(&sb, "@rule %s(%s) requires=%d (%s)\n",
				casSanitizeLine(r.Name), strings.Join(ins, ", "), len(r.Requires), casShortHash(mod.ObjectHash))
		}
		for _, tr := range comp.Ast.Transforms {
			fmt.Fprintf(&sb, "@transform %s inputs=%d outputs=%d (%s)\n",
				casSanitizeLine(tr.Name), len(tr.Inputs), len(tr.Outputs), casShortHash(mod.ObjectHash))
		}
		for _, fl := range comp.Ast.Flows {
			fmt.Fprintf(&sb, "@flow %s states=%d gates=%d (%s)\n",
				casSanitizeLine(fl.Name), len(fl.States), len(fl.Gates), casShortHash(mod.ObjectHash))
		}
		for _, pr := range comp.Ast.Protocols {
			fmt.Fprintf(&sb, "@protocol %s roles=[%s] (%s)\n",
				casSanitizeLine(pr.Name), strings.Join(pr.Roles, ","), casShortHash(mod.ObjectHash))
		}
		for _, w := range comp.Ast.Worlds {
			fmt.Fprintf(&sb, "@world %s e%d entities=%d facts=%d threads=%d (%s)\n",
				casSanitizeLine(w.Name), w.Epoch, len(w.Entities), len(w.Facts), len(w.Threads), casShortHash(mod.ObjectHash))
		}
	}

	// List active A2A sessions on the local bus (F19: lets cold-started agents immediately see ongoing negotiations)
	busSessDir := filepath.Join(s.dir, "bus", "sessions")
	if entries, err := os.ReadDir(busSessDir); err == nil {
		for _, ent := range entries {
			if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".json") || strings.HasPrefix(ent.Name(), ".cas-tmp-") {
				continue
			}
			raw, rErr := os.ReadFile(filepath.Join(busSessDir, ent.Name()))
			if rErr != nil {
				continue
			}
			var rec persistedMPSTSession
			if json.Unmarshal(raw, &rec) != nil || rec.ID == "" {
				continue
			}
			fmt.Fprintf(&sb, "@bus %s proto=%s turns=%d signed=%v\n",
				casSanitizeLine(rec.ID), casSanitizeLine(rec.ProtocolName), rec.TurnCount, rec.RequireSignedAL2A)
		}
	}
	return sb.String(), nil
}

func casNormalizeExpr(e *Expr) string {
	if e == nil {
		return ""
	}
	s := explainFormatExpr(e, false)
	s = strings.ReplaceAll(s, "≤", "<=")
	s = strings.ReplaceAll(s, "≥", ">=")
	s = strings.ReplaceAll(s, "≠", "!=")
	return strings.TrimSpace(s)
}

func casUnitEvoStatus(detail, unit string) string {
	if strings.TrimSpace(detail) == "" {
		return ""
	}
	for _, part := range strings.Split(detail, ",") {
		part = strings.TrimSpace(part)
		u, st, ok := strings.Cut(part, ":")
		if ok && strings.TrimSpace(u) == unit {
			return strings.TrimSpace(st)
		}
	}
	return ""
}

// HistoryDiff reconstructs cross-epoch change history for every memory and world unit (added, removed, tightened, relaxed, and world continuity diffs) along with rejected attempts.
func (s *CASStore) HistoryDiff(unitFilter string) (CASHistoryReport, error) {
	s.mu.Lock()
	_ = s.loadAuditLogLocked()
	leaves := make([]AuditLeaf, len(s.leaves))
	copy(leaves, s.leaves)
	rejected := s.loadRejectedEventsLocked(unitFilter)
	s.mu.Unlock()

	type invSnap struct {
		code string
		expr string
		note string
	}
	prevByUnit := map[string][]invSnap{}
	prevWorldByUnit := map[string]WorldDecl{}
	entries := make([]CASHistoryEntry, 0)

	for _, leaf := range leaves {
		if leaf.Kind != "memory_commit" && leaf.Kind != "memory_evolve" && leaf.Kind != "module_commit" && leaf.Kind != "world_commit" && leaf.Kind != "world_evolve" {
			continue
		}
		srcText, err := s.GetSource(leaf.ObjectHash)
		if err != nil {
			continue
		}
		comp := Compile(srcText, CompileOptions{Z3: false, Strict: false})
		if !comp.Ok {
			continue
		}
		for _, m := range comp.Ast.Memories {
			if unitFilter != "" && m.Name != unitFilter {
				continue
			}
			cur := make([]invSnap, 0, len(m.Invariants))
			curByCode := make(map[string]invSnap, len(m.Invariants))
			for _, inv := range m.Invariants {
				sn := invSnap{
					code: inv.Code,
					expr: casNormalizeExpr(inv.Expr),
					note: inv.Note,
				}
				cur = append(cur, sn)
				curByCode[sn.code] = sn
			}

			prev, existed := prevByUnit[m.Name]
			evoStatus := casUnitEvoStatus(leaf.Detail, m.Name)
			var diffs []CASInvariantDiff

			if !existed {
				if evoStatus == "" {
					evoStatus = "GENESIS"
				}
				for _, sn := range cur {
					diffs = append(diffs, CASInvariantDiff{
						Code:    sn.code,
						Change:  "ADDED",
						NewExpr: sn.expr,
						Note:    sn.note,
					})
				}
			} else {
				if evoStatus == "" {
					evoStatus = "UPDATED"
				}
				prevByCode := make(map[string]invSnap, len(prev))
				for _, p := range prev {
					prevByCode[p.code] = p
				}
				for _, sn := range cur {
					oldSn, had := prevByCode[sn.code]
					if !had {
						diffs = append(diffs, CASInvariantDiff{
							Code:    sn.code,
							Change:  "ADDED",
							NewExpr: sn.expr,
							Note:    sn.note,
						})
						continue
					}
					if oldSn.expr != sn.expr {
						chg := "MODIFIED"
						switch evoStatus {
						case "STRICT_TIGHTENING":
							chg = "TIGHTENED"
						case "CONTROLLED_RELAXATION":
							chg = "RELAXED"
						}
						diffs = append(diffs, CASInvariantDiff{
							Code:    sn.code,
							Change:  chg,
							OldExpr: oldSn.expr,
							NewExpr: sn.expr,
							Note:    sn.note,
						})
					}
				}
				for _, p := range prev {
					if _, still := curByCode[p.code]; !still {
						diffs = append(diffs, CASInvariantDiff{
							Code:    p.code,
							Change:  "REMOVED",
							OldExpr: p.expr,
							Note:    p.note,
						})
					}
				}
				slices.SortFunc(diffs, func(a, b CASInvariantDiff) int {
					return strings.Compare(a.Code, b.Code)
				})
			}

			entries = append(entries, CASHistoryEntry{
				AuditIndex:         leaf.Index,
				TimestampUnixMicro: leaf.TimestampUnixMicro,
				Module:             leaf.Module,
				Unit:               m.Name,
				Epoch:              m.Epoch,
				ObjectHash:         leaf.ObjectHash,
				Author:             leaf.Author,
				EvolutionStatus:    evoStatus,
				Changes:            diffs,
			})
			prevByUnit[m.Name] = cur
		}

		// F23: also include cross-epoch World evolution diffs (entity attrs, thread statuses, persistent ban additions/removals)
		for _, w := range comp.Ast.Worlds {
			if unitFilter != "" && w.Name != unitFilter {
				continue
			}
			prevW, existed := prevWorldByUnit[w.Name]
			var wDiffs []CASInvariantDiff
			evoStatus := "WORLD_GENESIS"
			if !existed {
				for _, fb := range w.Forbids {
					wDiffs = append(wDiffs, CASInvariantDiff{
						Code:    fb.Code,
						Change:  "ADDED",
						NewExpr: "forbid: " + fb.Description,
					})
				}
				for _, th := range w.Threads {
					wDiffs = append(wDiffs, CASInvariantDiff{
						Code:    "thread:" + th.ID,
						Change:  "ADDED",
						NewExpr: th.Status,
						Note:    th.Note,
					})
				}
			} else {
				evoStatus = "WORLD_EVOLVED"
				wDiffs = casDiffWorlds(prevW, w)
			}
			if !existed || len(wDiffs) > 0 || prevW.Epoch != w.Epoch || unitFilter == w.Name {
				entries = append(entries, CASHistoryEntry{
					AuditIndex:         leaf.Index,
					TimestampUnixMicro: leaf.TimestampUnixMicro,
					Module:             leaf.Module,
					Unit:               w.Name,
					Epoch:              w.Epoch,
					ObjectHash:         leaf.ObjectHash,
					Author:             leaf.Author,
					EvolutionStatus:    evoStatus,
					Changes:            wDiffs,
				})
			}
			prevWorldByUnit[w.Name] = w
		}
	}

	return CASHistoryReport{
		Ok:             true,
		StoreDir:       filepath.ToSlash(s.dir),
		UnitFilter:     unitFilter,
		Entries:        entries,
		RejectedEvents: rejected,
	}, nil
}

func casDiffWorlds(oldW, newW WorldDecl) []CASInvariantDiff {
	var diffs []CASInvariantDiff

	// 1. Entity attribute changes
	oldAttrs := map[string]string{}
	for _, e := range oldW.Entities {
		for _, a := range e.Attrs {
			oldAttrs[e.ID+"."+a.Key] = a.Value
		}
	}
	newAttrs := map[string]string{}
	for _, e := range newW.Entities {
		for _, a := range e.Attrs {
			newAttrs[e.ID+"."+a.Key] = a.Value
		}
	}
	for k, nv := range newAttrs {
		if ov, ok := oldAttrs[k]; !ok {
			diffs = append(diffs, CASInvariantDiff{Code: "attr:" + k, Change: "ADDED", NewExpr: nv})
		} else if ov != nv {
			diffs = append(diffs, CASInvariantDiff{Code: "attr:" + k, Change: "MODIFIED", OldExpr: ov, NewExpr: nv})
		}
	}
	for k, ov := range oldAttrs {
		if _, ok := newAttrs[k]; !ok {
			diffs = append(diffs, CASInvariantDiff{Code: "attr:" + k, Change: "REMOVED", OldExpr: ov})
		}
	}

	// 2. Thread status changes
	oldThreads := map[string]string{}
	for _, th := range oldW.Threads {
		oldThreads[th.ID] = th.Status
	}
	newThreads := map[string]string{}
	for _, th := range newW.Threads {
		newThreads[th.ID] = th.Status
	}
	for id, ns := range newThreads {
		if osStatus, ok := oldThreads[id]; !ok {
			diffs = append(diffs, CASInvariantDiff{Code: "thread:" + id, Change: "ADDED", NewExpr: ns})
		} else if osStatus != ns {
			diffs = append(diffs, CASInvariantDiff{Code: "thread:" + id, Change: "MODIFIED", OldExpr: osStatus, NewExpr: ns})
		}
	}
	for id, osStatus := range oldThreads {
		if _, ok := newThreads[id]; !ok {
			diffs = append(diffs, CASInvariantDiff{Code: "thread:" + id, Change: "REMOVED", OldExpr: osStatus})
		}
	}

	// 3. World top-level persistent ban additions/removals
	oldForbids := map[string]string{}
	for _, fb := range oldW.Forbids {
		oldForbids[fb.Code] = fb.Description
	}
	newForbids := map[string]string{}
	for _, fb := range newW.Forbids {
		newForbids[fb.Code] = fb.Description
	}
	for code, desc := range newForbids {
		if _, ok := oldForbids[code]; !ok {
			diffs = append(diffs, CASInvariantDiff{Code: code, Change: "ADDED", NewExpr: "forbid: " + desc})
		}
	}
	for code, desc := range oldForbids {
		if _, ok := newForbids[code]; !ok {
			diffs = append(diffs, CASInvariantDiff{Code: code, Change: "REMOVED", OldExpr: "forbid: " + desc})
		}
	}

	slices.SortFunc(diffs, func(a, b CASInvariantDiff) int {
		return strings.Compare(a.Code, b.Code)
	})
	return diffs
}

// FormatHistoryCompact formats a CASHistoryReport into concise readable text for quick AI post-mortem auditing.
func FormatHistoryCompact(rep CASHistoryReport) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "# CAS HISTORY %s | commits=%d rejected=%d\n", casSanitizeLine(rep.StoreDir), len(rep.Entries), len(rep.RejectedEvents))
	for _, e := range rep.Entries {
		fmt.Fprintf(&sb, "[#%d] %s e%d (%s) by=%s status=%s\n",
			e.AuditIndex, casSanitizeLine(e.Unit), e.Epoch, casShortHash(e.ObjectHash), casSanitizeLine(e.Author), casSanitizeLine(e.EvolutionStatus))
		for _, ch := range e.Changes {
			switch ch.Change {
			case "ADDED":
				fmt.Fprintf(&sb, "  + [%s] %s", casSanitizeLine(ch.Code), casSanitizeLine(ch.NewExpr))
			case "REMOVED":
				fmt.Fprintf(&sb, "  - [%s] %s", casSanitizeLine(ch.Code), casSanitizeLine(ch.OldExpr))
			default:
				fmt.Fprintf(&sb, "  ~ [%s] (%s) %s -> %s", casSanitizeLine(ch.Code), casSanitizeLine(ch.Change), casSanitizeLine(ch.OldExpr), casSanitizeLine(ch.NewExpr))
			}
			if ch.Note != "" {
				fmt.Fprintf(&sb, " ; %s", casSanitizeLine(ch.Note))
			}
			sb.WriteByte('\n')
		}
	}
	if len(rep.RejectedEvents) > 0 {
		sb.WriteString("# REJECTED ATTEMPTS\n")
		for _, r := range rep.RejectedEvents {
			fmt.Fprintf(&sb, "  ! unit=%s by=%s code=%s class=%s msg=%s\n",
				casSanitizeLine(r.Unit), casSanitizeLine(r.Author), casSanitizeLine(r.ErrorCode), casSanitizeLine(r.Classification), casSanitizeLine(r.Message))
		}
	}
	return sb.String()
}
