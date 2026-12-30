package alang

import (
	"bufio"
	"bytes"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math/bits"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"
)

// AuditLeaf represents a single tamper-evident event leaf written to the RFC-6962 transparent audit log (audit/log.jsonl).
type AuditLeaf struct {
	Index              int    `json:"index"`
	TimestampUnixMicro int64  `json:"timestamp_unix_micro"`
	Kind               string `json:"kind"`
	Module             string `json:"module"`
	Unit               string `json:"unit,omitempty"`
	ObjectHash         string `json:"object_hash"`
	Author             string `json:"author"`
	Detail             string `json:"detail,omitempty"`
}

// MerkleInclusionProof is an RFC-6962 leaf inclusion proof (Audit Path) allowing independent verifiers to recompute the root hash without downloading the full log.
type MerkleInclusionProof struct {
	LeafIndex int      `json:"leaf_index"`
	TreeSize  int      `json:"tree_size"`
	LeafHash  string   `json:"leaf_hash"`
	AuditPath []string `json:"audit_path"`
	RootHash  string   `json:"root_hash"`
}

// MerkleConsistencyProof is an RFC-6962 append-only consistency proof demonstrating that the new tree strictly extends the old tree.
type MerkleConsistencyProof struct {
	OldSize     int      `json:"old_size"`
	NewSize     int      `json:"new_size"`
	OldRoot     string   `json:"old_root"`
	NewRoot     string   `json:"new_root"`
	ProofHashes []string `json:"proof_hashes"`
}

// CASCommitReceipt is the structured commit receipt returned by CASStore.CommitModule.
type CASCommitReceipt struct {
	Ok               bool                    `json:"ok"`
	ObjectHash       string                  `json:"object_hash"`
	Module           string                  `json:"module"`
	AuditIndex       int                     `json:"audit_index"`
	MerkleRoot       string                  `json:"merkle_root"`
	EvolutionReports []MemoryEvolutionReport `json:"evolution_reports,omitempty"`
	ErrorCode        string                  `json:"error_code,omitempty"`
	Message          string                  `json:"message,omitempty"`
}

// MemoryRef records the crystallized memory ledger pointer persisted in refs/memories/<unit>.json.
type MemoryRef struct {
	Unit       string `json:"unit"`
	Module     string `json:"module,omitempty"`
	Epoch      int64  `json:"epoch"`
	HeadHash   string `json:"head_hash"`
	ParentHash string `json:"parent_hash"`
	UpdatedAt  int64  `json:"updated_at_unix_micro"`
}

// CASStore is a thread-safe, persistent content-addressed Merkle-DAG store with an RFC-6962 transparent audit log.
type CASStore struct {
	mu         sync.RWMutex
	dir        string
	readOnly   bool
	leaves     []AuditLeaf
	leafHashes [][32]byte
}

// OpenCASStore opens or initializes a persistent CASStore at the given directory and loads the existing transparent audit log.
func OpenCASStore(dir string) (*CASStore, error) {
	cleanDir := filepath.Clean(strings.TrimSpace(dir))
	if cleanDir == "" || cleanDir == "." && strings.TrimSpace(dir) == "" {
		return nil, errors.New("CAS store directory must not be empty")
	}

	subdirs := []string{
		filepath.Join(cleanDir, "objects"),
		filepath.Join(cleanDir, "sources"),
		filepath.Join(cleanDir, "certs"),
		filepath.Join(cleanDir, "refs", "memories"),
		filepath.Join(cleanDir, "refs", "worlds"),
		filepath.Join(cleanDir, "audit"),
	}
	for _, sub := range subdirs {
		if err := os.MkdirAll(sub, 0o755); err != nil {
			return nil, fmt.Errorf("create CAS directory %s: %w", sub, err)
		}
	}

	s := &CASStore{
		dir: cleanDir,
	}
	if err := s.loadAuditLogLocked(); err != nil {
		return nil, err
	}
	return s, nil
}

// OpenCASStoreReadOnly opens a CASStore at the given directory in strictly read-only mode (R12 / F18):
// inspecting status/history/audit never creates any .alang-cas/ directories or files on disk; write attempts return E_CAS_READ_ONLY.
func OpenCASStoreReadOnly(storeDir string) (*CASStore, error) {
	cleanDir := filepath.Clean(strings.TrimSpace(storeDir))
	if cleanDir == "" || (cleanDir == "." && strings.TrimSpace(storeDir) == "") {
		return nil, errors.New("CAS store directory must not be empty")
	}
	s := &CASStore{
		dir:      cleanDir,
		readOnly: true,
	}
	if err := s.loadAuditLogLocked(); err != nil {
		return nil, err
	}
	return s, nil
}

func (s *CASStore) auditLogPath() string {
	return filepath.Join(s.dir, "audit", "log.jsonl")
}

func (s *CASStore) objectPath(hashHex string) string {
	return filepath.Join(s.dir, "objects", hashHex+".albc")
}

func (s *CASStore) sourcePath(hashHex string) string {
	return filepath.Join(s.dir, "sources", hashHex+".alang")
}

func (s *CASStore) sourceHashPath(hashHex string) string {
	return filepath.Join(s.dir, "sources", hashHex+".sha256")
}

func (s *CASStore) commitLockPath() string {
	return filepath.Join(s.dir, "audit", ".commit.lock")
}

func (s *CASStore) certPath(hashHex string) string {
	return filepath.Join(s.dir, "certs", hashHex+".json")
}

func (s *CASStore) memoryRefPath(unit string) string {
	return filepath.Join(s.dir, "refs", "memories", sanitizeCASName(unit)+".json")
}

func (s *CASStore) worldRefPath(unit string) string {
	return filepath.Join(s.dir, "refs", "worlds", sanitizeCASName(unit)+".json")
}

func sanitizeCASName(name string) string {
	var sb strings.Builder
	for i := 0; i < len(name); i++ {
		c := name[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c == '-' {
			sb.WriteByte(c)
		} else {
			sb.WriteByte('_')
		}
	}
	out := sb.String()
	if out == "" {
		return "unnamed"
	}
	return out
}

func isValidSHA256Hex(h string) bool {
	if len(h) != 64 {
		return false
	}
	for i := 0; i < len(h); i++ {
		c := h[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return false
		}
	}
	return true
}

func (s *CASStore) loadAuditLogLocked() error {
	s.leaves = nil
	s.leafHashes = nil

	path := s.auditLogPath()
	f, err := os.Open(path)
	if err != nil {
		if os.IsNotExist(err) {
			return nil
		}
		return fmt.Errorf("open audit log: %w", err)
	}
	defer f.Close()

	scanner := bufio.NewScanner(f)
	scanner.Buffer(make([]byte, 0, 64*1024), 8*1024*1024)
	lineNo := 0
	for scanner.Scan() {
		lineNo++
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		var leaf AuditLeaf
		if err := json.Unmarshal([]byte(line), &leaf); err != nil {
			return fmt.Errorf("corrupted audit log at line %d: %w", lineNo, err)
		}
		if leaf.Index != len(s.leaves) {
			return fmt.Errorf("corrupted audit log at line %d: expected leaf index %d, got %d", lineNo, len(s.leaves), leaf.Index)
		}
		h, err := hashAuditLeaf(leaf)
		if err != nil {
			return fmt.Errorf("hash audit leaf at line %d: %w", lineNo, err)
		}
		s.leaves = append(s.leaves, leaf)
		s.leafHashes = append(s.leafHashes, h)
	}
	if err := scanner.Err(); err != nil {
		return fmt.Errorf("scan audit log: %w", err)
	}
	return nil
}

// withAtomicDirLock implements a cross-process mutex using atomic directory creation plus a unique owner token file (owner-<token>) to prevent accidental deletion (R2-CRYPTO-1 / R2-CRYPTO-2):
// 1. Immediately create owner-<token> and owner.json upon acquiring the lock;
// 2. On release, verify we still own owner-<token>, remove our marker, and call non-recursive os.Remove(lockDir) - even if a stale lock was taken over, a live lock is never deleted;
// 3. On stale takeover, atomically os.Rename the expired lock into a dedicated reclaim directory before cleanup to prevent waiters from deleting each other's new locks.
func withAtomicDirLock(lockDir string, timeout time.Duration, staleAge time.Duration, fn func() error) error {
	if err := os.MkdirAll(filepath.Dir(lockDir), 0o755); err != nil {
		return fmt.Errorf("create lock parent dir: %w", err)
	}
	var tokBuf [16]byte
	if _, err := rand.Read(tokBuf[:]); err != nil {
		return fmt.Errorf("generate lock token: %w", err)
	}
	myToken := hex.EncodeToString(tokBuf[:])
	deadline := time.Now().Add(timeout)

	type lockOwnerMeta struct {
		Token    string `json:"token"`
		PID      int    `json:"pid"`
		UnixNano int64  `json:"unix_nano"`
	}

	for {
		err := os.Mkdir(lockDir, 0o755)
		if err == nil {
			markerPath := filepath.Join(lockDir, "owner-"+myToken)
			ownerPath := filepath.Join(lockDir, "owner.json")
			metaBytes, _ := json.Marshal(lockOwnerMeta{
				Token:    myToken,
				PID:      os.Getpid(),
				UnixNano: time.Now().UnixNano(),
			})
			_ = os.WriteFile(markerPath, metaBytes, 0o600)
			_ = os.WriteFile(ownerPath, metaBytes, 0o600)

			defer func() {
				// Only release if our unique marker still exists and owner.json belongs to us, using non-recursive os.Remove to never delete another holder's live lock
				if _, mErr := os.Stat(markerPath); mErr != nil {
					return
				}
				if rawOwner, oErr := os.ReadFile(ownerPath); oErr == nil {
					var cur lockOwnerMeta
					if json.Unmarshal(rawOwner, &cur) == nil && cur.Token != "" && cur.Token != myToken {
						return
					}
					_ = os.Remove(ownerPath)
				}
				_ = os.Remove(markerPath)
				_ = os.Remove(lockDir)
			}()
			return fn()
		}
		if !os.IsExist(err) {
			return fmt.Errorf("acquire dir lock %s: %w", lockDir, err)
		}

		ownerPath := filepath.Join(lockDir, "owner.json")
		statInfo, statErr := os.Stat(ownerPath)
		if statErr != nil {
			// Avoid declaring a freshly created lock stale before owner.json is written; reclaim only if lockDir itself is older than staleAge
			statInfo, statErr = os.Stat(lockDir)
		}
		if statErr == nil && staleAge > 0 && time.Since(statInfo.ModTime()) > staleAge {
			reapDir := lockDir + ".reap-" + myToken
			if rErr := os.Rename(lockDir, reapDir); rErr == nil {
				_ = os.RemoveAll(reapDir)
			}
			continue
		}
		if time.Now().After(deadline) {
			return fmt.Errorf("timeout acquiring lock at %s", lockDir)
		}
		time.Sleep(15 * time.Millisecond)
	}
}

func isPureSyntaxErrorCode(code string) bool {
	switch strings.TrimSpace(code) {
	case "E_SYNTAX", "E_LEX", "E_UNKNOWN_TOPLEVEL", "E_PARSE":
		return true
	default:
		return false
	}
}

// readVerifiedSourceLocked reads sources/<hash>.alang and enforces integrity verification (R2-CRYPTO-4):
// 1) If sources/<hash>.sha256 exists, verify raw byte SHA-256 first (detecting any bit tampering);
// 2) Also recompile the source to ALIR/ALBC and verify content-addressed hash == hashHex (preventing .sha256 deletion or legacy store tampering).
func (s *CASStore) readVerifiedSourceLocked(hashHex string) (string, error) {
	norm := strings.ToLower(strings.TrimSpace(hashHex))
	if !isValidSHA256Hex(norm) {
		return "", fmt.Errorf("E_CAS_INVALID_HASH: invalid SHA-256 hex %q", hashHex)
	}
	raw, err := os.ReadFile(s.sourcePath(norm))
	if err != nil {
		return "", err
	}
	if sidecar, sErr := os.ReadFile(s.sourceHashPath(norm)); sErr == nil {
		wantSrcHash := strings.ToLower(strings.TrimSpace(string(sidecar)))
		gotSum := sha256.Sum256(raw)
		gotSrcHash := hex.EncodeToString(gotSum[:])
		if wantSrcHash != "" && gotSrcHash != wantSrcHash {
			return "", fmt.Errorf("E_CAS_SOURCE_TAMPERED: source %s SHA-256 mismatch (got %s, expected %s)", norm, gotSrcHash, wantSrcHash)
		}
	}
	comp := Compile(string(raw), CompileOptions{Z3: false, Strict: false})
	if !comp.Ok {
		return "", fmt.Errorf("E_CAS_SOURCE_TAMPERED: stored source %s failed integrity re-compile", norm)
	}
	alirProg, aErr := CompileToALIR(comp.Ast)
	if aErr != nil {
		return "", fmt.Errorf("E_CAS_SOURCE_TAMPERED: stored source %s ALIR re-compile failed: %w", norm, aErr)
	}
	_, albcSum, eErr := EncodeALBC(alirProg)
	if eErr != nil {
		return "", fmt.Errorf("E_CAS_SOURCE_TAMPERED: stored source %s ALBC re-encode failed: %w", norm, eErr)
	}
	if hex.EncodeToString(albcSum[:]) != norm {
		return "", fmt.Errorf("E_CAS_SOURCE_TAMPERED: source %s compiled ALBC digest %x does not match content hash", norm, albcSum)
	}
	return string(raw), nil
}

// writeFileAtomic writes to a temp file in the same directory, fsyncs, and atomically replaces the target path to prevent partial writes on crash.
func writeFileAtomic(dst string, data []byte) error {
	dir := filepath.Dir(dst)
	tmp, err := os.CreateTemp(dir, ".cas-tmp-*")
	if err != nil {
		return err
	}
	tmpPath := tmp.Name()
	cleanup := true
	defer func() {
		if cleanup {
			_ = os.Remove(tmpPath)
		}
	}()

	if _, err := tmp.Write(data); err != nil {
		_ = tmp.Close()
		return err
	}
	if err := tmp.Sync(); err != nil {
		_ = tmp.Close()
		return err
	}
	if err := tmp.Close(); err != nil {
		return err
	}
	if err := os.Rename(tmpPath, dst); err != nil {
		return err
	}
	cleanup = false
	return nil
}

// CommitModule compiles with strict Z3, verifies crystallized memory evolution, encodes ALBC, issues ProofCertificates,
// and atomically commits the module to the content-addressed store while appending to the RFC-6962 transparent audit log.
func (s *CASStore) CommitModule(src string, humanAuthorized bool, author string, privHex string) (CASCommitReceipt, error) {
	return s.CommitModuleWithBaseDir(src, "", humanAuthorized, author, privHex)
}

// CommitModuleWithBaseDir is like CommitModule but accepts baseDir for resolving relative (import ...) modules;
// when imports are present, it projects the expanded self-contained AST back to import-free .alang source for memory evolution and storage,
// ensuring CAS snapshots and future cross-epoch EvolveMemory checks are completely self-contained with no external file dependencies.
func (s *CASStore) CommitModuleWithBaseDir(src, baseDir string, humanAuthorized bool, author string, privHex string) (CASCommitReceipt, error) {
	return s.CommitModuleWithAuth(src, baseDir, humanAuthorized, nil, author, privHex)
}

// CommitModuleWithAuth extends CommitModuleWithBaseDir with Ed25519 Capability Token verification:
// when .alang-cas/trust/human.pub is pinned, memory relaxations require a valid human-signed token, and all rejected attempts are logged to audit/rejected.jsonl.
func (s *CASStore) CommitModuleWithAuth(src, baseDir string, humanAuthorized bool, capToken *CapabilityToken, author string, privHex string) (CASCommitReceipt, error) {
	if s.readOnly {
		return CASCommitReceipt{
			Ok:        false,
			ErrorCode: "E_CAS_READ_ONLY",
			Message:   "E_CAS_READ_ONLY: CAS store opened read-only",
		}, nil
	}
	if strings.TrimSpace(src) == "" {
		return CASCommitReceipt{
			Ok:        false,
			ErrorCode: "E_EMPTY_SOURCE",
			Message:   "source must not be empty",
		}, nil
	}

	// 1. Compile and verify with Z3 + Strict (hold both the in-process write lock and cross-process file lock to prevent
	// concurrent commit races on memory evolution and audit indices, reloading audit/log.jsonl under the lock.)
	s.mu.Lock()
	defer s.mu.Unlock()

	var finalReceipt CASCommitReceipt
	var finalErr error
	lockErr := withAtomicDirLock(s.commitLockPath(), 15*time.Second, 120*time.Second, func() error {
		if err := s.loadAuditLogLocked(); err != nil {
			finalReceipt = CASCommitReceipt{
				Ok:        false,
				ErrorCode: "E_CAS_CORRUPT_AUDIT",
				Message:   err.Error(),
			}
			finalErr = err
			return nil
		}
		finalReceipt, finalErr = s.commitModuleWithAuthLocked(src, baseDir, humanAuthorized, capToken, author, privHex)
		return nil
	})
	if lockErr != nil {
		return CASCommitReceipt{
			Ok:        false,
			ErrorCode: "E_CAS_LOCK_TIMEOUT",
			Message:   lockErr.Error(),
		}, lockErr
	}
	return finalReceipt, finalErr
}

func (s *CASStore) commitModuleWithAuthLocked(src, baseDir string, humanAuthorized bool, capToken *CapabilityToken, author string, privHex string) (CASCommitReceipt, error) {
	res := Compile(src, CompileOptions{Z3: true, Strict: true, BaseDir: baseDir})
	if !res.Ok {
		errCode := "E_COMPILE_FAILED"
		msg := "module compilation failed"
		unit := ""
		for _, d := range res.Diagnostics {
			if d.Severity == "error" {
				errCode = d.Code
				msg = d.Message
				unit = d.Unit
				break
			}
		}
		if errCode == "E_COMPILE_FAILED" && len(res.Diagnostics) > 0 {
			errCode = res.Diagnostics[0].Code
			msg = res.Diagnostics[0].Message
			unit = res.Diagnostics[0].Unit
		}
		// F23: do not record pure syntax/lexer typos in audit/rejected.jsonl to avoid diluting genuine security and anti-relaxation alerts
		if !isPureSyntaxErrorCode(errCode) {
			s.appendRejectedEventLocked(CASRejectedEvent{
				Module:         res.Ast.Module,
				Unit:           unit,
				Author:         author,
				ErrorCode:      errCode,
				Classification: "COMPILE_REJECTED",
				Message:        msg,
			})
		}
		return CASCommitReceipt{
			Ok:        false,
			Module:    res.Ast.Module,
			ErrorCode: errCode,
			Message:   msg,
		}, nil
	}

	// 1b. If the module has imports, project the resolved AST (without Imports) to self-contained .alang source
	// so EvolveMemory and sources/<hash>.alang snapshots have no external filesystem path dependencies.
	effectiveSrc := src
	if len(res.Ast.Imports) > 0 {
		flatAst := res.Ast
		flatAst.Imports = nil
		flatAlir, fErr := CompileToALIR(flatAst)
		if fErr != nil {
			return CASCommitReceipt{
				Ok:        false,
				Module:    res.Ast.Module,
				ErrorCode: "E_ALIR_COMPILE",
				Message:   fErr.Error(),
			}, fErr
		}
		effectiveSrc = ProjectToAlang(flatAlir)
	}

	// 1c. Precompute canonical ALIR/ALBC hashes of the target module and units for exact R7 CapabilityToken SpecHash matching
	alirAst := res.Ast
	alirAst.Imports = nil
	alirProg, err := CompileToALIR(alirAst)
	if err != nil {
		return CASCommitReceipt{
			Ok:        false,
			Module:    res.Ast.Module,
			ErrorCode: "E_ALIR_COMPILE",
			Message:   err.Error(),
		}, err
	}
	albcBytes, albcSum, err := EncodeALBC(alirProg)
	if err != nil {
		return CASCommitReceipt{
			Ok:        false,
			Module:    res.Ast.Module,
			ErrorCode: "E_ALBC_ENCODE",
			Message:   err.Error(),
		}, err
	}
	objectHash := hex.EncodeToString(albcSum[:])
	alirModHash := hex.EncodeToString(alirProg.Digest[:])
	rawSrcSum := sha256.Sum256([]byte(src))
	effSrcSum := sha256.Sum256([]byte(effectiveSrc))
	baseTargetHashes := []string{
		alirModHash,
		objectHash,
		hex.EncodeToString(effSrcSum[:]),
		hex.EncodeToString(rawSrcSum[:]),
	}
	targetHashesForUnit := func(unitKind, unitName string) []string {
		out := slices.Clone(baseTargetHashes)
		if unitKind == "memory" {
			for _, u := range alirProg.Units {
				if u.Kind == "memory" && u.Name == unitName {
					out = append(out, hex.EncodeToString(u.Digest[:]))
					break
				}
			}
		} else if unitKind == "world" {
			for _, w := range res.Ast.Worlds {
				if w.Name == unitName {
					if wh, wErr := worldStructDigestHex(w); wErr == nil && wh != "" {
						out = append(out, wh)
					}
					break
				}
			}
		}
		return out
	}
	capTokenErrCode := func(err error) string {
		if err != nil && strings.Contains(err.Error(), "E_CAPABILITY_TOKEN_REPLAYED") {
			return "E_CAPABILITY_TOKEN_REPLAYED"
		}
		if err != nil && strings.Contains(err.Error(), "E_EXPIRED_CAPABILITY") {
			return "E_EXPIRED_CAPABILITY"
		}
		return "E_CAPABILITY_TOKEN_REQUIRED"
	}
	capTokenAuthorized := false

	// 2. For every MemoryDecl, check for a previous version and verify logical evolution rules with Z3
	type pendingRefUpdate struct {
		unit       string
		module     string
		epoch      int64
		parentHash string
	}
	var evoReports []MemoryEvolutionReport
	pendingRefs := make([]pendingRefUpdate, 0, len(res.Ast.Memories))

	for _, mem := range res.Ast.Memories {
		refPath := s.memoryRefPath(mem.Name)
		rawRef, err := os.ReadFile(refPath)
		if err != nil {
			if !os.IsNotExist(err) {
				return CASCommitReceipt{
					Ok:        false,
					Module:    res.Ast.Module,
					ErrorCode: "E_CAS_IO",
					Message:   fmt.Sprintf("read memory ref %s: %v", mem.Name, err),
				}, err
			}
			// Initial commit of this crystallized memory
			parentHash := mem.ParentHash
			if parentHash == "" {
				parentHash = "genesis"
			}
			pendingRefs = append(pendingRefs, pendingRefUpdate{
				unit:       mem.Name,
				module:     strings.TrimSpace(res.Ast.Module),
				epoch:      mem.Epoch,
				parentHash: parentHash,
			})
			continue
		}

		var prevRef MemoryRef
		if err := json.Unmarshal(rawRef, &prevRef); err != nil {
			return CASCommitReceipt{
				Ok:        false,
				Module:    res.Ast.Module,
				ErrorCode: "E_CAS_CORRUPT_REF",
				Message:   fmt.Sprintf("unmarshal memory ref %s: %v", mem.Name, err),
			}, err
		}

		oldSrc, err := s.readVerifiedSourceLocked(prevRef.HeadHash)
		if err != nil {
			errCode := "E_CAS_MISSING_PARENT"
			if strings.Contains(err.Error(), "E_CAS_SOURCE_TAMPERED") {
				errCode = "E_CAS_SOURCE_TAMPERED"
			}
			return CASCommitReceipt{
				Ok:        false,
				Module:    res.Ast.Module,
				ErrorCode: errCode,
				Message:   fmt.Sprintf("read previous source %s for memory %s: %v", prevRef.HeadHash, mem.Name, err),
			}, err
		}

		// When .alang-cas/trust/human.pub is pinned, relaxation evolution must never pass on --human-authorized alone;
		// humanAuthorized=true requires passing Ed25519 Capability Token signature, SpecHash binding, finite TTL, and one-time replay checks (R7).
		effectiveHumanAuth := humanAuthorized
		hasTrust := s.hasHumanTrustLocked()
		if hasTrust {
			effectiveHumanAuth = false
			if capToken != nil {
				memGates := []string{"relax_memory:" + mem.Name, "relax_memory", "*"}
				if err := s.verifyHumanCapTokenLocked(capToken, targetHashesForUnit("memory", mem.Name), memGates); err != nil {
					ec := capTokenErrCode(err)
					s.appendRejectedEventLocked(CASRejectedEvent{
						Module:         res.Ast.Module,
						Unit:           mem.Name,
						Author:         author,
						ErrorCode:      ec,
						Classification: "INVALID_CAPABILITY_TOKEN",
						Message:        err.Error(),
					})
					return CASCommitReceipt{
						Ok:        false,
						Module:    res.Ast.Module,
						ErrorCode: ec,
						Message:   err.Error(),
					}, nil
				}
				effectiveHumanAuth = true
				capTokenAuthorized = true
			}
		}

		// CRYPTO-2: forbid stripping (module "...") to rewrite a named module's memory to an empty module name for two-step laundering/deletion
		trimmedMod := strings.TrimSpace(res.Ast.Module)
		if prevRef.Module != "" && trimmedMod == "" && !effectiveHumanAuth {
			errCode := "E_MEMORY_ILLEGAL_DELETION"
			msg := fmt.Sprintf("memory %q belongs to module %q and cannot be committed with empty module name without human authorization", mem.Name, prevRef.Module)
			if hasTrust {
				errCode = "E_CAPABILITY_TOKEN_REQUIRED"
				msg = fmt.Sprintf("human trust key is pinned; clearing module name %q on memory %q requires a signed --cap-token", prevRef.Module, mem.Name)
			}
			s.appendRejectedEventLocked(CASRejectedEvent{
				Module:         prevRef.Module,
				Unit:           mem.Name,
				Author:         author,
				ErrorCode:      errCode,
				Classification: "MEMORY_MODULE_LAUNDERING",
				Message:        msg,
			})
			return CASCommitReceipt{
				Ok:        false,
				Module:    res.Ast.Module,
				ErrorCode: errCode,
				Message:   msg,
			}, nil
		}

		rep, err := EvolveMemory(oldSrc, effectiveSrc, mem.Name, effectiveHumanAuth)
		if err != nil {
			return CASCommitReceipt{
				Ok:        false,
				Module:    res.Ast.Module,
				ErrorCode: "E_MEMORY_EVOLUTION_ERROR",
				Message:   err.Error(),
			}, err
		}
		evoReports = append(evoReports, rep)
		if !rep.Ok {
			errCode := rep.ErrorCode
			msg := rep.Message
			if hasTrust && rep.Status == MemEvoRelax && capToken == nil {
				errCode = "E_CAPABILITY_TOKEN_REQUIRED"
				msg = "human trust key is pinned in .alang-cas/trust/human.pub; memory relaxation requires --cap-token signed by the pinned human key (--human-authorized flag alone is ignored)"
			}
			s.appendRejectedEventLocked(CASRejectedEvent{
				Module:         res.Ast.Module,
				Unit:           mem.Name,
				Author:         author,
				ErrorCode:      errCode,
				Classification: string(rep.Status),
				Message:        msg,
			})
			// Evolution verification failed (e.g. E_MEMORY_ILLEGAL_RELAXATION or SELF_UNSAT): abort immediately without touching disk
			return CASCommitReceipt{
				Ok:               false,
				Module:           res.Ast.Module,
				EvolutionReports: evoReports,
				ErrorCode:        errCode,
				Message:          msg,
			}, nil
		}

		nextEpoch := prevRef.Epoch + 1
		if mem.Epoch > nextEpoch {
			nextEpoch = mem.Epoch
		}
		refMod := trimmedMod
		if refMod == "" {
			refMod = prevRef.Module
		}
		pendingRefs = append(pendingRefs, pendingRefUpdate{
			unit:       mem.Name,
			module:     refMod,
			epoch:      nextEpoch,
			parentHash: prevRef.HeadHash,
		})
	}

	// 2a-bis. Protect registered memories from silent relaxation or laundering via renaming/omission within the same module, world, or parent_hash chain
	presentMemNames := make(map[string]bool, len(res.Ast.Memories))
	presentParentHashes := make(map[string]bool, len(res.Ast.Memories))
	for _, mem := range res.Ast.Memories {
		presentMemNames[mem.Name] = true
		if ph := strings.TrimSpace(mem.ParentHash); ph != "" && ph != "genesis" {
			presentParentHashes[ph] = true
		}
	}
	linkedModules := map[string]bool{}
	if res.Ast.Module != "" {
		linkedModules[res.Ast.Module] = true
	}
	for _, mem := range res.Ast.Memories {
		if rawM, mErr := os.ReadFile(s.memoryRefPath(mem.Name)); mErr == nil {
			var pm MemoryRef
			if json.Unmarshal(rawM, &pm) == nil && pm.Module != "" {
				linkedModules[pm.Module] = true
			}
		}
	}
	for _, w := range res.Ast.Worlds {
		if rawW, wErr := os.ReadFile(s.worldRefPath(w.Name)); wErr == nil {
			var pw MemoryRef
			if json.Unmarshal(rawW, &pw) == nil && pw.Module != "" {
				linkedModules[pw.Module] = true
			}
		}
	}
	memRefsDir := filepath.Join(s.dir, "refs", "memories")
	if memEntries, rErr := os.ReadDir(memRefsDir); rErr == nil {
		for _, ent := range memEntries {
			if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".json") {
				continue
			}
			rawExisting, rErr2 := os.ReadFile(filepath.Join(memRefsDir, ent.Name()))
			if rErr2 != nil {
				continue
			}
			var existingRef MemoryRef
			if json.Unmarshal(rawExisting, &existingRef) != nil || existingRef.Unit == "" {
				continue
			}
			if presentMemNames[existingRef.Unit] {
				continue
			}
			sameLineage := (existingRef.Module != "" && linkedModules[existingRef.Module]) ||
				(existingRef.Module == "" && strings.TrimSpace(res.Ast.Module) == "") ||
				presentParentHashes[existingRef.HeadHash]
			if !sameLineage {
				continue
			}
			effectiveHumanAuth := humanAuthorized
			hasTrust := s.hasHumanTrustLocked()
			var capErr error
			if hasTrust {
				effectiveHumanAuth = false
				if capToken != nil {
					memGates := []string{"relax_memory:" + existingRef.Unit, "relax_memory", "*"}
					if err := s.verifyHumanCapTokenLocked(capToken, baseTargetHashes, memGates); err != nil {
						capErr = err
					} else {
						effectiveHumanAuth = true
						capTokenAuthorized = true
					}
				}
			}
			if !effectiveHumanAuth {
				errCode := "E_MEMORY_ILLEGAL_DELETION"
				msg := fmt.Sprintf("memory %q (module %q) cannot be omitted or renamed without human authorization", existingRef.Unit, existingRef.Module)
				if hasTrust {
					if capErr != nil {
						errCode = capTokenErrCode(capErr)
						msg = capErr.Error()
					} else {
						errCode = "E_CAPABILITY_TOKEN_REQUIRED"
						msg = fmt.Sprintf("human trust key is pinned; omitting or renaming memory %q requires a signed --cap-token", existingRef.Unit)
					}
				}
				s.appendRejectedEventLocked(CASRejectedEvent{
					Module:         res.Ast.Module,
					Unit:           existingRef.Unit,
					Author:         author,
					ErrorCode:      errCode,
					Classification: "MEMORY_OMISSION_OR_RENAME",
					Message:        msg,
				})
				return CASCommitReceipt{
					Ok:        false,
					Module:    res.Ast.Module,
					ErrorCode: errCode,
					Message:   msg,
				}, nil
			}
		}
	}

	// 2b. Verify cross-epoch semantic continuity for all WorldDecls (preventing dropped threads, attribute retcons, and perspective leaks)
	pendingWorldRefs := make([]pendingRefUpdate, 0, len(res.Ast.Worlds))
	var worldDetailParts []string
	worldEvolved := false
	for _, w := range res.Ast.Worlds {
		wRefPath := s.worldRefPath(w.Name)
		rawWRef, err := os.ReadFile(wRefPath)
		if err != nil {
			if !os.IsNotExist(err) {
				return CASCommitReceipt{
					Ok:        false,
					Module:    res.Ast.Module,
					ErrorCode: "E_CAS_IO",
					Message:   fmt.Sprintf("read world ref %s: %v", w.Name, err),
				}, err
			}
			ph := w.ParentHash
			if ph == "" {
				ph = "genesis"
			}
			pendingWorldRefs = append(pendingWorldRefs, pendingRefUpdate{unit: w.Name, module: strings.TrimSpace(res.Ast.Module), epoch: w.Epoch, parentHash: ph})
			worldDetailParts = append(worldDetailParts, fmt.Sprintf("world:%s:GENESIS", w.Name))
			continue
		}
		var prevWRef MemoryRef
		if err := json.Unmarshal(rawWRef, &prevWRef); err != nil {
			return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_CORRUPT_REF", Message: err.Error()}, err
		}
		oldWSrc, err := s.readVerifiedSourceLocked(prevWRef.HeadHash)
		if err != nil {
			errCode := "E_CAS_MISSING_PARENT"
			if strings.Contains(err.Error(), "E_CAS_SOURCE_TAMPERED") {
				errCode = "E_CAS_SOURCE_TAMPERED"
			}
			return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: errCode, Message: err.Error()}, err
		}
		effectiveHumanAuth := humanAuthorized
		hasTrust := s.hasHumanTrustLocked()
		if hasTrust {
			effectiveHumanAuth = false
			if capToken != nil {
				worldGates := []string{"relax_world:" + w.Name, "relax_world", "*"}
				if err := s.verifyHumanCapTokenLocked(capToken, targetHashesForUnit("world", w.Name), worldGates); err != nil {
					ec := capTokenErrCode(err)
					s.appendRejectedEventLocked(CASRejectedEvent{
						Module:         res.Ast.Module,
						Unit:           w.Name,
						Author:         author,
						ErrorCode:      ec,
						Classification: "INVALID_CAPABILITY_TOKEN",
						Message:        err.Error(),
					})
					return CASCommitReceipt{
						Ok:        false,
						Module:    res.Ast.Module,
						ErrorCode: ec,
						Message:   err.Error(),
					}, nil
				}
				effectiveHumanAuth = true
				capTokenAuthorized = true
			}
		}
		wRep, err := EvolveWorld(oldWSrc, effectiveSrc, w.Name, effectiveHumanAuth)
		if err != nil {
			return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_WORLD_EVOLUTION_ERROR", Message: err.Error()}, err
		}
		if !wRep.Ok {
			firstCode := "E_WORLD_CONTINUITY_BROKEN"
			firstMsg := "world continuity violation"
			if len(wRep.Violations) > 0 {
				firstCode = wRep.Violations[0].Code
				firstMsg = wRep.Violations[0].Message
			}
			if hasTrust && humanAuthorized && capToken == nil {
				firstCode = "E_CAPABILITY_TOKEN_REQUIRED"
				firstMsg = fmt.Sprintf("human trust key is pinned; relaxing world %q requires a signed --cap-token with gate relax_world:%s", w.Name, w.Name)
			}
			s.appendRejectedEventLocked(CASRejectedEvent{
				Module:         res.Ast.Module,
				Unit:           w.Name,
				Author:         author,
				ErrorCode:      firstCode,
				Classification: "WORLD_CONTINUITY_REJECTED",
				Message:        firstMsg,
			})
			return CASCommitReceipt{
				Ok:        false,
				Module:    res.Ast.Module,
				ErrorCode: firstCode,
				Message:   firstMsg,
			}, nil
		}
		nextEpoch := prevWRef.Epoch + 1
		if w.Epoch > nextEpoch {
			nextEpoch = w.Epoch
		}
		wMod := strings.TrimSpace(res.Ast.Module)
		if wMod == "" {
			wMod = prevWRef.Module
		}
		worldEvolved = true
		worldDetailParts = append(worldDetailParts, fmt.Sprintf("world:%s:EVOLVED", w.Name))
		pendingWorldRefs = append(pendingWorldRefs, pendingRefUpdate{unit: w.Name, module: wMod, epoch: nextEpoch, parentHash: prevWRef.HeadHash})
	}

	// 3. Issue ProofCertificates (ALIR and ALBC were already compiled in step 1c)
	certs, err := IssueProofCertificates(res.Ast, res.Proofs, privHex)
	if err != nil {
		return CASCommitReceipt{
			Ok:        false,
			Module:    res.Ast.Module,
			ErrorCode: "E_PROOF_CERT_ISSUE",
			Message:   err.Error(),
		}, err
	}
	certsJSON, err := json.MarshalIndent(certs, "", "  ")
	if err != nil {
		return CASCommitReceipt{
			Ok:        false,
			Module:    res.Ast.Module,
			ErrorCode: "E_CAS_SERIALIZE",
			Message:   err.Error(),
		}, err
	}

	// 4. Write immutable content-addressed objects (objects / sources / sources.sha256 / certs)
	if err := writeFileAtomic(s.objectPath(objectHash), albcBytes); err != nil {
		return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: err.Error()}, err
	}
	effSrcBytes := []byte(effectiveSrc)
	if err := writeFileAtomic(s.sourcePath(objectHash), effSrcBytes); err != nil {
		return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: err.Error()}, err
	}
	if err := writeFileAtomic(s.sourceHashPath(objectHash), []byte(hex.EncodeToString(effSrcSum[:])+"\n")); err != nil {
		return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: err.Error()}, err
	}
	if err := writeFileAtomic(s.certPath(objectHash), certsJSON); err != nil {
		return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: err.Error()}, err
	}

	nowMicro := time.Now().UnixMicro()

	// 5. Atomically update all crystallized memory ref pointers
	for _, upd := range pendingRefs {
		ref := MemoryRef{
			Unit:       upd.unit,
			Module:     upd.module,
			Epoch:      upd.epoch,
			HeadHash:   objectHash,
			ParentHash: upd.parentHash,
			UpdatedAt:  nowMicro,
		}
		refBytes, mErr := json.MarshalIndent(ref, "", "  ")
		if mErr != nil {
			return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_SERIALIZE", Message: mErr.Error()}, mErr
		}
		if wErr := writeFileAtomic(s.memoryRefPath(upd.unit), refBytes); wErr != nil {
			return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: wErr.Error()}, wErr
		}
	}
	for _, upd := range pendingWorldRefs {
		_ = os.MkdirAll(filepath.Dir(s.worldRefPath(upd.unit)), 0o755)
		ref := MemoryRef{
			Unit:       upd.unit,
			Module:     upd.module,
			Epoch:      upd.epoch,
			HeadHash:   objectHash,
			ParentHash: upd.parentHash,
			UpdatedAt:  nowMicro,
		}
		if refBytes, mErr := json.MarshalIndent(ref, "", "  "); mErr == nil {
			if wErr := writeFileAtomic(s.worldRefPath(upd.unit), refBytes); wErr != nil {
				return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: wErr.Error()}, wErr
			}
		}
	}

	// 6. Append tamper-evident AuditLeaf to audit/log.jsonl and update in-memory Merkle leaf hashes
	authorName := strings.TrimSpace(author)
	if authorName == "" {
		authorName = "anonymous"
	}
	primaryUnit := ""
	kind := "module_commit"
	if len(res.Ast.Memories) > 0 {
		primaryUnit = res.Ast.Memories[0].Name
		if len(evoReports) > 0 {
			kind = "memory_evolve"
		} else {
			kind = "memory_commit"
		}
	} else if len(res.Ast.Worlds) > 0 {
		primaryUnit = res.Ast.Worlds[0].Name
		if worldEvolved {
			kind = "world_evolve"
		} else {
			kind = "world_commit"
		}
	} else if len(res.Ast.Rules) > 0 {
		primaryUnit = res.Ast.Rules[0].Name
	} else if len(res.Ast.Transforms) > 0 {
		primaryUnit = res.Ast.Transforms[0].Name
	} else if len(res.Ast.Flows) > 0 {
		primaryUnit = res.Ast.Flows[0].Name
	} else if len(res.Ast.Protocols) > 0 {
		primaryUnit = res.Ast.Protocols[0].Name
	}

	var detailParts []string
	for _, er := range evoReports {
		detailParts = append(detailParts, fmt.Sprintf("%s:%s", er.Unit, er.Status))
	}
	detailParts = append(detailParts, worldDetailParts...)

	leafIndex := len(s.leaves)
	leaf := AuditLeaf{
		Index:              leafIndex,
		TimestampUnixMicro: nowMicro,
		Kind:               kind,
		Module:             res.Ast.Module,
		Unit:               primaryUnit,
		ObjectHash:         objectHash,
		Author:             authorName,
		Detail:             strings.Join(detailParts, ","),
	}

	leafLine, err := json.Marshal(leaf)
	if err != nil {
		return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_SERIALIZE", Message: err.Error()}, err
	}
	leafHash := merkleHashLeafBytes(leafLine)

	f, err := os.OpenFile(s.auditLogPath(), os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: err.Error()}, err
	}
	if _, err := f.Write(append(leafLine, '\n')); err != nil {
		_ = f.Close()
		return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: err.Error()}, err
	}
	if err := f.Sync(); err != nil {
		_ = f.Close()
		return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: err.Error()}, err
	}
	if err := f.Close(); err != nil {
		return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: err.Error()}, err
	}

	s.leaves = append(s.leaves, leaf)
	s.leafHashes = append(s.leafHashes, leafHash)

	// 7. If a human relaxation CapabilityToken was used in this commit, persist it to the consumed replay ledger immediately (R7)
	if capTokenAuthorized && capToken != nil {
		if spErr := s.recordSpentCapTokenLocked(*capToken, objectHash, authorName); spErr != nil {
			return CASCommitReceipt{Ok: false, Module: res.Ast.Module, ErrorCode: "E_CAS_IO", Message: spErr.Error()}, spErr
		}
	}

	root := merkleTreeHash(s.leafHashes)
	rootHex := hex.EncodeToString(root[:])
	return CASCommitReceipt{
		Ok:               true,
		ObjectHash:       objectHash,
		Module:           res.Ast.Module,
		AuditIndex:       leafIndex,
		MerkleRoot:       rootHex,
		EvolutionReports: evoReports,
		Message:          "committed to CAS store",
	}, nil
}

// GetObjectALBC reads and verifies a binary .albc object by content hash.
func (s *CASStore) GetObjectALBC(hashHex string) ([]byte, error) {
	norm := strings.ToLower(strings.TrimSpace(hashHex))
	if !isValidSHA256Hex(norm) {
		return nil, fmt.Errorf("E_CAS_INVALID_HASH: invalid SHA-256 hex %q", hashHex)
	}
	s.mu.RLock()
	path := s.objectPath(norm)
	s.mu.RUnlock()

	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	_, sum, err := DecodeALBC(data)
	if err != nil {
		return nil, err
	}
	if hex.EncodeToString(sum[:]) != norm {
		return nil, fmt.Errorf("E_ALBC_INTEGRITY_MISMATCH: content digest %x does not match requested hash %s", sum, norm)
	}
	return data, nil
}

// GetSource reads and verifies the original .alang source code by content hash (R2-CRYPTO-4).
func (s *CASStore) GetSource(hashHex string) (string, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.readVerifiedSourceLocked(hashHex)
}

// ListAuditLeaves returns an immutable copy of all leaves in the transparent audit log.
func (s *CASStore) ListAuditLeaves() []AuditLeaf {
	s.mu.RLock()
	defer s.mu.RUnlock()
	out := make([]AuditLeaf, len(s.leaves))
	copy(out, s.leaves)
	return out
}

// SnapshotAudit atomically retrieves a consistent copy of the audit leaves and matching RFC-6962 Merkle Root under one lock (R2-CRYPTO-4), preventing torn reads.
func (s *CASStore) SnapshotAudit() ([]AuditLeaf, string) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	out := make([]AuditLeaf, len(s.leaves))
	copy(out, s.leaves)
	root := merkleTreeHash(s.leafHashes)
	return out, hex.EncodeToString(root[:])
}

// ---------- RFC-6962 Certificate Transparency Merkle Tree ----------

func merkleHashLeafBytes(canonicalLeaf []byte) [32]byte {
	buf := make([]byte, 1+len(canonicalLeaf))
	buf[0] = 0x00
	copy(buf[1:], canonicalLeaf)
	return sha256.Sum256(buf)
}

func hashAuditLeaf(leaf AuditLeaf) ([32]byte, error) {
	raw, err := json.Marshal(leaf)
	if err != nil {
		return [32]byte{}, err
	}
	return merkleHashLeafBytes(raw), nil
}

func merkleHashInterior(left, right [32]byte) [32]byte {
	var buf [1 + 32 + 32]byte
	buf[0] = 0x01
	copy(buf[1:33], left[:])
	copy(buf[33:65], right[:])
	return sha256.Sum256(buf[:])
}

func merkleEmptyRoot() [32]byte {
	return sha256.Sum256(nil)
}

func largestPowerOf2LessThan(n int) int {
	return 1 << (bits.Len(uint(n-1)) - 1)
}

// merkleTreeHash implements RFC-6962 Section 2.1 MTH(D[0:n]).
func merkleTreeHash(leaves [][32]byte) [32]byte {
	n := len(leaves)
	if n == 0 {
		return merkleEmptyRoot()
	}
	if n == 1 {
		return leaves[0]
	}
	k := largestPowerOf2LessThan(n)
	left := merkleTreeHash(leaves[:k])
	right := merkleTreeHash(leaves[k:])
	return merkleHashInterior(left, right)
}

// ComputeMerkleRoot computes the hex-encoded RFC-6962 Merkle Tree Root of the current transparent audit log.
func (s *CASStore) ComputeMerkleRoot() string {
	s.mu.RLock()
	defer s.mu.RUnlock()
	root := merkleTreeHash(s.leafHashes)
	return hex.EncodeToString(root[:])
}

func merkleAuditPath(m int, leaves [][32]byte) [][32]byte {
	n := len(leaves)
	if n <= 1 {
		return nil
	}
	k := largestPowerOf2LessThan(n)
	if m < k {
		sub := merkleAuditPath(m, leaves[:k])
		return append(sub, merkleTreeHash(leaves[k:]))
	}
	sub := merkleAuditPath(m-k, leaves[k:])
	return append(sub, merkleTreeHash(leaves[:k]))
}

// GenerateInclusionProof generates an RFC-6962 inclusion proof for leafIndex in the current audit tree.
func (s *CASStore) GenerateInclusionProof(leafIndex int) (MerkleInclusionProof, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	n := len(s.leafHashes)
	if n == 0 || leafIndex < 0 || leafIndex >= n {
		return MerkleInclusionProof{}, fmt.Errorf("leaf index %d out of range for tree size %d", leafIndex, n)
	}

	rawPath := merkleAuditPath(leafIndex, s.leafHashes)
	pathHex := make([]string, len(rawPath))
	for i, h := range rawPath {
		pathHex[i] = hex.EncodeToString(h[:])
	}
	root := merkleTreeHash(s.leafHashes)

	return MerkleInclusionProof{
		LeafIndex: leafIndex,
		TreeSize:  n,
		LeafHash:  hex.EncodeToString(s.leafHashes[leafIndex][:]),
		AuditPath: pathHex,
		RootHash:  hex.EncodeToString(root[:]),
	}, nil
}

func decodeHash32(h string) ([32]byte, bool) {
	var out [32]byte
	raw, err := hex.DecodeString(strings.TrimSpace(h))
	if err != nil || len(raw) != 32 {
		return out, false
	}
	copy(out[:], raw)
	return out, true
}

// VerifyMerkleInclusion independently verifies an RFC-6962 inclusion proof: using only LeafHash, LeafIndex, TreeSize, and AuditPath,
// it recomputes the root hash with 0x01 internal node prefixes and compares against RootHash.
func VerifyMerkleInclusion(proof MerkleInclusionProof) bool {
	if proof.TreeSize <= 0 || proof.LeafIndex < 0 || proof.LeafIndex >= proof.TreeSize {
		return false
	}
	leafHash, okLeaf := decodeHash32(proof.LeafHash)
	rootHash, okRoot := decodeHash32(proof.RootHash)
	if !okLeaf || !okRoot {
		return false
	}

	path := make([][32]byte, len(proof.AuditPath))
	for i, ph := range proof.AuditPath {
		h, ok := decodeHash32(ph)
		if !ok {
			return false
		}
		path[i] = h
	}

	fn := proof.LeafIndex
	sn := proof.TreeSize - 1
	r := leafHash

	for _, p := range path {
		if sn == 0 {
			return false
		}
		if (fn&1) == 1 || fn == sn {
			r = merkleHashInterior(p, r)
			for (fn&1) == 0 && fn != 0 {
				fn >>= 1
				sn >>= 1
			}
		} else {
			r = merkleHashInterior(r, p)
		}
		fn >>= 1
		sn >>= 1
	}

	return sn == 0 && bytes.Equal(r[:], rootHash[:])
}

// merkleSubproof implements RFC-6962 Section 2.1.2 SUBPROOF(m, D[n], b).
func merkleSubproof(m int, leaves [][32]byte, complete bool) [][32]byte {
	n := len(leaves)
	if m == n {
		if complete {
			return nil
		}
		return [][32]byte{merkleTreeHash(leaves)}
	}
	k := largestPowerOf2LessThan(n)
	if m <= k {
		sub := merkleSubproof(m, leaves[:k], complete)
		return append(sub, merkleTreeHash(leaves[k:]))
	}
	sub := merkleSubproof(m-k, leaves[k:], false)
	return append(sub, merkleTreeHash(leaves[:k]))
}

// GenerateConsistencyProof generates an RFC-6962 append-only consistency proof from oldSize to newSize.
func (s *CASStore) GenerateConsistencyProof(oldSize, newSize int) (MerkleConsistencyProof, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	total := len(s.leafHashes)
	if oldSize < 0 || newSize < 0 || oldSize > newSize || newSize > total {
		return MerkleConsistencyProof{}, fmt.Errorf("invalid consistency proof range [%d, %d] for tree size %d", oldSize, newSize, total)
	}

	oldRoot := merkleTreeHash(s.leafHashes[:oldSize])
	newRoot := merkleTreeHash(s.leafHashes[:newSize])

	var rawProof [][32]byte
	if oldSize > 0 && oldSize < newSize {
		rawProof = merkleSubproof(oldSize, s.leafHashes[:newSize], true)
	}
	proofHex := make([]string, len(rawProof))
	for i, h := range rawProof {
		proofHex[i] = hex.EncodeToString(h[:])
	}

	return MerkleConsistencyProof{
		OldSize:     oldSize,
		NewSize:     newSize,
		OldRoot:     hex.EncodeToString(oldRoot[:]),
		NewRoot:     hex.EncodeToString(newRoot[:]),
		ProofHashes: proofHex,
	}, nil
}

// CASMemoryDigest is a compact wakeup summary of the left-brain crystallized memory ledger for fast single-call AI restoration of invariants and notes.
type CASMemoryDigest struct {
	Unit               string   `json:"unit"`
	Module             string   `json:"module,omitempty"`
	Epoch              int64    `json:"epoch"`
	HeadHash           string   `json:"head_hash"`
	ParentHash         string   `json:"parent_hash,omitempty"`
	UpdatedAtUnixMicro int64    `json:"updated_at_unix_micro"`
	Inputs             []string `json:"inputs,omitempty"`
	Invariants         []string `json:"invariants,omitempty"`
}

// CASModuleDigest records the latest committed unit index and provenance info for each module in the CAS store.
type CASModuleDigest struct {
	Module             string   `json:"module"`
	ObjectHash         string   `json:"object_hash"`
	Author             string   `json:"author,omitempty"`
	TimestampUnixMicro int64    `json:"timestamp_unix_micro"`
	Rules              []string `json:"rules,omitempty"`
	Memories           []string `json:"memories,omitempty"`
	Transforms         []string `json:"transforms,omitempty"`
	Flows              []string `json:"flows,omitempty"`
	Protocols          []string `json:"protocols,omitempty"`
	Worlds             []string `json:"worlds,omitempty"`
}

// CASStoreStatus is the left-brain memory overview returned by `alang cas status` and MCP `alang_cas{op:"status"}`.
type CASStoreStatus struct {
	Ok             bool              `json:"ok"`
	StoreDir       string            `json:"store_dir"`
	TreeSize       int               `json:"tree_size"`
	MerkleRoot     string            `json:"merkle_root"`
	IntegrityOk    bool              `json:"integrity_ok"`
	ActiveMemories []CASMemoryDigest `json:"active_memories"`
	LatestModules  []CASModuleDigest `json:"latest_modules"`
}

// Status verifies transparent audit log integrity and outputs all active crystallized memories and latest module summaries for fast AI wakeup.
func (s *CASStore) Status() (CASStoreStatus, error) {
	s.mu.Lock()
	defer s.mu.Unlock()

	integrityOk := true
	if err := s.loadAuditLogLocked(); err != nil {
		integrityOk = false
	}
	if integrityOk && len(s.leaves) != len(s.leafHashes) {
		integrityOk = false
	}
	if integrityOk {
		for i, leaf := range s.leaves {
			if leaf.Index != i {
				integrityOk = false
				break
			}
			h, err := hashAuditLeaf(leaf)
			if err != nil || !bytes.Equal(h[:], s.leafHashes[i][:]) {
				integrityOk = false
				break
			}
		}
	}
	root := merkleTreeHash(s.leafHashes)
	rootHex := hex.EncodeToString(root[:])

	// 1. Read all refs/memories/*.json and verify/parse their memory invariants
	refsDir := filepath.Join(s.dir, "refs", "memories")
	entries, err := os.ReadDir(refsDir)
	if err != nil && !os.IsNotExist(err) {
		return CASStoreStatus{}, fmt.Errorf("read memory refs: %w", err)
	}
	activeMemories := make([]CASMemoryDigest, 0, len(entries))
	for _, ent := range entries {
		if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".json") {
			continue
		}
		rawRef, err := os.ReadFile(filepath.Join(refsDir, ent.Name()))
		if err != nil {
			continue
		}
		var ref MemoryRef
		if err := json.Unmarshal(rawRef, &ref); err != nil {
			integrityOk = false
			continue
		}
		digest := CASMemoryDigest{
			Unit:               ref.Unit,
			Module:             ref.Module,
			Epoch:              ref.Epoch,
			HeadHash:           ref.HeadHash,
			ParentHash:         ref.ParentHash,
			UpdatedAtUnixMicro: ref.UpdatedAt,
		}
		srcText, sErr := s.readVerifiedSourceLocked(ref.HeadHash)
		if sErr != nil {
			integrityOk = false
		} else {
			comp := Compile(srcText, CompileOptions{Z3: false, Strict: false})
			if comp.Ok {
				for _, m := range comp.Ast.Memories {
					if m.Name != ref.Unit {
						continue
					}
					if len(m.Resolved) > 0 {
						digest.Inputs = make([]string, 0, len(m.Resolved))
						for _, f := range m.Resolved {
							digest.Inputs = append(digest.Inputs, fmt.Sprintf("%s: %s", f.Name, explainFormatType(f.Ty)))
						}
					} else if len(m.Inputs) > 0 {
						digest.Inputs = make([]string, 0, len(m.Inputs))
						for _, in := range m.Inputs {
							digest.Inputs = append(digest.Inputs, in.Name)
						}
					}
					digest.Invariants = make([]string, 0, len(m.Invariants))
					for _, inv := range m.Invariants {
						exprStr := explainFormatExpr(inv.Expr, false)
						line := exprStr
						if inv.Code != "" {
							line = fmt.Sprintf("[%s] %s", inv.Code, exprStr)
						}
						if inv.Note != "" {
							line += fmt.Sprintf(" — %s", inv.Note)
						}
						digest.Invariants = append(digest.Invariants, line)
					}
					break
				}
			}
		}
		activeMemories = append(activeMemories, digest)
	}
	slices.SortFunc(activeMemories, func(a, b CASMemoryDigest) int {
		return strings.Compare(a.Unit, b.Unit)
	})

	// 2. Scan the audit log from newest to oldest to aggregate each module's latest commit and unit list
	seenModules := make(map[string]bool)
	latestModules := make([]CASModuleDigest, 0)
	for i := len(s.leaves) - 1; i >= 0; i-- {
		leaf := s.leaves[i]
		if (leaf.Kind != "module_commit" && leaf.Kind != "memory_commit" && leaf.Kind != "memory_evolve" && leaf.Kind != "world_commit" && leaf.Kind != "world_evolve") || leaf.Module == "" {
			continue
		}
		if seenModules[leaf.Module] {
			continue
		}
		seenModules[leaf.Module] = true

		mod := CASModuleDigest{
			Module:             leaf.Module,
			ObjectHash:         leaf.ObjectHash,
			Author:             leaf.Author,
			TimestampUnixMicro: leaf.TimestampUnixMicro,
		}
		srcText, sErr := s.readVerifiedSourceLocked(leaf.ObjectHash)
		if sErr != nil {
			integrityOk = false
		} else {
			comp := Compile(srcText, CompileOptions{Z3: false, Strict: false})
			if comp.Ok {
				for _, r := range comp.Ast.Rules {
					mod.Rules = append(mod.Rules, r.Name)
				}
				for _, m := range comp.Ast.Memories {
					mod.Memories = append(mod.Memories, fmt.Sprintf("%s@e%d", m.Name, m.Epoch))
				}
				for _, tr := range comp.Ast.Transforms {
					mod.Transforms = append(mod.Transforms, tr.Name)
				}
				for _, fl := range comp.Ast.Flows {
					mod.Flows = append(mod.Flows, fl.Name)
				}
				for _, pr := range comp.Ast.Protocols {
					mod.Protocols = append(mod.Protocols, pr.Name)
				}
				for _, w := range comp.Ast.Worlds {
					mod.Worlds = append(mod.Worlds, fmt.Sprintf("%s@e%d", w.Name, w.Epoch))
				}
			}
		}
		latestModules = append(latestModules, mod)
	}

	return CASStoreStatus{
		Ok:             true,
		StoreDir:       filepath.ToSlash(s.dir),
		TreeSize:       len(s.leaves),
		MerkleRoot:     rootHex,
		IntegrityOk:    integrityOk,
		ActiveMemories: activeMemories,
		LatestModules:  latestModules,
	}, nil
}

// VerifyMerkleConsistency independently verifies an RFC-6962 consistency proof, ensuring the new audit tree is a valid append-only extension of the old one.
func VerifyMerkleConsistency(proof MerkleConsistencyProof) bool {
	first := proof.OldSize
	second := proof.NewSize
	if first < 0 || second < 0 || first > second {
		return false
	}
	firstHash, okOld := decodeHash32(proof.OldRoot)
	secondHash, okNew := decodeHash32(proof.NewRoot)
	if !okOld || !okNew {
		return false
	}

	if first == 0 {
		empty := merkleEmptyRoot()
		if len(proof.ProofHashes) != 0 || !bytes.Equal(firstHash[:], empty[:]) {
			return false
		}
		if second == 0 {
			return bytes.Equal(secondHash[:], empty[:])
		}
		return !bytes.Equal(secondHash[:], empty[:])
	}
	if first == second {
		return len(proof.ProofHashes) == 0 && bytes.Equal(firstHash[:], secondHash[:])
	}
	if len(proof.ProofHashes) == 0 {
		return false
	}

	rawPath := make([][32]byte, len(proof.ProofHashes))
	for i, ph := range proof.ProofHashes {
		h, ok := decodeHash32(ph)
		if !ok {
			return false
		}
		rawPath[i] = h
	}

	// RFC-9162 Section 2.1.4.2: if first is an exact power of 2, prepend firstHash to the proof path.
	p := rawPath
	if (first & (first - 1)) == 0 {
		p = make([][32]byte, 0, len(rawPath)+1)
		p = append(p, firstHash)
		p = append(p, rawPath...)
	}

	fn := first - 1
	sn := second - 1
	for (fn & 1) == 1 {
		fn >>= 1
		sn >>= 1
	}

	fr := p[0]
	sr := p[0]
	for _, c := range p[1:] {
		if sn == 0 {
			return false
		}
		if (fn&1) == 1 || fn == sn {
			fr = merkleHashInterior(c, fr)
			sr = merkleHashInterior(c, sr)
			for (fn&1) == 0 && fn != 0 {
				fn >>= 1
				sn >>= 1
			}
		} else {
			sr = merkleHashInterior(sr, c)
		}
		fn >>= 1
		sn >>= 1
	}

	return sn == 0 && bytes.Equal(fr[:], firstHash[:]) && bytes.Equal(sr[:], secondHash[:])
}

// BoundCASMemoryRef describes metadata for a named CAS crystallized memory bound to an A2A MPST negotiation session (Phase C4).
type BoundCASMemoryRef struct {
	Unit       string `json:"unit"`
	Module     string `json:"module,omitempty"`
	Epoch      int64  `json:"epoch"`
	HeadHash   string `json:"head_hash"`
	ParentHash string `json:"parent_hash,omitempty"`
}

// BoundCASMemory holds a SHA-256/ALBC content-addressed verified CAS memory reference and its parsed AST.
type BoundCASMemory struct {
	Ref BoundCASMemoryRef
	Ast ProgramAst
}

// LoadCommittedMemories loads and content-address verifies committed crystallized memories from the CAS store (refs/memories/*.json).
// If units is empty, loads all committed memories (failing closed with E_CAS_MEMORY_NOT_FOUND if none exist);
// if units is non-empty, strictly requires every named unit to exist and loads only that subset.
func (s *CASStore) LoadCommittedMemories(units []string) ([]BoundCASMemory, error) {
	if s == nil {
		return nil, errors.New("E_CAS_STORE_UNAVAILABLE: CAS store is nil")
	}
	s.mu.RLock()
	defer s.mu.RUnlock()

	refsDir := filepath.Join(s.dir, "refs", "memories")
	entries, err := os.ReadDir(refsDir)
	if err != nil {
		if os.IsNotExist(err) {
			if len(units) > 0 {
				return nil, fmt.Errorf("E_CAS_MEMORY_NOT_FOUND: committed CAS memory %q not found", strings.TrimSpace(units[0]))
			}
			return nil, errors.New("E_CAS_MEMORY_NOT_FOUND: no committed memories found in CAS store")
		}
		return nil, fmt.Errorf("E_CAS_IO: read memory refs: %w", err)
	}

	wantSet := make(map[string]bool)
	var wantList []string
	for _, rawU := range units {
		for _, part := range strings.Split(rawU, ",") {
			u := strings.TrimSpace(part)
			if u != "" && !wantSet[u] {
				wantSet[u] = true
				wantList = append(wantList, u)
			}
		}
	}

	refsByUnit := make(map[string]MemoryRef)
	for _, ent := range entries {
		if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".json") {
			continue
		}
		rawRef, rErr := os.ReadFile(filepath.Join(refsDir, ent.Name()))
		if rErr != nil {
			return nil, fmt.Errorf("E_CAS_IO: read memory ref %s: %w", ent.Name(), rErr)
		}
		var ref MemoryRef
		if uErr := json.Unmarshal(rawRef, &ref); uErr != nil {
			return nil, fmt.Errorf("E_CAS_CORRUPT_REF: unmarshal memory ref %s: %w", ent.Name(), uErr)
		}
		if strings.TrimSpace(ref.Unit) == "" || strings.TrimSpace(ref.HeadHash) == "" {
			return nil, fmt.Errorf("E_CAS_CORRUPT_REF: memory ref %s missing unit or head_hash", ent.Name())
		}
		refsByUnit[ref.Unit] = ref
	}

	var targetRefs []MemoryRef
	if len(wantList) > 0 {
		for _, u := range wantList {
			ref, ok := refsByUnit[u]
			if !ok {
				return nil, fmt.Errorf("E_CAS_MEMORY_NOT_FOUND: committed CAS memory %q not found", u)
			}
			targetRefs = append(targetRefs, ref)
		}
	} else {
		for _, ref := range refsByUnit {
			targetRefs = append(targetRefs, ref)
		}
	}
	if len(targetRefs) == 0 {
		return nil, errors.New("E_CAS_MEMORY_NOT_FOUND: no committed memories found in CAS store")
	}

	slices.SortFunc(targetRefs, func(a, b MemoryRef) int {
		return strings.Compare(a.Unit, b.Unit)
	})

	out := make([]BoundCASMemory, 0, len(targetRefs))
	for _, ref := range targetRefs {
		bm, lErr := s.loadSingleVerifiedMemoryLocked(BoundCASMemoryRef{
			Unit:       ref.Unit,
			Module:     ref.Module,
			Epoch:      ref.Epoch,
			HeadHash:   ref.HeadHash,
			ParentHash: ref.ParentHash,
		})
		if lErr != nil {
			return nil, lErr
		}
		out = append(out, bm)
	}
	return out, nil
}

// LoadPinnedMemories reloads and verifies CAS memories by the HeadHash list pinned to an existing session (preventing substitution or tampering after restart).
func (s *CASStore) LoadPinnedMemories(refs []BoundCASMemoryRef) ([]BoundCASMemory, error) {
	if s == nil {
		return nil, errors.New("E_CAS_STORE_UNAVAILABLE: CAS store is nil")
	}
	s.mu.RLock()
	defer s.mu.RUnlock()

	out := make([]BoundCASMemory, 0, len(refs))
	for _, ref := range refs {
		bm, err := s.loadSingleVerifiedMemoryLocked(ref)
		if err != nil {
			return nil, err
		}
		out = append(out, bm)
	}
	return out, nil
}

func (s *CASStore) loadSingleVerifiedMemoryLocked(ref BoundCASMemoryRef) (BoundCASMemory, error) {
	srcText, err := s.readVerifiedSourceLocked(ref.HeadHash)
	if err != nil {
		if strings.Contains(err.Error(), "E_CAS_SOURCE_TAMPERED") || strings.Contains(err.Error(), "E_CAS_INVALID_HASH") {
			return BoundCASMemory{}, err
		}
		return BoundCASMemory{}, fmt.Errorf("E_CAS_MISSING_PARENT: load pinned memory %s (%s): %w", ref.Unit, ref.HeadHash, err)
	}
	comp := Compile(srcText, CompileOptions{Z3: false, Strict: false})
	if !comp.Ok {
		return BoundCASMemory{}, fmt.Errorf("E_CAS_SOURCE_TAMPERED: pinned memory %s (%s) failed compile verification", ref.Unit, ref.HeadHash)
	}
	foundUnit := false
	for _, m := range comp.Ast.Memories {
		if m.Name == ref.Unit {
			foundUnit = true
			if ref.Epoch != 0 && m.Epoch != ref.Epoch {
				return BoundCASMemory{}, fmt.Errorf("E_CAS_CORRUPT_REF: memory %s epoch mismatch (ref=%d, source=%d)", ref.Unit, ref.Epoch, m.Epoch)
			}
			break
		}
	}
	if !foundUnit {
		return BoundCASMemory{}, fmt.Errorf("E_CAS_CORRUPT_REF: pinned source %s does not declare memory %q", ref.HeadHash, ref.Unit)
	}
	return BoundCASMemory{Ref: ref, Ast: comp.Ast}, nil
}

func canonicalTypeDeclSignature(t TypeDecl) string {
	t.Span = Span{}
	t.SourceFile = ""
	b, _ := json.Marshal(t)
	return string(b)
}

// MergeBoundCASMemoriesIntoAst safely merges CAS-verified memories and their dependent types/helper rules into a negotiation protocol AST:
// any same-named (memory ...) in the protocol is overwritten by the authoritative CAS version; type conflicts return E_CAS_MEMORY_CONFLICT.
func MergeBoundCASMemoriesIntoAst(dst *ProgramAst, bound []BoundCASMemory) error {
	if dst == nil || len(bound) == 0 {
		return nil
	}
	typeByName := make(map[string]TypeDecl, len(dst.Types))
	for _, t := range dst.Types {
		typeByName[t.Name] = t
	}
	ruleByName := make(map[string]RuleDecl, len(dst.Rules))
	for _, r := range dst.Rules {
		ruleByName[r.Name] = r
	}
	transformByName := make(map[string]TransformDecl, len(dst.Transforms))
	for _, tr := range dst.Transforms {
		transformByName[tr.Name] = tr
	}
	memIndexByName := make(map[string]int, len(dst.Memories))
	for i, m := range dst.Memories {
		memIndexByName[m.Name] = i
	}

	for _, bm := range bound {
		for _, t := range bm.Ast.Types {
			if existing, exists := typeByName[t.Name]; exists {
				if canonicalTypeDeclSignature(existing) != canonicalTypeDeclSignature(t) {
					return fmt.Errorf("E_CAS_MEMORY_CONFLICT: type %q in CAS memory %q conflicts with protocol declaration", t.Name, bm.Ref.Unit)
				}
				continue
			}
			tCopy := t
			if tCopy.SourceFile == "" {
				tCopy.SourceFile = "cas:" + bm.Ref.Unit
			}
			typeByName[tCopy.Name] = tCopy
			dst.Types = append(dst.Types, tCopy)
		}
		for _, r := range bm.Ast.Rules {
			if _, exists := ruleByName[r.Name]; exists {
				continue
			}
			rCopy := r
			if rCopy.SourceFile == "" {
				rCopy.SourceFile = "cas:" + bm.Ref.Unit
			}
			ruleByName[rCopy.Name] = rCopy
			dst.Rules = append(dst.Rules, rCopy)
		}
		for _, tr := range bm.Ast.Transforms {
			if _, exists := transformByName[tr.Name]; exists {
				continue
			}
			trCopy := tr
			if trCopy.SourceFile == "" {
				trCopy.SourceFile = "cas:" + bm.Ref.Unit
			}
			transformByName[trCopy.Name] = trCopy
			dst.Transforms = append(dst.Transforms, trCopy)
		}
		for _, m := range bm.Ast.Memories {
			if m.Name != bm.Ref.Unit {
				continue
			}
			mCopy := m
			if mCopy.SourceFile == "" {
				mCopy.SourceFile = "cas:" + bm.Ref.Unit + "@" + bm.Ref.HeadHash
			}
			if idx, exists := memIndexByName[mCopy.Name]; exists {
				dst.Memories[idx] = mCopy
			} else {
				memIndexByName[mCopy.Name] = len(dst.Memories)
				dst.Memories = append(dst.Memories, mCopy)
			}
			break
		}
	}
	return nil
}
