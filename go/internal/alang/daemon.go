package alang

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"net"
	"net/http"
	"net/url"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
)

const omegaDaemonVersion = "2.6.0"

// A2AMailboxMessage represents an immutable verified audit message enqueued in the A2A session bus.
type A2AMailboxMessage struct {
	Seq              int                  `json:"seq"`
	TurnCount        int                  `json:"turn_count"`
	ExecutedStepID   string               `json:"executed_step_id"`
	ExecutedBranch   string               `json:"executed_branch,omitempty"`
	FromRole         string               `json:"from_role"`
	ToRole           string               `json:"to_role"`
	MsgName          string               `json:"msg_name"`
	Performative     string               `json:"performative,omitempty"`
	Payload          any                  `json:"payload,omitempty"`
	Residual         *ResidualPacket      `json:"residual,omitempty"`
	ResidualResult   *ResidualSolveResult `json:"residual_result,omitempty"`
	FarkasProof      *FarkasProof         `json:"farkas_proof,omitempty"`
	FarkasVerified   *bool                `json:"farkas_verified,omitempty"`
	VerifiedEnvelope map[string]any       `json:"verified_envelope,omitempty"`
	WireSHA256       string               `json:"wire_sha256,omitempty"`
	WireBytes        int                  `json:"wire_bytes"`
	TimestampMicro   int64                `json:"timestamp_unix_micro"`
}

// MPSTSessionState is a live snapshot of a Multiparty Session Types (MPST) session.
type MPSTSessionState struct {
	SessionID         string           `json:"session_id"`
	ProtocolName      string           `json:"protocol_name"`
	ExpectedRole      string           `json:"expected_role"`
	CurrentStepID     string           `json:"current_step_id"`
	AvailableBranches []string         `json:"available_branches,omitempty"`
	RemainingBudgets  map[string]int64 `json:"remaining_budgets"`
	DeadlineUnixMicro int64            `json:"deadline_unix_micro"`
	TurnCount         int              `json:"turn_count"`
	Completed         bool             `json:"completed"`
	History           []string         `json:"history,omitempty"`
}

type protoFrame struct {
	nodes []ProtoNode
	idx   int
}

type mpstSession struct {
	mu                sync.Mutex
	id                string
	source            string
	baseDir           string
	ast               ProgramAst
	protocol          ProtocolDecl
	protocolHash      [32]byte
	requireSignedAL2A bool
	boundCASMemories  []BoundCASMemoryRef
	tamperedErrCode   string
	tamperedErrMsg    string
	knownRoles        map[string]bool
	roleKeys          map[string]string // role -> lowercase 64-hex Ed25519 pubkey
	stack             []protoFrame
	remainingBudgets  map[string]int64
	deadlineUnixMicro int64
	turnCount         int
	history           []string
	mailbox           []A2AMailboxMessage
	waiters           map[chan struct{}]struct{}
}

type localBusCtxKey struct{}

func isLocalBusRequest(r *http.Request) bool {
	if r == nil {
		return false
	}
	v, _ := r.Context().Value(localBusCtxKey{}).(bool)
	return v
}

// localBusLockStaleAge controls the stale lock threshold for the local bus (default 120s; adjustable for unit tests only).
var localBusLockStaleAge = 120 * time.Second

// OmegaDaemon is the concurrent multi-agent HTTP + binary AL2A runtime and MPST session daemon.
type OmegaDaemon struct {
	store     *CASStore
	fencing   *FencingTracker
	authToken string

	mu                 sync.RWMutex
	sessions           map[string]*mpstSession
	flows              map[string]FlowRuntimeCtx
	flowFencing        map[string]*FencingTracker
	seenEnvelopes      map[string]string // wireSHA256 -> sessionID (prevents cross-session replay)
	allowedImportRoots []string
}

// NewOmegaDaemon creates an OmegaDaemon with a persistent CASStore, FencingTracker, MPST session registry, and Flow state registry,
// automatically restoring existing active and historical MPST sessions from <storeDir>/bus/sessions/ (supporting crash recovery and the serverless local bus).
func NewOmegaDaemon(storeDir string) (*OmegaDaemon, error) {
	return NewOmegaDaemonWithAuth(storeDir, strings.TrimSpace(os.Getenv("ALANG_DAEMON_TOKEN")))
}

// NewOmegaDaemonWithAuth creates an OmegaDaemon with an optional Bearer auth token.
func NewOmegaDaemonWithAuth(storeDir, authToken string) (*OmegaDaemon, error) {
	store, err := OpenCASStore(storeDir)
	if err != nil {
		return nil, err
	}
	d := &OmegaDaemon{
		store:         store,
		fencing:       NewFencingTracker(),
		authToken:     strings.TrimSpace(authToken),
		sessions:      make(map[string]*mpstSession),
		flows:         make(map[string]FlowRuntimeCtx),
		flowFencing:   make(map[string]*FencingTracker),
		seenEnvelopes: make(map[string]string),
	}
	_ = d.loadPersistedSessions()
	return d, nil
}

// AllowImportRoot explicitly registers a trusted root directory on the server side for resolving (import ...) via base_dir in the HTTP API (CRYPTO-6).
func (d *OmegaDaemon) AllowImportRoot(dir string) {
	trimmed := strings.TrimSpace(dir)
	if trimmed == "" {
		return
	}
	abs, err := filepath.Abs(trimmed)
	if err != nil {
		return
	}
	if resolved, rErr := filepath.EvalSymlinks(abs); rErr == nil {
		abs = resolved
	}
	clean := filepath.Clean(abs)
	d.mu.Lock()
	defer d.mu.Unlock()
	if !slices.Contains(d.allowedImportRoots, clean) {
		d.allowedImportRoots = append(d.allowedImportRoots, clean)
	}
}

func pathWithinRoot(candidate, root string) bool {
	if candidate == "" || root == "" {
		return false
	}
	rel, err := filepath.Rel(root, candidate)
	if err != nil {
		return false
	}
	if rel == "." {
		return true
	}
	return !strings.HasPrefix(rel, ".."+string(filepath.Separator)) && rel != ".." && !filepath.IsAbs(rel)
}

func (d *OmegaDaemon) validateClientBaseDir(r *http.Request, rawBaseDir string) (string, error) {
	trimmed := strings.TrimSpace(rawBaseDir)
	if trimmed == "" {
		return "", nil
	}
	// Serverless local bus (in-process call) still allows the local CLI to pass the spec's parent directory
	if isLocalBusRequest(r) {
		return filepath.Clean(trimmed), nil
	}
	absReq, err := filepath.Abs(trimmed)
	if err != nil {
		return "", fmt.Errorf("E_FORBIDDEN_BASE_DIR: invalid base_dir: %w", err)
	}
	if resolved, rErr := filepath.EvalSymlinks(absReq); rErr == nil {
		absReq = resolved
	}
	absReq = filepath.Clean(absReq)

	// Only allow paths inside storeDir or inside trusted roots explicitly registered via AllowImportRoot
	var roots []string
	if d.store != nil && strings.TrimSpace(d.store.dir) != "" {
		if absStore, sErr := filepath.Abs(d.store.dir); sErr == nil {
			if rs, rErr := filepath.EvalSymlinks(absStore); rErr == nil {
				absStore = rs
			}
			roots = append(roots, filepath.Clean(absStore))
		}
	}
	d.mu.RLock()
	roots = append(roots, d.allowedImportRoots...)
	d.mu.RUnlock()

	for _, root := range roots {
		if pathWithinRoot(absReq, root) {
			return absReq, nil
		}
	}
	return "", fmt.Errorf("E_FORBIDDEN_BASE_DIR: client-supplied base_dir %q is not within store directory or server AllowImportRoot", trimmed)
}

func (d *OmegaDaemon) flowFencingForSessionLocked(sessionID string) *FencingTracker {
	sid := strings.TrimSpace(sessionID)
	if sid == "" {
		return NewFencingTracker()
	}
	if d.flowFencing == nil {
		d.flowFencing = make(map[string]*FencingTracker)
	}
	ft, ok := d.flowFencing[sid]
	if !ok {
		ft = NewFencingTracker()
		d.flowFencing[sid] = ft
	}
	return ft
}

// SetAuthToken sets or updates the HTTP API Bearer auth token (empty string disables auth).
func (d *OmegaDaemon) SetAuthToken(tok string) {
	d.mu.Lock()
	defer d.mu.Unlock()
	d.authToken = strings.TrimSpace(tok)
}

func (d *OmegaDaemon) currentAuthToken() string {
	d.mu.RLock()
	defer d.mu.RUnlock()
	return d.authToken
}

func (d *OmegaDaemon) requireAuth(next http.HandlerFunc) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		expected := d.currentAuthToken()
		if expected == "" {
			next(w, r)
			return
		}
		got := ""
		authHdr := strings.TrimSpace(r.Header.Get("Authorization"))
		if len(authHdr) > 7 && strings.EqualFold(authHdr[:7], "Bearer ") {
			got = strings.TrimSpace(authHdr[7:])
		} else if alt := strings.TrimSpace(r.Header.Get("X-Alang-Token")); alt != "" {
			got = alt
		}
		if subtle.ConstantTimeCompare([]byte(got), []byte(expected)) != 1 {
			writeJSON(w, http.StatusUnauthorized, map[string]any{
				"ok":         false,
				"code":       "E_UNAUTHORIZED",
				"error_code": "E_UNAUTHORIZED",
				"error":      "missing or invalid daemon bearer token",
				"message":    "missing or invalid daemon bearer token",
			})
			return
		}
		next(w, r)
	}
}

// OmegaDaemonServeOptions controls listener security options for ServeOmegaDaemonWithOptions.
type OmegaDaemonServeOptions struct {
	AuthToken           string
	AllowInsecureNoAuth bool
}

func isLoopbackListenAddr(addr string) bool {
	host, _, err := net.SplitHostPort(strings.TrimSpace(addr))
	if err != nil {
		host = strings.TrimSpace(addr)
	}
	host = strings.Trim(host, "[]")
	if strings.EqualFold(host, "localhost") {
		return true
	}
	ip := net.ParseIP(host)
	return ip != nil && ip.IsLoopback()
}

// ServeOmegaDaemon binds the listen address and serves HTTP in the background until ctx.Done(), immediately returning listener.Addr().String().
func ServeOmegaDaemon(ctx context.Context, addr, storeDir string) (string, error) {
	return ServeOmegaDaemonWithOptions(ctx, addr, storeDir, OmegaDaemonServeOptions{
		AuthToken: strings.TrimSpace(os.Getenv("ALANG_DAEMON_TOKEN")),
	})
}

// ServeOmegaDaemonWithOptions binds the listen address and requires AuthToken on non-loopback addresses unless explicitly allowed.
func ServeOmegaDaemonWithOptions(ctx context.Context, addr, storeDir string, opts OmegaDaemonServeOptions) (string, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return "", err
	}
	tok := strings.TrimSpace(opts.AuthToken)
	if !isLoopbackListenAddr(addr) && tok == "" && !opts.AllowInsecureNoAuth {
		return "", fmt.Errorf("E_DAEMON_AUTH_REQUIRED: refusing to bind non-loopback address %q without --auth-token / ALANG_DAEMON_TOKEN", addr)
	}
	daemon, err := NewOmegaDaemonWithAuth(storeDir, tok)
	if err != nil {
		return "", err
	}
	ln, err := net.Listen("tcp", addr)
	if err != nil {
		return "", fmt.Errorf("listen %s: %w", addr, err)
	}

	srv := &http.Server{
		Handler:           daemon.Handler(),
		ReadHeaderTimeout: 10 * time.Second,
	}

	go func() {
		_ = srv.Serve(ln)
	}()
	go func() {
		<-ctx.Done()
		shutCtx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		_ = srv.Shutdown(shutCtx)
	}()

	return ln.Addr().String(), nil
}

// Store returns the persistent CASStore held by the daemon.
func (d *OmegaDaemon) Store() *CASStore {
	return d.store
}

// Fencing returns the monotonic FencingTracker held by the daemon.
func (d *OmegaDaemon) Fencing() *FencingTracker {
	return d.fencing
}

// Handler returns the complete HTTP router handler for OmegaDaemon.
func (d *OmegaDaemon) Handler() http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("/healthz", d.handleHealthz)
	mux.HandleFunc("/v1/cas/commit", d.requireAuth(d.handleCASCommit))
	mux.HandleFunc("/v1/cas/audit", d.requireAuth(d.handleCASAudit))
	mux.HandleFunc("/v1/vm/run", d.requireAuth(d.handleVMRun))
	mux.HandleFunc("/v1/a2a/session/open", d.requireAuth(d.handleA2ASessionOpen))
	mux.HandleFunc("/v1/a2a/session/join", d.requireAuth(d.handleA2ASessionJoin))
	mux.HandleFunc("/v1/a2a/session/step", d.requireAuth(d.handleA2ASessionStep))
	mux.HandleFunc("/v1/a2a/session/inbox", d.requireAuth(d.handleA2ASessionInbox))
	mux.HandleFunc("/v1/a2a/session/transcript", d.requireAuth(d.handleA2ASessionTranscript))
	return mux
}

// ---------- JSON Request / Response Helpers ----------

func writeJSON(w http.ResponseWriter, status int, v any) {
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(v)
}

func decodeJSONBody(r *http.Request, dst any) error {
	defer r.Body.Close()
	limited := io.LimitReader(r.Body, 16*1024*1024)
	dec := json.NewDecoder(limited)
	dec.UseNumber()
	if err := dec.Decode(dst); err != nil {
		return err
	}
	return nil
}

func generateDaemonSessionID() string {
	var buf [16]byte
	if _, err := rand.Read(buf[:]); err != nil {
		return fmt.Sprintf("sess-%d", time.Now().UnixNano())
	}
	return "sess-" + hex.EncodeToString(buf[:])
}

// ---------- 1. GET /healthz ----------

func (d *OmegaDaemon) handleHealthz(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		writeJSON(w, http.StatusMethodNotAllowed, map[string]any{"ok": false, "error_code": "E_METHOD_NOT_ALLOWED"})
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"ok":          true,
		"version":     omegaDaemonVersion,
		"merkle_root": d.store.ComputeMerkleRoot(),
	})
}

// ---------- 2. POST /v1/cas/commit ----------

type casCommitRequest struct {
	Source          string           `json:"source"`
	BaseDir         string           `json:"base_dir,omitempty"`
	HumanAuthorized bool             `json:"human_authorized"`
	CapToken        *CapabilityToken `json:"cap_token,omitempty"`
	Author          string           `json:"author"`
	PrivHex         string           `json:"priv_hex"`
}

func (d *OmegaDaemon) handleCASCommit(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeJSON(w, http.StatusMethodNotAllowed, map[string]any{"ok": false, "error_code": "E_METHOD_NOT_ALLOWED"})
		return
	}
	var req casCommitRequest
	if err := decodeJSONBody(r, &req); err != nil {
		writeJSON(w, http.StatusBadRequest, CASCommitReceipt{
			Ok:        false,
			ErrorCode: "E_BAD_JSON",
			Message:   err.Error(),
		})
		return
	}

	baseDir, bErr := d.validateClientBaseDir(r, req.BaseDir)
	if bErr != nil {
		writeJSON(w, http.StatusForbidden, CASCommitReceipt{
			Ok:        false,
			ErrorCode: "E_FORBIDDEN_BASE_DIR",
			Message:   bErr.Error(),
		})
		return
	}

	receipt, err := d.store.CommitModuleWithAuth(req.Source, baseDir, req.HumanAuthorized, req.CapToken, req.Author, req.PrivHex)
	if err != nil {
		writeJSON(w, http.StatusInternalServerError, receipt)
		return
	}
	if !receipt.Ok {
		status := http.StatusUnprocessableEntity
		switch receipt.ErrorCode {
		case "E_CAPABILITY_TOKEN_REQUIRED", "E_CAPABILITY_TOKEN_REPLAYED", "E_EXPIRED_CAPABILITY", "E_INVALID_CAPABILITY_TOKEN", "E_CAS_READ_ONLY":
			status = http.StatusForbidden
		case "E_MEMORY_ILLEGAL_RELAXATION", "E_MEMORY_ILLEGAL_DELETION", "E_MEMORY_SELF_UNSAT", "E_MEMORY_TYPE_INCOMPATIBLE":
			status = http.StatusConflict
		case "E_EMPTY_SOURCE":
			status = http.StatusBadRequest
		}
		writeJSON(w, status, receipt)
		return
	}
	writeJSON(w, http.StatusOK, receipt)
}

// ---------- 3. GET /v1/cas/audit?index=N ----------

type casAuditResponse struct {
	Ok               bool                    `json:"ok"`
	MerkleRoot       string                  `json:"merkle_root"`
	TreeSize         int                     `json:"tree_size"`
	InclusionProof   *MerkleInclusionProof   `json:"inclusion_proof,omitempty"`
	ConsistencyProof *MerkleConsistencyProof `json:"consistency_proof,omitempty"`
	Leaves           []AuditLeaf             `json:"leaves,omitempty"`
	ErrorCode        string                  `json:"error_code,omitempty"`
	Message          string                  `json:"message,omitempty"`
}

func (d *OmegaDaemon) handleCASAudit(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		writeJSON(w, http.StatusMethodNotAllowed, casAuditResponse{Ok: false, ErrorCode: "E_METHOD_NOT_ALLOWED"})
		return
	}

	q := r.URL.Query()
	indexParam := strings.TrimSpace(q.Get("index"))
	oldSizeParam := strings.TrimSpace(q.Get("old_size"))
	newSizeParam := strings.TrimSpace(q.Get("new_size"))

	var inclProof *MerkleInclusionProof
	var consProof *MerkleConsistencyProof
	var merkleRoot string
	var treeSize int

	if indexParam != "" {
		idx, err := strconv.Atoi(indexParam)
		if err != nil {
			writeJSON(w, http.StatusBadRequest, casAuditResponse{
				Ok:        false,
				ErrorCode: "E_INVALID_INDEX",
				Message:   fmt.Sprintf("invalid index %q", indexParam),
			})
			return
		}
		p, err := d.store.GenerateInclusionProof(idx)
		if err != nil {
			writeJSON(w, http.StatusNotFound, casAuditResponse{
				Ok:        false,
				ErrorCode: "E_AUDIT_INDEX_OUT_OF_RANGE",
				Message:   err.Error(),
			})
			return
		}
		inclProof = &p
		merkleRoot = p.RootHash
		treeSize = p.TreeSize
	}

	if oldSizeParam != "" {
		oldSz, err := strconv.Atoi(oldSizeParam)
		if err != nil {
			writeJSON(w, http.StatusBadRequest, casAuditResponse{
				Ok:        false,
				ErrorCode: "E_INVALID_SIZE",
				Message:   fmt.Sprintf("invalid old_size %q", oldSizeParam),
			})
			return
		}
		var newSz int
		if newSizeParam != "" {
			newSz, err = strconv.Atoi(newSizeParam)
			if err != nil {
				writeJSON(w, http.StatusBadRequest, casAuditResponse{
					Ok:        false,
					ErrorCode: "E_INVALID_SIZE",
					Message:   fmt.Sprintf("invalid new_size %q", newSizeParam),
				})
				return
			}
		} else {
			snapLeaves, _ := d.store.SnapshotAudit()
			newSz = len(snapLeaves)
		}
		cp, err := d.store.GenerateConsistencyProof(oldSz, newSz)
		if err != nil {
			writeJSON(w, http.StatusBadRequest, casAuditResponse{
				Ok:        false,
				ErrorCode: "E_INVALID_CONSISTENCY_RANGE",
				Message:   err.Error(),
			})
			return
		}
		consProof = &cp
		if merkleRoot == "" {
			merkleRoot = cp.NewRoot
			treeSize = cp.NewSize
		}
	}

	if inclProof == nil && consProof == nil {
		leaves, snapRoot := d.store.SnapshotAudit()
		writeJSON(w, http.StatusOK, casAuditResponse{
			Ok:         true,
			MerkleRoot: snapRoot,
			TreeSize:   len(leaves),
			Leaves:     leaves,
		})
		return
	}

	writeJSON(w, http.StatusOK, casAuditResponse{
		Ok:               true,
		MerkleRoot:       merkleRoot,
		TreeSize:         treeSize,
		InclusionProof:   inclProof,
		ConsistencyProof: consProof,
	})
}

// ---------- 4. POST /v1/vm/run ----------

type vmRunRequest struct {
	Source     string                    `json:"source"`
	ObjectHash string                    `json:"object_hash,omitempty"`
	Unit       string                    `json:"unit"`
	Input      map[string]any            `json:"input,omitempty"`
	Action     string                    `json:"action,omitempty"`
	SessionID  string                    `json:"session_id,omitempty"`
	Ctx        *FlowRuntimeCtx           `json:"ctx,omitempty"`
	RuleInputs map[string]map[string]any `json:"rule_inputs,omitempty"`
	Token      *CapabilityToken          `json:"token,omitempty"`
}

type vmRunResponse struct {
	Ok         bool            `json:"ok"`
	Kind       string          `json:"kind,omitempty"`
	Unit       string          `json:"unit,omitempty"`
	Value      map[string]any  `json:"value,omitempty"`
	Errors     []string        `json:"errors,omitempty"`
	Ctx        *FlowRuntimeCtx `json:"ctx,omitempty"`
	Effects    []string        `json:"effects,omitempty"`
	Error      string          `json:"error,omitempty"`
	RuleErrors []string        `json:"ruleErrors,omitempty"`
}

func (d *OmegaDaemon) handleVMRun(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeJSON(w, http.StatusMethodNotAllowed, vmRunResponse{Ok: false, Error: "E_METHOD_NOT_ALLOWED"})
		return
	}
	var req vmRunRequest
	if err := decodeJSONBody(r, &req); err != nil {
		writeJSON(w, http.StatusBadRequest, vmRunResponse{Ok: false, Error: "E_BAD_JSON: " + err.Error()})
		return
	}

	src := req.Source
	if strings.TrimSpace(src) == "" && strings.TrimSpace(req.ObjectHash) != "" {
		loaded, err := d.store.GetSource(req.ObjectHash)
		if err != nil {
			writeJSON(w, http.StatusNotFound, vmRunResponse{Ok: false, Error: "E_CAS_OBJECT_NOT_FOUND: " + err.Error()})
			return
		}
		src = loaded
	}
	if strings.TrimSpace(src) == "" {
		writeJSON(w, http.StatusBadRequest, vmRunResponse{Ok: false, Error: "E_EMPTY_SOURCE: source or object_hash is required"})
		return
	}

	ast, err := meParseAndCheck(src)
	if err != nil {
		writeJSON(w, http.StatusBadRequest, vmRunResponse{Ok: false, Error: err.Error()})
		return
	}

	unit := strings.TrimSpace(req.Unit)
	if unit == "" {
		switch {
		case len(ast.Flows) == 1 && req.Action != "":
			unit = ast.Flows[0].Name
		case len(ast.Rules) == 1 && len(ast.Memories) == 0 && len(ast.Transforms) == 0 && len(ast.Flows) == 0:
			unit = ast.Rules[0].Name
		case len(ast.Memories) == 1 && len(ast.Rules) == 0 && len(ast.Transforms) == 0 && len(ast.Flows) == 0:
			unit = ast.Memories[0].Name
		case len(ast.Transforms) == 1 && len(ast.Rules) == 0 && len(ast.Memories) == 0 && len(ast.Flows) == 0:
			unit = ast.Transforms[0].Name
		case len(ast.Flows) == 1 && len(ast.Rules) == 0 && len(ast.Memories) == 0 && len(ast.Transforms) == 0:
			unit = ast.Flows[0].Name
		default:
			writeJSON(w, http.StatusBadRequest, vmRunResponse{Ok: false, Error: "E_MISSING_UNIT: unit name is required"})
			return
		}
	}

	for i := range ast.Rules {
		if ast.Rules[i].Name == unit {
			res := EvalRuleVM(ast, unit, req.Input)
			writeJSON(w, http.StatusOK, vmRunResponse{
				Ok:     res.Ok,
				Kind:   "rule",
				Unit:   unit,
				Errors: res.Errors,
			})
			return
		}
	}
	for i := range ast.Memories {
		if ast.Memories[i].Name == unit {
			res := EvalMemoryVM(ast, unit, req.Input)
			writeJSON(w, http.StatusOK, vmRunResponse{
				Ok:     res.Ok,
				Kind:   "memory",
				Unit:   unit,
				Errors: res.Errors,
			})
			return
		}
	}
	for i := range ast.Transforms {
		if ast.Transforms[i].Name == unit {
			res := EvalTransformVM(ast, unit, req.Input)
			writeJSON(w, http.StatusOK, vmRunResponse{
				Ok:     res.Ok,
				Kind:   "transform",
				Unit:   unit,
				Value:  res.Value,
				Errors: res.Errors,
			})
			return
		}
	}
	for i := range ast.Flows {
		if ast.Flows[i].Name == unit {
			flowDecl := ast.Flows[i]
			sid := strings.TrimSpace(req.SessionID)

			// Validate client Ctx: forbidden when session_id is present; without session_id, forbid pre-passed gates/rules, teleporting to non-start states, and tampering with loop_counts (CRYPTO-8)
			if req.Ctx != nil {
				if sid != "" {
					writeJSON(w, http.StatusForbidden, vmRunResponse{
						Ok:    false,
						Kind:  "flow",
						Unit:  unit,
						Error: "E_FORBIDDEN_CTX_OVERRIDE: server-managed session_id forbids client-supplied ctx",
					})
					return
				}
				if len(req.Ctx.PassedGates) > 0 || len(req.Ctx.PassedRules) > 0 {
					writeJSON(w, http.StatusForbidden, vmRunResponse{
						Ok:    false,
						Kind:  "flow",
						Unit:  unit,
						Error: "E_FORBIDDEN_CTX_OVERRIDE: client ctx cannot pre-assert passed gates or rules",
					})
					return
				}
				if !slices.Contains(flowDecl.States, req.Ctx.State) {
					writeJSON(w, http.StatusBadRequest, vmRunResponse{
						Ok:    false,
						Kind:  "flow",
						Unit:  unit,
						Error: fmt.Sprintf("E_INVALID_FLOW_CTX: undeclared state %q", req.Ctx.State),
					})
					return
				}
				if req.Ctx.State != flowDecl.Start {
					writeJSON(w, http.StatusForbidden, vmRunResponse{
						Ok:    false,
						Kind:  "flow",
						Unit:  unit,
						Error: fmt.Sprintf("E_FORBIDDEN_CTX_OVERRIDE: stateless ctx cannot jump to non-start state %q (use server-managed session_id)", req.Ctx.State),
					})
					return
				}
				for _, cnt := range req.Ctx.LoopCounts {
					if cnt != 0 {
						writeJSON(w, http.StatusForbidden, vmRunResponse{
							Ok:    false,
							Kind:  "flow",
							Unit:  unit,
							Error: "E_FORBIDDEN_CTX_OVERRIDE: stateless ctx cannot tamper with loop_counts",
						})
						return
					}
				}
			}

			// Hold d.mu across read, key verification, StepFlowVM, and writeback to eliminate max_loops concurrent TOCTOU races (CRYPTO-8)
			d.mu.Lock()
			var flowCtx FlowRuntimeCtx
			if req.Ctx != nil {
				flowCtx = *req.Ctx
				flowCtx.PassedGates = []string{}
				flowCtx.PassedRules = []string{}
				flowCtx.LoopCounts = map[string]int64{}
			} else if sid != "" {
				if saved, ok := d.flows[sid]; ok {
					flowCtx = cloneFlowRuntimeCtx(saved)
				} else {
					var cErr error
					flowCtx, cErr = CreateFlowCtxVM(ast, unit)
					if cErr != nil {
						d.mu.Unlock()
						writeJSON(w, http.StatusBadRequest, vmRunResponse{Ok: false, Kind: "flow", Unit: unit, Error: cErr.Error()})
						return
					}
				}
			} else {
				var cErr error
				flowCtx, cErr = CreateFlowCtxVM(ast, unit)
				if cErr != nil {
					d.mu.Unlock()
					writeJSON(w, http.StatusBadRequest, vmRunResponse{Ok: false, Kind: "flow", Unit: unit, Error: cErr.Error()})
					return
				}
			}

			if strings.TrimSpace(req.Action) == "" {
				if sid != "" {
					d.flows[sid] = cloneFlowRuntimeCtx(flowCtx)
				}
				d.mu.Unlock()
				writeJSON(w, http.StatusOK, vmRunResponse{
					Ok:   true,
					Kind: "flow",
					Unit: unit,
					Ctx:  &flowCtx,
				})
				return
			}

			// If CAS store pins trust/human.pub, strictly verify the public key for human gates or human tokens to block self-signed impersonation (CRYPTO-8)
			if d.store != nil && d.store.HasHumanTrust() {
				pinnedRaw, pErr := os.ReadFile(d.store.humanTrustPath())
				pinnedPub := strings.ToLower(strings.TrimSpace(string(pinnedRaw)))
				if pErr == nil && pinnedPub != "" {
					edgeNeedsHuman := false
					for _, e := range flowDecl.Edges {
						if e.From == flowCtx.State && e.Action == req.Action {
							for _, g := range e.Passes {
								if flowDecl.GatePrincipals[g] == "human" {
									edgeNeedsHuman = true
									break
								}
							}
							break
						}
					}
					if edgeNeedsHuman || (req.Token != nil && strings.TrimSpace(req.Token.PrincipalKind) == "human") {
						if req.Token == nil || !strings.EqualFold(strings.TrimSpace(req.Token.PubKeyHex), pinnedPub) {
							d.mu.Unlock()
							writeJSON(w, http.StatusOK, vmRunResponse{
								Ok:    false,
								Kind:  "flow",
								Unit:  unit,
								Error: "E_PRINCIPAL_UNAUTHORIZED: human capability token public key does not match pinned trust/human.pub",
							})
							return
						}
					}
				}
			}

			sessFencing := d.flowFencingForSessionLocked(sid)
			stepRes := StepFlowVM(ast, unit, flowCtx, req.Action, req.RuleInputs, req.Token, sessFencing)
			if stepRes.Ok && sid != "" {
				d.flows[sid] = cloneFlowRuntimeCtx(stepRes.Ctx)
			}
			d.mu.Unlock()

			var outCtx *FlowRuntimeCtx
			if stepRes.Ok {
				c := stepRes.Ctx
				outCtx = &c
			}
			writeJSON(w, http.StatusOK, vmRunResponse{
				Ok:         stepRes.Ok,
				Kind:       "flow",
				Unit:       unit,
				Ctx:        outCtx,
				Effects:    stepRes.Effects,
				Error:      stepRes.Error,
				RuleErrors: stepRes.RuleErrors,
			})
			return
		}
	}

	writeJSON(w, http.StatusNotFound, vmRunResponse{
		Ok:    false,
		Unit:  unit,
		Error: "unknown_unit:" + unit,
	})
}

func cloneFlowRuntimeCtx(c FlowRuntimeCtx) FlowRuntimeCtx {
	loops := make(map[string]int64, len(c.LoopCounts))
	for k, v := range c.LoopCounts {
		loops[k] = v
	}
	return FlowRuntimeCtx{
		State:       c.State,
		PassedGates: slices.Clone(c.PassedGates),
		PassedRules: slices.Clone(c.PassedRules),
		LoopCounts:  loops,
		LastFencing: c.LastFencing,
	}
}

// ---------- 5. MPST Session State Machine Core Engine ----------

func normalizeProtoStack(stack []protoFrame) []protoFrame {
	for len(stack) > 0 {
		top := &stack[len(stack)-1]
		if top.idx < len(top.nodes) {
			break
		}
		stack = stack[:len(stack)-1]
	}
	return stack
}

func cloneProtoStack(stack []protoFrame) []protoFrame {
	out := make([]protoFrame, len(stack))
	copy(out, stack)
	return out
}

func findProtoStepTarget(nodes []ProtoNode, targetID string) ([]protoFrame, bool) {
	for i := range nodes {
		n := &nodes[i]
		if n.Kind == "step" && n.ID == targetID {
			return []protoFrame{{nodes: nodes, idx: i}}, true
		}
		if n.Kind == "choice" {
			for bi := range n.Branches {
				if sub, ok := findProtoStepTarget(n.Branches[bi].Nodes, targetID); ok {
					res := make([]protoFrame, 0, 1+len(sub))
					res = append(res, protoFrame{nodes: nodes, idx: i + 1})
					res = append(res, sub...)
					return res, true
				}
			}
		}
	}
	return nil, false
}

// advanceLoops automatically processes consecutive loop_to jumps and budget deductions before advancing or terminating.
func advanceLoops(rootNodes []ProtoNode, stack []protoFrame, budgets map[string]int64) ([]protoFrame, string, string) {
	for {
		stack = normalizeProtoStack(stack)
		if len(stack) == 0 {
			return stack, "", ""
		}
		top := &stack[len(stack)-1]
		node := top.nodes[top.idx]
		if node.Kind != "loop_to" {
			return stack, "", ""
		}
		for _, bName := range node.UsesBudgets {
			rem, exists := budgets[bName]
			if !exists || rem <= 0 {
				return nil, "E_PROTOCOL_BUDGET_EXCEEDED", fmt.Sprintf("protocol loop budget %q exhausted before loop_to %s", bName, node.LoopTarget)
			}
		}
		for _, bName := range node.UsesBudgets {
			// max_turns was already atomically decremented in this turn's main step; only check remaining budget here without double-charging.
			if bName == "max_turns" {
				continue
			}
			budgets[bName]--
		}
		targetStack, ok := findProtoStepTarget(rootNodes, node.LoopTarget)
		if !ok {
			return nil, "E_PROTOCOL_CAUSAL_GAP", fmt.Sprintf("loop_to target %q not found", node.LoopTarget)
		}
		stack = targetStack
	}
}

func (s *mpstSession) snapshotLocked() MPSTSessionState {
	stack := normalizeProtoStack(s.stack)
	budgetsCopy := make(map[string]int64, len(s.remainingBudgets))
	maps.Copy(budgetsCopy, s.remainingBudgets)

	st := MPSTSessionState{
		SessionID:         s.id,
		ProtocolName:      s.protocol.Name,
		RemainingBudgets:  budgetsCopy,
		DeadlineUnixMicro: s.deadlineUnixMicro,
		TurnCount:         s.turnCount,
		History:           slices.Clone(s.history),
	}

	if len(stack) == 0 {
		st.Completed = true
		return st
	}
	top := stack[len(stack)-1]
	node := top.nodes[top.idx]
	switch node.Kind {
	case "step":
		st.ExpectedRole = node.From
		st.CurrentStepID = node.ID
	case "choice":
		st.ExpectedRole = node.AtRole
		st.CurrentStepID = ""
		branches := make([]string, len(node.Branches))
		for i, br := range node.Branches {
			branches[i] = br.Name
		}
		st.AvailableBranches = branches
	}
	return st
}

func (s *mpstSession) notifyWaitersLocked() {
	for ch := range s.waiters {
		close(ch)
		delete(s.waiters, ch)
	}
}

func (s *mpstSession) boundRolesCopyLocked() map[string]string {
	out := make(map[string]string, len(s.roleKeys))
	maps.Copy(out, s.roleKeys)
	return out
}

func (s *mpstSession) filterInboxLocked(role string, sinceSeq int) []A2AMailboxMessage {
	out := make([]A2AMailboxMessage, 0)
	for _, m := range s.mailbox {
		if m.Seq <= sinceSeq {
			continue
		}
		if role == "" || m.ToRole == role || m.ToRole == "" {
			out = append(out, m)
		}
	}
	return out
}

func normalizeEd25519PubKeyHex(raw string) (string, error) {
	norm := strings.ToLower(strings.TrimSpace(raw))
	if len(norm) != ed25519.PublicKeySize*2 {
		return "", fmt.Errorf("invalid Ed25519 public key hex length %d (expected %d)", len(norm), ed25519.PublicKeySize*2)
	}
	decoded, err := hex.DecodeString(norm)
	if err != nil || len(decoded) != ed25519.PublicKeySize {
		return "", fmt.Errorf("invalid Ed25519 public key hex")
	}
	if err := validateEd25519PublicKeyBytes(decoded); err != nil {
		return "", err
	}
	return norm, nil
}

const validA2APerformativesList = "PROPOSE, ASK_RESIDUAL, REFUTE_FARKAS, ACCEPT_WITNESS, COMMIT_RECEIPT"

func isValidA2APerformative(p string) bool {
	switch p {
	case "PROPOSE", "ASK_RESIDUAL", "REFUTE_FARKAS", "ACCEPT_WITNESS", "COMMIT_RECEIPT":
		return true
	default:
		return false
	}
}

func requiredUnitInputs(ast ProgramAst, unit string) ([]InputDecl, []ResolvedField, bool) {
	for i := range ast.Rules {
		if ast.Rules[i].Name == unit {
			return ast.Rules[i].Inputs, ast.Rules[i].Resolved, true
		}
	}
	for i := range ast.Memories {
		if ast.Memories[i].Name == unit {
			return ast.Memories[i].Inputs, ast.Memories[i].Resolved, true
		}
	}
	for i := range ast.Transforms {
		if ast.Transforms[i].Name == unit {
			return ast.Transforms[i].Inputs, ast.Transforms[i].ResolvedInputs, true
		}
	}
	return nil, nil, false
}

func requiredUnitInputNames(ast ProgramAst, unit string) ([]string, bool) {
	ins, _, ok := requiredUnitInputs(ast, unit)
	if !ok {
		return nil, false
	}
	names := make([]string, len(ins))
	for j, in := range ins {
		names[j] = in.Name
	}
	return names, true
}

func protocolRoleAncestryBit(roles []string, role string) uint64 {
	for i, r := range roles {
		if r == role {
			return uint64(1) << uint(i%64)
		}
	}
	return 1
}

func propagatePayloadOpinionAncestry(val any, ty RType, roleBit uint64, headerAncestry uint64) (any, uint64) {
	switch ty.Kind {
	case TyOpinion:
		switch ov := val.(type) {
		case OpinionVal:
			// CRYPTO-11: unconditionally OR sender roleBit with header ancestry mask to prevent bypassing echo-chamber detection via pre-set non-zero ancestry
			ov.Ancestry |= roleBit | headerAncestry
			return ov, ov.Ancestry
		case *OpinionVal:
			if ov == nil {
				return val, 0
			}
			cp := *ov
			cp.Ancestry |= roleBit | headerAncestry
			return cp, cp.Ancestry
		case map[string]any:
			cp := make(map[string]any, len(ov)+1)
			maps.Copy(cp, ov)
			var anc uint64
			if rawAnc, ok := cp["ancestry"]; ok && rawAnc != nil {
				if u, okU := toUint64Strict(rawAnc); okU {
					anc = u
				}
			}
			anc |= roleBit | headerAncestry
			cp["ancestry"] = anc
			return cp, anc
		default:
			return val, 0
		}
	case TyRecord:
		m, ok := val.(map[string]any)
		if !ok || m == nil {
			return val, 0
		}
		out := make(map[string]any, len(m))
		maps.Copy(out, m)
		var mask uint64
		for _, f := range ty.Fields {
			if sub, exists := out[f.Name]; exists {
				nv, fm := propagatePayloadOpinionAncestry(sub, f.Ty, roleBit, headerAncestry)
				out[f.Name] = nv
				mask |= fm
			}
		}
		return out, mask
	case TyVec:
		if ty.Elem == nil {
			return val, 0
		}
		s, ok := val.([]any)
		if !ok {
			return val, 0
		}
		out := make([]any, len(s))
		var mask uint64
		for i, elem := range s {
			nv, em := propagatePayloadOpinionAncestry(elem, *ty.Elem, roleBit, headerAncestry)
			out[i] = nv
			mask |= em
		}
		return out, mask
	default:
		return val, 0
	}
}

func payloadMatchesRuleInputs(payloadMap map[string]any, inputNames []string) bool {
	if len(inputNames) == 0 || len(payloadMap) == 0 {
		return false
	}
	for _, name := range inputNames {
		if _, exists := payloadMap[name]; !exists {
			return false
		}
	}
	return true
}

func recordFieldSetMatch(rf RType, payloadMap map[string]any) bool {
	if rf.Kind != TyRecord || len(rf.Fields) == 0 || len(payloadMap) == 0 {
		return false
	}
	for _, f := range rf.Fields {
		if _, ok := payloadMap[f.Name]; !ok {
			return false
		}
	}
	return true
}

// mergePayloadIntoRuleInputs enforces "Payload-wins merge":
// allows the receiver to supply extra context fields (e.g. contract_cap) via rule_inputs, while any field or nested record
// matching the signed payload is unconditionally overwritten with the authoritative payload value to prevent Bait-and-Switch substitution (V3).
func mergePayloadIntoRuleInputs(ast ProgramAst, step ProtoNode, unit string, payload any, existing map[string]any) map[string]any {
	ins, resolved, ok := requiredUnitInputs(ast, unit)
	if !ok {
		return existing
	}
	var merged map[string]any
	if existing != nil {
		merged = make(map[string]any, len(existing))
		maps.Copy(merged, existing)
	}
	if payload == nil {
		return merged
	}
	if payloadMap, isMap := payload.(map[string]any); isMap {
		// 1. Overwrite top-level fields with matching names directly
		for _, in := range ins {
			if pv, exists := payloadMap[in.Name]; exists {
				if merged == nil {
					merged = make(map[string]any, len(ins))
				}
				merged[in.Name] = pv
			}
		}
		// 2. If a rule/memory input is a record type (matching the step payload type or exact fields), overwrite the payload into that record input
		for idx, in := range ins {
			matchesType := step.PayloadType.IsNamed && in.Type.IsNamed && in.Type.Name == step.PayloadType.Name
			matchesFields := idx < len(resolved) && recordFieldSetMatch(resolved[idx].Ty, payloadMap)
			if matchesType || matchesFields {
				if merged != nil || len(ins) == 1 {
					if merged == nil {
						merged = make(map[string]any, 1)
					}
					if sub, okSub := merged[in.Name].(map[string]any); okSub {
						clonedSub := make(map[string]any, len(sub)+len(payloadMap))
						maps.Copy(clonedSub, sub)
						maps.Copy(clonedSub, payloadMap)
						merged[in.Name] = clonedSub
					} else {
						clonedPayload := make(map[string]any, len(payloadMap))
						maps.Copy(clonedPayload, payloadMap)
						merged[in.Name] = clonedPayload
					}
				}
			}
		}
	} else if len(ins) == 1 && merged != nil {
		merged[ins[0].Name] = payload
	}
	return merged
}

func collectAstSymbolHints(ast ProgramAst) map[string]bool {
	syms := make(map[string]bool)
	add := func(s string) {
		s = strings.ToLower(strings.TrimSpace(s))
		if s != "" {
			syms[s] = true
		}
	}
	for _, td := range ast.Types {
		add(td.Name)
		for _, f := range td.Ref.Spec.Fields {
			add(f.Name)
		}
	}
	for _, r := range ast.Rules {
		add(r.Name)
		for _, in := range r.Inputs {
			add(in.Name)
		}
		for _, rf := range r.Resolved {
			add(rf.Name)
			for _, f := range rf.Ty.Fields {
				add(f.Name)
			}
		}
		for _, req := range r.Requires {
			add(req.Code)
		}
	}
	for _, m := range ast.Memories {
		add(m.Name)
		for _, in := range m.Inputs {
			add(in.Name)
		}
		for _, rf := range m.Resolved {
			add(rf.Name)
			for _, f := range rf.Ty.Fields {
				add(f.Name)
			}
		}
		for _, inv := range m.Invariants {
			add(inv.Code)
		}
	}
	for _, p := range ast.Protocols {
		add(p.Name)
		for _, role := range p.Roles {
			add(role)
		}
	}
	return syms
}

func collectUnitSymbolHints(ast ProgramAst, unitNames []string) map[string]bool {
	syms := make(map[string]bool)
	want := make(map[string]bool, len(unitNames))
	for _, u := range unitNames {
		want[u] = true
	}
	add := func(s string) {
		s = strings.ToLower(strings.TrimSpace(s))
		if s != "" {
			syms[s] = true
		}
	}
	for _, r := range ast.Rules {
		if !want[r.Name] {
			continue
		}
		add(r.Name)
		for _, in := range r.Inputs {
			add(in.Name)
		}
		for _, rf := range r.Resolved {
			add(rf.Name)
			for _, f := range rf.Ty.Fields {
				add(f.Name)
			}
		}
		for _, req := range r.Requires {
			add(req.Code)
		}
	}
	for _, m := range ast.Memories {
		if !want[m.Name] {
			continue
		}
		add(m.Name)
		for _, in := range m.Inputs {
			add(in.Name)
		}
		for _, rf := range m.Resolved {
			add(rf.Name)
			for _, f := range rf.Ty.Fields {
				add(f.Name)
			}
		}
		for _, inv := range m.Invariants {
			add(inv.Code)
		}
	}
	return syms
}

func symbolMatchesToken(sym string, candidates map[string]bool) bool {
	raw := strings.TrimSpace(sym)
	if raw == "" {
		return false
	}
	lower := strings.ToLower(raw)
	if candidates[lower] {
		return true
	}
	// R1 structured keys (u:<name> / f:<parent>.<field> / len:... / op:... / elem:...) only accept exact extracted identifier matches,
	// preventing field names containing "__" from spoofing real variables via prefix/suffix substring matching.
	ids := extractStructuredKeyIdentifiers(raw)
	for _, id := range ids {
		if candidates[strings.ToLower(id)] {
			return true
		}
	}
	return false
}

func extractPayloadLinearInts(payload any, resolved *RType) map[string]int64 {
	out := map[string]int64{}
	toInt := func(v any, scale int) (int64, bool) {
		if scale > 0 {
			var raw string
			switch tv := v.(type) {
			case json.Number:
				raw = tv.String()
			case string:
				raw = tv
			case float64:
				raw = strconv.FormatFloat(tv, 'f', -1, 64)
			case int64:
				raw = strconv.FormatInt(tv, 10)
			case int:
				raw = strconv.Itoa(tv)
			default:
				return 0, false
			}
			if scaled, errCode := scaleDecimalRaw(raw, scale); errCode == "" {
				return scaled, true
			}
			return 0, false
		}
		switch tv := v.(type) {
		case int64:
			return tv, true
		case int:
			return int64(tv), true
		case float64:
			if float64(int64(tv)) == tv {
				return int64(tv), true
			}
		case json.Number:
			if n, err := tv.Int64(); err == nil {
				return n, true
			}
		}
		return 0, false
	}

	fieldScales := map[string]int{}
	if resolved != nil && resolved.Kind == TyRecord {
		for _, f := range resolved.Fields {
			if f.Ty.Kind == TyDecimal {
				fieldScales[f.Name] = f.Ty.Scale
			}
		}
	}

	if m, ok := payload.(map[string]any); ok {
		for k, v := range m {
			if n, okN := toInt(v, fieldScales[k]); okN {
				out[k] = n
			}
		}
	} else if payload != nil && resolved != nil {
		scale := 0
		if resolved.Kind == TyDecimal {
			scale = resolved.Scale
		}
		if n, okN := toInt(payload, scale); okN {
			out["payload"] = n
		}
	}
	return out
}

func validateFarkasProofContext(ast ProgramAst, step ProtoNode, hasStep bool, residual *ResidualPacket, effectivePayload any, fp FarkasProof) error {
	// R8 (CRYPTO-4): protocol steps without declared requires_rule / requires_memory always reject Farkas proofs
	if !hasStep || len(step.RequiresRules) == 0 {
		return farkasErr("Farkas proof rejected on step %q with no requires_rule or requires_memory", step.ID)
	}

	fpVars := make([]string, 0)
	seenVar := make(map[string]bool)
	for _, v := range fp.Variables {
		vn := strings.TrimSpace(v)
		if vn != "" && !seenVar[vn] {
			seenVar[vn] = true
			fpVars = append(fpVars, vn)
		}
	}
	for _, c := range fp.Constraints {
		for k := range c.Coeffs {
			kn := strings.TrimSpace(k)
			if kn != "" && !seenVar[kn] {
				seenVar[kn] = true
				fpVars = append(fpVars, kn)
			}
		}
	}

	allowedSyms := collectUnitSymbolHints(ast, step.RequiresRules)
	if residual != nil {
		for _, uf := range residual.UnknownFields {
			if s := strings.ToLower(strings.TrimSpace(uf)); s != "" {
				allowedSyms[s] = true
			}
		}
		for _, line := range strings.Split(residual.ResidualAlir, "\n") {
			flds := strings.Fields(strings.TrimSpace(line))
			if len(flds) >= 2 && flds[0] == "IN" {
				if s := strings.ToLower(strings.TrimSpace(flds[1])); s != "" {
					allowedSyms[s] = true
				}
			}
		}
	}

	nonAuxCount := 0
	for _, v := range fpVars {
		if isStructuredAuxKey(v) {
			continue
		}
		nonAuxCount++
		if !symbolMatchesToken(v, allowedSyms) {
			return farkasErr("proof variable %q is unrelated to step %s required rules (%s)", v, step.ID, strings.Join(step.RequiresRules, ", "))
		}
	}
	if len(fpVars) > 0 && nonAuxCount == 0 {
		return farkasErr("proof contains only auxiliary variables with no step domain variables")
	}

	payloadInts := extractPayloadLinearInts(effectivePayload, step.ResolvedPayload)
	return ValidateFarkasConstraintsAgainstStep(ast, step, hasStep, residual, payloadInts, fp)
}

func decodeJSONValueUseNumber(raw []byte) (any, error) {
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	var v any
	if err := dec.Decode(&v); err != nil {
		return nil, err
	}
	return v, nil
}

func remarshalInto(src any, dst any) error {
	b, err := json.Marshal(src)
	if err != nil {
		return err
	}
	dec := json.NewDecoder(bytes.NewReader(b))
	dec.UseNumber()
	return dec.Decode(dst)
}

func normalizeMailboxMessage(m A2AMailboxMessage) A2AMailboxMessage {
	raw, err := json.Marshal(m)
	if err != nil {
		return m
	}
	var norm A2AMailboxMessage
	if err := json.Unmarshal(raw, &norm); err != nil {
		return m
	}
	return norm
}

// ---------- 6. POST /v1/a2a/session/open ----------

type a2aSessionOpenRequest struct {
	Source            string            `json:"source"`
	BaseDir           string            `json:"base_dir,omitempty"`
	ProtocolName      string            `json:"protocol_name"`
	RequireSignedAL2A bool              `json:"require_signed_al2a,omitempty"`
	RolePubKeys       map[string]string `json:"role_pub_keys,omitempty"`
	BindCASMemory     bool              `json:"bind_cas_memory,omitempty"`
	BindCASUnits      []string          `json:"bind_cas_units,omitempty"`
}

type a2aSessionOpenResponse struct {
	Ok                bool                `json:"ok"`
	SessionID         string              `json:"session_id,omitempty"`
	Protocol          string              `json:"protocol,omitempty"`
	ProtocolName      string              `json:"protocol_name,omitempty"`
	ProtocolHash      string              `json:"protocol_hash,omitempty"`
	RequireSignedAL2A bool                `json:"require_signed_al2a"`
	BoundRoles        map[string]string   `json:"bound_roles,omitempty"`
	BoundCASMemories  []BoundCASMemoryRef `json:"bound_cas_memories,omitempty"`
	ExpectedRole      string              `json:"expected_role,omitempty"`
	CurrentStepID     string              `json:"current_step_id,omitempty"`
	AvailableBranches []string            `json:"available_branches,omitempty"`
	RemainingBudgets  map[string]int64    `json:"remaining_budgets,omitempty"`
	DeadlineUnixMicro int64               `json:"deadline_unix_micro,omitempty"`
	Completed         bool                `json:"completed,omitempty"`
	State             MPSTSessionState    `json:"state,omitempty"`
	Code              string              `json:"code,omitempty"`
	ErrorCode         string              `json:"error_code,omitempty"`
	Error             string              `json:"error,omitempty"`
	Message           string              `json:"message,omitempty"`
}

func extractErrorCodePrefix(err error, fallback string) string {
	if err == nil {
		return fallback
	}
	s := strings.TrimSpace(err.Error())
	if idx := strings.IndexByte(s, ':'); idx > 0 {
		prefix := strings.TrimSpace(s[:idx])
		if strings.HasPrefix(prefix, "E_") {
			return prefix
		}
	}
	return fallback
}

func compileSessionSourceWithCAS(src, baseDir string, boundCAS []BoundCASMemory) CompileResult {
	if len(boundCAS) == 0 {
		return Compile(src, CompileOptions{
			Z3:      false,
			Strict:  false,
			BaseDir: baseDir,
		})
	}
	clean := strings.TrimPrefix(src, "\uFEFF")
	var ast ProgramAst
	var diags []Diagnostic
	if IsALIRSource(clean) {
		ast, _, diags = ParseALIR(clean)
	} else {
		ast, diags = ParseProgram(clean)
	}
	if len(ast.Imports) > 0 {
		diags = append(diags, ResolveImportsWithRoot(&ast, baseDir, "")...)
	}
	if !HasError(diags) {
		if mErr := MergeBoundCASMemoriesIntoAst(&ast, boundCAS); mErr != nil {
			code := extractErrorCodePrefix(mErr, "E_CAS_MEMORY_CONFLICT")
			diags = append(diags, makeDiag(code, "cas", Span{Line: 1, Col: 1}, mErr.Error(), "verify protocol declarations match the type definitions of committed CAS memories", "error", nil))
		}
	}
	diags = append(diags, CheckProgram(&ast)...)
	if !HasError(diags) {
		diags = append(diags, VerifyFlows(ast)...)
	}
	errCnt := 0
	for _, d := range diags {
		if d.Severity == "error" {
			errCnt++
		}
	}
	return CompileResult{
		Ok:          errCnt == 0,
		Ast:         ast,
		Diagnostics: diags,
	}
}

func writeOpenError(w http.ResponseWriter, status int, code, msg string) {
	writeJSON(w, status, a2aSessionOpenResponse{
		Ok:        false,
		Code:      code,
		ErrorCode: code,
		Error:     msg,
		Message:   msg,
	})
}

func (d *OmegaDaemon) handleA2ASessionOpen(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeOpenError(w, http.StatusMethodNotAllowed, "E_METHOD_NOT_ALLOWED", "method not allowed")
		return
	}
	var req a2aSessionOpenRequest
	if err := decodeJSONBody(r, &req); err != nil {
		writeOpenError(w, http.StatusBadRequest, "E_BAD_JSON", err.Error())
		return
	}
	if strings.TrimSpace(req.Source) == "" {
		writeOpenError(w, http.StatusBadRequest, "E_EMPTY_SOURCE", "source is required")
		return
	}

	baseDir, bErr := d.validateClientBaseDir(r, req.BaseDir)
	if bErr != nil {
		writeOpenError(w, http.StatusForbidden, "E_FORBIDDEN_BASE_DIR", bErr.Error())
		return
	}

	var boundCAS []BoundCASMemory
	var boundRefs []BoundCASMemoryRef
	if req.BindCASMemory || len(req.BindCASUnits) > 0 {
		if d.store == nil {
			writeOpenError(w, http.StatusBadRequest, "E_CAS_STORE_UNAVAILABLE", "CAS store is not configured on this bus daemon")
			return
		}
		loaded, cErr := d.store.LoadCommittedMemories(req.BindCASUnits)
		if cErr != nil {
			code := extractErrorCodePrefix(cErr, "E_CAS_MEMORY_LOAD_FAILED")
			status := http.StatusUnprocessableEntity
			switch code {
			case "E_CAS_MEMORY_NOT_FOUND":
				status = http.StatusNotFound
			case "E_CAS_STORE_UNAVAILABLE":
				status = http.StatusBadRequest
			}
			writeOpenError(w, status, code, cErr.Error())
			return
		}
		boundCAS = loaded
		boundRefs = make([]BoundCASMemoryRef, len(loaded))
		for i, bm := range loaded {
			boundRefs[i] = bm.Ref
		}
	}

	// Static compilation, import expansion (trusted base_dir only), CAS memory binding, and MPST causality/bounded-loop verification
	compRes := compileSessionSourceWithCAS(req.Source, baseDir, boundCAS)
	if !compRes.Ok {
		errCode := "E_PROTOCOL_INVALID"
		msg := "protocol validation failed"
		for _, diag := range compRes.Diagnostics {
			if diag.Severity == "error" {
				errCode = diag.Code
				msg = diag.Message
				break
			}
		}
		writeOpenError(w, http.StatusUnprocessableEntity, errCode, msg)
		return
	}

	var proto *ProtocolDecl
	wantName := strings.TrimSpace(req.ProtocolName)
	if wantName == "" && len(compRes.Ast.Protocols) == 1 {
		proto = &compRes.Ast.Protocols[0]
	} else {
		for i := range compRes.Ast.Protocols {
			if compRes.Ast.Protocols[i].Name == wantName {
				proto = &compRes.Ast.Protocols[i]
				break
			}
		}
	}
	if proto == nil {
		writeOpenError(w, http.StatusNotFound, "E_UNKNOWN_PROTOCOL", fmt.Sprintf("protocol %q not found", req.ProtocolName))
		return
	}

	protoHash, err := ComputeProtocolHash(req.Source, proto.Name)
	if err != nil {
		writeOpenError(w, http.StatusBadRequest, "E_PROTOCOL_INVALID", err.Error())
		return
	}

	knownRoles := make(map[string]bool, len(proto.Roles))
	for _, rName := range proto.Roles {
		knownRoles[rName] = true
	}

	// Validate and pre-bind role_pub_keys (roles must be in proto.Roles, pubkeys are 32-byte hex, same pubkey cannot bind multiple roles)
	roleKeys := make(map[string]string, len(req.RolePubKeys))
	if len(req.RolePubKeys) > 0 {
		roleNames := make([]string, 0, len(req.RolePubKeys))
		for rk := range req.RolePubKeys {
			roleNames = append(roleNames, rk)
		}
		slices.Sort(roleNames)
		keyOwner := make(map[string]string, len(req.RolePubKeys))
		for _, rawRole := range roleNames {
			rName := strings.TrimSpace(rawRole)
			if !knownRoles[rName] {
				writeOpenError(w, http.StatusBadRequest, "E_PROTOCOL_UNKNOWN_ROLE", fmt.Sprintf("unknown protocol role %q", rName))
				return
			}
			pubHex, kErr := normalizeEd25519PubKeyHex(req.RolePubKeys[rawRole])
			if kErr != nil {
				writeOpenError(w, http.StatusBadRequest, "E_INVALID_PUBKEY", fmt.Sprintf("role %q: %v", rName, kErr))
				return
			}
			if prevRole, dup := keyOwner[pubHex]; dup && prevRole != rName {
				writeOpenError(w, http.StatusForbidden, "E_KEY_ALREADY_BOUND", fmt.Sprintf("public key already bound to role %q", prevRole))
				return
			}
			keyOwner[pubHex] = rName
			roleKeys[rName] = pubHex
		}
	}

	budgets := make(map[string]int64, len(proto.Budgets))
	for _, b := range proto.Budgets {
		budgets[b.Name] = b.Limit
	}
	var deadlineMicro int64
	if proto.DeadlineMs > 0 {
		deadlineMicro = time.Now().UnixMicro() + proto.DeadlineMs*1000
	}

	initStack := normalizeProtoStack([]protoFrame{{nodes: proto.Nodes, idx: 0}})
	sessID := generateDaemonSessionID()
	sess := &mpstSession{
		id:                sessID,
		source:            req.Source,
		baseDir:           baseDir,
		ast:               compRes.Ast,
		protocol:          *proto,
		protocolHash:      protoHash,
		requireSignedAL2A: req.RequireSignedAL2A,
		boundCASMemories:  slices.Clone(boundRefs),
		knownRoles:        knownRoles,
		roleKeys:          roleKeys,
		stack:             initStack,
		remainingBudgets:  budgets,
		deadlineUnixMicro: deadlineMicro,
		mailbox:           []A2AMailboxMessage{},
		waiters:           make(map[chan struct{}]struct{}),
	}

	// Persist to disk before publishing to d.sessions so unpersisted state is never visible and write errors are never swallowed (CRYPTO-14 / R2-CRYPTO-2)
	sess.mu.Lock()
	if err := d.saveSessionLocked(sess); err != nil {
		sess.mu.Unlock()
		writeOpenError(w, http.StatusInternalServerError, "E_SESSION_PERSIST_FAILED", "failed to persist session: "+err.Error())
		return
	}
	state := sess.snapshotLocked()
	boundRoles := sess.boundRolesCopyLocked()
	sess.mu.Unlock()

	d.mu.Lock()
	d.sessions[sessID] = sess
	d.mu.Unlock()

	protoHashHex := hex.EncodeToString(protoHash[:])
	writeJSON(w, http.StatusOK, a2aSessionOpenResponse{
		Ok:                true,
		SessionID:         sessID,
		Protocol:          state.ProtocolName,
		ProtocolName:      state.ProtocolName,
		ProtocolHash:      protoHashHex,
		RequireSignedAL2A: sess.requireSignedAL2A,
		BoundRoles:        boundRoles,
		BoundCASMemories:  slices.Clone(boundRefs),
		ExpectedRole:      state.ExpectedRole,
		CurrentStepID:     state.CurrentStepID,
		AvailableBranches: state.AvailableBranches,
		RemainingBudgets:  state.RemainingBudgets,
		DeadlineUnixMicro: state.DeadlineUnixMicro,
		Completed:         state.Completed,
		State:             state,
	})
}

// ---------- 6b. POST /v1/a2a/session/join ----------

type a2aSessionJoinRequest struct {
	SessionID string `json:"session_id"`
	Role      string `json:"role"`
	PubKeyHex string `json:"pub_key_hex"`
	PoPSigHex string `json:"pop_sig_hex,omitempty"`
}

type a2aSessionJoinResponse struct {
	Ok           bool              `json:"ok"`
	SessionID    string            `json:"session_id,omitempty"`
	Role         string            `json:"role,omitempty"`
	PubKeyHex    string            `json:"pub_key_hex,omitempty"`
	ProtocolHash string            `json:"protocol_hash,omitempty"`
	BoundRoles   map[string]string `json:"bound_roles,omitempty"`
	Code         string            `json:"code,omitempty"`
	ErrorCode    string            `json:"error_code,omitempty"`
	Error        string            `json:"error,omitempty"`
	Message      string            `json:"message,omitempty"`
}

func writeJoinError(w http.ResponseWriter, status int, sessID, code, msg string) {
	writeJSON(w, status, a2aSessionJoinResponse{
		Ok:        false,
		SessionID: sessID,
		Code:      code,
		ErrorCode: code,
		Error:     msg,
		Message:   msg,
	})
}

func (d *OmegaDaemon) handleA2ASessionJoin(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeJoinError(w, http.StatusMethodNotAllowed, "", "E_METHOD_NOT_ALLOWED", "method not allowed")
		return
	}
	var req a2aSessionJoinRequest
	if err := decodeJSONBody(r, &req); err != nil {
		writeJoinError(w, http.StatusBadRequest, "", "E_BAD_JSON", err.Error())
		return
	}

	sessID := strings.TrimSpace(req.SessionID)
	d.mu.RLock()
	sess, exists := d.sessions[sessID]
	d.mu.RUnlock()
	if !exists {
		writeJoinError(w, http.StatusNotFound, sessID, "E_SESSION_NOT_FOUND", fmt.Sprintf("session %q not found", req.SessionID))
		return
	}

	role := strings.TrimSpace(req.Role)
	pubHex, err := normalizeEd25519PubKeyHex(req.PubKeyHex)
	if err != nil {
		writeJoinError(w, http.StatusBadRequest, sessID, "E_INVALID_PUBKEY", err.Error())
		return
	}

	sess.mu.Lock()
	defer sess.mu.Unlock()

	if sess.tamperedErrCode != "" {
		writeJoinError(w, http.StatusUnprocessableEntity, sess.id, sess.tamperedErrCode, sess.tamperedErrMsg)
		return
	}

	if !sess.knownRoles[role] {
		writeJoinError(w, http.StatusBadRequest, sess.id, "E_PROTOCOL_UNKNOWN_ROLE", fmt.Sprintf("role %q is not declared in protocol %q", role, sess.protocol.Name))
		return
	}

	// R11 (R2-CRYPTO-5a): in strict mode or when pop_sig_hex is provided, enforce Ed25519 Proof-of-Possession to prevent claiming another party's pubkey without the private key or binding invalid pubkeys
	popSigHex := strings.TrimSpace(req.PoPSigHex)
	if sess.requireSignedAL2A || popSigHex != "" {
		if popSigHex == "" {
			writeJoinError(w, http.StatusForbidden, sess.id, "E_JOIN_POP_REQUIRED",
				fmt.Sprintf("session %q requires pop_sig_hex (Ed25519 Proof-of-Possession) to join role %q", sess.id, role))
			return
		}
		if err := VerifyJoinPoP(sess.id, role, pubHex, popSigHex); err != nil {
			writeJoinError(w, http.StatusForbidden, sess.id, "E_INVALID_JOIN_POP", err.Error())
			return
		}
	}

	if existingKey, bound := sess.roleKeys[role]; bound {
		if existingKey != pubHex {
			writeJoinError(w, http.StatusForbidden, sess.id, "E_ROLE_ALREADY_BOUND", fmt.Sprintf("role %q is already bound to a different public key", role))
			return
		}
		// Same role re-joining with the same pubkey -> idempotent 200 OK
		writeJSON(w, http.StatusOK, a2aSessionJoinResponse{
			Ok:           true,
			SessionID:    sess.id,
			Role:         role,
			PubKeyHex:    pubHex,
			ProtocolHash: hex.EncodeToString(sess.protocolHash[:]),
			BoundRoles:   sess.boundRolesCopyLocked(),
		})
		return
	}

	for otherRole, otherKey := range sess.roleKeys {
		if otherRole != role && otherKey == pubHex {
			writeJoinError(w, http.StatusForbidden, sess.id, "E_KEY_ALREADY_BOUND", fmt.Sprintf("public key is already bound to role %q", otherRole))
			return
		}
	}

	sess.roleKeys[role] = pubHex
	if err := d.saveSessionLocked(sess); err != nil {
		delete(sess.roleKeys, role)
		writeJoinError(w, http.StatusInternalServerError, sess.id, "E_SESSION_PERSIST_FAILED", "failed to persist role binding: "+err.Error())
		return
	}
	writeJSON(w, http.StatusOK, a2aSessionJoinResponse{
		Ok:           true,
		SessionID:    sess.id,
		Role:         role,
		PubKeyHex:    pubHex,
		ProtocolHash: hex.EncodeToString(sess.protocolHash[:]),
		BoundRoles:   sess.boundRolesCopyLocked(),
	})
}

// ---------- 7. POST /v1/a2a/session/step ----------

type a2aSessionStepRequest struct {
	SessionID      string                    `json:"session_id"`
	Role           string                    `json:"role"`
	StepID         string                    `json:"step_id,omitempty"`
	Branch         string                    `json:"branch,omitempty"`
	Performative   string                    `json:"performative,omitempty"`
	Payload        any                       `json:"payload,omitempty"`
	FarkasProof    *FarkasProof              `json:"farkas_proof,omitempty"`
	AL2AWireBase64 string                    `json:"al2a_wire_base64,omitempty"`
	Residual       *ResidualPacket           `json:"residual,omitempty"`
	PeerUnit       string                    `json:"peer_unit,omitempty"`
	PeerSource     string                    `json:"peer_source,omitempty"`
	Objective      map[string]string         `json:"objective,omitempty"`
	RuleInputs     map[string]map[string]any `json:"rule_inputs,omitempty"`
}

type a2aEnvelopeSummary struct {
	FencingToken   uint64 `json:"fencing_token"`
	StateID        uint16 `json:"state_id"`
	TurnCounter    uint16 `json:"turn_counter"`
	DeadlineMicros uint32 `json:"deadline_micros"`
	AncestryMask   uint64 `json:"ancestry_mask,omitempty"`
	PubKeyHex      string `json:"pub_key_hex"`
	ProtocolHash   string `json:"protocol_hash,omitempty"`
	PayloadSize    int    `json:"payload_size"`
}

type a2aSessionStepResponse struct {
	Ok                bool                 `json:"ok"`
	SessionID         string               `json:"session_id,omitempty"`
	Seq               int                  `json:"seq,omitempty"`
	ExecutedStepID    string               `json:"executed_step_id,omitempty"`
	ExecutedRole      string               `json:"executed_role,omitempty"`
	ExecutedBranch    string               `json:"executed_branch,omitempty"`
	ExpectedRole      string               `json:"expected_role,omitempty"`
	CurrentStepID     string               `json:"current_step_id,omitempty"`
	AvailableBranches []string             `json:"available_branches,omitempty"`
	RemainingBudgets  map[string]int64     `json:"remaining_budgets,omitempty"`
	DeadlineUnixMicro int64                `json:"deadline_unix_micro,omitempty"`
	Completed         bool                 `json:"completed,omitempty"`
	State             MPSTSessionState     `json:"state,omitempty"`
	VerifiedEnvelope  *a2aEnvelopeSummary  `json:"verified_envelope,omitempty"`
	ResidualResult    *ResidualSolveResult `json:"residual_result,omitempty"`
	Witness           map[string]any       `json:"witness,omitempty"`
	FarkasVerified    *bool                `json:"farkas_verified,omitempty"`
	Code              string               `json:"code,omitempty"`
	ErrorCode         string               `json:"error_code,omitempty"`
	Error             string               `json:"error,omitempty"`
	Details           []string             `json:"details,omitempty"`
	Message           any                  `json:"message,omitempty"`
}

func writeStepError(w http.ResponseWriter, status int, sessID string, curState MPSTSessionState, code, msg string, details []string) {
	writeJSON(w, status, a2aSessionStepResponse{
		Ok:                false,
		SessionID:         sessID,
		ExpectedRole:      curState.ExpectedRole,
		CurrentStepID:     curState.CurrentStepID,
		AvailableBranches: curState.AvailableBranches,
		RemainingBudgets:  curState.RemainingBudgets,
		DeadlineUnixMicro: curState.DeadlineUnixMicro,
		Completed:         curState.Completed,
		State:             curState,
		Code:              code,
		ErrorCode:         code,
		Error:             msg,
		Details:           details,
		Message:           msg,
	})
}

func decodeBase64Flexible(s string) ([]byte, error) {
	trimmed := strings.TrimSpace(s)
	if raw, err := base64.StdEncoding.DecodeString(trimmed); err == nil {
		return raw, nil
	}
	if raw, err := base64.RawStdEncoding.DecodeString(trimmed); err == nil {
		return raw, nil
	}
	return base64.URLEncoding.DecodeString(trimmed)
}

func (d *OmegaDaemon) handleA2ASessionStep(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeJSON(w, http.StatusMethodNotAllowed, a2aSessionStepResponse{
			Ok:        false,
			Code:      "E_METHOD_NOT_ALLOWED",
			ErrorCode: "E_METHOD_NOT_ALLOWED",
			Error:     "method not allowed",
			Message:   "method not allowed",
		})
		return
	}
	var req a2aSessionStepRequest
	if err := decodeJSONBody(r, &req); err != nil {
		writeJSON(w, http.StatusBadRequest, a2aSessionStepResponse{
			Ok:        false,
			Code:      "E_BAD_JSON",
			ErrorCode: "E_BAD_JSON",
			Error:     err.Error(),
			Message:   err.Error(),
		})
		return
	}

	d.mu.RLock()
	sess, exists := d.sessions[strings.TrimSpace(req.SessionID)]
	d.mu.RUnlock()
	if !exists {
		msg := fmt.Sprintf("session %q not found", req.SessionID)
		writeJSON(w, http.StatusNotFound, a2aSessionStepResponse{
			Ok:        false,
			SessionID: req.SessionID,
			Code:      "E_SESSION_NOT_FOUND",
			ErrorCode: "E_SESSION_NOT_FOUND",
			Error:     msg,
			Message:   msg,
		})
		return
	}

	sess.mu.Lock()
	defer sess.mu.Unlock()

	curState := sess.snapshotLocked()

	if sess.tamperedErrCode != "" {
		writeStepError(w, http.StatusUnprocessableEntity, sess.id, curState, sess.tamperedErrCode, sess.tamperedErrMsg, nil)
		return
	}

	// 1. Check whether the session has already terminated
	if curState.Completed {
		writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_COMPLETED", "protocol session has already completed", nil)
		return
	}

	// 2. Check whether the protocol deadline has expired
	if sess.deadlineUnixMicro > 0 && time.Now().UnixMicro() > sess.deadlineUnixMicro {
		writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_DEADLINE_EXCEEDED", fmt.Sprintf("protocol deadline %d exceeded", sess.deadlineUnixMicro), nil)
		return
	}

	// 3. Validate HTTP-supplied performative (if non-empty; F22 attaches valid list)
	effectivePerformative := strings.TrimSpace(req.Performative)
	if effectivePerformative != "" && !isValidA2APerformative(effectivePerformative) {
		writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_INVALID_PERFORMATIVE",
			fmt.Sprintf("invalid performative %q (valid: %s; or omit performative to use step msg)", effectivePerformative, validA2APerformativesList), nil)
		return
	}

	// 4. Enforce MPST role turn order (wrong role always returns HTTP 409 + E_PROTOCOL_TURN_VIOLATION)
	role := strings.TrimSpace(req.Role)
	if role != curState.ExpectedRole {
		writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_TURN_VIOLATION", fmt.Sprintf("expected role %q, got %q", curState.ExpectedRole, role), nil)
		return
	}

	// 5. Verify role pubkey binding, AL2A signed envelope, ProtocolHash, cross-session replay protection, monotonic FencingToken, and signed payload unpacking (CRYPTO-7).
	//    Must unpack before step/branch decisions so choice branch, step_id, and all fields in strict mode come solely from the signed packet.
	effectivePayload := req.Payload
	effectiveResidual := req.Residual
	effectiveFarkas := req.FarkasProof
	effectiveRuleInputs := req.RuleInputs
	effectivePeerUnit := strings.TrimSpace(req.PeerUnit)
	effectivePeerSource := strings.TrimSpace(req.PeerSource)
	effectiveObjective := req.Objective
	effectiveBranch := strings.TrimSpace(req.Branch)
	effectiveStepID := strings.TrimSpace(req.StepID)
	hasSignedBranch := false

	boundKeyHex, roleIsBound := sess.roleKeys[role]
	strictRole := sess.requireSignedAL2A || (roleIsBound && boundKeyHex != "")
	fencingScope := sess.id
	if strictRole {
		fencingScope = sess.id + ":" + role
	}

	var verifiedEnv *A2AEnvelope
	var rawWireBytes []byte
	var wireHashHex string

	if strictRole && strings.TrimSpace(req.AL2AWireBase64) == "" {
		writeStepError(w, http.StatusForbidden, sess.id, curState, "E_PROTOCOL_ROLE_IMPERSONATION", "signed AL2A envelope required", nil)
		return
	}

	if strings.TrimSpace(req.AL2AWireBase64) != "" {
		wire, err := decodeBase64Flexible(req.AL2AWireBase64)
		if err != nil {
			writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_INVALID_A2A_SIGNATURE", "invalid base64 for al2a_wire_base64: "+err.Error(), nil)
			return
		}
		env, err := DecodeAndVerifyA2AEnvelope(wire)
		if err != nil {
			writeStepError(w, http.StatusUnauthorized, sess.id, curState, "E_INVALID_A2A_SIGNATURE", err.Error(), nil)
			return
		}
		if strictRole {
			if !roleIsBound || boundKeyHex == "" {
				writeStepError(w, http.StatusForbidden, sess.id, curState, "E_PROTOCOL_ROLE_UNBOUND", fmt.Sprintf("role %q has no bound Ed25519 public key (call /v1/a2a/session/join first)", role), nil)
				return
			}
			actualPubHex := strings.ToLower(hex.EncodeToString(env.PubKey))
			if actualPubHex != boundKeyHex {
				writeStepError(w, http.StatusForbidden, sess.id, curState, "E_PROTOCOL_ROLE_IMPERSONATION",
					fmt.Sprintf("envelope public key %s does not match bound key for role %q", actualPubHex, role), nil)
				return
			}
		}

		// ProtocolHash binding check: strict mode requires exact match with sess.protocolHash (rejects all-zero and legacy name-only hash);
		// non-strict legacy mode retains compatibility with existing sha256(protocolName) tests while still rejecting wrong hashes.
		var zeroHash [32]byte
		legacyNameHash := sha256.Sum256([]byte(sess.protocol.Name))
		if strictRole {
			if env.ProtocolHash == zeroHash || env.ProtocolHash != sess.protocolHash {
				writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_HASH_MISMATCH",
					fmt.Sprintf("envelope protocol_hash %x does not match session protocol_hash %x", env.ProtocolHash, sess.protocolHash), nil)
				return
			}
		} else {
			if env.ProtocolHash != zeroHash && env.ProtocolHash != sess.protocolHash && env.ProtocolHash != legacyNameHash {
				writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_HASH_MISMATCH",
					fmt.Sprintf("envelope protocol_hash %x does not match session protocol_hash %x", env.ProtocolHash, sess.protocolHash), nil)
				return
			}
		}

		// Cross-session replay protection (CRYPTO-7):
		// 1) If header carries SessionHash, it must match current sess.id;
		// 2) Global seen-envelope hash table blocks any signed packet already consumed in this or another session.
		var zeroSessHash [16]byte
		if env.SessionHash != zeroSessHash && env.SessionHash != ComputeSessionHash16(sess.id) {
			writeStepError(w, http.StatusConflict, sess.id, curState, "E_SESSION_MISMATCH", "AL2A envelope session_hash does not match target session_id", nil)
			return
		}
		sumWire := sha256.Sum256(wire)
		wireHashHex = hex.EncodeToString(sumWire[:])
		d.mu.RLock()
		prevSessID, alreadySpent := d.seenEnvelopes[wireHashHex]
		d.mu.RUnlock()
		if alreadySpent {
			writeStepError(w, http.StatusConflict, sess.id, curState, "E_STALE_FENCING_TOKEN",
				fmt.Sprintf("AL2A envelope already spent in session %q (replay blocked)", prevSessID), nil)
			return
		}

		// Pre-check FencingToken (do not commit yet to avoid polluting FencingTracker on later validation failure)
		if err := d.fencing.checkStale(fencingScope, env.FencingToken); err != nil {
			writeStepError(w, http.StatusConflict, sess.id, curState, "E_STALE_FENCING_TOKEN", err.Error(), nil)
			return
		}

		// In strict mode, verify TurnCounter matches the expected next turn (prevents skipped/reordered packets)
		if strictRole && env.TurnCounter != 0 && int(env.TurnCounter) != sess.turnCount+1 {
			writeStepError(w, http.StatusConflict, sess.id, curState, "E_TURN_MISMATCH",
				fmt.Sprintf("envelope turn_counter %d does not match expected turn %d", env.TurnCounter, sess.turnCount+1), nil)
			return
		}

		// In strict mode, clear all unsigned HTTP spillover fields first (peer_unit/peer_source/objective/residual/farkas/rule_inputs/payload/performative/branch/step_id),
		// preventing non-bundle, empty-payload, or partial fields from falling back to unsigned HTTP content (CRYPTO-7).
		if strictRole {
			effectivePerformative = ""
			effectivePayload = nil
			effectiveResidual = nil
			effectiveFarkas = nil
			effectiveRuleInputs = nil
			effectivePeerUnit = ""
			effectivePeerSource = ""
			effectiveObjective = nil
			effectiveBranch = ""
			effectiveStepID = ""
		}

		// Extract authoritative payload from verified env.Payload:
		if len(env.Payload) == 0 {
			if strictRole {
				writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_INVALID_A2A_SIGNATURE", "strict signed AL2A envelope requires non-empty JSON payload", nil)
				return
			}
		} else {
			rawObj, decErr := decodeJSONValueUseNumber(env.Payload)
			if decErr != nil {
				if strictRole {
					writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_INVALID_A2A_SIGNATURE", "strict signed AL2A envelope payload must be valid JSON: "+decErr.Error(), nil)
					return
				}
			} else if bundleMap, isMap := rawObj.(map[string]any); isMap {
				if isBundle, _ := bundleMap["_al2a_bundle"].(bool); isBundle {
					// If signed bundle contains session_id, it must strictly equal the current session ID
					if sidRaw, hasSID := bundleMap["session_id"]; hasSID && sidRaw != nil {
						sidStr, okS := sidRaw.(string)
						if !okS || strings.TrimSpace(sidStr) != sess.id {
							writeStepError(w, http.StatusConflict, sess.id, curState, "E_SESSION_MISMATCH",
								fmt.Sprintf("signed bundle session_id %q does not match target session %q", sidStr, sess.id), nil)
							return
						}
					}

					// If signed bundle contains branch / step_id, overwrite and verify consistency with unsigned HTTP params (prevents MITM branch flipping)
					if brRaw, hasBr := bundleMap["branch"]; hasBr && brRaw != nil {
						brStr, okB := brRaw.(string)
						if !okB {
							writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_PROTOCOL_INVALID_BRANCH", "bundle branch must be a string", nil)
							return
						}
						brStr = strings.TrimSpace(brStr)
						if reqBr := strings.TrimSpace(req.Branch); reqBr != "" && brStr != "" && reqBr != brStr {
							writeStepError(w, http.StatusConflict, sess.id, curState, "E_SIGNED_FIELD_MISMATCH",
								fmt.Sprintf("unsigned HTTP branch %q disagrees with signed bundle branch %q", reqBr, brStr), nil)
							return
						}
						if brStr != "" {
							effectiveBranch = brStr
							hasSignedBranch = true
						}
					}
					if stRaw, hasSt := bundleMap["step_id"]; hasSt && stRaw != nil {
						stStr, okSt := stRaw.(string)
						if !okSt {
							writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_PROTOCOL_STEP_MISMATCH", "bundle step_id must be a string", nil)
							return
						}
						stStr = strings.TrimSpace(stStr)
						if reqSt := strings.TrimSpace(req.StepID); reqSt != "" && stStr != "" && reqSt != stStr {
							writeStepError(w, http.StatusConflict, sess.id, curState, "E_SIGNED_FIELD_MISMATCH",
								fmt.Sprintf("unsigned HTTP step_id %q disagrees with signed bundle step_id %q", reqSt, stStr), nil)
							return
						}
						effectiveStepID = stStr
					} else if !strictRole {
						effectiveStepID = strings.TrimSpace(req.StepID)
					}

					if pRaw, ok := bundleMap["performative"]; ok && pRaw != nil {
						ps, okS := pRaw.(string)
						if !okS {
							writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_INVALID_PERFORMATIVE", "bundle performative must be a string", nil)
							return
						}
						effectivePerformative = strings.TrimSpace(ps)
					} else {
						effectivePerformative = ""
					}

					if v, ok := bundleMap["payload"]; ok {
						effectivePayload = v
					} else {
						effectivePayload = nil
					}

					if v, ok := bundleMap["residual"]; ok && v != nil {
						var rp ResidualPacket
						if err := remarshalInto(v, &rp); err != nil {
							writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_BAD_JSON", "invalid signed bundle residual: "+err.Error(), nil)
							return
						}
						effectiveResidual = &rp
					} else {
						effectiveResidual = nil
					}

					if v, ok := bundleMap["farkas_proof"]; ok && v != nil {
						var fp FarkasProof
						if err := remarshalInto(v, &fp); err != nil {
							writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_BAD_JSON", "invalid signed bundle farkas_proof: "+err.Error(), nil)
							return
						}
						effectiveFarkas = &fp
					} else {
						effectiveFarkas = nil
					}

					if v, ok := bundleMap["rule_inputs"]; ok && v != nil {
						var ri map[string]map[string]any
						if err := remarshalInto(v, &ri); err != nil {
							writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_BAD_JSON", "invalid signed bundle rule_inputs: "+err.Error(), nil)
							return
						}
						effectiveRuleInputs = ri
					} else {
						effectiveRuleInputs = nil
					}

					// CRYPTO-7: zero out peer_unit / peer_source / objective when absent from bundle; never fall back to unsigned HTTP fields
					if v, ok := bundleMap["peer_unit"].(string); ok && strings.TrimSpace(v) != "" {
						effectivePeerUnit = strings.TrimSpace(v)
					} else {
						effectivePeerUnit = ""
					}
					if v, ok := bundleMap["peer_source"].(string); ok && strings.TrimSpace(v) != "" {
						effectivePeerSource = strings.TrimSpace(v)
					} else {
						effectivePeerSource = ""
					}
					if v, ok := bundleMap["objective"]; ok && v != nil {
						var obj map[string]string
						if err := remarshalInto(v, &obj); err != nil {
							writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_BAD_JSON", "invalid signed bundle objective: "+err.Error(), nil)
							return
						}
						effectiveObjective = obj
					} else {
						effectiveObjective = nil
					}
				} else if strictRole {
					// In strict mode, non-_al2a_bundle signed JSON may only serve as payload; smuggling unsigned HTTP residual/farkas/objective is forbidden
					effectivePayload = rawObj
				}
			} else if strictRole {
				effectivePayload = rawObj
			}
		}

		// If the signed bundle overwrote performative, re-validate it
		if effectivePerformative != "" && !isValidA2APerformative(effectivePerformative) {
			writeStepError(w, http.StatusBadRequest, sess.id, curState, "E_INVALID_PERFORMATIVE",
				fmt.Sprintf("invalid performative %q (valid: %s; or omit performative to use step msg)", effectivePerformative, validA2APerformativesList), nil)
			return
		}

		verifiedEnv = &env
		rawWireBytes = wire
	}

	// 6. Identify and advance MPST step/branch on a candidate copy (never mutate session state before all preconditions pass)
	candStack := cloneProtoStack(normalizeProtoStack(sess.stack))
	candBudgets := make(map[string]int64, len(sess.remainingBudgets))
	maps.Copy(candBudgets, sess.remainingBudgets)

	top := &candStack[len(candStack)-1]
	node := top.nodes[top.idx]

	var executedStep ProtoNode
	hasExecutedStep := false
	executedBranch := ""

	switch node.Kind {
	case "step":
		wantStep := effectiveStepID
		if wantStep == "" && !strictRole {
			wantStep = strings.TrimSpace(req.StepID)
		}
		if wantStep != "" && wantStep != node.ID {
			writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_STEP_MISMATCH", fmt.Sprintf("expected step_id %q, got %q", node.ID, wantStep), nil)
			return
		}
		executedStep = node
		hasExecutedStep = true
		top.idx++

	case "choice":
		wantBranch := effectiveBranch
		wantStep := effectiveStepID
		if strictRole && !hasSignedBranch {
			writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_BRANCH_REQUIRED",
				fmt.Sprintf("strict signed AL2A mode requires choice branch inside signed _al2a_bundle (available: %s)", strings.Join(curState.AvailableBranches, ", ")), nil)
			return
		}
		var chosen *ProtoBranch
		if wantBranch != "" {
			for i := range node.Branches {
				if node.Branches[i].Name == wantBranch {
					chosen = &node.Branches[i]
					break
				}
			}
			if chosen == nil {
				writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_INVALID_BRANCH",
					fmt.Sprintf("unknown branch %q (available: %s)", wantBranch, strings.Join(curState.AvailableBranches, ", ")), nil)
				return
			}
		} else if wantStep != "" {
			for i := range node.Branches {
				if len(node.Branches[i].Nodes) > 0 && node.Branches[i].Nodes[0].Kind == "step" && node.Branches[i].Nodes[0].ID == wantStep {
					chosen = &node.Branches[i]
					break
				}
			}
			if chosen == nil {
				writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_INVALID_BRANCH",
					fmt.Sprintf("no branch starts with step_id %q (available branches: %s)", wantStep, strings.Join(curState.AvailableBranches, ", ")), nil)
				return
			}
		} else {
			writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_BRANCH_REQUIRED",
				fmt.Sprintf("choice at %q requires branch (%s)", node.AtRole, strings.Join(curState.AvailableBranches, ", ")), nil)
			return
		}

		executedBranch = chosen.Name
		top.idx++
		if len(chosen.Nodes) > 0 {
			candStack = append(candStack, protoFrame{nodes: chosen.Nodes, idx: 0})
			brTop := &candStack[len(candStack)-1]
			firstNode := brTop.nodes[0]
			if firstNode.Kind == "step" {
				if firstNode.From != role {
					writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_TURN_VIOLATION",
						fmt.Sprintf("branch %q step %q requires role %q, got %q", chosen.Name, firstNode.ID, firstNode.From, role), nil)
					return
				}
				if wantStep != "" && wantStep != firstNode.ID {
					writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_STEP_MISMATCH",
						fmt.Sprintf("branch %q expects step_id %q, got %q", chosen.Name, firstNode.ID, wantStep), nil)
					return
				}
				executedStep = firstNode
				hasExecutedStep = true
				brTop.idx++
			}
		}

	default:
		writeStepError(w, http.StatusInternalServerError, sess.id, curState, "E_PROTOCOL_INTERNAL", fmt.Sprintf("unexpected protocol node kind %q", node.Kind), nil)
		return
	}

	// 6a. If ResidualPacket is attached, verify WorldHash / ALANG-ALIR consistency first (R2-CRYPTO-3), then strip private known fields (CRYPTO-10)
	if effectiveResidual != nil {
		if err := VerifyResidualPacketIntegrity(*effectiveResidual); err != nil {
			writeStepError(w, http.StatusUnprocessableEntity, sess.id, curState, "E_RESIDUAL_HASH_MISMATCH", err.Error(), nil)
			return
		}
		if cleaned, ok := SanitizeResidualKnownAny(effectiveResidual).(*ResidualPacket); ok && cleaned != nil {
			effectiveResidual = cleaned
		}
	}

	// 6b. Conditional Performative check (V6): if the step's msg name is a reserved A2A performative (e.g. ASK_RESIDUAL / PROPOSE),
	// require the request's performative to match the step to prevent phase confusion spoofing.
	if hasExecutedStep && isValidA2APerformative(executedStep.MsgName) {
		if effectivePerformative == "" {
			effectivePerformative = executedStep.MsgName
		} else if effectivePerformative != executedStep.MsgName {
			writeStepError(w, http.StatusConflict, sess.id, curState, "E_INVALID_PERFORMATIVE",
				fmt.Sprintf("step %s expects performative %q, got %q", executedStep.ID, executedStep.MsgName, effectivePerformative), nil)
			return
		}
	}

	// 7. Recursive typed wire payload validation (ResolvedPayload != nil) and cross-boundary AncestryMask pinning (P3-2)
	if hasExecutedStep && executedStep.ResolvedPayload != nil {
		if effectivePayload != nil {
			if pErrs := ValidatePayloadValue(effectivePayload, *executedStep.ResolvedPayload, "payload"); len(pErrs) > 0 {
				writeStepError(w, http.StatusUnprocessableEntity, sess.id, curState, "E_PROTOCOL_PAYLOAD_INVALID",
					fmt.Sprintf("step %s payload validation failed: %s", executedStep.ID, strings.Join(pErrs, "; ")), pErrs)
				return
			}
			roleBit := protocolRoleAncestryBit(sess.protocol.Roles, role)
			var hdrAnc uint64
			if verifiedEnv != nil {
				hdrAnc = verifiedEnv.AncestryMask
			}
			stampedPayload, ancMask := propagatePayloadOpinionAncestry(effectivePayload, *executedStep.ResolvedPayload, roleBit, hdrAnc)
			effectivePayload = stampedPayload
			if verifiedEnv != nil && ancMask != 0 {
				verifiedEnv.AncestryMask |= ancMask
			}
		} else if sess.requireSignedAL2A && effectiveResidual == nil {
			writeStepError(w, http.StatusUnprocessableEntity, sess.id, curState, "E_PROTOCOL_PAYLOAD_INVALID", "typed payload required", nil)
			return
		}
	}

	// 8. Enforce step-declared requires_rule / requires_memory (Payload-wins merge + missing input returns 409 in both strict and non-strict modes, CRYPTO-14);
	//    if the step is explicitly REFUTE_FARKAS with a farkas_proof, defer to step 9 to verify joint UNSAT with the residual via strict linear dual proof.
	skipRuleWitnessForRefute := hasExecutedStep && executedStep.MsgName == "REFUTE_FARKAS" && effectiveFarkas != nil
	if hasExecutedStep && len(executedStep.RequiresRules) > 0 && !skipRuleWitnessForRefute {
		payloadMap, payloadIsMap := effectivePayload.(map[string]any)
		for _, rn := range executedStep.RequiresRules {
			var provided map[string]any
			if effectiveRuleInputs != nil {
				provided = effectiveRuleInputs[rn]
			}
			var inMap map[string]any
			if provided != nil {
				inMap = mergePayloadIntoRuleInputs(sess.ast, executedStep, rn, effectivePayload, provided)
			} else if payloadIsMap {
				if reqInputs, resolved, found := requiredUnitInputs(sess.ast, rn); found {
					names := make([]string, len(reqInputs))
					for idx, in := range reqInputs {
						names[idx] = in.Name
					}
					if payloadMatchesRuleInputs(payloadMap, names) {
						inMap = payloadMap
					} else if len(resolved) == 1 && resolved[0].Ty.Kind == TyRecord && recordFieldSetMatch(resolved[0].Ty, payloadMap) {
						inMap = map[string]any{resolved[0].Name: payloadMap}
					}
				}
			}
			if inMap != nil {
				if ok, rErrs := evalFlowRequiredUnitVM(sess.ast, rn, inMap); !ok {
					writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_RULE_VIOLATED",
						fmt.Sprintf("step %s failed required rule/memory %s: %v", executedStep.ID, rn, rErrs), rErrs)
					return
				}
			} else {
				writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_RULE_MISSING", "missing required rule input for "+rn, nil)
				return
			}
		}
	}

	// 9. Zero-trust Farkas proof mathematical verification and session context binding (V9: any tampered, forged, or unrelated proof returns 422 E_INVALID_FARKAS_PROOF)
	var farkasVerified *bool
	if effectiveFarkas != nil {
		if err := VerifyFarkasProof(*effectiveFarkas); err != nil {
			writeStepError(w, http.StatusUnprocessableEntity, sess.id, curState, "E_INVALID_FARKAS_PROOF", err.Error(), nil)
			return
		}
		if err := validateFarkasProofContext(sess.ast, executedStep, hasExecutedStep, effectiveResidual, effectivePayload, *effectiveFarkas); err != nil {
			writeStepError(w, http.StatusUnprocessableEntity, sess.id, curState, "E_INVALID_FARKAS_PROOF", err.Error(), nil)
			return
		}
		v := true
		farkasVerified = &v
	}

	// 10. Deduct global max_turns budget and auto-advance subsequent loop_to (V7: exhaustion returns HTTP 409 + E_PROTOCOL_BUDGET_EXCEEDED)
	if hasExecutedStep {
		if rem, hasMaxTurns := candBudgets["max_turns"]; hasMaxTurns {
			if rem <= 0 {
				writeStepError(w, http.StatusConflict, sess.id, curState, "E_PROTOCOL_BUDGET_EXCEEDED", "protocol budget \"max_turns\" exhausted", nil)
				return
			}
			candBudgets["max_turns"] = rem - 1
		}
	}
	nextStack, loopErrCode, loopErrMsg := advanceLoops(sess.protocol.Nodes, candStack, candBudgets)
	if loopErrCode != "" {
		writeStepError(w, http.StatusConflict, sess.id, curState, loopErrCode, loopErrMsg, nil)
		return
	}

	// 11. If ResidualPacket is attached (and not pure zero-Z3 REFUTE_FARKAS refutation), run zero-LLM-token Z3 intersection and optimization solving
	var residualRes *ResidualSolveResult
	var witness map[string]any
	if effectiveResidual != nil && (effectiveFarkas == nil || effectivePeerUnit != "" || effectivePeerSource != "") {
		peerSrc := effectivePeerSource
		peerBaseDir := ""
		if peerSrc == "" {
			peerSrc = sess.source
			peerBaseDir = sess.baseDir
		}
		res, err := SolveResidualA2AWithBaseDir(peerSrc, peerBaseDir, effectivePeerUnit, nil, *effectiveResidual, effectiveObjective, nil)
		if err != nil {
			writeStepError(w, http.StatusUnprocessableEntity, sess.id, curState, "E_RESIDUAL_SOLVE_FAILED", err.Error(), nil)
			return
		}
		residualRes = &res
		witness = res.Witness
	}

	// 12. Once all checks pass, atomically advance FencingToken, session state, disk persistence, and wake waiters;
	//     if saveSessionLocked fails, fully roll back in-memory state and FencingToken and return 500 (R2-CRYPTO-2).
	prevStack := sess.stack
	prevBudgets := sess.remainingBudgets
	prevTurnCount := sess.turnCount
	prevHistory := sess.history
	prevMailbox := sess.mailbox
	prevFencing := d.fencing.lastSeen(fencingScope)
	hadPrevFencing := prevFencing > 0

	var envSummary *a2aEnvelopeSummary
	var envMap map[string]any
	if verifiedEnv != nil {
		if err := d.fencing.ValidateAndAdvance(fencingScope, verifiedEnv.FencingToken); err != nil {
			writeStepError(w, http.StatusConflict, sess.id, curState, "E_STALE_FENCING_TOKEN", err.Error(), nil)
			return
		}
		pubHex := hex.EncodeToString(verifiedEnv.PubKey)
		protoHashHex := hex.EncodeToString(verifiedEnv.ProtocolHash[:])
		envSummary = &a2aEnvelopeSummary{
			FencingToken:   verifiedEnv.FencingToken,
			StateID:        verifiedEnv.StateID,
			TurnCounter:    verifiedEnv.TurnCounter,
			DeadlineMicros: verifiedEnv.DeadlineMicros,
			AncestryMask:   verifiedEnv.AncestryMask,
			PubKeyHex:      pubHex,
			ProtocolHash:   protoHashHex,
			PayloadSize:    len(verifiedEnv.Payload),
		}
		envMap = map[string]any{
			"fencing_token":   verifiedEnv.FencingToken,
			"state_id":        verifiedEnv.StateID,
			"turn_counter":    verifiedEnv.TurnCounter,
			"deadline_micros": verifiedEnv.DeadlineMicros,
			"pub_key_hex":     pubHex,
			"protocol_hash":   protoHashHex,
			"payload_size":    len(verifiedEnv.Payload),
		}
		if verifiedEnv.AncestryMask != 0 {
			envMap["ancestry_mask"] = verifiedEnv.AncestryMask
		}
	}

	sess.stack = nextStack
	sess.remainingBudgets = candBudgets
	sess.turnCount++
	histEntry := role
	if executedBranch != "" {
		histEntry += ":" + executedBranch
	}
	if hasExecutedStep {
		histEntry += ":" + executedStep.ID
	}
	sess.history = append(sess.history, histEntry)

	var wireBytes int
	var wireSHA256 string
	if len(rawWireBytes) > 0 {
		wireBytes = len(rawWireBytes)
		wireSHA256 = wireHashHex
	} else {
		fallbackWire, _ := json.Marshal(map[string]any{
			"performative": effectivePerformative,
			"payload":      effectivePayload,
			"residual":     effectiveResidual,
			"farkas_proof": effectiveFarkas,
		})
		wireBytes = len(fallbackWire)
		sum := sha256.Sum256(fallbackWire)
		wireSHA256 = hex.EncodeToString(sum[:])
	}

	fromRole := role
	toRole := ""
	msgName := ""
	stepID := ""
	if hasExecutedStep {
		fromRole = executedStep.From
		toRole = executedStep.To
		msgName = executedStep.MsgName
		stepID = executedStep.ID
	}

	mailboxMsg := normalizeMailboxMessage(A2AMailboxMessage{
		Seq:              len(sess.mailbox) + 1,
		TurnCount:        sess.turnCount,
		ExecutedStepID:   stepID,
		ExecutedBranch:   executedBranch,
		FromRole:         fromRole,
		ToRole:           toRole,
		MsgName:          msgName,
		Performative:     effectivePerformative,
		Payload:          effectivePayload,
		Residual:         effectiveResidual,
		ResidualResult:   residualRes,
		FarkasProof:      effectiveFarkas,
		FarkasVerified:   farkasVerified,
		VerifiedEnvelope: envMap,
		WireSHA256:       wireSHA256,
		WireBytes:        wireBytes,
		TimestampMicro:   time.Now().UnixMicro(),
	})
	sess.mailbox = append(sess.mailbox, mailboxMsg)
	if err := d.saveSessionLocked(sess); err != nil {
		// Persistence failed: strictly roll back in-memory state and FencingToken; never silently swallow the error and return 200 OK
		sess.stack = prevStack
		sess.remainingBudgets = prevBudgets
		sess.turnCount = prevTurnCount
		sess.history = prevHistory
		sess.mailbox = prevMailbox
		if verifiedEnv != nil {
			d.fencing.rollbackSessionToken(fencingScope, prevFencing, hadPrevFencing)
		}
		writeStepError(w, http.StatusInternalServerError, sess.id, curState, "E_SESSION_PERSIST_FAILED", "failed to persist session step: "+err.Error(), nil)
		return
	}
	if verifiedEnv != nil && wireHashHex != "" {
		d.mu.Lock()
		if d.seenEnvelopes == nil {
			d.seenEnvelopes = make(map[string]string)
		}
		d.seenEnvelopes[wireHashHex] = sess.id
		d.mu.Unlock()
	}
	sess.notifyWaitersLocked()

	nextState := sess.snapshotLocked()
	resp := a2aSessionStepResponse{
		Ok:                true,
		SessionID:         sess.id,
		Seq:               mailboxMsg.Seq,
		ExecutedStepID:    stepID,
		ExecutedRole:      role,
		ExecutedBranch:    executedBranch,
		ExpectedRole:      nextState.ExpectedRole,
		CurrentStepID:     nextState.CurrentStepID,
		AvailableBranches: nextState.AvailableBranches,
		RemainingBudgets:  nextState.RemainingBudgets,
		DeadlineUnixMicro: nextState.DeadlineUnixMicro,
		Completed:         nextState.Completed,
		State:             nextState,
		VerifiedEnvelope:  envSummary,
		ResidualResult:    residualRes,
		Witness:           witness,
		FarkasVerified:    farkasVerified,
		Message:           &mailboxMsg,
	}
	writeJSON(w, http.StatusOK, resp)
}

// ---------- 8. GET /v1/a2a/session/inbox ----------

type a2aSessionInboxResponse struct {
	Ok                bool                `json:"ok"`
	SessionID         string              `json:"session_id,omitempty"`
	ProtocolHash      string              `json:"protocol_hash,omitempty"`
	Role              string              `json:"role,omitempty"`
	SinceSeq          int                 `json:"since_seq"`
	LatestSeq         int                 `json:"latest_seq"`
	YourTurn          bool                `json:"your_turn"`
	Completed         bool                `json:"completed"`
	NextFencingByRole map[string]uint64   `json:"next_fencing_by_role,omitempty"`
	NextStepSchema    map[string]any      `json:"next_step_schema,omitempty"`
	State             MPSTSessionState    `json:"state,omitempty"`
	Messages          []A2AMailboxMessage `json:"messages"`
	Code              string              `json:"code,omitempty"`
	ErrorCode         string              `json:"error_code,omitempty"`
	Error             string              `json:"error,omitempty"`
	Message           string              `json:"message,omitempty"`
}

func (d *OmegaDaemon) buildNextFencingByRoleLocked(sess *mpstSession) map[string]uint64 {
	out := make(map[string]uint64, len(sess.protocol.Roles))
	for _, rName := range sess.protocol.Roles {
		scope := sess.id
		if sess.requireSignedAL2A || sess.roleKeys[rName] != "" {
			scope = sess.id + ":" + rName
		}
		out[rName] = d.fencing.lastSeen(scope) + 1
	}
	return out
}

func describeProtoStepSchema(n ProtoNode) map[string]any {
	m := map[string]any{
		"step_id":  n.ID,
		"from":     n.From,
		"to":       n.To,
		"msg_name": n.MsgName,
	}
	if n.ResolvedPayload != nil {
		m["payload_type"] = explainFormatType(*n.ResolvedPayload)
	}
	if len(n.RequiresRules) > 0 {
		m["requires_rules"] = slices.Clone(n.RequiresRules)
	}
	return m
}

func buildNextStepSchemaLocked(sess *mpstSession) map[string]any {
	stack := normalizeProtoStack(sess.stack)
	if len(stack) == 0 {
		return nil
	}
	top := stack[len(stack)-1]
	node := top.nodes[top.idx]
	schema := map[string]any{
		"kind":                node.Kind,
		"require_signed_al2a": sess.requireSignedAL2A,
		"valid_performatives": []string{"PROPOSE", "ASK_RESIDUAL", "REFUTE_FARKAS", "ACCEPT_WITNESS", "COMMIT_RECEIPT"},
	}
	switch node.Kind {
	case "step":
		schema["expected_role"] = node.From
		for k, v := range describeProtoStepSchema(node) {
			schema[k] = v
		}
	case "choice":
		schema["expected_role"] = node.AtRole
		branches := make(map[string]any, len(node.Branches))
		for _, br := range node.Branches {
			if len(br.Nodes) > 0 && br.Nodes[0].Kind == "step" {
				branches[br.Name] = describeProtoStepSchema(br.Nodes[0])
			} else {
				branches[br.Name] = map[string]any{"kind": "branch"}
			}
		}
		schema["branches"] = branches
	}
	return schema
}

func writeInboxError(w http.ResponseWriter, status int, sessID, code, msg string) {
	writeJSON(w, status, a2aSessionInboxResponse{
		Ok:        false,
		SessionID: sessID,
		Messages:  []A2AMailboxMessage{},
		Code:      code,
		ErrorCode: code,
		Error:     msg,
		Message:   msg,
	})
}

func (d *OmegaDaemon) handleA2ASessionInbox(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		writeInboxError(w, http.StatusMethodNotAllowed, "", "E_METHOD_NOT_ALLOWED", "method not allowed")
		return
	}

	q := r.URL.Query()
	sessID := strings.TrimSpace(q.Get("session_id"))
	if sessID == "" {
		writeInboxError(w, http.StatusBadRequest, "", "E_MISSING_SESSION_ID", "session_id query parameter is required")
		return
	}
	role := strings.TrimSpace(q.Get("role"))

	sinceSeq := 0
	if rawSince := strings.TrimSpace(q.Get("since_seq")); rawSince != "" {
		v, err := strconv.Atoi(rawSince)
		if err != nil || v < 0 {
			writeInboxError(w, http.StatusBadRequest, sessID, "E_INVALID_PARAM", fmt.Sprintf("invalid since_seq %q", rawSince))
			return
		}
		sinceSeq = v
	}

	waitMs := 0
	if rawWait := strings.TrimSpace(q.Get("wait_ms")); rawWait != "" {
		v, err := strconv.Atoi(rawWait)
		if err != nil || v < 0 {
			writeInboxError(w, http.StatusBadRequest, sessID, "E_INVALID_PARAM", fmt.Sprintf("invalid wait_ms %q", rawWait))
			return
		}
		if v > 30000 {
			v = 30000
		}
		waitMs = v
	}

	d.mu.RLock()
	sess, exists := d.sessions[sessID]
	d.mu.RUnlock()
	if !exists {
		writeInboxError(w, http.StatusNotFound, sessID, "E_SESSION_NOT_FOUND", fmt.Sprintf("session %q not found", sessID))
		return
	}

	var deadline time.Time
	if waitMs > 0 {
		deadline = time.Now().Add(time.Duration(waitMs) * time.Millisecond)
	}

	for {
		sess.mu.Lock()
		if sess.tamperedErrCode != "" {
			code, msg := sess.tamperedErrCode, sess.tamperedErrMsg
			sess.mu.Unlock()
			writeInboxError(w, http.StatusUnprocessableEntity, sess.id, code, msg)
			return
		}
		state := sess.snapshotLocked()
		msgs := sess.filterInboxLocked(role, sinceSeq)
		latestSeq := len(sess.mailbox)
		yourTurn := !state.Completed && role != "" && state.ExpectedRole == role

		if len(msgs) > 0 || waitMs <= 0 || state.Completed || (role != "" && state.ExpectedRole == role) {
			protoHashHex := hex.EncodeToString(sess.protocolHash[:])
			nextFencing := d.buildNextFencingByRoleLocked(sess)
			nextSchema := buildNextStepSchemaLocked(sess)
			sess.mu.Unlock()
			writeJSON(w, http.StatusOK, a2aSessionInboxResponse{
				Ok:                true,
				SessionID:         sess.id,
				ProtocolHash:      protoHashHex,
				Role:              role,
				SinceSeq:          sinceSeq,
				LatestSeq:         latestSeq,
				YourTurn:          yourTurn,
				Completed:         state.Completed,
				NextFencingByRole: nextFencing,
				NextStepSchema:    nextSchema,
				State:             state,
				Messages:          msgs,
			})
			return
		}

		remaining := time.Until(deadline)
		if remaining <= 0 {
			protoHashHex := hex.EncodeToString(sess.protocolHash[:])
			nextFencing := d.buildNextFencingByRoleLocked(sess)
			nextSchema := buildNextStepSchemaLocked(sess)
			sess.mu.Unlock()
			writeJSON(w, http.StatusOK, a2aSessionInboxResponse{
				Ok:                true,
				SessionID:         sess.id,
				ProtocolHash:      protoHashHex,
				Role:              role,
				SinceSeq:          sinceSeq,
				LatestSeq:         latestSeq,
				YourTurn:          yourTurn,
				Completed:         state.Completed,
				NextFencingByRole: nextFencing,
				NextStepSchema:    nextSchema,
				State:             state,
				Messages:          msgs,
			})
			return
		}

		ch := make(chan struct{})
		if sess.waiters == nil {
			sess.waiters = make(map[chan struct{}]struct{})
		}
		sess.waiters[ch] = struct{}{}
		sess.mu.Unlock()

		timer := time.NewTimer(remaining)
		select {
		case <-ch:
			timer.Stop()
		case <-timer.C:
			sess.mu.Lock()
			delete(sess.waiters, ch)
			sess.mu.Unlock()
		case <-r.Context().Done():
			timer.Stop()
			sess.mu.Lock()
			delete(sess.waiters, ch)
			sess.mu.Unlock()
			return
		}
	}
}

// ---------- 9. GET /v1/a2a/session/transcript ----------

type a2aSessionTranscriptResponse struct {
	Ok                   bool                `json:"ok"`
	SessionID            string              `json:"session_id,omitempty"`
	Protocol             string              `json:"protocol,omitempty"`
	ProtocolName         string              `json:"protocol_name,omitempty"`
	ProtocolHash         string              `json:"protocol_hash,omitempty"`
	RequireSignedAL2A    bool                `json:"require_signed_al2a"`
	BoundRoles           map[string]string   `json:"bound_roles"`
	BoundCASMemories     []BoundCASMemoryRef `json:"bound_cas_memories,omitempty"`
	State                MPSTSessionState    `json:"state,omitempty"`
	TotalTurns           int                 `json:"total_turns"`
	TotalWireBytes       int                 `json:"total_wire_bytes"`
	TranscriptMerkleRoot string              `json:"transcript_merkle_root,omitempty"`
	Messages             []A2AMailboxMessage `json:"messages"`
	Code                 string              `json:"code,omitempty"`
	ErrorCode            string              `json:"error_code,omitempty"`
	Error                string              `json:"error,omitempty"`
	Message              string              `json:"message,omitempty"`
}

func writeTranscriptError(w http.ResponseWriter, status int, sessID, code, msg string) {
	writeJSON(w, status, a2aSessionTranscriptResponse{
		Ok:         false,
		SessionID:  sessID,
		BoundRoles: map[string]string{},
		Messages:   []A2AMailboxMessage{},
		Code:       code,
		ErrorCode:  code,
		Error:      msg,
		Message:    msg,
	})
}

func (d *OmegaDaemon) handleA2ASessionTranscript(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		writeTranscriptError(w, http.StatusMethodNotAllowed, "", "E_METHOD_NOT_ALLOWED", "method not allowed")
		return
	}

	sessID := strings.TrimSpace(r.URL.Query().Get("session_id"))
	if sessID == "" {
		writeTranscriptError(w, http.StatusBadRequest, "", "E_MISSING_SESSION_ID", "session_id query parameter is required")
		return
	}

	d.mu.RLock()
	sess, exists := d.sessions[sessID]
	d.mu.RUnlock()
	if !exists {
		writeTranscriptError(w, http.StatusNotFound, sessID, "E_SESSION_NOT_FOUND", fmt.Sprintf("session %q not found", sessID))
		return
	}

	sess.mu.Lock()
	if sess.tamperedErrCode != "" {
		code, msg := sess.tamperedErrCode, sess.tamperedErrMsg
		sess.mu.Unlock()
		writeTranscriptError(w, http.StatusUnprocessableEntity, sess.id, code, msg)
		return
	}
	state := sess.snapshotLocked()
	msgs := slices.Clone(sess.mailbox)
	if msgs == nil {
		msgs = []A2AMailboxMessage{}
	}
	boundRoles := sess.boundRolesCopyLocked()
	boundCAS := slices.Clone(sess.boundCASMemories)
	protoHashHex := hex.EncodeToString(sess.protocolHash[:])
	reqSigned := sess.requireSignedAL2A
	totalTurns := sess.turnCount
	sess.mu.Unlock()

	leafHashes := make([][32]byte, len(msgs))
	totalWireBytes := 0
	for i, m := range msgs {
		totalWireBytes += m.WireBytes
		rawLeaf, err := json.Marshal(m)
		if err != nil {
			rawLeaf = []byte("{}")
		}
		leafHashes[i] = merkleHashLeafBytes(rawLeaf)
	}
	root := merkleTreeHash(leafHashes)

	writeJSON(w, http.StatusOK, a2aSessionTranscriptResponse{
		Ok:                   true,
		SessionID:            sess.id,
		Protocol:             state.ProtocolName,
		ProtocolName:         state.ProtocolName,
		ProtocolHash:         protoHashHex,
		RequireSignedAL2A:    reqSigned,
		BoundRoles:           boundRoles,
		BoundCASMemories:     boundCAS,
		State:                state,
		TotalTurns:           totalTurns,
		TotalWireBytes:       totalWireBytes,
		TranscriptMerkleRoot: hex.EncodeToString(root[:]),
		Messages:             msgs,
	})
}

// ---------- 10. Serverless Local Bus & Crash-Safe Session Persistence ----------

type persistedMPSTSession struct {
	ID                string              `json:"id"`
	Source            string              `json:"source"`
	BaseDir           string              `json:"base_dir,omitempty"`
	ProtocolName      string              `json:"protocol_name"`
	ProtocolHashHex   string              `json:"protocol_hash_hex"`
	RequireSignedAL2A bool                `json:"require_signed_al2a"`
	BoundCASMemories  []BoundCASMemoryRef `json:"bound_cas_memories,omitempty"`
	RoleKeys          map[string]string   `json:"role_keys"`
	RemainingBudgets  map[string]int64    `json:"remaining_budgets"`
	DeadlineUnixMicro int64               `json:"deadline_unix_micro"`
	TurnCount         int                 `json:"turn_count"`
	History           []string            `json:"history,omitempty"`
	Mailbox           []A2AMailboxMessage `json:"mailbox"`
	FencingTokens     map[string]uint64   `json:"fencing_tokens,omitempty"`
	UpdatedUnixMicro  int64               `json:"updated_unix_micro"`
}

func (d *OmegaDaemon) busSessionsDir() string {
	return filepath.Join(d.store.dir, "bus", "sessions")
}

func (d *OmegaDaemon) sessionFilePath(sessionID string) string {
	return filepath.Join(d.busSessionsDir(), sanitizeCASName(sessionID)+".json")
}

func (d *OmegaDaemon) saveSessionLocked(sess *mpstSession) error {
	if d == nil || d.store == nil || sess == nil {
		return nil
	}
	dir := d.busSessionsDir()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	budgetsCopy := make(map[string]int64, len(sess.remainingBudgets))
	maps.Copy(budgetsCopy, sess.remainingBudgets)
	rec := persistedMPSTSession{
		ID:                sess.id,
		Source:            sess.source,
		BaseDir:           sess.baseDir,
		ProtocolName:      sess.protocol.Name,
		ProtocolHashHex:   hex.EncodeToString(sess.protocolHash[:]),
		RequireSignedAL2A: sess.requireSignedAL2A,
		BoundCASMemories:  slices.Clone(sess.boundCASMemories),
		RoleKeys:          sess.boundRolesCopyLocked(),
		RemainingBudgets:  budgetsCopy,
		DeadlineUnixMicro: sess.deadlineUnixMicro,
		TurnCount:         sess.turnCount,
		History:           slices.Clone(sess.history),
		Mailbox:           slices.Clone(sess.mailbox),
		FencingTokens:     d.fencing.exportSessionTokens(sess.id),
		UpdatedUnixMicro:  time.Now().UnixMicro(),
	}
	raw, err := json.MarshalIndent(rec, "", "  ")
	if err != nil {
		return err
	}
	return writeFileAtomic(d.sessionFilePath(sess.id), raw)
}

func replayMailboxStack(proto ProtocolDecl, mailbox []A2AMailboxMessage) ([]protoFrame, error) {
	stack := normalizeProtoStack([]protoFrame{{nodes: proto.Nodes, idx: 0}})
	replayBudgets := make(map[string]int64, len(proto.Budgets))
	for _, b := range proto.Budgets {
		replayBudgets[b.Name] = b.Limit
	}
	for _, m := range mailbox {
		stack = normalizeProtoStack(stack)
		if len(stack) == 0 {
			break
		}
		top := &stack[len(stack)-1]
		node := top.nodes[top.idx]
		switch node.Kind {
		case "step":
			top.idx++
		case "choice":
			var chosen *ProtoBranch
			for i := range node.Branches {
				if node.Branches[i].Name == m.ExecutedBranch {
					chosen = &node.Branches[i]
					break
				}
			}
			if chosen == nil {
				return nil, fmt.Errorf("replay branch %q not found", m.ExecutedBranch)
			}
			top.idx++
			if len(chosen.Nodes) > 0 {
				stack = append(stack, protoFrame{nodes: chosen.Nodes, idx: 0})
				brTop := &stack[len(stack)-1]
				if brTop.nodes[0].Kind == "step" {
					brTop.idx++
				}
			}
		}
		nextStack, errCode, errMsg := advanceLoops(proto.Nodes, stack, replayBudgets)
		if errCode != "" {
			return nil, fmt.Errorf("replay loop %s: %s", errCode, errMsg)
		}
		stack = nextStack
	}
	return stack, nil
}

func (d *OmegaDaemon) loadPersistedSessions() error {
	if d == nil || d.store == nil {
		return nil
	}
	dir := d.busSessionsDir()
	entries, err := os.ReadDir(dir)
	if err != nil {
		if os.IsNotExist(err) {
			return nil
		}
		return err
	}
	for _, ent := range entries {
		if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".json") || strings.HasPrefix(ent.Name(), ".cas-tmp-") {
			continue
		}
		raw, err := os.ReadFile(filepath.Join(dir, ent.Name()))
		if err != nil {
			continue
		}
		var rec persistedMPSTSession
		if err := json.Unmarshal(raw, &rec); err != nil || rec.ID == "" || strings.TrimSpace(rec.Source) == "" {
			continue
		}
		var boundCAS []BoundCASMemory
		var tamperedCode, tamperedMsg string
		if len(rec.BoundCASMemories) > 0 {
			loaded, cErr := d.store.LoadPinnedMemories(rec.BoundCASMemories)
			if cErr != nil {
				tamperedCode = extractErrorCodePrefix(cErr, "E_CAS_SOURCE_TAMPERED")
				tamperedMsg = cErr.Error()
			} else {
				boundCAS = loaded
			}
		}
		var compRes CompileResult
		if tamperedCode == "" {
			compRes = compileSessionSourceWithCAS(rec.Source, rec.BaseDir, boundCAS)
		} else {
			// Retain a fail-closed session placeholder when CAS memory tampering/loss is detected so subsequent calls explicitly report 422 E_CAS_SOURCE_TAMPERED
			cleanSrc := strings.TrimPrefix(rec.Source, "\uFEFF")
			var rawAst ProgramAst
			if IsALIRSource(cleanSrc) {
				rawAst, _, _ = ParseALIR(cleanSrc)
			} else {
				rawAst, _ = ParseProgram(cleanSrc)
			}
			compRes = CompileResult{Ok: true, Ast: rawAst}
		}
		if !compRes.Ok {
			continue
		}
		var proto *ProtocolDecl
		for i := range compRes.Ast.Protocols {
			if compRes.Ast.Protocols[i].Name == rec.ProtocolName {
				proto = &compRes.Ast.Protocols[i]
				break
			}
		}
		if proto == nil {
			continue
		}
		stack, err := replayMailboxStack(*proto, rec.Mailbox)
		if err != nil {
			continue
		}
		var protoHash [32]byte
		if hb, err := hex.DecodeString(rec.ProtocolHashHex); err == nil && len(hb) == 32 {
			copy(protoHash[:], hb)
		} else if h, err := ComputeProtocolHash(rec.Source, proto.Name); err == nil {
			protoHash = h
		}
		knownRoles := make(map[string]bool, len(proto.Roles))
		for _, rName := range proto.Roles {
			knownRoles[rName] = true
		}
		roleKeys := make(map[string]string, len(rec.RoleKeys))
		maps.Copy(roleKeys, rec.RoleKeys)
		budgets := make(map[string]int64, len(rec.RemainingBudgets))
		maps.Copy(budgets, rec.RemainingBudgets)
		mailbox := rec.Mailbox
		if mailbox == nil {
			mailbox = []A2AMailboxMessage{}
		}
		sess := &mpstSession{
			id:                rec.ID,
			source:            rec.Source,
			baseDir:           rec.BaseDir,
			ast:               compRes.Ast,
			protocol:          *proto,
			protocolHash:      protoHash,
			requireSignedAL2A: rec.RequireSignedAL2A,
			boundCASMemories:  slices.Clone(rec.BoundCASMemories),
			tamperedErrCode:   tamperedCode,
			tamperedErrMsg:    tamperedMsg,
			knownRoles:        knownRoles,
			roleKeys:          roleKeys,
			stack:             stack,
			remainingBudgets:  budgets,
			deadlineUnixMicro: rec.DeadlineUnixMicro,
			turnCount:         rec.TurnCount,
			history:           rec.History,
			mailbox:           mailbox,
			waiters:           make(map[chan struct{}]struct{}),
		}
		d.sessions[rec.ID] = sess
		d.fencing.importTokens(rec.FencingTokens)
		for _, m := range mailbox {
			if m.WireSHA256 != "" && len(m.VerifiedEnvelope) > 0 {
				d.seenEnvelopes[m.WireSHA256] = rec.ID
			}
		}
	}
	return nil
}

type localBusResponseWriter struct {
	header http.Header
	code   int
	body   bytes.Buffer
}

func newLocalBusResponseWriter() *localBusResponseWriter {
	return &localBusResponseWriter{
		header: make(http.Header),
		code:   http.StatusOK,
	}
}

func (w *localBusResponseWriter) Header() http.Header         { return w.header }
func (w *localBusResponseWriter) WriteHeader(statusCode int)  { w.code = statusCode }
func (w *localBusResponseWriter) Write(p []byte) (int, error) { return w.body.Write(p) }

func withLocalBusLock(storeDir string, fn func() error) error {
	cleanDir := filepath.Clean(strings.TrimSpace(storeDir))
	if cleanDir == "" || (cleanDir == "." && strings.TrimSpace(storeDir) == "") {
		cleanDir = ".alang-cas"
	}
	busDir := filepath.Join(cleanDir, "bus")
	if err := os.MkdirAll(busDir, 0o755); err != nil {
		return fmt.Errorf("create local bus dir: %w", err)
	}
	lockDir := filepath.Join(busDir, ".lock")
	return withAtomicDirLock(lockDir, 15*time.Second, localBusLockStaleAge, fn)
}

func runLocalBusOnce(storeDir, method, pathAndQuery string, reqBody any) (int, []byte, error) {
	var bodyBytes []byte
	if reqBody != nil {
		var err error
		bodyBytes, err = json.Marshal(reqBody)
		if err != nil {
			return 0, nil, err
		}
	}
	var status int
	var respBytes []byte
	err := withLocalBusLock(storeDir, func() error {
		// CRYPTO-14: serverless local file-locked bus does not listen over the network and must not trigger 401 from ALANG_DAEMON_TOKEN
		d, err := NewOmegaDaemonWithAuth(storeDir, "")
		if err != nil {
			return err
		}
		var reader io.Reader
		if len(bodyBytes) > 0 {
			reader = bytes.NewReader(bodyBytes)
		}
		req, err := http.NewRequest(method, "http://local-bus"+pathAndQuery, reader)
		if err != nil {
			return err
		}
		req = req.WithContext(context.WithValue(req.Context(), localBusCtxKey{}, true))
		if len(bodyBytes) > 0 {
			req.Header.Set("Content-Type", "application/json")
		}
		rec := newLocalBusResponseWriter()
		d.Handler().ServeHTTP(rec, req)
		status = rec.code
		respBytes = append([]byte(nil), rec.body.Bytes()...)
		return nil
	})
	return status, respBytes, err
}

// ExecuteLocalBus runs full zero-trust A2A bus operations without starting a background TCP daemon (Serverless Local Bus),
// using cross-process atomic locks and persisted state in <storeDir>/bus/sessions/<id>.json.
func ExecuteLocalBus(storeDir, method, pathAndQuery string, reqBody any, waitMs int) (int, []byte, error) {
	if strings.TrimSpace(storeDir) == "" {
		storeDir = ".alang-cas"
	}
	parsedURL, err := url.Parse(pathAndQuery)
	if err != nil {
		return 0, nil, err
	}
	if parsedURL.Path != "/v1/a2a/session/inbox" || waitMs <= 0 {
		return runLocalBusOnce(storeDir, method, pathAndQuery, reqBody)
	}

	if waitMs > 30000 {
		waitMs = 30000
	}
	q := parsedURL.Query()
	sessID := strings.TrimSpace(q.Get("session_id"))
	q.Set("wait_ms", "0")
	parsedURL.RawQuery = q.Encode()
	noWaitTarget := parsedURL.RequestURI()

	isInboxReady := func(code int, raw []byte) bool {
		if code != http.StatusOK {
			return true
		}
		var snap struct {
			Messages  []json.RawMessage `json:"messages"`
			Completed bool              `json:"completed"`
			YourTurn  bool              `json:"your_turn"`
		}
		if err := json.Unmarshal(raw, &snap); err != nil {
			return true
		}
		return len(snap.Messages) > 0 || snap.Completed || snap.YourTurn
	}

	status, raw, err := runLocalBusOnce(storeDir, method, noWaitTarget, nil)
	if err != nil || isInboxReady(status, raw) {
		return status, raw, err
	}

	sessionFile := filepath.Join(filepath.Clean(storeDir), "bus", "sessions", sanitizeCASName(sessID)+".json")
	var lastMod time.Time
	var lastSize int64 = -1
	if info, statErr := os.Stat(sessionFile); statErr == nil {
		lastMod = info.ModTime()
		lastSize = info.Size()
	}

	deadline := time.Now().Add(time.Duration(waitMs) * time.Millisecond)
	for time.Now().Before(deadline) {
		time.Sleep(50 * time.Millisecond)
		info, statErr := os.Stat(sessionFile)
		if statErr == nil && (!info.ModTime().Equal(lastMod) || info.Size() != lastSize) {
			lastMod = info.ModTime()
			lastSize = info.Size()
			status, raw, err = runLocalBusOnce(storeDir, method, noWaitTarget, nil)
			if err != nil || isInboxReady(status, raw) {
				return status, raw, err
			}
		}
	}
	return runLocalBusOnce(storeDir, method, noWaitTarget, nil)
}
