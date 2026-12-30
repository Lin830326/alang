package alang

import (
	"bufio"
	"bytes"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math"
	"net"
	"net/http"
	"net/url"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

const (
	maxMCPLineBytes         = 16 * 1024 * 1024 // 16 MiB (prevents SURF-7 OOM)
	maxBusWaitMs            = 30000            // Remote/local long-poll cap 30s (prevents SURF-5 resource lock)
	MaxCapabilityTTLSec     = 365 * 24 * 3600  // Maximum CapabilityToken TTL 1 year (prevents R2-SURF-4 int64 overflow)
	DefaultCapabilityTTLSec = 3600             // Default finite TTL 1 hour when ttl_sec is omitted
	maxMCPFlowSessions      = 1024             // Server-side MCP Flow session cap (prevents unbounded memory growth)
)

// MCPServerOptions controls multi-root workspace isolation and write boundaries for the MCP server (R12 / SURF-1 / SURF-2).
type MCPServerOptions struct {
	// AllowedRoots explicitly lists allowed root directories; if empty, reads ALANG_ALLOWED_ROOTS,
	// and if that is also empty and DisableDefaultRoots is false, defaults to startup CWD and os.TempDir().
	AllowedRoots []string
	// AllowWrite controls whether tools may write to the filesystem (out_path / out_dir / cas commit / local bus state).
	// When nil, writes inside allowed roots are enabled by default (preserving programmatic and unit test compatibility);
	// the CLI `alang mcp` passes false by default and enables writes only with --allow-write.
	AllowWrite *bool
	// When DisableDefaultRoots is true and neither AllowedRoots nor ALANG_ALLOWED_ROOTS is set,
	// do not fall back to CWD + os.TempDir(); only allow workspace roots dynamically announced via MCP roots/list.
	DisableDefaultRoots bool
	// KeyringFiles lists read-only Ed25519 keyring JSON files preloaded at startup (or via ALANG_MCP_KEYRING) for zero-exposure key_ref signing (Phase C4).
	KeyringFiles []string
	// KeyringKeys holds programmatically pre-registered in-memory keyring pairs (key_ref -> 128-hex priv_key).
	KeyringKeys map[string]string
}

type mcpFlowSession struct {
	SpecHash string
	Unit     string
	Ctx      FlowRuntimeCtx
	Fencing  *FencingTracker
}

type mcpServer struct {
	version             string
	explicitRoots       []string
	defaultRoots        []string
	dynamicRoots        []string
	hasDynamicRoots     bool
	clientSupportsRoots bool
	pendingRootsReqID   string
	rootsReqSeq         int
	allowWrite          bool
	mu                  sync.Mutex
	flowSessions        map[string]*mcpFlowSession
	flowSessionOrder    []string
	keyring             map[string]mcpKeyringEntry
	keyringInitErr      error
}

func mcpCanonicalizePath(raw string) (string, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" || strings.ContainsRune(trimmed, 0) {
		return "", errors.New("E_MCP_PATH_FORBIDDEN: invalid file path")
	}
	abs, err := filepath.Abs(trimmed)
	if err != nil {
		return "", err
	}
	abs = filepath.Clean(abs)
	if resolved, err := filepath.EvalSymlinks(abs); err == nil {
		return filepath.Clean(resolved), nil
	}
	// When the target does not yet exist, walk up to the deepest existing ancestor and resolve symlinks to prevent symlink directory escape.
	cur := abs
	var tail []string
	for {
		parent := filepath.Dir(cur)
		if parent == cur {
			return abs, nil
		}
		tail = append(tail, filepath.Base(cur))
		cur = parent
		if resolved, err := filepath.EvalSymlinks(cur); err == nil {
			parts := make([]string, 0, len(tail)+1)
			parts = append(parts, filepath.Clean(resolved))
			for i := len(tail) - 1; i >= 0; i-- {
				parts = append(parts, tail[i])
			}
			return filepath.Clean(filepath.Join(parts...)), nil
		}
	}
}

func mcpFileURIToPath(rawURI string) (string, bool) {
	trimmed := strings.TrimSpace(rawURI)
	if trimmed == "" {
		return "", false
	}
	u, err := url.Parse(trimmed)
	if err != nil || !strings.EqualFold(u.Scheme, "file") {
		return "", false
	}
	p := u.Path
	if unesc, err2 := url.PathUnescape(p); err2 == nil {
		p = unesc
	}
	p = strings.ReplaceAll(p, "\\", "/")
	if p == "" {
		return "", false
	}
	// Windows file:///C:/dir -> C:/dir
	if len(p) >= 3 && p[0] == '/' && isASCIIAlpha(p[1]) && p[2] == ':' {
		p = strings.ToUpper(p[1:2]) + p[2:]
	} else if u.Host != "" && !strings.EqualFold(u.Host, "localhost") {
		p = "//" + u.Host + p
	}
	return filepath.Clean(filepath.FromSlash(p)), true
}

func mcpAddCanonicalRoot(dst []string, raw string) []string {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return dst
	}
	canon, err := mcpCanonicalizePath(trimmed)
	if err != nil {
		return dst
	}
	for _, existing := range dst {
		if strings.EqualFold(existing, canon) && existing == canon {
			return dst
		}
		if isPathInsideDir(existing, canon) && isPathInsideDir(canon, existing) {
			return dst
		}
	}
	return append(dst, canon)
}

func newMCPServer(version string, opts MCPServerOptions) *mcpServer {
	if strings.TrimSpace(version) == "" {
		version = "2.6.0"
	}
	allowWrite := true
	if opts.AllowWrite != nil {
		allowWrite = *opts.AllowWrite
	}
	srv := &mcpServer{
		version:      version,
		allowWrite:   allowWrite,
		flowSessions: make(map[string]*mcpFlowSession),
	}
	srv.keyringInitErr = srv.initKeyring(opts)
	if len(opts.AllowedRoots) > 0 {
		for _, r := range opts.AllowedRoots {
			srv.explicitRoots = mcpAddCanonicalRoot(srv.explicitRoots, r)
		}
	} else if envRoots := strings.TrimSpace(os.Getenv("ALANG_ALLOWED_ROOTS")); envRoots != "" {
		for _, r := range filepath.SplitList(envRoots) {
			srv.explicitRoots = mcpAddCanonicalRoot(srv.explicitRoots, r)
		}
	}
	if len(srv.explicitRoots) == 0 && !opts.DisableDefaultRoots {
		if cwd, err := os.Getwd(); err == nil {
			srv.defaultRoots = mcpAddCanonicalRoot(srv.defaultRoots, cwd)
		}
		if tmp := os.TempDir(); strings.TrimSpace(tmp) != "" {
			srv.defaultRoots = mcpAddCanonicalRoot(srv.defaultRoots, tmp)
		}
	}
	return srv
}

func (s *mcpServer) effectiveRoots() []string {
	if len(s.explicitRoots) > 0 {
		return s.explicitRoots
	}
	if s.hasDynamicRoots {
		return s.dynamicRoots
	}
	return s.defaultRoots
}

func (s *mcpServer) inlineBaseDir() string {
	if len(s.explicitRoots) > 0 {
		return s.explicitRoots[0]
	}
	if s.hasDynamicRoots {
		if len(s.dynamicRoots) > 0 {
			return s.dynamicRoots[0]
		}
		return ""
	}
	return ""
}

func mcpPathHasSegment(p string, targets ...string) bool {
	norm := strings.ReplaceAll(filepath.Clean(p), "\\", "/")
	for _, seg := range strings.Split(norm, "/") {
		if seg == "" || seg == "." {
			continue
		}
		for _, tgt := range targets {
			if strings.EqualFold(seg, tgt) {
				return true
			}
		}
	}
	return false
}

func (s *mcpServer) matchAllowedRoot(canon string) (string, bool) {
	for _, root := range s.effectiveRoots() {
		if isPathInsideDir(root, canon) {
			return root, true
		}
	}
	return "", false
}

func (s *mcpServer) validateReadPath(raw string) (string, error) {
	canon, err := mcpCanonicalizePath(raw)
	if err != nil {
		return "", errors.New("E_MCP_PATH_FORBIDDEN: invalid file path")
	}
	matchedRoot, ok := s.matchAllowedRoot(canon)
	if !ok {
		return "", errors.New("E_MCP_PATH_FORBIDDEN: path is outside MCP allowed workspace roots (authorize via --allow-root, ALANG_ALLOWED_ROOTS, or MCP roots/list)")
	}
	if mcpPathHasSegment(canon, ".git", ".ssh") {
		return "", errors.New("E_MCP_PATH_FORBIDDEN: access to sensitive system directories (.git / .ssh) is forbidden")
	}
	if rel, rErr := filepath.Rel(matchedRoot, canon); rErr == nil && mcpPathHasSegment(rel, ".git", ".ssh") {
		return "", errors.New("E_MCP_PATH_FORBIDDEN: access to sensitive system directories (.git / .ssh) is forbidden")
	}
	return canon, nil
}

func (s *mcpServer) validateWritePath(raw string) (string, error) {
	if !s.allowWrite {
		return "", errors.New("E_MCP_WRITE_FORBIDDEN: MCP server is in read-only mode; filesystem writes are forbidden (start alang mcp with --allow-write)")
	}
	canon, err := mcpCanonicalizePath(raw)
	if err != nil {
		return "", errors.New("E_MCP_PATH_FORBIDDEN: invalid write path")
	}
	matchedRoot, ok := s.matchAllowedRoot(canon)
	if !ok {
		return "", errors.New("E_MCP_PATH_FORBIDDEN: write path is outside MCP allowed workspace roots")
	}
	// SURF-1 / SURF-2: writing to .git, .ssh, or trust/ directories is strictly forbidden under all circumstances.
	if mcpPathHasSegment(canon, ".git", ".ssh") || mcpPathHasSegment(raw, ".git", ".ssh", "trust") {
		return "", errors.New("E_MCP_FORBIDDEN_WRITE_TARGET: writing to protected directories (.git / .ssh / trust/) is forbidden")
	}
	if rel, rErr := filepath.Rel(matchedRoot, canon); rErr == nil {
		if mcpPathHasSegment(rel, ".git", ".ssh", "trust") {
			return "", errors.New("E_MCP_FORBIDDEN_WRITE_TARGET: writing to protected directories (.git / .ssh / trust/) is forbidden")
		}
	}
	if strings.EqualFold(filepath.Base(matchedRoot), "trust") {
		return "", errors.New("E_MCP_FORBIDDEN_WRITE_TARGET: writing to protected directory (trust/) is forbidden")
	}
	return canon, nil
}

func mcpSafeWriteFile(dest string, data []byte, perm fs.FileMode) error {
	parent := filepath.Dir(dest)
	if parent != "" && parent != "." {
		if info, err := os.Lstat(parent); err == nil && info.Mode()&os.ModeSymlink != 0 {
			return errors.New("refusing to write under symlink directory")
		}
		if err := os.MkdirAll(parent, 0o755); err != nil {
			return err
		}
	}
	if info, err := os.Lstat(dest); err == nil && info.Mode()&os.ModeSymlink != 0 {
		return errors.New("refusing to overwrite symlink target")
	}
	return os.WriteFile(dest, data, perm)
}

func mcpNewFlowSessionID() string {
	var buf [16]byte
	if _, err := rand.Read(buf[:]); err != nil {
		return fmt.Sprintf("flow-%d", time.Now().UnixNano())
	}
	return "flow-" + hex.EncodeToString(buf[:])
}

func (s *mcpServer) putFlowSessionLocked(sid string, sess *mcpFlowSession) {
	if _, exists := s.flowSessions[sid]; !exists {
		if len(s.flowSessionOrder) >= maxMCPFlowSessions {
			evictID := s.flowSessionOrder[0]
			s.flowSessionOrder = s.flowSessionOrder[1:]
			delete(s.flowSessions, evictID)
		}
		s.flowSessionOrder = append(s.flowSessionOrder, sid)
	}
	s.flowSessions[sid] = sess
}

func cloneMCPFlowCtx(c FlowRuntimeCtx) FlowRuntimeCtx {
	lc := make(map[string]int64, len(c.LoopCounts))
	for k, v := range c.LoopCounts {
		lc[k] = v
	}
	pg := slices.Clone(c.PassedGates)
	if pg == nil {
		pg = []string{}
	}
	pr := slices.Clone(c.PassedRules)
	if pr == nil {
		pr = []string{}
	}
	return FlowRuntimeCtx{
		State:       c.State,
		PassedGates: pg,
		PassedRules: pr,
		LoopCounts:  lc,
		LastFencing: c.LastFencing,
	}
}

// InspectCASStoreReadOnly inspects an existing CAS store read-only without silently creating .alang-cas/ on disk (F18).
func InspectCASStoreReadOnly(storeDir string) (*CASStore, bool, error) {
	store, err := OpenCASStoreReadOnly(storeDir)
	if err != nil {
		return nil, false, err
	}
	_, logErr := os.Stat(store.auditLogPath())
	return store, logErr == nil, nil
}

// VerifyProofCertificateStatus separately reports a proof certificate's mathematical integrity (integrityOk) and Ed25519 signature / trusted public key verification status (sigVerified) (R15 / SURF-10).
func VerifyProofCertificateStatus(cert ProofCertificate, ast ProgramAst, opts ProofCertVerifyOptions) (integrityOk bool, sigVerified bool, err error) {
	unsigned := cert
	unsigned.PubKeyHex = ""
	unsigned.SignatureHex = ""
	integrityOpts := ProofCertVerifyOptions{
		RequireSignature:      false,
		TrustedPubKeys:        nil,
		RequireStrictComplete: opts.RequireStrictComplete,
	}
	integrityOk = VerifyProofCertificateWithOptions(unsigned, ast, integrityOpts) == nil

	pubHexNorm := strings.ToLower(strings.TrimSpace(cert.PubKeyHex))
	sigHexNorm := strings.TrimSpace(cert.SignatureHex)
	hasSig := pubHexNorm != "" || sigHexNorm != ""
	if integrityOk && hasSig {
		if pub, pErr := parseEd25519PublicKey(cert.PubKeyHex); pErr == nil {
			if sig, sErr := hex.DecodeString(sigHexNorm); sErr == nil && len(sig) == ed25519.SignatureSize {
				if ed25519.Verify(pub, proofCertSignMessage(cert.Digest), sig) {
					trusted := len(opts.TrustedPubKeys) == 0
					for _, tk := range opts.TrustedPubKeys {
						if strings.ToLower(strings.TrimSpace(tk)) == pubHexNorm {
							trusted = true
							break
						}
					}
					sigVerified = trusted
				}
			}
		}
	}

	err = VerifyProofCertificateWithOptions(cert, ast, opts)
	return integrityOk, sigVerified, err
}

func mcpSignJoinPoP(sessionID, role string, privKey ed25519.PrivateKey) (pubHex, popSigHex string) {
	pub := privKey.Public().(ed25519.PublicKey)
	pubHex = hex.EncodeToString(pub)
	popSigHex = SignJoinPoP(sessionID, role, privKey)
	return pubHex, popSigHex
}

// ValidateCapabilityTTLSec verifies that capability token ttl_sec is a positive integer not exceeding MaxCapabilityTTLSec (prevents zero/negative/overflow non-expiring tokens).
func ValidateCapabilityTTLSec(sec int64) error {
	if sec <= 0 || sec > MaxCapabilityTTLSec {
		return fmt.Errorf("ttl_sec must be between 1 and %d seconds (cannot be 0, negative, or overflow)", MaxCapabilityTTLSec)
	}
	return nil
}

// ValidateBusServerURL strictly validates A2A Bus --server / server URLs, blocking non-http/https schemes, '#' truncation, '?' query injection, and userinfo SSRF (SURF-5).
func ValidateBusServerURL(raw string) (*url.URL, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return nil, errors.New("server URL cannot be empty")
	}
	if strings.ContainsAny(trimmed, "#?\r\n\t ") {
		return nil, errors.New("invalid server URL: '#', '?', whitespace, and control characters are forbidden (prevents path-truncation SSRF)")
	}
	u, err := url.Parse(trimmed)
	if err != nil {
		return nil, errors.New("invalid server URL format")
	}
	scheme := strings.ToLower(u.Scheme)
	if scheme != "http" && scheme != "https" {
		return nil, fmt.Errorf("unsupported server URL scheme %q (only http / https allowed)", u.Scheme)
	}
	if u.User != nil {
		return nil, errors.New("invalid server URL: embedded credentials (userinfo) are forbidden")
	}
	if u.Host == "" || u.Hostname() == "" {
		return nil, errors.New("invalid server URL: missing hostname")
	}
	if u.RawQuery != "" || u.Fragment != "" {
		return nil, errors.New("invalid server URL: query string or fragment is forbidden")
	}
	u.Path = strings.TrimRight(u.Path, "/")
	return u, nil
}

// IsLoopbackHost reports whether host (optionally with port) is a local loopback address (localhost / 127.0.0.0/8 / ::1).
func IsLoopbackHost(host string) bool {
	h := strings.TrimSpace(host)
	if h == "" {
		return false
	}
	if parsedHost, _, err := net.SplitHostPort(h); err == nil {
		h = parsedHost
	}
	h = strings.Trim(h, "[]")
	if strings.EqualFold(h, "localhost") {
		return true
	}
	ip := net.ParseIP(h)
	return ip != nil && ip.IsLoopback()
}

// ShouldSendDaemonToken attaches ALANG_DAEMON_TOKEN only for loopback hosts or servers matching the exact origin of ALANG_DAEMON_URL / ALANG_TRUSTED_SERVER_ORIGIN (SURF-5).
func ShouldSendDaemonToken(target *url.URL) bool {
	if target == nil {
		return false
	}
	if IsLoopbackHost(target.Host) {
		return true
	}
	for _, envKey := range []string{"ALANG_TRUSTED_SERVER_ORIGIN", "ALANG_DAEMON_URL"} {
		trustedRaw := strings.TrimSpace(os.Getenv(envKey))
		if trustedRaw == "" {
			continue
		}
		tu, err := ValidateBusServerURL(trustedRaw)
		if err != nil {
			continue
		}
		if strings.EqualFold(tu.Scheme, target.Scheme) && strings.EqualFold(tu.Host, target.Host) {
			return true
		}
	}
	return false
}

// ExtractJSONAncestryMask recursively extracts all opinion ancestry bitmasks from payload JSON, shared by CLI and MCP (R2-SURF-2).
func ExtractJSONAncestryMask(v any) uint64 {
	var mask uint64
	switch tv := v.(type) {
	case map[string]any:
		if rawAnc, ok := tv["ancestry"]; ok && rawAnc != nil {
			switch av := rawAnc.(type) {
			case float64:
				if av > 0 {
					mask |= uint64(av)
				}
			case int64:
				if av > 0 {
					mask |= uint64(av)
				}
			case json.Number:
				if u, err := strconv.ParseUint(av.String(), 10, 64); err == nil {
					mask |= u
				}
			}
		}
		for _, sub := range tv {
			mask |= ExtractJSONAncestryMask(sub)
		}
	case []any:
		for _, elem := range tv {
			mask |= ExtractJSONAncestryMask(elem)
		}
	}
	return mask
}

// sanitizeMCPError redacts raw OS and low-level network errors to prevent leaking host absolute paths or internal network topology to untrusted agents (R2-SURF-7).
func sanitizeMCPError(action string, err error) string {
	if err == nil {
		return action
	}
	if errors.Is(err, os.ErrNotExist) {
		return action + ": target file or directory not found"
	}
	if errors.Is(err, os.ErrPermission) {
		return action + ": permission denied accessing target resource"
	}
	if os.IsTimeout(err) {
		return action + ": operation timed out"
	}
	var netErr net.Error
	if errors.As(err, &netErr) {
		if netErr.Timeout() {
			return action + ": remote connection timed out"
		}
		return action + ": remote network connection failed"
	}
	var urlErr *url.Error
	if errors.As(err, &urlErr) {
		return action + ": remote request failed"
	}
	var pathErr *os.PathError
	if errors.As(err, &pathErr) {
		return action + ": filesystem access failed"
	}
	var linkErr *os.LinkError
	if errors.As(err, &linkErr) {
		return action + ": filesystem link operation failed"
	}
	msg := strings.TrimSpace(strings.ReplaceAll(strings.ReplaceAll(err.Error(), "\r", " "), "\n", " "))
	if len(msg) > 256 {
		msg = msg[:256] + "..."
	}
	return action + ": " + msg
}

func trimMCPSpecExt(name string) string {
	low := strings.ToLower(name)
	for _, ext := range []string{".alang", ".alir", ".albc", ".al"} {
		if strings.HasSuffix(low, ext) {
			return name[:len(name)-len(ext)]
		}
	}
	return name
}

func mcpTargetExt(t TargetLang) string {
	switch t {
	case TargetPy:
		return ".py"
	case TargetGo:
		return ".go"
	case TargetRust:
		return ".rs"
	case TargetWasm:
		return ".wasm"
	case TargetALIR:
		return ".alir"
	case TargetALBC:
		return ".albc"
	default:
		return ".ts"
	}
}

type rpcRequest struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Method  string          `json:"method,omitempty"`
	Params  json.RawMessage `json:"params,omitempty"`
	Result  json.RawMessage `json:"result,omitempty"`
	Error   *rpcError       `json:"error,omitempty"`
}

type rpcServerRequest struct {
	JSONRPC string `json:"jsonrpc"`
	ID      string `json:"id"`
	Method  string `json:"method"`
}

type rpcError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

type rpcResponse struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id"`
	Result  any             `json:"result,omitempty"`
	Error   *rpcError       `json:"error,omitempty"`
}

type mcpTextContent struct {
	Type string `json:"type"`
	Text string `json:"text"`
}

type mcpCallResult struct {
	Content []mcpTextContent `json:"content"`
	IsError bool             `json:"isError,omitempty"`
}

type mcpToolDef struct {
	Name        string         `json:"name"`
	Description string         `json:"description"`
	InputSchema map[string]any `json:"inputSchema"`
}

const alangGuideSummary = `# A-Lang Omega Quick Guide (alang v2.6.0)

## When to Use
- **Use for**: Business validation rules (rule), crystallized memory invariants (memory), 128-bit fixed-point pricing and epistemic promotion (transform), principal-bound high-risk side-effect state machines (flow), multiparty session protocols (protocol), modular imports (import), bounded vector quantifiers (vec / forall_vec / exists_vec / vec_map_sum), numeric WebAssembly (--target wasm), zero-trust Farkas proof certificates, CAS Merkle-DAG transparency logs, and Dual-Brain Agent Skill packaging.
- **Do not use for**: UI styling/layout, plain CRUD boilerplate, database schemas, or one-off scripts.

## Five Core Invariants
1. **Tri-state isomorphism, zero syntax sugar**: .alang (S-Expression) <-> .alir (parenthesis-free linear SSA DAG) <-> .albc (SHA-256 content-addressed binary) round-trip losslessly; no quote, no macros, no globals; acyclic DAG imports with SHA-256 pinning (import "path" (sha256 "...")).
2. **Strict types & exact bounds**: int / (decimal min max scale) / (str min max) / bool / date / opinion / (enum ...) / (record ...) / (vec ...) forbid implicit casts; scale_mul (banker's rounding) numerator/denominator and decay factor must be constants; supports bounded vectors vec_lit, at (Z3 bounds proof), vec_sum, vec_map_sum, forall_vec, exists_vec.
3. **Five-level epistemic lattice**: axiom < verified < grounded < claim < untrusted. claim/untrusted values must pass promote_quorum or promote_verified (with Z3-proved preconditions) before flowing into higher-trust outputs; consensus forbids shared evidence ancestry (Sybil echo-chamber protection).
4. **Strong local isolation & non-self-signing principals**: rule/transform/memory only read their own inputs; human/verifier gates in flow cannot be self-signed by AI and enforce Ed25519 Capability Tokens plus monotonic Fencing Tokens at runtime.
5. **Formal closed loop & zero-trust proofs**: Always call alang_check first (defaults: z3=true, strict=true) and fix diagnostics[].counterexample / unsat_core / fix_hint until ok=true; issue Proof Certificates with Farkas UNSAT dual proofs (alang_cert) and commit to RFC-6962 transparency CAS stores (alang_cas).

## 13-Tool MCP Closed Loop
1. **alang_guide**: Retrieve this v2.6.0 syntax and operational quick reference.
2. **alang_check**: Verify .alang / .alir / .albc specs (syntax, import DAG, types, bounded vectors, epistemic lattice, Z3, product automata, and MPST).
3. **alang_build**: Compile to zero-dependency ts / py / go (optional emit_http_stub / emit_mcp_stub), zero-external-crate Rust (rust), numeric WebAssembly (wasm), Dual-Brain skill, .alir, or .albc.
4. **alang_explain**: Generate human- and auditor-readable Markdown acceptance reports (with Z3 witness tables and Mermaid diagrams).
5. **alang_ir**: Convert between .alang <-> .alir <-> .albc and measure token reduction and parenthesis depth.
6. **alang_run**: Execute rule / memory / transform / flow steps directly on the zero-LLM native Go VM (with register bytecode acceleration and Capability Token support).
7. **alang_memory**: Evolve crystallized memory (evolve), semilattice merge (merge), interval-index query (query), and E-Graph primitive synthesis (synthesize).
8. **alang_a2a**: Cross-agent symbolic residual partial evaluation (partial_eval, automatically stripping known private fields), Z3 zero-token optimal solving (solve), Ed25519 key/keyring management (keygen with zero-exposure use_keyring/key_ref, list_keys, delete_key), and capability token signing (sign_token with key_ref).
9. **alang_grammar**: Export .alir constrained-decoding grammars (gbnf / lark / json_schema), optionally specialized to a spec's symbols.
10. **alang_complete**: Validate .alir prefixes with the stateful type-stack prefix automaton and return strictly type-filtered legal next tokens (AllowedTokens).
11. **alang_cert**: Issue (issue, supporting key_ref keyring signing) and zero-Z3 verify (verify) Proof Certificates with Ed25519 signatures and Farkas dual proofs.
12. **alang_cas**: Operate persistent content-addressed stores and RFC-6962 Merkle transparency audit logs (commit with key_ref / audit / verify_proof).
13. **alang_bus**: Zero-trust multi-agent negotiation bus client (open with bind_cas_memory and role_key_refs / join / send with automatic key_ref keyring signing / inbox / transcript), supporting Ed25519 role key pinning, automatic AL2A signed binary envelopes, and RFC-6962 Merkle transcript auditing.`

func mcpMarshalPretty(v any) string {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	_ = enc.Encode(v)
	return strings.TrimRight(buf.String(), "\n")
}

func mcpWriteLine(out io.Writer, resp rpcResponse) error {
	return mcpWriteJSONLine(out, resp)
}

func mcpWriteJSONLine(out io.Writer, msg any) error {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(msg); err != nil {
		return err
	}
	_, err := out.Write(buf.Bytes())
	return err
}

func mcpBoolDefault(p *bool, def bool) bool {
	if p == nil {
		return def
	}
	return *p
}

func mcpErrResult(msg string) mcpCallResult {
	return mcpCallResult{IsError: true, Content: []mcpTextContent{{Type: "text", Text: msg}}}
}

func mcpJSONResult(v any) mcpCallResult {
	return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: mcpMarshalPretty(v)}}}
}

func mcpHasSpecExt(name string) bool {
	low := strings.ToLower(name)
	return strings.HasSuffix(low, ".alang") || strings.HasSuffix(low, ".alir") || strings.HasSuffix(low, ".albc")
}

func mcpIsALBCBytes(data []byte) bool {
	return len(data) >= 4 && string(data[:4]) == albcMagic
}

func mcpReadSpecFile(filePath string) (string, error) {
	b, err := os.ReadFile(filePath)
	if err != nil {
		return "", errors.New(sanitizeMCPError("failed to read spec file", err))
	}
	if strings.HasSuffix(strings.ToLower(filePath), ".albc") || mcpIsALBCBytes(b) {
		prog, _, err := DecodeALBC(b)
		if err != nil {
			return "", errors.New(sanitizeMCPError("failed to decode .albc file", err))
		}
		return ProjectToAlang(prog), nil
	}
	return string(b), nil
}

func mcpCollectFiles(targetPath string) (bool, []string, error) {
	info, err := os.Stat(targetPath)
	if err != nil {
		return false, nil, err
	}
	if !info.IsDir() {
		return false, []string{targetPath}, nil
	}
	var files []string
	err = filepath.WalkDir(targetPath, func(p string, d fs.DirEntry, wErr error) error {
		if wErr != nil {
			return wErr
		}
		if d.IsDir() && (strings.EqualFold(d.Name(), ".git") || strings.EqualFold(d.Name(), ".ssh")) {
			return filepath.SkipDir
		}
		// Reject symlink traversal (R2-SURF-1).
		if d.Type()&fs.ModeSymlink != 0 {
			if hasSpecExt := mcpHasSpecExt(d.Name()); hasSpecExt {
				return errors.New("symlinked spec files inside directory are forbidden")
			}
			return nil
		}
		if !d.IsDir() && mcpHasSpecExt(d.Name()) {
			files = append(files, p)
		}
		return nil
	})
	if err != nil {
		return true, nil, err
	}
	sort.Strings(files)
	return true, files, nil
}

func (s *mcpServer) readSingleSource(source, filePath string) (src, sourceName, baseDir string, err error) {
	if source != "" {
		name := "inline.alang"
		if IsALIRSource(source) {
			name = "inline.alir"
		}
		if filePath != "" {
			// Extract filename for display only; never let inline source borrow an unvalidated path as BaseDir (SURF-2).
			name = SanitizeSourceName(filepath.Base(filePath))
		}
		return source, name, s.inlineBaseDir(), nil
	}
	if strings.TrimSpace(filePath) == "" {
		return "", "", "", errors.New("provide source (spec content) or path (.alang / .alir / .albc file path)")
	}
	canonPath, vErr := s.validateReadPath(filePath)
	if vErr != nil {
		return "", "", "", vErr
	}
	info, err := os.Stat(canonPath)
	if err != nil {
		return "", "", "", errors.New(sanitizeMCPError("failed to read file", err))
	}
	if info.IsDir() {
		return "", "", "", errors.New("specified path is a directory; this tool only accepts a single file path or source")
	}
	src, err = mcpReadSpecFile(canonPath)
	if err != nil {
		return "", "", "", err
	}
	return src, SanitizeSourceName(filepath.Base(canonPath)), filepath.Dir(canonPath), nil
}

// mcpUnwrapJSONString allows MCP clients to pass either a raw JSON object/array or JSON text wrapped in a JSON string.
func mcpUnwrapJSONString(raw json.RawMessage) ([]byte, error) {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null")) {
		return nil, nil
	}
	if trimmed[0] == '"' {
		var s string
		if err := json.Unmarshal(trimmed, &s); err != nil {
			return nil, err
		}
		return []byte(strings.TrimSpace(s)), nil
	}
	return trimmed, nil
}

func mcpDecodeNumberJSON(data []byte, dst any) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	return dec.Decode(dst)
}

func mcpDecodeMap(raw json.RawMessage) (map[string]any, error) {
	data, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return nil, err
	}
	if len(data) == 0 {
		return map[string]any{}, nil
	}
	var m map[string]any
	if err := mcpDecodeNumberJSON(data, &m); err != nil {
		return nil, err
	}
	if m == nil {
		m = map[string]any{}
	}
	return m, nil
}

func mcpDecodeRuleInputs(raw json.RawMessage) (map[string]map[string]any, error) {
	data, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return nil, err
	}
	if len(data) == 0 {
		return nil, nil
	}
	data = bytes.TrimPrefix(data, []byte{0xEF, 0xBB, 0xBF})
	var m map[string]map[string]any
	if err := mcpDecodeNumberJSON(data, &m); err != nil {
		// F22: if the caller passes a flat field object instead of nested {"<rule_name>": {...}}, provide a clear fix hint.
		var flat map[string]any
		if flatErr := mcpDecodeNumberJSON(data, &flat); flatErr == nil && len(flat) > 0 {
			return nil, errors.New("rule_inputs must be a nested JSON object grouped by rule name, e.g. {\"<rule_name>\": {\"field\": 123}} (flat object detected)")
		}
		return nil, err
	}
	return m, nil
}

func mcpDecodeStringMap(raw json.RawMessage) (map[string]string, error) {
	data, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return nil, err
	}
	if len(data) == 0 {
		return nil, nil
	}
	var m map[string]string
	if err := json.Unmarshal(data, &m); err != nil {
		return nil, err
	}
	return m, nil
}

func mcpDecodeGates(raw json.RawMessage) ([]string, error) {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null")) {
		return []string{}, nil
	}
	if trimmed[0] == '[' {
		var list []string
		if err := json.Unmarshal(trimmed, &list); err != nil {
			return nil, err
		}
		return list, nil
	}
	if trimmed[0] == '"' {
		var s string
		if err := json.Unmarshal(trimmed, &s); err != nil {
			return nil, err
		}
		var out []string
		for _, part := range strings.Split(s, ",") {
			if p := strings.TrimSpace(part); p != "" {
				out = append(out, p)
			}
		}
		return out, nil
	}
	return nil, errors.New("gates must be a string array or comma-separated string")
}

func mcpToolDefs() []mcpToolDef {
	return []mcpToolDef{
		{
			Name:        "alang_guide",
			Description: "Look up A-Lang syntax before writing a specification. Omit topic for a Traditional Chinese overview and example index, or choose a feature such as flow for a focused example. Unknown topics return the available choices. This read-only reference does not validate code. Use alang_check to test your draft.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"topic": map[string]any{"type": "string", "description": "Optional topic. Choose all, rule, memory, transform, flow, protocol, world, a2a, or cas."},
				},
			},
		},
		{
			Name:        "alang_check",
			Description: "Validate a specification before building or running it. Pass inline source or a path to one file or a directory. Returns JSON with ok, summary, diagnostics and timing, plus proofs when available or per-file results for directories. Inspect diagnostics when ok is false. Z3 proofs can be slow. Set z3=false for a quick check, or strict=false to allow warnings. Read-only. Use alang_build to generate artifacts.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source": map[string]any{"type": "string", "description": "Inline .alang or .alir source. Provide either source or path."},
					"path":   map[string]any{"type": "string", "description": "Path to a .alang, .alir, or .albc file or directory. Provide either path or source."},
					"z3":     map[string]any{"type": "boolean", "description": "Run formal proofs with Z3. Defaults to true."},
					"strict": map[string]any{"type": "boolean", "description": "Treat warnings as failures. Defaults to true."},
				},
			},
		},
		{
			Name:        "alang_build",
			Description: "Compile source or one file (path) to TypeScript by default. Choose target=py, go, rust, wasm, skill, alir or albc for other formats. Use alang_check for validation alone and alang_run for execution. Z3 proofs default on and strict mode rejects warnings. Failed validation returns ok=false and diagnostics before any writes. Success returns JSON containing code, skill files or Base64 binary data. Output paths can create directories and overwrite files. Tests require ts. HTTP and MCP stubs require ts, py or go.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source":     map[string]any{"type": "string", "description": "Inline .alang or .alir source. Provide either source or path."},
					"path":       map[string]any{"type": "string", "description": "Path to one .alang, .alir, or .albc file. Provide either path or source."},
					"target":     map[string]any{"type": "string", "enum": []string{"ts", "py", "go", "rust", "wasm", "skill", "alir", "albc"}, "description": "Output format. Defaults to ts."},
					"z3":         map[string]any{"type": "boolean", "description": "Enable Z3 verification. Defaults to true."},
					"strict":     map[string]any{"type": "boolean", "description": "Treat warnings as validation failures. Defaults to true."},
					"emit_tests":     map[string]any{"type": "boolean", "description": "Generate automated tests for target=ts|py|go|rust. Defaults to false."},
					"out_tests":      map[string]any{"type": "string", "description": "Optional file path for generated automated tests (enables emit_tests for target=ts|py|go|rust)."},
					"emit_http_stub": map[string]any{"type": "boolean", "description": "Generate a zero-dependency HTTP router or handler for ts, py, or go. Defaults to false."},
					"out_http_stub":  map[string]any{"type": "string", "description": "Providing this file path enables HTTP stub generation even if emit_http_stub is false. Overrides out_dir for this stub."},
					"emit_mcp_stub":  map[string]any{"type": "boolean", "description": "Generate a zero-dependency MCP tool schema and JSON-RPC 2.0 stdio server for ts, py, or go. Defaults to false."},
					"out_mcp_stub":   map[string]any{"type": "string", "description": "Providing this file path enables MCP stub generation even if emit_mcp_stub is false. Overrides out_dir for this stub."},
					"out_path":       map[string]any{"type": "string", "description": "Optional output file path. For target=skill, this can be the root output directory."},
					"out_dir":        map[string]any{"type": "string", "description": "For target=skill, write under <out_dir>/<skill_name>/ and prefer this root over out_path. For code targets, use this directory for requested stubs without explicit paths."},
					"go_package":     map[string]any{"type": "string", "description": "Optional Go package name for target=go."},
					"rust_serde":     map[string]any{"type": "boolean", "description": "Optional: for target=rust, attach #[derive(::serde::Serialize, ::serde::Deserialize)] on all public structs and enums. Defaults to false."},
				},
			},
		},
		{
			Name:        "alang_explain",
			Description: "Generate a Markdown review report with provenance, gates, diagrams and available Z3 witnesses. Pass inline source or one file directly. Validation runs first and returns JSON diagnostics instead of Markdown on failure. Use alang_check for machine-readable checks alone. The report is returned as text. Only out_path writes it to disk, creating directories and overwriting an existing file.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source":   map[string]any{"type": "string", "description": "Inline .alang or .alir source. Provide either source or path."},
					"path":     map[string]any{"type": "string", "description": "Path to one .alang, .alir, or .albc file. Provide either path or source."},
					"z3":       map[string]any{"type": "boolean", "description": "Run Z3 proofs and include available witnesses in the report. Defaults to true."},
					"strict":   map[string]any{"type": "boolean", "description": "Treat warnings as validation failures. Defaults to true."},
					"out_path": map[string]any{"type": "string", "description": "Optional file path for the Markdown report."},
				},
			},
		},
		{
			Name:        "alang_ir",
			Description: "Convert inline source or one file between .alang, .alir and .albc for interchange. Set to=albc for bytecode. Returns JSON with text in output or binary in albc_base64, hashes and optional token and nesting statistics. Compilation failures return diagnostics. Only out_path writes or replaces a file, using raw bytes for .albc. Use alang_check for Z3 proofs or alang_build for code generation.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source":   map[string]any{"type": "string", "description": "Inline .alang or .alir source. Provide either source or path."},
					"path":     map[string]any{"type": "string", "description": "Path to one .alang, .alir, or .albc file. Provide either path or source."},
					"to":       map[string]any{"type": "string", "enum": []string{"alir", "alang", "albc"}, "description": "Output format. Defaults to alir for .alang input and alang for .alir input."},
					"stats":    map[string]any{"type": "boolean", "description": "Compute token counts and parenthesis nesting depth. Defaults to true."},
					"out_path": map[string]any{"type": "string", "description": "Optional file path for the converted artifact."},
				},
			},
		},
		{
			Name:        "alang_run",
			Description: "Evaluate a named unit locally in the Go VM without an LLM. Use alang_check for validation alone. Supply source or path and unit. Pass input for a rule, memory or transform. For authoritative flow execution (default mode=execute), omit ctx and advance via server-managed session_id starting from flow.start (forged inline passed_gates/passed_rules are rejected). Use mode=simulate for stateless dry-run preview with custom ctx (always returns simulated=true). The VM reports effects without executing them.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"source":      map[string]any{"type": "string", "description": "Inline .alang or .alir source. Provide either source or path."},
					"path":        map[string]any{"type": "string", "description": "Path to one .alang, .alir, or .albc file. Provide either path or source."},
					"unit":        map[string]any{"type": "string", "description": "Name of the rule, memory, transform, or flow to execute."},
					"input":       map[string]any{"description": "Inputs for a rule, memory, or transform as a JSON object or JSON-encoded string."},
					"session_id":  map[string]any{"type": "string", "description": "Server-managed authoritative flow session ID (for mode=execute). Omit on the first step to create a new session starting at flow.start."},
					"mode":        map[string]any{"type": "string", "enum": []string{"execute", "simulate"}, "description": "Flow execution mode. Defaults to execute (authoritative server-tracked session_id). Set to simulate for stateless ctx preview (always returns simulated=true)."},
					"action":      map[string]any{"type": "string", "description": "Flow action to perform. Omit to inspect or initialize the flow context."},
					"ctx":         map[string]any{"description": "FlowRuntimeCtx JSON object (only accepted for arbitrary state/passed_gates/passed_rules when mode=simulate)."},
					"rule_inputs": map[string]any{"description": "Inputs for rules and memories required by the transition, keyed by name, e.g. {\"ruleName\": {...}}."},
					"token":       map[string]any{"description": "Ed25519 CapabilityToken object authorizing the principal to pass the flow gate."},
				},
				"required": []string{"unit"},
			},
		},
		{
			Name:        "alang_memory",
			Description: "Analyze memory constraints or world continuity without saving changes. Use evolve or world_evolve with old and new specs to check revisions, or merge with branches A and B for a merge report. For a single spec, use query to find matches for obs or synthesize to measure rewrite savings. world_lens returns a text handoff. world_audit_doc checks a Markdown draft for violations. Other reports are JSON. Use alang_cas to persist an approved revision.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"op":               map[string]any{"type": "string", "enum": []string{"evolve", "merge", "query", "synthesize", "world_lens", "world_evolve", "world_audit_doc"}, "description": "Choose old_source/old_path and new_source/new_path for evolution, a_source/a_path and b_source/b_path for merge, or source/path for other operations."},
					"old_source":       map[string]any{"type": "string", "description": "Previous specification source for evolve or world_evolve."},
					"old_path":         map[string]any{"type": "string", "description": "Previous specification file path for evolve or world_evolve."},
					"new_source":       map[string]any{"type": "string", "description": "New specification source for evolve or world_evolve."},
					"new_path":         map[string]any{"type": "string", "description": "New specification file path for evolve or world_evolve."},
					"human_authorized": map[string]any{"type": "boolean", "description": "Whether a human authorized relaxing constraints for evolve or world_evolve. Defaults to false."},
					"a_source":         map[string]any{"type": "string", "description": "Inline branch A specification for merge. Pair with b_source or b_path."},
					"a_path":           map[string]any{"type": "string", "description": "Specification file path for branch A for merge."},
					"b_source":         map[string]any{"type": "string", "description": "Inline branch B specification for merge. Pair with a_source or a_path."},
					"b_path":           map[string]any{"type": "string", "description": "Specification file path for branch B for merge."},
					"source":           map[string]any{"type": "string", "description": "Specification source for query, synthesize, world_lens, or world_audit_doc."},
					"path":             map[string]any{"type": "string", "description": "Specification file path for query, synthesize, world_lens, or world_audit_doc."},
					"unit":             map[string]any{"type": "string", "description": "Optional memory, rule, or world name."},
					"actor":            map[string]any{"type": "string", "description": "For world_lens, restrict the view to this entity."},
					"compact":          map[string]any{"type": "boolean", "description": "Use a compact handoff card for world_lens. Defaults to true."},
					"doc_content":      map[string]any{"type": "string", "description": "Markdown draft for world_audit_doc. Takes precedence over doc_path when nonempty."},
					"doc_path":         map[string]any{"type": "string", "description": "Path to the Markdown draft file for world_audit_doc (used when doc_content is empty; must stay inside allowed roots)."},
					"audience":         map[string]any{"type": "string", "enum": []string{"internal", "external"}, "description": "Optional target audience for world_audit_doc (internal or external)."},
					"obs":              map[string]any{"description": "Observed field values for query as a JSON object, e.g. {\"discount_bps\": 1500}."},
				},
				"required": []string{"op"},
			},
		},
		{
			Name:        "alang_a2a",
			Description: "Prepare negotiation data locally without sending messages. Use partial_eval with source or path and known inputs to produce a residual packet. Pass residual and a peer spec to solve for a Z3 solution. keygen supports use_keyring=true or key_ref to store private keys exclusively inside the server keyring and return only key_ref and pub_key. list_keys and delete_key manage keyring handles. sign_token accepts key_ref (or legacy priv) to sign agent capability tokens. Use alang_bus for delivery.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"op":          map[string]any{"type": "string", "enum": []string{"partial_eval", "solve", "keygen", "sign_token", "list_keys", "delete_key"}, "description": "Agent-to-agent or keyring operation."},
					"source":      map[string]any{"type": "string", "description": "Specification source for partial_eval or as a fallback for solve."},
					"path":        map[string]any{"type": "string", "description": "Specification file path for partial_eval or as a fallback for solve."},
					"peer_source": map[string]any{"type": "string", "description": "Peer specification source for solve."},
					"peer_path":   map[string]any{"type": "string", "description": "Peer specification file path for solve."},
					"unit":         map[string]any{"type": "string", "description": "Optional rule or memory name for partial_eval or solve."},
					"known":        map[string]any{"description": "Known inputs as a JSON object for partial_eval or solve. Use this to apply private local budgets or limits during solve."},
					"redact_known": map[string]any{"type": "boolean", "description": "Clear known fields from the partial_eval result. Defaults to redaction. An explicit redact_known overrides keep_known."},
					"keep_known":   map[string]any{"type": "boolean", "description": "Keep known fields in partial_eval results for debugging or sharing public inputs. Defaults to false."},
					"residual":     map[string]any{"description": "ResidualPacket for solve as a JSON object, JSON string, or file path."},
					"objective":    map[string]any{"description": "Optional optimization objectives for solve, e.g. {\"price\":\"minimize\"} or {\"minimize\":\"price\"}."},
					"priority":     map[string]any{"description": "Lexicographic priority for multiple solve objectives as an array or comma-separated string, e.g. \"price,lead_days\"."},
					"use_keyring": map[string]any{"type": "boolean", "description": "For keygen, store the generated Ed25519 private key in the MCP keyring and omit priv_key from the response. Defaults to false unless key_ref is supplied."},
					"key_ref":     map[string]any{"type": "string", "description": "Keyring handle for keygen (optional name or 'auto'), sign_token, or delete_key. Keeps private keys out of LLM context."},
					"label":       map[string]any{"type": "string", "description": "Optional human-readable label for a keyring entry created by keygen."},
					"priv":        map[string]any{"type": "string", "description": "Ed25519 private key in hexadecimal for sign_token (prefer key_ref instead)."},
					"principal":   map[string]any{"type": "string", "enum": []string{"agent"}, "description": "Principal type for MCP sign_token (agent-only; human/verifier tokens must be signed offline via CLI)."},
					"id":          map[string]any{"type": "string", "description": "Principal identifier for sign_token, e.g. worker-1."},
					"gates":       map[string]any{"description": "Gates authorized by sign_token as a string array or comma-separated string."},
					"fencing":     map[string]any{"type": "integer", "description": "Monotonically increasing fencing token for sign_token. Defaults to 1."},
					"spec_hash":   map[string]any{"type": "string", "description": "Optional specification hash to bind to the signed token."},
					"ttl_sec":     map[string]any{"type": "integer", "description": "Finite token lifetime in seconds (1..31536000). Defaults to 3600."},
				},
				"required": []string{"op"},
			},
		},
		{
			Name:        "alang_grammar",
			Description: "Export a reusable decoding grammar for linear .alir SSA. Choose gbnf for llama.cpp, lark for a CFG or json_schema for JSON Schema. Omit both source and path for a generic grammar, or supply one spec to constrain names and types. Returns grammar, format and specialized in JSON or diagnostics on invalid input. Read-only. Use alang_complete for the next token or alang_guide for .alang syntax.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"format": map[string]any{"type": "string", "enum": []string{"gbnf", "lark", "json_schema"}, "description": "Grammar format. Defaults to gbnf."},
					"source": map[string]any{"type": "string", "description": "Optional source to specialize the grammar with declared variables, types, and fields."},
					"path":   map[string]any{"type": "string", "description": "Optional specification file path to specialize the grammar with declared variables, types, and fields."},
				},
			},
		},
		{
			Name:        "alang_complete",
			Description: "Suggest legal next tokens while generating linear .alir. Send the full prefix each time, preserving trailing whitespace to distinguish a finished token from a partial one. Returns JSON with valid_prefix, complete_line, expected_category and allowed_tokens. If invalid, inspect reason and revise the prefix. Stateless and read-only. Use alang_check for a finished program or alang_grammar for a reusable grammar.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"prefix": map[string]any{"type": "string", "description": "Full .alir text so far, including newlines. Pass an empty string for initial suggestions."},
				},
				"required": []string{"prefix"},
			},
		},
		{
			Name:        "alang_cert",
			Description: "Issue or verify portable proof certificates for one specification (including rule, memory, transform, protocol, and world units). Pass source or path for both operations. issue runs Z3 in strict mode by default and returns count and certificates in JSON. verify checks offline without Z3 and returns distinct integrity_ok and signature_verified booleans, optionally enforcing require_signature, trusted_pub_keys, and strict_complete. No files are written.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"op":                map[string]any{"type": "string", "enum": []string{"issue", "verify"}, "description": "Certificate operation."},
					"source":            map[string]any{"type": "string", "description": "Specification source. Provide either source or path."},
					"path":              map[string]any{"type": "string", "description": "Specification file path. Provide either path or source."},
					"strict":            map[string]any{"type": "boolean", "description": "Treat warnings as failures during issue. Defaults to true."},
					"key_ref":           map[string]any{"type": "string", "description": "Optional MCP keyring reference for signing during issue without exposing private key hex."},
					"priv_hex":          map[string]any{"type": "string", "description": "Optional hexadecimal Ed25519 private key for signing during issue (prefer key_ref instead). Omit for unsigned certificates."},
					"cert_json":         map[string]any{"description": "One ProofCertificate or an array of certificates for verify, supplied as JSON, a JSON string, or a file path within allowed roots."},
					"require_signature": map[string]any{"type": "boolean", "description": "For verify, require every certificate to carry a valid Ed25519 signature. Defaults to false."},
					"trusted_pub_keys":  map[string]any{"type": "array", "items": map[string]any{"type": "string"}, "description": "For verify, list of trusted 64-hex Ed25519 public keys authorized to sign certificates."},
					"strict_complete":   map[string]any{"type": "boolean", "description": "For verify, require complete counterexamples and refuse a unit when any of its obligations cannot be proven again without Z3, claimed or not. Defaults to true when require_signature or trusted_pub_keys is set."},
				},
				"required": []string{"op"},
			},
		},
		{
			Name:        "alang_cas",
			Description: "Inspect or update a persistent local memory store. Read-only operations (status, history, audit) never create directories on missing stores. verify_proof checks an RFC-6962 inclusion proof. commit writes a verified revision from source or path (requires --allow-write when launched via CLI). Trust root initialization/rotation belongs exclusively to offline human CLI (alang cas init-trust).",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"op":               map[string]any{"type": "string", "enum": []string{"status", "commit", "history", "audit", "verify_proof"}, "description": "Repository operation."},
					"store_dir":        map[string]any{"type": "string", "description": "Repository directory (must stay within allowed roots). Defaults to .alang-cas."},
					"compact":          map[string]any{"type": "boolean", "description": "Return a compact one-line text summary for status or history."},
					"unit":             map[string]any{"type": "string", "description": "Filter history or audit by memory name."},
					"diff":             map[string]any{"type": "boolean", "description": "Include changes across epochs and rejected attempts in the audit."},
					"source":           map[string]any{"type": "string", "description": "Specification source for commit. Provide either source or path."},
					"path":             map[string]any{"type": "string", "description": "Specification file path for commit. Provide either path or source."},
					"human_authorized": map[string]any{"type": "boolean", "description": "Whether a human authorized relaxing memory constraints for commit. If human.pub is pinned, supply cap_token instead."},
					"cap_token":        map[string]any{"description": "Ed25519-signed human CapabilityToken JSON for commit. Required when human.pub is pinned."},
					"author":           map[string]any{"type": "string", "description": "Identity of the committer."},
					"key_ref":          map[string]any{"type": "string", "description": "Optional MCP keyring reference for signing repository certificates during commit."},
					"priv_hex":         map[string]any{"type": "string", "description": "Optional hexadecimal Ed25519 private key for signing repository certificates during commit (prefer key_ref instead)."},
					"index":            map[string]any{"type": "integer", "description": "Leaf index for an RFC 6962 inclusion proof. Leave diff false because audit processes diff before index."},
					"proof_json":       map[string]any{"description": "MerkleInclusionProof for verify_proof as a JSON object, JSON string, or a file path within allowed roots."},
				},
				"required": []string{"op"},
			},
		},
		{
			Name:        "alang_bus",
			Description: "Coordinate a stateful negotiation. Use open with source or file to create a session (optionally bind_cas_memory=true to bind verified CAS memories and role_key_refs for keyring-backed role keys). Reuse its session_id to join and send using key_ref (or priv_key_hex). These operations persist locally in store_dir unless server selects a remote HTTP endpoint. Use inbox with since_seq for new messages or transcript for the log and Merkle root.",
			InputSchema: map[string]any{
				"type": "object",
				"properties": map[string]any{
					"op":                  map[string]any{"type": "string", "enum": []string{"open", "join", "send", "inbox", "transcript"}, "description": "Negotiation bus operation."},
					"server":              map[string]any{"type": "string", "description": "OmegaDaemon HTTP URL, e.g. http://127.0.0.1:18945. Omit to use the local bus without a server."},
					"store_dir":           map[string]any{"type": "string", "description": "Local bus storage directory. Defaults to .alang-cas when server is omitted."},
					"session_id":          map[string]any{"type": "string", "description": "Session ID for join, send, inbox, or transcript."},
					"file":                map[string]any{"type": "string", "description": "Path to a .alang, .alir, or .albc file for open. Provide either file or source."},
					"source":              map[string]any{"type": "string", "description": "Inline specification for open. Provide either source or file."},
					"base_dir":            map[string]any{"type": "string", "description": "Base directory for resolving imports during open. Defaults to the directory containing file when supplied."},
					"protocol_name":       map[string]any{"type": "string", "description": "Protocol name for open."},
					"require_signed_al2a": map[string]any{"type": "boolean", "description": "Require signed AL2A envelopes and type checks for every step when opening a session. Defaults to false."},
					"bind_cas_memory":     map[string]any{"type": "boolean", "description": "For open, verify and bind committed CAS memories from the CAS store into the protocol session."},
					"bind_cas_units":      map[string]any{"description": "Optional list (array or comma-separated string) of specific CAS memory unit names to bind during open (implies bind_cas_memory)."},
					"role_pub_keys":       map[string]any{"description": "Optional map of roles to pinned public keys for open. Each key must contain 64 hexadecimal characters."},
					"role_key_refs":       map[string]any{"description": "Optional map of roles to MCP keyring key_ref handles for open; resolves public keys server-side without exposing private keys."},
					"role":                map[string]any{"type": "string", "description": "Required for join and send. Optional role filter for inbox."},
					"key_ref":             map[string]any{"type": "string", "description": "MCP keyring handle for join or send; derives pub_key_hex, Proof-of-Possession, and AL2A signatures server-side without exposing private keys."},
					"pub_key_hex":         map[string]any{"type": "string", "description": "Role's Ed25519 public key for join as 64 hexadecimal characters (auto-derived from key_ref or priv_key_hex when omitted)."},
					"priv_key_hex":        map[string]any{"type": "string", "description": "Role's Ed25519 private key as 128 hexadecimal characters (prefer key_ref instead). In join, automatically computes Proof-of-Possession (pop_sig_hex). In send, wraps and signs the binary AL2A envelope."},
					"pop_sig_hex":         map[string]any{"type": "string", "description": "Optional 128-hex Ed25519 Proof-of-Possession signature for join (auto-computed when priv_key_hex is supplied)."},
					"step_id":             map[string]any{"type": "string", "description": "Optional step ID for send."},
					"branch":              map[string]any{"type": "string", "description": "Branch name to select at a choice node during send."},
					"performative":        map[string]any{"type": "string", "enum": []string{"PROPOSE", "ASK_RESIDUAL", "REFUTE_FARKAS", "ACCEPT_WITNESS", "COMMIT_RECEIPT"}, "description": "Optional negotiation speech act for send."},
					"payload":             map[string]any{"description": "Optional typed JSON payload for send."},
					"residual":            map[string]any{"description": "Optional ResidualPacket JSON for send. The known fields are cleared by default to protect private inputs."},
					"redact_known":        map[string]any{"type": "boolean", "description": "Clear known fields from the outgoing residual packet by default. An explicit redact_known overrides keep_known."},
					"keep_known":          map[string]any{"type": "boolean", "description": "Explicitly retain known fields in the outgoing residual packet. Defaults to false."},
					"farkas_proof":        map[string]any{"description": "Optional FarkasProof JSON for send."},
					"rule_inputs":         map[string]any{"description": "Inputs for rules and memories required by the step, keyed by name, e.g. {\"ruleName\": {...}}."},
					"fencing_token":       map[string]any{"type": "integer", "description": "Monotonically increasing fencing token for send. Auto-populated from local/loopback inbox when omitted, otherwise defaults to 1."},
					"turn_counter":        map[string]any{"type": "integer", "description": "Optional expected protocol turn counter for signed AL2A envelopes. Auto-populated from local/loopback inbox when omitted."},
					"protocol_hash":       map[string]any{"type": "string", "description": "Protocol hash for the AL2A header as 64 hexadecimal characters to prevent cross-session replay. Auto-populated from local/loopback inbox when omitted."},
					"kind":                map[string]any{"type": "integer", "description": "Payload type code from 0 to 3. Defaults to 1 with a residual packet and 0 otherwise."},
					"since_seq":           map[string]any{"type": "integer", "description": "Only return inbox messages with a sequence number greater than this value. Defaults to 0."},
					"wait_ms":             map[string]any{"type": "integer", "description": "Inbox long-poll timeout in milliseconds, up to 30000."},
				},
				"required": []string{"op"},
			},
		},
	}
}

func mcpCheckReport(file string, res CompileResult, z3 bool) map[string]any {
	m := map[string]any{
		"ok":          res.Ok,
		"file":        filepath.ToSlash(file),
		"elapsed_ms":  res.ElapsedMs,
		"summary":     res.Summary,
		"diagnostics": res.Diagnostics,
	}
	if z3 && res.Ok && len(res.Proofs) > 0 {
		m["proofs"] = res.Proofs
	}
	return m
}

func mcpRunCheck(rawArgs json.RawMessage) mcpCallResult {
	return newMCPServer("2.6.0", MCPServerOptions{}).runCheck(rawArgs)
}

func (s *mcpServer) runCheck(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source string `json:"source"`
		Path   string `json:"path"`
		Z3     *bool  `json:"z3"`
		Strict *bool  `json:"strict"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	z3 := mcpBoolDefault(in.Z3, true)
	strict := mcpBoolDefault(in.Strict, true)

	if in.Source != "" {
		name := "inline.alang"
		if IsALIRSource(in.Source) {
			name = "inline.alir"
		}
		if in.Path != "" {
			// SURF-2: inline source never borrows an unvalidated path as BaseDir; retain only the sanitized filename for display.
			name = SanitizeSourceName(filepath.Base(in.Path))
		}
		res := Compile(in.Source, CompileOptions{Z3: z3, Strict: strict, SourceName: name, BaseDir: s.inlineBaseDir()})
		return mcpJSONResult(mcpCheckReport(name, res, z3))
	}
	if strings.TrimSpace(in.Path) == "" {
		return mcpErrResult("provide source or path")
	}
	canonPath, vErr := s.validateReadPath(in.Path)
	if vErr != nil {
		return mcpErrResult(vErr.Error())
	}
	isDir, files, err := mcpCollectFiles(canonPath)
	if err != nil {
		return mcpErrResult(sanitizeMCPError("failed to read path", err))
	}
	if !isDir {
		src, err := mcpReadSpecFile(files[0])
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(files[0]), BaseDir: filepath.Dir(files[0])})
		return mcpJSONResult(mcpCheckReport(files[0], res, z3))
	}
	if len(files) == 0 {
		return mcpErrResult("no .alang / .alir / .albc files found in directory")
	}

	var results []map[string]any
	compileResults := make([]CompileResult, 0, len(files))
	allOk := true
	var totalMs float64
	for _, f := range files {
		src, err := mcpReadSpecFile(f)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(f), BaseDir: filepath.Dir(f)})
		if !res.Ok {
			allOk = false
		}
		totalMs += res.ElapsedMs
		compileResults = append(compileResults, res)
		results = append(results, mcpCheckReport(f, res, z3))
	}
	report := map[string]any{
		"ok":               allOk,
		"dir":              filepath.ToSlash(in.Path),
		"strict":           strict,
		"files_checked":    len(results),
		"total_elapsed_ms": math.Round(totalMs*100) / 100,
		"summary":          SummarizeDirCheck(files, compileResults, z3),
		"results":          results,
	}
	return mcpJSONResult(report)
}

func (s *mcpServer) runBuild(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source       string `json:"source"`
		Path         string `json:"path"`
		Target       string `json:"target"`
		Z3           *bool  `json:"z3"`
		Strict       *bool  `json:"strict"`
		EmitTests    bool   `json:"emit_tests"`
		OutTests     string `json:"out_tests"`
		EmitHTTPStub bool   `json:"emit_http_stub"`
		OutHTTPStub  string `json:"out_http_stub"`
		EmitMCPStub  bool   `json:"emit_mcp_stub"`
		OutMCPStub   string `json:"out_mcp_stub"`
		OutPath      string `json:"out_path"`
		OutDir       string `json:"out_dir"`
		GoPackage    string `json:"go_package"`
		RustSerde    bool   `json:"rust_serde"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	src, sourceName, baseDir, err := s.readSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	if in.Target == "" {
		in.Target = "ts"
	}
	switch in.Target {
	case "ts", "py", "go", "rust", "wasm", "skill", "alir", "albc":
	default:
		return mcpErrResult("unsupported target: " + in.Target + " (supported: ts | py | go | rust | wasm | skill | alir | albc)")
	}
	target := TargetLang(in.Target)
	if target == TargetGo && strings.TrimSpace(in.GoPackage) != "" {
		if pkgErr := ValidateGoPackageName(in.GoPackage); pkgErr != nil {
			return mcpErrResult(pkgErr.Error())
		}
	}
	wantTests := in.EmitTests || strings.TrimSpace(in.OutTests) != ""
	if wantTests && target != TargetTS && target != TargetPy && target != TargetGo && target != TargetRust {
		return mcpErrResult("emit_tests currently supports target=ts|py|go|rust")
	}
	wantHTTPStub := in.EmitHTTPStub || strings.TrimSpace(in.OutHTTPStub) != ""
	wantMCPStub := in.EmitMCPStub || strings.TrimSpace(in.OutMCPStub) != ""
	if (wantHTTPStub || wantMCPStub) && target != TargetTS && target != TargetPy && target != TargetGo {
		return mcpErrResult("emit_http_stub / emit_mcp_stub currently supports target=ts|py|go")
	}
	z3 := mcpBoolDefault(in.Z3, true)
	strict := mcpBoolDefault(in.Strict, true)

	mcpRelImport := func(fromFile, toFile string) string {
		if fromFile == "" || toFile == "" {
			return ""
		}
		absFrom, err1 := filepath.Abs(filepath.Dir(fromFile))
		absTo, err2 := filepath.Abs(toFile)
		if err1 != nil || err2 != nil {
			return ""
		}
		rel, err := filepath.Rel(absFrom, absTo)
		if err != nil {
			return ""
		}
		rel = filepath.ToSlash(rel)
		if !strings.HasPrefix(rel, ".") {
			rel = "./" + rel
		}
		return rel
	}

	// F14: strip .alang/.al/.alir/.albc case-insensitively (fixes UPPERCASE.ALANG) and derive main output filename automatically when only out_dir is given.
	baseNoExt := trimMCPSpecExt(filepath.Base(sourceName))
	if baseNoExt == "" {
		baseNoExt = "out"
	}
	outPath := strings.TrimSpace(in.OutPath)
	if outPath == "" && strings.TrimSpace(in.OutDir) != "" && target != TargetSkill {
		outPath = filepath.Join(strings.TrimSpace(in.OutDir), baseNoExt+mcpTargetExt(target))
	}
	testsOutPath := strings.TrimSpace(in.OutTests)
	httpOutPath := strings.TrimSpace(in.OutHTTPStub)
	mcpOutPath := strings.TrimSpace(in.OutMCPStub)
	if in.OutDir != "" && target != TargetSkill {
		if wantHTTPStub && httpOutPath == "" {
			switch target {
			case TargetPy:
				httpOutPath = filepath.Join(in.OutDir, baseNoExt+"_http_stub.py")
			case TargetGo:
				httpOutPath = filepath.Join(in.OutDir, baseNoExt+"_http_stub.go")
			default:
				httpOutPath = filepath.Join(in.OutDir, baseNoExt+".http.ts")
			}
		}
		if wantMCPStub && mcpOutPath == "" {
			switch target {
			case TargetPy:
				mcpOutPath = filepath.Join(in.OutDir, baseNoExt+"_mcp_stub.py")
			case TargetGo:
				mcpOutPath = filepath.Join(in.OutDir, baseNoExt+"_mcp_stub.go")
			default:
				mcpOutPath = filepath.Join(in.OutDir, baseNoExt+".mcp.ts")
			}
		}
	}

	// R12: pre-validate before compilation writes that all output targets are inside allowed workspace roots and not in protected directories.
	var skillDestRoot string
	if target == TargetSkill {
		skillDestRoot = strings.TrimSpace(in.OutDir)
		if skillDestRoot == "" {
			skillDestRoot = strings.TrimSpace(in.OutPath)
		}
		if skillDestRoot != "" {
			canonRoot, vErr := s.validateWritePath(skillDestRoot)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			skillDestRoot = canonRoot
		}
	} else {
		if outPath != "" {
			canonOut, vErr := s.validateWritePath(outPath)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			outPath = canonOut
		}
		if testsOutPath != "" {
			canonTests, vErr := s.validateWritePath(testsOutPath)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			testsOutPath = canonTests
		}
		if httpOutPath != "" {
			canonHTTP, vErr := s.validateWritePath(httpOutPath)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			httpOutPath = canonHTTP
		}
		if mcpOutPath != "" {
			canonMCP, vErr := s.validateWritePath(mcpOutPath)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			mcpOutPath = canonMCP
		}
	}

	// F14: point TestImportPath to the actual compiled output file instead of ./xxx.alang.
	testImportPath := "./" + baseNoExt + mcpTargetExt(target)
	if outPath != "" {
		if testsOutPath != "" {
			if rel := mcpRelImport(testsOutPath, outPath); rel != "" {
				testImportPath = rel
			}
		} else {
			testImportPath = "./" + filepath.Base(outPath)
		}
	}
	wasmFileName := baseNoExt + ".wasm"
	if outPath != "" {
		wasmFileName = filepath.Base(outPath)
	}

	res := Compile(src, CompileOptions{
		Z3:                 z3,
		Strict:             strict,
		Emit:               true,
		Target:             target,
		EmitTests:          wantTests,
		TestImportPath:     testImportPath,
		EmitHTTPStub:       wantHTTPStub,
		HTTPStubImportPath: mcpRelImport(httpOutPath, outPath),
		EmitMCPStub:        wantMCPStub,
		MCPStubImportPath:  mcpRelImport(mcpOutPath, outPath),
		SourceName:         sourceName,
		GoPackage:          in.GoPackage,
		BaseDir:            baseDir,
		RustSerde:          in.RustSerde,
		WasmFileName:       wasmFileName,
	})
	if !res.Ok {
		failReport := mcpCheckReport(sourceName, res, z3)
		failReport["target"] = in.Target
		return mcpJSONResult(failReport)
	}

	out := map[string]any{
		"ok":         true,
		"file":       sourceName,
		"target":     in.Target,
		"elapsed_ms": res.ElapsedMs,
		"summary":    res.Summary,
	}

	switch target {
	case TargetSkill:
		if res.SkillBundle == nil {
			return mcpErrResult("failed to generate SkillBundle")
		}
		b := res.SkillBundle
		out["skill_name"] = b.SkillName
		out["albc_hash"] = b.AlbcHashHex
		out["skill_md"] = b.SkillMD
		out["memory_alang"] = b.MemoryAlang
		out["memory_alir"] = b.MemoryAlir
		out["guard_mjs"] = b.GuardMJS
		if skillDestRoot != "" {
			if _, vErr := s.validateWritePath(filepath.Join(skillDestRoot, b.SkillName)); vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			skillDir, wErr := WriteSkillBundle(*b, skillDestRoot)
			if wErr != nil {
				return mcpErrResult(sanitizeMCPError("failed to write Skill Bundle", wErr))
			}
			out["skill_dir"] = filepath.ToSlash(skillDir)
			out["files"] = []string{"SKILL.md", "memory.alang", "memory.alir", "memory.albc", "scripts/guard.mjs"}
		}

	case TargetALBC:
		out["albc_hash"] = res.AlbcHashHex
		out["albc_bytes"] = len(res.AlbcBytes)
		out["albc_base64"] = base64.StdEncoding.EncodeToString(res.AlbcBytes)
		if outPath != "" {
			if err := mcpSafeWriteFile(outPath, res.AlbcBytes, 0o644); err != nil {
				return mcpErrResult(sanitizeMCPError("failed to write .albc file", err))
			}
			out["out"] = filepath.ToSlash(outPath)
		}

	case TargetWasm:
		exports := res.WasmExports
		if exports == nil {
			exports = []string{}
		}
		out["wasm_bytes"] = len(res.WasmBytes)
		out["wasm_exports"] = exports
		out["wasm_base64"] = base64.StdEncoding.EncodeToString(res.WasmBytes)
		if res.WasmAbiJSON != "" {
			out["wasm_abi_json"] = res.WasmAbiJSON
		}
		if res.WasmDTS != "" {
			out["wasm_dts"] = res.WasmDTS
		}
		if res.WasmMJS != "" {
			out["wasm_mjs"] = res.WasmMJS
		}
		if outPath != "" {
			wasmBase := outPath
			if strings.EqualFold(filepath.Ext(outPath), ".wasm") {
				wasmBase = outPath[:len(outPath)-len(filepath.Ext(outPath))]
			}
			abiOut, dtsOut, mjsOut := wasmBase+".abi.json", wasmBase+".d.ts", wasmBase+".wasm.mjs"
			for _, p := range []string{abiOut, dtsOut, mjsOut} {
				if _, vErr := s.validateWritePath(p); vErr != nil {
					return mcpErrResult(vErr.Error())
				}
			}
			if err := mcpSafeWriteFile(outPath, res.WasmBytes, 0o644); err != nil {
				return mcpErrResult(sanitizeMCPError("failed to write .wasm file", err))
			}
			out["out"] = filepath.ToSlash(outPath)
			if res.WasmAbiJSON != "" {
				if err := mcpSafeWriteFile(abiOut, []byte(res.WasmAbiJSON), 0o644); err != nil {
					return mcpErrResult(sanitizeMCPError("failed to write .abi.json file", err))
				}
				out["out_abi"] = filepath.ToSlash(abiOut)
			}
			if res.WasmDTS != "" {
				if err := mcpSafeWriteFile(dtsOut, []byte(res.WasmDTS), 0o644); err != nil {
					return mcpErrResult(sanitizeMCPError("failed to write .d.ts file", err))
				}
				out["out_dts"] = filepath.ToSlash(dtsOut)
			}
			if res.WasmMJS != "" {
				if err := mcpSafeWriteFile(mjsOut, []byte(res.WasmMJS), 0o644); err != nil {
					return mcpErrResult(sanitizeMCPError("failed to write .wasm.mjs file", err))
				}
				out["out_mjs"] = filepath.ToSlash(mjsOut)
			}
		}

	default:
		out["code"] = res.Code
		if res.TestsTs != "" {
			out["tests_ts"] = res.TestsTs
		}
		testPayload := res.TestsCode
		if testPayload == "" {
			testPayload = res.TestsTs
		}
		if testPayload != "" {
			out["tests_code"] = testPayload
		}
		if res.HTTPStubCode != "" {
			out["http_stub_code"] = res.HTTPStubCode
		}
		if res.MCPStubCode != "" {
			out["mcp_stub_code"] = res.MCPStubCode
		}
		if outPath != "" {
			if err := mcpSafeWriteFile(outPath, []byte(res.Code), 0o644); err != nil {
				return mcpErrResult(sanitizeMCPError("failed to write file", err))
			}
			out["out"] = filepath.ToSlash(outPath)
		}
		if testsOutPath != "" && testPayload != "" {
			if err := mcpSafeWriteFile(testsOutPath, []byte(testPayload), 0o644); err != nil {
				return mcpErrResult(sanitizeMCPError("failed to write test file", err))
			}
			out["out_tests"] = filepath.ToSlash(testsOutPath)
		}
		if httpOutPath != "" && res.HTTPStubCode != "" {
			if err := mcpSafeWriteFile(httpOutPath, []byte(res.HTTPStubCode), 0o644); err != nil {
				return mcpErrResult(sanitizeMCPError("failed to write HTTP stub", err))
			}
			out["out_http_stub"] = filepath.ToSlash(httpOutPath)
		}
		if mcpOutPath != "" && res.MCPStubCode != "" {
			if err := mcpSafeWriteFile(mcpOutPath, []byte(res.MCPStubCode), 0o644); err != nil {
				return mcpErrResult(sanitizeMCPError("failed to write MCP stub", err))
			}
			out["out_mcp_stub"] = filepath.ToSlash(mcpOutPath)
		}
	}
	return mcpJSONResult(out)
}

func (s *mcpServer) runExplain(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source  string `json:"source"`
		Path    string `json:"path"`
		Z3      *bool  `json:"z3"`
		Strict  *bool  `json:"strict"`
		OutPath string `json:"out_path"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	src, sourceName, baseDir, err := s.readSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	outPath := strings.TrimSpace(in.OutPath)
	if outPath != "" {
		canonOut, vErr := s.validateWritePath(outPath)
		if vErr != nil {
			return mcpErrResult(vErr.Error())
		}
		outPath = canonOut
	}
	z3 := mcpBoolDefault(in.Z3, true)
	strict := mcpBoolDefault(in.Strict, true)

	res := Compile(src, CompileOptions{Z3: z3, Strict: strict, SourceName: sourceName, BaseDir: baseDir})
	if !res.Ok {
		return mcpJSONResult(mcpCheckReport(sourceName, res, z3))
	}
	md := EmitExplain(res, sourceName)
	if outPath != "" {
		if err := mcpSafeWriteFile(outPath, []byte(md), 0o644); err != nil {
			return mcpErrResult(sanitizeMCPError("failed to write file", err))
		}
	}
	return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: md}}}
}

func (s *mcpServer) runIR(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source  string `json:"source"`
		Path    string `json:"path"`
		To      string `json:"to"`
		Stats   *bool  `json:"stats"`
		OutPath string `json:"out_path"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	src, sourceName, baseDir, err := s.readSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	outPath := strings.TrimSpace(in.OutPath)
	if outPath != "" {
		canonOut, vErr := s.validateWritePath(outPath)
		if vErr != nil {
			return mcpErrResult(vErr.Error())
		}
		outPath = canonOut
	}
	clean := strings.TrimPrefix(src, "\uFEFF")
	inputIsALIR := IsALIRSource(clean)

	res := Compile(clean, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
	if !res.Ok {
		return mcpJSONResult(mcpCheckReport(sourceName, res, false))
	}
	alirProg, err := CompileToALIR(res.Ast)
	if err != nil {
		return mcpErrResult("ALIR conversion failed: " + err.Error())
	}
	alirText := FormatALIR(alirProg)
	alangText := ProjectToAlang(alirProg)
	albcBytes, albcSum, err := EncodeALBC(alirProg)
	if err != nil {
		return mcpErrResult("ALBC encoding failed: " + err.Error())
	}
	albcHashHex := hex.EncodeToString(albcSum[:])

	to := strings.ToLower(strings.TrimSpace(in.To))
	if to == "" {
		if inputIsALIR {
			to = "alang"
		} else {
			to = "alir"
		}
	}
	if to != "alir" && to != "alang" && to != "albc" {
		return mcpErrResult("unsupported `to` format: " + to + " (supported: alir | alang | albc)")
	}

	out := map[string]any{
		"ok":             true,
		"file":           sourceName,
		"to":             to,
		"canonical_hash": hex.EncodeToString(alirProg.Digest[:]),
		"albc_hash":      albcHashHex,
		"albc_bytes":     len(albcBytes),
	}
	switch to {
	case "alir":
		out["output"] = alirText
	case "alang":
		out["output"] = alangText
	case "albc":
		out["albc_base64"] = base64.StdEncoding.EncodeToString(albcBytes)
	}
	if mcpBoolDefault(in.Stats, true) {
		origAlang := alangText
		if !inputIsALIR {
			origAlang = clean
		}
		out["stats"] = MeasureTokenEfficiency(origAlang, alirText, alirProg.Digest)
	}
	if outPath != "" {
		var writeData []byte
		switch to {
		case "alir":
			writeData = []byte(alirText)
		case "alang":
			writeData = []byte(alangText)
		case "albc":
			writeData = albcBytes
		}
		if err := mcpSafeWriteFile(outPath, writeData, 0o644); err != nil {
			return mcpErrResult(sanitizeMCPError("failed to write file", err))
		}
		out["out"] = filepath.ToSlash(outPath)
	}
	return mcpJSONResult(out)
}

// mcpParseFlowCtx accepts both camelCase (passedGates) and snake_case (passed_gates),
// ensuring authoritative mode blocks snake_case spoofing too while simulate mode accepts both key styles.
func mcpParseFlowCtx(raw json.RawMessage) (ctx FlowRuntimeCtx, provided bool, err error) {
	ctxBytes, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return FlowRuntimeCtx{}, false, err
	}
	if len(ctxBytes) == 0 || strings.EqualFold(string(ctxBytes), "init") {
		return FlowRuntimeCtx{}, false, nil
	}
	var rawStruct struct {
		State        string           `json:"state"`
		PassedGates  []string         `json:"passedGates"`
		PassedGatesS []string         `json:"passed_gates"`
		PassedRules  []string         `json:"passedRules"`
		PassedRulesS []string         `json:"passed_rules"`
		LoopCounts   map[string]int64 `json:"loopCounts"`
		LoopCountsS  map[string]int64 `json:"loop_counts"`
		LastFencing  uint64           `json:"lastFencing"`
		LastFencingS uint64           `json:"last_fencing"`
	}
	if err := json.Unmarshal(ctxBytes, &rawStruct); err != nil {
		return FlowRuntimeCtx{}, true, err
	}
	gates := make([]string, 0, len(rawStruct.PassedGates)+len(rawStruct.PassedGatesS))
	for _, g := range append(rawStruct.PassedGates, rawStruct.PassedGatesS...) {
		if !slices.Contains(gates, g) {
			gates = append(gates, g)
		}
	}
	rules := make([]string, 0, len(rawStruct.PassedRules)+len(rawStruct.PassedRulesS))
	for _, r := range append(rawStruct.PassedRules, rawStruct.PassedRulesS...) {
		if !slices.Contains(rules, r) {
			rules = append(rules, r)
		}
	}
	loops := map[string]int64{}
	for k, v := range rawStruct.LoopCounts {
		loops[k] = v
	}
	for k, v := range rawStruct.LoopCountsS {
		if cur, ok := loops[k]; !ok || v > cur {
			loops[k] = v
		}
	}
	lastFencing := rawStruct.LastFencing
	if rawStruct.LastFencingS > lastFencing {
		lastFencing = rawStruct.LastFencingS
	}
	return FlowRuntimeCtx{
		State:       rawStruct.State,
		PassedGates: gates,
		PassedRules: rules,
		LoopCounts:  loops,
		LastFencing: lastFencing,
	}, true, nil
}

func (s *mcpServer) runVM(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Source     string          `json:"source"`
		Path       string          `json:"path"`
		Unit       string          `json:"unit"`
		Input      json.RawMessage `json:"input"`
		SessionID  string          `json:"session_id"`
		Mode       string          `json:"mode"`
		Action     string          `json:"action"`
		Ctx        json.RawMessage `json:"ctx"`
		RuleInputs json.RawMessage `json:"rule_inputs"`
		Token      json.RawMessage `json:"token"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	if strings.TrimSpace(in.Unit) == "" {
		return mcpErrResult("provide unit name")
	}
	mode := strings.ToLower(strings.TrimSpace(in.Mode))
	if mode != "" && mode != "execute" && mode != "simulate" {
		return mcpErrResult("unsupported mode: " + in.Mode + " (supported: execute | simulate)")
	}
	src, sourceName, baseDir, err := s.readSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
	if !res.Ok {
		return mcpJSONResult(mcpCheckReport(sourceName, res, false))
	}

	unit := strings.TrimSpace(in.Unit)
	for _, r := range res.Ast.Rules {
		if r.Name == unit {
			inp, err := mcpDecodeMap(in.Input)
			if err != nil {
				return mcpErrResult("failed to parse input: " + err.Error())
			}
			ev := EvalRuleVM(res.Ast, unit, inp)
			out := map[string]any{"ok": ev.Ok, "kind": "rule", "unit": unit}
			if len(ev.Errors) > 0 {
				out["errors"] = ev.Errors
			}
			return mcpJSONResult(out)
		}
	}
	for _, m := range res.Ast.Memories {
		if m.Name == unit {
			inp, err := mcpDecodeMap(in.Input)
			if err != nil {
				return mcpErrResult("failed to parse input: " + err.Error())
			}
			ev := EvalMemoryVM(res.Ast, unit, inp)
			out := map[string]any{"ok": ev.Ok, "kind": "memory", "unit": unit}
			if len(ev.Errors) > 0 {
				out["errors"] = ev.Errors
			}
			return mcpJSONResult(out)
		}
	}
	for _, tr := range res.Ast.Transforms {
		if tr.Name == unit {
			inp, err := mcpDecodeMap(in.Input)
			if err != nil {
				return mcpErrResult("failed to parse input: " + err.Error())
			}
			ev := EvalTransformVM(res.Ast, unit, inp)
			out := map[string]any{"ok": ev.Ok, "kind": "transform", "unit": unit}
			if ev.Value != nil {
				out["value"] = ev.Value
			}
			if len(ev.Errors) > 0 {
				out["errors"] = ev.Errors
			}
			return mcpJSONResult(out)
		}
	}
	for _, fl := range res.Ast.Flows {
		if fl.Name == unit {
			parsedCtx, hasClientCtx, err := mcpParseFlowCtx(in.Ctx)
			if err != nil {
				return mcpErrResult("failed to parse ctx: " + err.Error())
			}
			ruleInputs, err := mcpDecodeRuleInputs(in.RuleInputs)
			if err != nil {
				return mcpErrResult("failed to parse rule_inputs: " + err.Error())
			}
			var capTok *CapabilityToken
			tokBytes, err := mcpUnwrapJSONString(in.Token)
			if err != nil {
				return mcpErrResult("failed to parse token: " + err.Error())
			}
			if len(tokBytes) > 0 {
				var parsedTok CapabilityToken
				if err := json.Unmarshal(tokBytes, &parsedTok); err != nil {
					return mcpErrResult("failed to parse token JSON: " + err.Error())
				}
				capTok = &parsedTok
			}

			// R14 (SURF-9): explicit simulate dry-run mode -- allows any valid ctx, always marks simulated: true, and never mutates server sessions.
			if mode == "simulate" {
				var simCtx FlowRuntimeCtx
				if !hasClientCtx {
					simCtx, err = CreateFlowCtxVM(res.Ast, unit)
					if err != nil {
						return mcpErrResult(err.Error())
					}
				} else {
					if parsedCtx.State == "" {
						parsedCtx.State = fl.Start
					}
					if !slices.Contains(fl.States, parsedCtx.State) {
						return mcpJSONResult(map[string]any{
							"ok":        false,
							"kind":      "flow",
							"unit":      unit,
							"mode":      "simulate",
							"simulated": true,
							"error":     fmt.Sprintf("E_INVALID_FLOW_CTX: undeclared state %q", parsedCtx.State),
						})
					}
					simCtx = parsedCtx
				}
				if strings.TrimSpace(in.Action) == "" {
					return mcpJSONResult(map[string]any{
						"ok":        true,
						"kind":      "flow",
						"unit":      unit,
						"mode":      "simulate",
						"simulated": true,
						"ctx":       simCtx,
					})
				}
				fencing := NewFencingTracker()
				if simCtx.LastFencing > 0 {
					_ = fencing.ValidateAndAdvance(unit, simCtx.LastFencing)
				}
				step := StepFlowVM(res.Ast, unit, simCtx, in.Action, ruleInputs, capTok, fencing)
				out := map[string]any{
					"ok":        step.Ok,
					"kind":      "flow",
					"unit":      unit,
					"mode":      "simulate",
					"simulated": true,
				}
				if step.Ok {
					out["ctx"] = step.Ctx
					if len(step.Effects) > 0 {
						out["effects"] = step.Effects
					}
				} else {
					out["error"] = step.Error
					if len(step.RuleErrors) > 0 {
						out["ruleErrors"] = step.RuleErrors
					}
				}
				return mcpJSONResult(out)
			}

			// R14 (SURF-9): authoritative execute mode (default mode="execute") -- strictly forbids client spoofing of passed_gates / passed_rules / non-start state / loop_counts.
			sid := strings.TrimSpace(in.SessionID)
			if hasClientCtx {
				if sid != "" {
					return mcpJSONResult(map[string]any{
						"ok":         false,
						"kind":       "flow",
						"unit":       unit,
						"session_id": sid,
						"simulated":  false,
						"error":      "E_FORBIDDEN_CTX_OVERRIDE: client ctx is forbidden in authoritative session_id mode; omit ctx to let the server advance, or use mode=\"simulate\" for dry runs",
					})
				}
				forgedLoop := false
				for _, cnt := range parsedCtx.LoopCounts {
					if cnt != 0 {
						forgedLoop = true
						break
					}
				}
				if len(parsedCtx.PassedGates) > 0 || len(parsedCtx.PassedRules) > 0 ||
					parsedCtx.LastFencing > 0 || forgedLoop ||
					(parsedCtx.State != "" && parsedCtx.State != fl.Start) {
					return mcpJSONResult(map[string]any{
						"ok":        false,
						"kind":      "flow",
						"unit":      unit,
						"simulated": false,
						"error":     "E_FORBIDDEN_CTX_OVERRIDE: spoofing ctx (passed_gates / passed_rules / non-start state / loop_counts) is forbidden in authoritative execute mode; use session_id to advance or explicitly set mode=\"simulate\" for dry runs",
					})
				}
			}

			specHash := ""
			if alirProg, aErr := CompileToALIR(res.Ast); aErr == nil {
				specHash = hex.EncodeToString(alirProg.Digest[:])
			} else {
				sum := sha256.Sum256([]byte(src))
				specHash = hex.EncodeToString(sum[:])
			}

			s.mu.Lock()
			var sess *mcpFlowSession
			if sid == "" {
				sid = mcpNewFlowSessionID()
				initCtx, cErr := CreateFlowCtxVM(res.Ast, unit)
				if cErr != nil {
					s.mu.Unlock()
					return mcpErrResult(cErr.Error())
				}
				sess = &mcpFlowSession{
					SpecHash: specHash,
					Unit:     unit,
					Ctx:      initCtx,
					Fencing:  NewFencingTracker(),
				}
				s.putFlowSessionLocked(sid, sess)
			} else {
				existing, ok := s.flowSessions[sid]
				if ok {
					if existing.Unit != unit || existing.SpecHash != specHash {
						s.mu.Unlock()
						return mcpJSONResult(map[string]any{
							"ok":         false,
							"kind":       "flow",
							"unit":       unit,
							"session_id": sid,
							"simulated":  false,
							"error":      "E_FLOW_SESSION_MISMATCH: session_id is already bound to a different flow or spec hash; cross-spec substitution rejected",
						})
					}
					sess = existing
				} else {
					initCtx, cErr := CreateFlowCtxVM(res.Ast, unit)
					if cErr != nil {
						s.mu.Unlock()
						return mcpErrResult(cErr.Error())
					}
					sess = &mcpFlowSession{
						SpecHash: specHash,
						Unit:     unit,
						Ctx:      initCtx,
						Fencing:  NewFencingTracker(),
					}
					s.putFlowSessionLocked(sid, sess)
				}
			}

			if strings.TrimSpace(in.Action) == "" {
				ctxSnap := cloneMCPFlowCtx(sess.Ctx)
				s.mu.Unlock()
				return mcpJSONResult(map[string]any{
					"ok":         true,
					"kind":       "flow",
					"unit":       unit,
					"session_id": sid,
					"simulated":  false,
					"ctx":        ctxSnap,
				})
			}

			step := StepFlowVM(res.Ast, unit, cloneMCPFlowCtx(sess.Ctx), in.Action, ruleInputs, capTok, sess.Fencing)
			if step.Ok {
				sess.Ctx = cloneMCPFlowCtx(step.Ctx)
			}
			s.mu.Unlock()

			out := map[string]any{
				"ok":         step.Ok,
				"kind":       "flow",
				"unit":       unit,
				"session_id": sid,
				"simulated":  false,
			}
			if step.Ok {
				out["ctx"] = step.Ctx
				if len(step.Effects) > 0 {
					out["effects"] = step.Effects
				}
			} else {
				out["error"] = step.Error
				if len(step.RuleErrors) > 0 {
					out["ruleErrors"] = step.RuleErrors
				}
			}
			return mcpJSONResult(out)
		}
	}
	return mcpJSONResult(map[string]any{"ok": false, "error": "unknown_unit:" + unit, "unit": unit})
}

func (s *mcpServer) runMemory(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Op              string          `json:"op"`
		OldSource       string          `json:"old_source"`
		OldPath         string          `json:"old_path"`
		NewSource       string          `json:"new_source"`
		NewPath         string          `json:"new_path"`
		HumanAuthorized bool            `json:"human_authorized"`
		ASource         string          `json:"a_source"`
		APath           string          `json:"a_path"`
		BSource         string          `json:"b_source"`
		BPath           string          `json:"b_path"`
		SourceA         string          `json:"source_a"`
		PathA           string          `json:"path_a"`
		SourceB         string          `json:"source_b"`
		PathB           string          `json:"path_b"`
		Source          string          `json:"source"`
		Path            string          `json:"path"`
		Unit            string          `json:"unit"`
		Actor           string          `json:"actor"`
		Compact         *bool           `json:"compact"`
		DocContent      string          `json:"doc_content"`
		DocPath         string          `json:"doc_path"`
		Audience        string          `json:"audience"`
		Obs             json.RawMessage `json:"obs"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	switch strings.ToLower(strings.TrimSpace(in.Op)) {
	case "evolve":
		oldSrc, _, oldBaseDir, err := s.readSingleSource(in.OldSource, in.OldPath)
		if err != nil {
			return mcpErrResult("invalid old source: " + err.Error())
		}
		newSrc, _, newBaseDir, err := s.readSingleSource(in.NewSource, in.NewPath)
		if err != nil {
			return mcpErrResult("invalid new source: " + err.Error())
		}
		rep, err := EvolveMemoryWithBaseDir(oldSrc, oldBaseDir, newSrc, newBaseDir, in.Unit, in.HumanAuthorized)
		if err != nil {
			return mcpErrResult("evolution verification failed: " + err.Error())
		}
		return mcpJSONResult(rep)

	case "merge":
		srcAArg, pathAArg := in.ASource, in.APath
		if srcAArg == "" {
			srcAArg = in.SourceA
		}
		if pathAArg == "" {
			pathAArg = in.PathA
		}
		srcBArg, pathBArg := in.BSource, in.BPath
		if srcBArg == "" {
			srcBArg = in.SourceB
		}
		if pathBArg == "" {
			pathBArg = in.PathB
		}
		srcA, _, baseDirA, err := s.readSingleSource(srcAArg, pathAArg)
		if err != nil {
			return mcpErrResult("invalid branch A source: " + err.Error())
		}
		srcB, _, baseDirB, err := s.readSingleSource(srcBArg, pathBArg)
		if err != nil {
			return mcpErrResult("invalid branch B source: " + err.Error())
		}
		rep, err := MergeMemoriesSemilatticeWithBaseDir(srcA, baseDirA, srcB, baseDirB, in.Unit)
		if err != nil {
			return mcpErrResult("semilattice merge failed: " + err.Error())
		}
		return mcpJSONResult(rep)

	case "query":
		src, sourceName, baseDir, err := s.readSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		obs, err := mcpDecodeMap(in.Obs)
		if err != nil {
			return mcpErrResult("failed to parse obs: " + err.Error())
		}
		idx := BuildMemoryIndex(res.Ast)
		matched := idx.QueryApplicable(obs)
		return mcpJSONResult(map[string]any{
			"ok":      true,
			"file":    sourceName,
			"matched": matched,
			"count":   len(matched),
		})

	case "synthesize":
		src, sourceName, baseDir, err := s.readSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		rep, err := CompressAndSynthesize(res.Ast)
		if err != nil {
			return mcpErrResult("E-Graph primitive synthesis failed: " + err.Error())
		}
		return mcpJSONResult(map[string]any{
			"ok":                 true,
			"file":               sourceName,
			"eclasses":           rep.EClasses,
			"enodes":             rep.ENodes,
			"rewrites_applied":   rep.RewritesApplied,
			"total_saved_tokens": rep.TotalSavedTokens,
			"primitives":         rep.Primitives,
		})

	case "world_lens":
		src, sourceName, baseDir, err := s.readSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		w, ok := findWorldInAst(res.Ast, in.Unit)
		if !ok {
			return mcpErrResult("no (world ...) unit found in spec")
		}
		return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: FormatWorldLens(w, strings.TrimSpace(in.Actor), mcpBoolDefault(in.Compact, true))}}}

	case "world_evolve":
		oldSrc, _, _, err := s.readSingleSource(in.OldSource, in.OldPath)
		if err != nil {
			return mcpErrResult("invalid old world source: " + err.Error())
		}
		newSrc, _, _, err := s.readSingleSource(in.NewSource, in.NewPath)
		if err != nil {
			return mcpErrResult("invalid new world source: " + err.Error())
		}
		rep, err := EvolveWorld(oldSrc, newSrc, in.Unit, in.HumanAuthorized)
		if err != nil {
			return mcpErrResult("world cross-epoch evolution check failed: " + err.Error())
		}
		return mcpJSONResult(rep)

	case "world_audit_doc":
		audience := strings.ToLower(strings.TrimSpace(in.Audience))
		if audience != "" && audience != "internal" && audience != "external" {
			return mcpErrResult("audience must be internal or external")
		}
		src, sourceName, baseDir, err := s.readSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		w, ok := findWorldInAst(res.Ast, in.Unit)
		if !ok {
			return mcpErrResult("no (world ...) unit found in spec")
		}
		doc := in.DocContent
		if doc == "" && strings.TrimSpace(in.DocPath) != "" {
			canonDoc, vErr := s.validateReadPath(in.DocPath)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			b, rErr := os.ReadFile(canonDoc)
			if rErr != nil {
				return mcpErrResult(sanitizeMCPError("failed to read document", rErr))
			}
			doc = string(b)
		}
		rep := AuditDocAgainstWorldWithOptions(w, doc, AuditDocOptions{Audience: audience})
		if audience != "" {
			type worldDocAuditWithAudience struct {
				WorldDocAuditReport
				Audience string `json:"audience"`
			}
			return mcpJSONResult(worldDocAuditWithAudience{
				WorldDocAuditReport: rep,
				Audience:            audience,
			})
		}
		return mcpJSONResult(rep)

	default:
		return mcpErrResult("unsupported alang_memory op: " + in.Op + " (supported: evolve | merge | query | synthesize | world_lens | world_evolve | world_audit_doc)")
	}
}

func (s *mcpServer) runA2A(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Op            string          `json:"op"`
		Source        string          `json:"source"`
		Path          string          `json:"path"`
		PeerSource    string          `json:"peer_source"`
		PeerPath      string          `json:"peer_path"`
		Unit          string          `json:"unit"`
		PeerUnit      string          `json:"peer_unit"`
		Known         json.RawMessage `json:"known"`
		RedactKnown   *bool           `json:"redact_known"`
		KeepKnown     *bool           `json:"keep_known"`
		Residual      json.RawMessage `json:"residual"`
		Objective     json.RawMessage `json:"objective"`
		Priority      json.RawMessage `json:"priority"`
		UseKeyring    bool            `json:"use_keyring"`
		KeyRef        string          `json:"key_ref"`
		Label         string          `json:"label"`
		Priv          string          `json:"priv"`
		PrivKey       string          `json:"priv_key"`
		Principal     string          `json:"principal"`
		PrincipalKind string          `json:"principal_kind"`
		ID            string          `json:"id"`
		PrincipalID   string          `json:"principal_id"`
		Gates         json.RawMessage `json:"gates"`
		Fencing       uint64          `json:"fencing"`
		SpecHash      string          `json:"spec_hash"`
		TTLSec        *int64          `json:"ttl_sec"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	op := strings.ReplaceAll(strings.ToLower(strings.TrimSpace(in.Op)), "-", "_")
	switch op {
	case "partial_eval":
		src, _, baseDir, err := s.readSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		known, err := mcpDecodeMap(in.Known)
		if err != nil {
			return mcpErrResult("failed to parse known: " + err.Error())
		}
		keepKnown := false
		if in.KeepKnown != nil && *in.KeepKnown {
			keepKnown = true
		}
		if in.RedactKnown != nil {
			keepKnown = !*in.RedactKnown
		}
		pkt, err := PartialEvalResidualWithOptions(src, in.Unit, known, PartialEvalOptions{KeepKnown: keepKnown, BaseDir: baseDir})
		if err != nil {
			return mcpErrResult("partial evaluation failed: " + err.Error())
		}
		return mcpJSONResult(pkt)

	case "solve":
		peerSrcArg, peerPathArg := in.PeerSource, in.PeerPath
		if peerSrcArg == "" {
			peerSrcArg = in.Source
		}
		if peerPathArg == "" {
			peerPathArg = in.Path
		}
		peerSrc, _, peerBaseDir, err := s.readSingleSource(peerSrcArg, peerPathArg)
		if err != nil {
			return mcpErrResult("invalid peer source: " + err.Error())
		}
		resData, err := mcpUnwrapJSONString(in.Residual)
		if err != nil {
			return mcpErrResult("invalid residual argument: " + err.Error())
		}
		if len(resData) == 0 {
			return mcpErrResult("provide residual (ResidualPacket JSON or a file path within allowed workspace roots)")
		}
		if resData[0] != '{' {
			canonRes, vErr := s.validateReadPath(string(resData))
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			fileBytes, rErr := os.ReadFile(canonRes)
			if rErr != nil {
				return mcpErrResult(sanitizeMCPError("failed to read residual file", rErr))
			}
			resData = bytes.TrimPrefix(fileBytes, []byte{0xEF, 0xBB, 0xBF})
		}
		var pkt ResidualPacket
		if err := mcpDecodeNumberJSON(resData, &pkt); err != nil {
			return mcpErrResult("failed to parse residual JSON: " + err.Error())
		}
		obj, err := mcpDecodeStringMap(in.Objective)
		if err != nil {
			return mcpErrResult("failed to parse objective: " + err.Error())
		}
		peerKnown, err := mcpDecodeMap(in.Known)
		if err != nil {
			return mcpErrResult("failed to parse known: " + err.Error())
		}
		prio, err := mcpDecodeGates(in.Priority)
		if err != nil {
			return mcpErrResult("failed to parse priority: " + err.Error())
		}
		unit := in.Unit
		if unit == "" {
			unit = in.PeerUnit
		}
		sol, err := SolveResidualA2AWithBaseDir(peerSrc, peerBaseDir, unit, peerKnown, pkt, obj, prio)
		if err != nil {
			return mcpErrResult("A2A solve failed: " + err.Error())
		}
		return mcpJSONResult(sol)

	case "keygen":
		if in.UseKeyring || strings.TrimSpace(in.KeyRef) != "" {
			info, err := s.generateKeyInKeyring(in.KeyRef, in.Label)
			if err != nil {
				return mcpErrResult(err.Error())
			}
			return mcpJSONResult(map[string]any{
				"ok":                true,
				"key_ref":           info.KeyRef,
				"pub_key":           info.PubKeyHex,
				"label":             info.Label,
				"source":            info.Source,
				"stored_in_keyring": true,
			})
		}
		pubHex, privHex, err := GenerateEd25519KeyPair()
		if err != nil {
			return mcpErrResult("key generation failed: " + err.Error())
		}
		return mcpJSONResult(map[string]any{
			"ok":       true,
			"pub_key":  pubHex,
			"priv_key": privHex,
		})

	case "list_keys":
		keys, err := s.listKeyringKeys()
		if err != nil {
			return mcpErrResult(err.Error())
		}
		return mcpJSONResult(map[string]any{
			"ok":    true,
			"count": len(keys),
			"keys":  keys,
		})

	case "delete_key":
		if strings.TrimSpace(in.KeyRef) == "" {
			return mcpErrResult("delete_key requires key_ref")
		}
		if err := s.deleteKeyringKey(in.KeyRef); err != nil {
			return mcpErrResult(err.Error())
		}
		return mcpJSONResult(map[string]any{
			"ok":      true,
			"deleted": strings.TrimSpace(in.KeyRef),
		})

	case "sign_token":
		rawPriv := in.Priv
		if rawPriv == "" {
			rawPriv = in.PrivKey
		}
		priv, err := s.resolveEffectivePrivHex(rawPriv, in.KeyRef)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		if strings.TrimSpace(priv) == "" {
			return mcpErrResult("sign_token requires key_ref (or priv) Ed25519 private key")
		}
		principal := strings.ToLower(strings.TrimSpace(in.Principal))
		if principal == "" {
			principal = strings.ToLower(strings.TrimSpace(in.PrincipalKind))
		}
		// SURF-1 / R12: MCP interface is restricted to agent tokens; human/verifier tokens must be issued via offline CLI.
		if principal == "human" || principal == "verifier" {
			return mcpErrResult("E_MCP_FORBIDDEN_PRINCIPAL: MCP alang_a2a(sign_token) may only issue agent tokens; human / verifier tokens must be issued via offline CLI (alang a2a sign-token)")
		}
		if principal != "agent" {
			return mcpErrResult("principal must be agent (issuing human / verifier tokens via MCP is forbidden)")
		}
		pid := in.ID
		if pid == "" {
			pid = in.PrincipalID
		}
		gates, err := mcpDecodeGates(in.Gates)
		if err != nil {
			return mcpErrResult("failed to parse gates: " + err.Error())
		}
		fencing := in.Fencing
		if fencing == 0 {
			fencing = 1
		}
		ttlSec := int64(DefaultCapabilityTTLSec)
		if in.TTLSec != nil {
			if err := ValidateCapabilityTTLSec(*in.TTLSec); err != nil {
				return mcpErrResult(err.Error())
			}
			ttlSec = *in.TTLSec
		}
		expires := time.Now().Add(time.Duration(ttlSec) * time.Second).UnixMicro()
		tok := CapabilityToken{
			Version:          1,
			PrincipalKind:    principal,
			PrincipalID:      pid,
			AllowedGates:     gates,
			SpecHash:         in.SpecHash,
			FencingToken:     fencing,
			ExpiresUnixMicro: expires,
		}
		signed, err := SignCapabilityToken(tok, priv)
		if err != nil {
			return mcpErrResult("failed to sign CapabilityToken: " + err.Error())
		}
		return mcpJSONResult(signed)

	default:
		return mcpErrResult("unsupported alang_a2a op: " + in.Op + " (supported: partial_eval | solve | keygen | sign_token | list_keys | delete_key)")
	}
}

func (s *mcpServer) runGrammar(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Format string `json:"format"`
		Source string `json:"source"`
		Path   string `json:"path"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	format := strings.ToLower(strings.TrimSpace(in.Format))
	if format == "" {
		format = "gbnf"
	}

	var astPtr *ProgramAst
	if in.Source != "" || in.Path != "" {
		src, sourceName, baseDir, err := s.readSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		astCopy := res.Ast
		astPtr = &astCopy
	}

	grammar, err := ExportConstrainedGrammar(format, astPtr)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	return mcpJSONResult(map[string]any{
		"ok":          true,
		"format":      format,
		"specialized": astPtr != nil,
		"grammar":     grammar,
	})
}

func (s *mcpServer) runComplete(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Prefix string `json:"prefix"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	pv := ValidateAndCompleteALIRPrefix(in.Prefix)
	return mcpJSONResult(pv)
}

func (s *mcpServer) parseProofCerts(raw json.RawMessage) ([]ProofCertificate, error) {
	data, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return nil, err
	}
	if len(data) == 0 {
		return nil, errors.New("provide cert_json (ProofCertificate JSON array, object, or file path within allowed workspace roots)")
	}
	if data[0] != '[' && data[0] != '{' {
		canonCert, vErr := s.validateReadPath(string(data))
		if vErr != nil {
			return nil, vErr
		}
		fileBytes, rErr := os.ReadFile(canonCert)
		if rErr != nil {
			return nil, errors.New(sanitizeMCPError("failed to read certificate file", rErr))
		}
		data = bytes.TrimSpace(bytes.TrimPrefix(fileBytes, []byte{0xEF, 0xBB, 0xBF}))
	}
	if len(data) == 0 {
		return nil, errors.New("certificate content is empty")
	}
	if data[0] == '[' {
		var list []ProofCertificate
		if err := mcpDecodeNumberJSON(data, &list); err != nil {
			return nil, err
		}
		return list, nil
	}
	var wrapper struct {
		Certificates []ProofCertificate `json:"certificates"`
	}
	if err := mcpDecodeNumberJSON(data, &wrapper); err == nil && len(wrapper.Certificates) > 0 {
		return wrapper.Certificates, nil
	}
	var single ProofCertificate
	if err := mcpDecodeNumberJSON(data, &single); err != nil {
		return nil, err
	}
	if single.Unit == "" && single.ModuleHash == "" {
		return nil, errors.New("invalid ProofCertificate JSON")
	}
	return []ProofCertificate{single}, nil
}

func (s *mcpServer) runCert(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Op               string          `json:"op"`
		Source           string          `json:"source"`
		Path             string          `json:"path"`
		Strict           *bool           `json:"strict"`
		KeyRef           string          `json:"key_ref"`
		PrivHex          string          `json:"priv_hex"`
		Priv             string          `json:"priv"`
		CertJSON         json.RawMessage `json:"cert_json"`
		Cert             json.RawMessage `json:"cert"`
		RequireSignature bool            `json:"require_signature"`
		TrustedPubKeys   json.RawMessage `json:"trusted_pub_keys"`
		StrictComplete   *bool           `json:"strict_complete"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	op := strings.ToLower(strings.TrimSpace(in.Op))
	src, sourceName, baseDir, err := s.readSingleSource(in.Source, in.Path)
	if err != nil {
		return mcpErrResult(err.Error())
	}

	switch op {
	case "issue":
		// R15 / SURF-10: defaults to strict mode (Strict=true) covering all rule / memory / transform / flow / protocol / world certificates.
		strict := mcpBoolDefault(in.Strict, true)
		res := Compile(src, CompileOptions{Z3: true, Strict: strict, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, true))
		}
		rawPriv := in.PrivHex
		if rawPriv == "" {
			rawPriv = in.Priv
		}
		priv, err := s.resolveEffectivePrivHex(rawPriv, in.KeyRef)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		certs, notCertified, err := IssueCheckedProofCertificates(res.Ast, res.Proofs, priv)
		if err != nil {
			return mcpErrResult("failed to issue ProofCertificate: " + err.Error())
		}
		rep := map[string]any{
			"ok":           true,
			"file":         sourceName,
			"strict":       strict,
			"count":        len(certs),
			"certificates": certs,
		}
		if len(notCertified) > 0 {
			rep["not_certified"] = notCertified
		}
		return mcpJSONResult(rep)

	case "verify":
		res := Compile(src, CompileOptions{Z3: false, Strict: false, SourceName: sourceName, BaseDir: baseDir})
		if !res.Ok {
			return mcpJSONResult(mcpCheckReport(sourceName, res, false))
		}
		certRaw := in.CertJSON
		if len(bytes.TrimSpace(certRaw)) == 0 {
			certRaw = in.Cert
		}
		certs, err := s.parseProofCerts(certRaw)
		if err != nil {
			return mcpErrResult("failed to parse cert_json: " + err.Error())
		}
		trustedKeys, err := mcpDecodeGates(in.TrustedPubKeys)
		if err != nil {
			return mcpErrResult("failed to parse trusted_pub_keys: " + err.Error())
		}
		strictComplete := in.RequireSignature || len(trustedKeys) > 0
		if in.StrictComplete != nil {
			strictComplete = *in.StrictComplete
		}
		verifyOpts := ProofCertVerifyOptions{
			RequireSignature:      in.RequireSignature,
			TrustedPubKeys:        trustedKeys,
			RequireStrictComplete: strictComplete,
		}
		allOk := len(certs) > 0
		allIntegrityOk := len(certs) > 0
		allSigVerified := len(certs) > 0
		results := make([]map[string]any, 0, len(certs))
		for _, c := range certs {
			integrityOk, sigVerified, vErr := VerifyProofCertificateStatus(c, res.Ast, verifyOpts)
			itemOk := vErr == nil
			if !itemOk {
				allOk = false
			}
			if !integrityOk {
				allIntegrityOk = false
			}
			if !sigVerified {
				allSigVerified = false
			}
			item := map[string]any{
				"unit":               c.Unit,
				"kind":               c.Kind,
				"farkas_proofs":      len(c.FarkasProofs),
				"ok":                 itemOk,
				"integrity_ok":       integrityOk,
				"signature_verified": sigVerified,
			}
			if vErr != nil {
				item["error"] = vErr.Error()
			}
			results = append(results, item)
		}
		return mcpJSONResult(map[string]any{
			"ok":                 allOk,
			"integrity_ok":       allIntegrityOk,
			"signature_verified": allSigVerified,
			"file":               sourceName,
			"verified":           len(certs),
			"results":            results,
		})

	default:
		return mcpErrResult("unsupported alang_cert op: " + in.Op + " (supported: issue | verify)")
	}
}

func (s *mcpServer) runCAS(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Op              string          `json:"op"`
		StoreDir        string          `json:"store_dir"`
		Compact         bool            `json:"compact"`
		Unit            string          `json:"unit"`
		Diff            bool            `json:"diff"`
		Source          string          `json:"source"`
		Path            string          `json:"path"`
		HumanAuthorized bool            `json:"human_authorized"`
		CapToken        json.RawMessage `json:"cap_token"`
		Author          string          `json:"author"`
		KeyRef          string          `json:"key_ref"`
		PrivHex         string          `json:"priv_hex"`
		Index           *int            `json:"index"`
		ProofJSON       json.RawMessage `json:"proof_json"`
		Proof           json.RawMessage `json:"proof"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}
	op := strings.ReplaceAll(strings.ToLower(strings.TrimSpace(in.Op)), "-", "_")

	if op == "init_trust" {
		// SURF-1 / R12: trust root initialization and rotation are offline human-only local CLI operations.
		return mcpErrResult("E_MCP_FORBIDDEN_OP: trust root initialization (init_trust) is an offline human operation and is forbidden via MCP; run `alang cas init-trust --pub <64-hex>` locally in a terminal")
	}

	storeDir := strings.TrimSpace(in.StoreDir)
	if storeDir == "" {
		storeDir = ".alang-cas"
	}

	switch op {
	case "status":
		canonStore, vErr := s.validateReadPath(storeDir)
		if vErr != nil {
			return mcpErrResult(vErr.Error())
		}
		store, err := OpenCASStoreReadOnly(canonStore)
		if err != nil {
			return mcpErrResult(sanitizeMCPError("failed to read CAS store", err))
		}
		if in.Compact {
			txt, err := store.CompactStatus()
			if err != nil {
				return mcpErrResult(sanitizeMCPError("failed to read compact CAS status", err))
			}
			return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: txt}}}
		}
		st, err := store.Status()
		if err != nil {
			return mcpErrResult(sanitizeMCPError("failed to read CAS status", err))
		}
		return mcpJSONResult(st)

	case "history":
		canonStore, vErr := s.validateReadPath(storeDir)
		if vErr != nil {
			return mcpErrResult(vErr.Error())
		}
		store, err := OpenCASStoreReadOnly(canonStore)
		if err != nil {
			return mcpErrResult(sanitizeMCPError("failed to read CAS store", err))
		}
		rep, err := store.HistoryDiff(strings.TrimSpace(in.Unit))
		if err != nil {
			return mcpErrResult(sanitizeMCPError("failed to read CAS history", err))
		}
		if in.Compact {
			return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: FormatHistoryCompact(rep)}}}
		}
		return mcpJSONResult(rep)

	case "commit":
		canonStore, vErr := s.validateWritePath(storeDir)
		if vErr != nil {
			return mcpErrResult(vErr.Error())
		}
		src, _, baseDir, err := s.readSingleSource(in.Source, in.Path)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		store, err := OpenCASStore(canonStore)
		if err != nil {
			return mcpErrResult(sanitizeMCPError("failed to open CAS store", err))
		}
		var capTok *CapabilityToken
		if len(bytes.TrimSpace(in.CapToken)) > 0 && !bytes.Equal(bytes.TrimSpace(in.CapToken), []byte("null")) {
			tb, err := mcpUnwrapJSONString(in.CapToken)
			if err != nil {
				return mcpErrResult("failed to parse cap_token: " + err.Error())
			}
			var parsed CapabilityToken
			if err := json.Unmarshal(bytes.TrimPrefix(tb, []byte{0xEF, 0xBB, 0xBF}), &parsed); err != nil {
				return mcpErrResult("invalid cap_token JSON format: " + err.Error())
			}
			capTok = &parsed
		}
		privHex, err := s.resolveEffectivePrivHex(in.PrivHex, in.KeyRef)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		receipt, err := store.CommitModuleWithAuth(src, baseDir, in.HumanAuthorized, capTok, in.Author, privHex)
		if err != nil {
			return mcpErrResult(sanitizeMCPError("CAS commit failed", err))
		}
		return mcpJSONResult(receipt)

	case "audit":
		canonStore, vErr := s.validateReadPath(storeDir)
		if vErr != nil {
			return mcpErrResult(vErr.Error())
		}
		store, err := OpenCASStoreReadOnly(canonStore)
		if err != nil {
			return mcpErrResult(sanitizeMCPError("failed to read CAS store", err))
		}
		if in.Diff {
			rep, err := store.HistoryDiff(strings.TrimSpace(in.Unit))
			if err != nil {
				return mcpErrResult(sanitizeMCPError("failed to generate diff audit", err))
			}
			if in.Compact {
				return mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: FormatHistoryCompact(rep)}}}
			}
			return mcpJSONResult(rep)
		}
		if in.Index != nil {
			proof, err := store.GenerateInclusionProof(*in.Index)
			if err != nil {
				return mcpErrResult(sanitizeMCPError("failed to generate Merkle inclusion proof", err))
			}
			return mcpJSONResult(map[string]any{
				"ok":              true,
				"merkle_root":     proof.RootHash,
				"tree_size":       proof.TreeSize,
				"inclusion_proof": proof,
			})
		}
		leaves := store.ListAuditLeaves()
		return mcpJSONResult(map[string]any{
			"ok":          true,
			"merkle_root": store.ComputeMerkleRoot(),
			"tree_size":   len(leaves),
			"leaves":      leaves,
		})

	case "verify_proof":
		proofRaw := in.ProofJSON
		if len(bytes.TrimSpace(proofRaw)) == 0 {
			proofRaw = in.Proof
		}
		data, err := mcpUnwrapJSONString(proofRaw)
		if err != nil {
			return mcpErrResult("failed to parse proof_json: " + err.Error())
		}
		if len(data) == 0 {
			return mcpErrResult("cas verify_proof requires proof_json")
		}
		if data[0] != '{' {
			canonProof, vErr := s.validateReadPath(string(data))
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			fileBytes, rErr := os.ReadFile(canonProof)
			if rErr != nil {
				return mcpErrResult(sanitizeMCPError("failed to read proof file", rErr))
			}
			data = bytes.TrimSpace(bytes.TrimPrefix(fileBytes, []byte{0xEF, 0xBB, 0xBF}))
		}
		var proof MerkleInclusionProof
		var wrapper struct {
			InclusionProof *MerkleInclusionProof `json:"inclusion_proof"`
		}
		if err := json.Unmarshal(data, &wrapper); err == nil && wrapper.InclusionProof != nil {
			proof = *wrapper.InclusionProof
		} else if err := json.Unmarshal(data, &proof); err != nil {
			return mcpErrResult("invalid proof_json format: " + err.Error())
		}
		valid := VerifyMerkleInclusion(proof)
		return mcpJSONResult(map[string]any{
			"ok":         valid,
			"leaf_index": proof.LeafIndex,
			"tree_size":  proof.TreeSize,
			"root_hash":  proof.RootHash,
		})

	default:
		return mcpErrResult("unsupported alang_cas op: " + in.Op + " (supported: status | history | commit | audit | verify_proof)")
	}
}

func mcpDecodeAny(raw json.RawMessage) (any, bool, error) {
	data, err := mcpUnwrapJSONString(raw)
	if err != nil {
		return nil, false, err
	}
	if len(data) == 0 {
		return nil, false, nil
	}
	var val any
	if err := mcpDecodeNumberJSON(data, &val); err != nil {
		return nil, false, err
	}
	return val, true, nil
}

func mcpBusFormatResponse(statusCode int, respBytes []byte) mcpCallResult {
	trimmed := bytes.TrimSpace(respBytes)
	if len(trimmed) > 0 && (trimmed[0] == '{' || trimmed[0] == '[') {
		var parsed any
		if err := mcpDecodeNumberJSON(trimmed, &parsed); err == nil {
			if m, ok := parsed.(map[string]any); ok && statusCode >= 400 {
				if _, hasOk := m["ok"]; !hasOk {
					m["ok"] = false
				}
				m["http_status"] = statusCode
				return mcpJSONResult(m)
			}
			return mcpJSONResult(parsed)
		}
	}
	if statusCode >= 400 {
		snippet := strings.TrimSpace(strings.ReplaceAll(strings.ReplaceAll(string(trimmed), "\r", " "), "\n", " "))
		if len(snippet) > 256 {
			snippet = snippet[:256] + "..."
		}
		return mcpErrResult(fmt.Sprintf("A2A Bus returned HTTP %d: %s", statusCode, snippet))
	}
	return mcpJSONResult(map[string]any{
		"ok":          true,
		"http_status": statusCode,
		"body":        string(trimmed),
	})
}

func mcpBusHTTPRaw(method string, baseURL *url.URL, pathAndQuery string, reqBody any, timeout time.Duration) (int, []byte, error) {
	var bodyReader io.Reader
	if reqBody != nil {
		var buf bytes.Buffer
		enc := json.NewEncoder(&buf)
		enc.SetEscapeHTML(false)
		if err := enc.Encode(reqBody); err != nil {
			return 0, nil, fmt.Errorf("failed to marshal request: %w", err)
		}
		bodyReader = &buf
	}
	fullURL := baseURL.String() + pathAndQuery
	req, err := http.NewRequest(method, fullURL, bodyReader)
	if err != nil {
		return 0, nil, err
	}
	if reqBody != nil {
		req.Header.Set("Content-Type", "application/json")
	}
	req.Header.Set("Accept", "application/json")
	if tok := strings.TrimSpace(os.Getenv("ALANG_DAEMON_TOKEN")); tok != "" && ShouldSendDaemonToken(baseURL) {
		req.Header.Set("Authorization", "Bearer "+tok)
	}
	client := &http.Client{
		Timeout: timeout,
		CheckRedirect: func(_ *http.Request, _ []*http.Request) error {
			return http.ErrUseLastResponse
		},
	}
	resp, err := client.Do(req)
	if err != nil {
		return 0, nil, err
	}
	defer resp.Body.Close()
	respBytes, err := io.ReadAll(io.LimitReader(resp.Body, 32*1024*1024))
	if err != nil {
		return resp.StatusCode, nil, err
	}
	return resp.StatusCode, respBytes, nil
}

func mcpBusRawDispatch(parsedServer *url.URL, storeDir, method, pathAndQuery string, reqBody any, waitMs int, timeout time.Duration) (int, []byte, error) {
	if parsedServer == nil {
		return ExecuteLocalBus(storeDir, method, pathAndQuery, reqBody, waitMs)
	}
	return mcpBusHTTPRaw(method, parsedServer, pathAndQuery, reqBody, timeout)
}

func mcpBusDispatch(server, storeDir, method, pathAndQuery string, reqBody any, waitMs int, timeout time.Duration) mcpCallResult {
	if server == "" {
		status, raw, err := ExecuteLocalBus(storeDir, method, pathAndQuery, reqBody, waitMs)
		if err != nil {
			return mcpErrResult(sanitizeMCPError("failed to execute local serverless A2A Bus", err))
		}
		return mcpBusFormatResponse(status, raw)
	}
	parsedServer, err := ValidateBusServerURL(server)
	if err != nil {
		return mcpErrResult(err.Error())
	}
	return mcpBusHTTP(method, parsedServer, pathAndQuery, reqBody, timeout)
}

func mcpBusHTTP(method string, baseURL *url.URL, pathAndQuery string, reqBody any, timeout time.Duration) mcpCallResult {
	statusCode, respBytes, err := mcpBusHTTPRaw(method, baseURL, pathAndQuery, reqBody, timeout)
	if err != nil {
		return mcpErrResult(sanitizeMCPError("failed to call A2A Bus", err))
	}
	return mcpBusFormatResponse(statusCode, respBytes)
}

func (s *mcpServer) runBus(rawArgs json.RawMessage) mcpCallResult {
	var in struct {
		Op                string          `json:"op"`
		Server            string          `json:"server"`
		StoreDir          string          `json:"store_dir"`
		SessionID         string          `json:"session_id"`
		File              string          `json:"file"`
		Path              string          `json:"path"`
		Source            string          `json:"source"`
		BaseDir           string          `json:"base_dir"`
		ProtocolName      string          `json:"protocol_name"`
		RequireSignedAL2A bool            `json:"require_signed_al2a"`
		BindCASMemory     bool            `json:"bind_cas_memory"`
		BindCASUnits      json.RawMessage `json:"bind_cas_units"`
		RolePubKeys       json.RawMessage `json:"role_pub_keys"`
		RoleKeyRefs       json.RawMessage `json:"role_key_refs"`
		Role              string          `json:"role"`
		KeyRef            string          `json:"key_ref"`
		PubKeyHex         string          `json:"pub_key_hex"`
		PrivKeyHex        string          `json:"priv_key_hex"`
		PopSigHex         string          `json:"pop_sig_hex"`
		StepID            string          `json:"step_id"`
		Branch            string          `json:"branch"`
		Performative      string          `json:"performative"`
		Payload           json.RawMessage `json:"payload"`
		Residual          json.RawMessage `json:"residual"`
		RedactKnown       *bool           `json:"redact_known"`
		KeepKnown         *bool           `json:"keep_known"`
		FarkasProof       json.RawMessage `json:"farkas_proof"`
		RuleInputs        json.RawMessage `json:"rule_inputs"`
		FencingToken      uint64          `json:"fencing_token"`
		TurnCounter       uint16          `json:"turn_counter"`
		ProtocolHash      string          `json:"protocol_hash"`
		Kind              *uint16         `json:"kind"`
		SinceSeq          int             `json:"since_seq"`
		WaitMs            int             `json:"wait_ms"`
	}
	if len(rawArgs) > 0 {
		if err := json.Unmarshal(rawArgs, &in); err != nil {
			return mcpErrResult("failed to parse arguments: " + err.Error())
		}
	}

	server := strings.TrimSpace(in.Server)
	var parsedServer *url.URL
	if server != "" {
		u, err := ValidateBusServerURL(server)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		parsedServer = u
		server = u.String()
	}
	storeDir := strings.TrimSpace(in.StoreDir)
	if server == "" && storeDir == "" {
		storeDir = ".alang-cas"
	}
	op := strings.ToLower(strings.TrimSpace(in.Op))

	switch op {
	case "open":
		if server == "" {
			canonStore, vErr := s.validateWritePath(storeDir)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			storeDir = canonStore
		}
		filePath := strings.TrimSpace(in.File)
		if filePath == "" {
			filePath = strings.TrimSpace(in.Path)
		}
		src := in.Source
		baseDir := strings.TrimSpace(in.BaseDir)
		if strings.TrimSpace(src) == "" {
			if filePath == "" {
				return mcpErrResult("bus open requires source or file")
			}
			canonFile, vErr := s.validateReadPath(filePath)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			loaded, err := mcpReadSpecFile(canonFile)
			if err != nil {
				return mcpErrResult(err.Error())
			}
			src = loaded
			if baseDir == "" && (parsedServer == nil || IsLoopbackHost(parsedServer.Host)) {
				baseDir = filepath.Dir(canonFile)
			}
		}
		if baseDir != "" && (parsedServer == nil || IsLoopbackHost(parsedServer.Host)) {
			canonBase, vErr := s.validateReadPath(baseDir)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			baseDir = canonBase
		}
		if parsedServer != nil && !IsLoopbackHost(parsedServer.Host) {
			// Never leak local absolute base_dir to non-local remote servers (R2-SURF-8).
			baseDir = ""
		}
		rolePubKeys, err := mcpDecodeStringMap(in.RolePubKeys)
		if err != nil {
			return mcpErrResult("failed to parse role_pub_keys: " + err.Error())
		}
		roleKeyRefs, err := mcpDecodeStringMap(in.RoleKeyRefs)
		if err != nil {
			return mcpErrResult("failed to parse role_key_refs: " + err.Error())
		}
		if len(roleKeyRefs) > 0 {
			if rolePubKeys == nil {
				rolePubKeys = make(map[string]string, len(roleKeyRefs))
			}
			for rName, kRef := range roleKeyRefs {
				resolvedPub, rErr := s.resolveKeyRefPubHex(kRef)
				if rErr != nil {
					return mcpErrResult(rErr.Error())
				}
				if existingPub, hasExisting := rolePubKeys[rName]; hasExisting && !strings.EqualFold(strings.TrimSpace(existingPub), resolvedPub) {
					return mcpErrResult(fmt.Sprintf("E_AMBIGUOUS_KEY_SOURCE: role %q specifies conflicting role_pub_keys and role_key_refs", rName))
				}
				rolePubKeys[rName] = resolvedPub
			}
		}
		bindCASUnits, err := mcpDecodeGates(in.BindCASUnits)
		if err != nil {
			return mcpErrResult("failed to parse bind_cas_units: " + err.Error())
		}
		reqBody := map[string]any{
			"source":              src,
			"base_dir":            baseDir,
			"protocol_name":       strings.TrimSpace(in.ProtocolName),
			"require_signed_al2a": in.RequireSignedAL2A,
		}
		if in.BindCASMemory || len(bindCASUnits) > 0 {
			reqBody["bind_cas_memory"] = true
			if len(bindCASUnits) > 0 {
				reqBody["bind_cas_units"] = bindCASUnits
			}
		}
		if len(rolePubKeys) > 0 {
			reqBody["role_pub_keys"] = rolePubKeys
		}
		return mcpBusDispatch(server, storeDir, http.MethodPost, "/v1/a2a/session/open", reqBody, 0, 30*time.Second)

	case "join":
		if server == "" {
			canonStore, vErr := s.validateWritePath(storeDir)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			storeDir = canonStore
		}
		sessID := strings.TrimSpace(in.SessionID)
		role := strings.TrimSpace(in.Role)
		pubHex := strings.TrimSpace(in.PubKeyHex)
		privHex, err := s.resolveEffectivePrivHex(in.PrivKeyHex, in.KeyRef)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		popSigHex := strings.TrimSpace(in.PopSigHex)
		if privHex != "" {
			privBytes, err := hex.DecodeString(privHex)
			if err != nil || len(privBytes) != ed25519.PrivateKeySize {
				return mcpErrResult("priv_key_hex must be a 128-hex (64-byte) Ed25519 private key")
			}
			derivedPub, autoPop := mcpSignJoinPoP(sessID, role, ed25519.PrivateKey(privBytes))
			if pubHex == "" {
				pubHex = derivedPub
			} else if !strings.EqualFold(pubHex, derivedPub) {
				return mcpErrResult("pub_key_hex does not match the public key derived from key_ref/priv_key_hex")
			}
			if popSigHex == "" {
				popSigHex = autoPop
			}
		}
		if sessID == "" || role == "" || pubHex == "" {
			return mcpErrResult("bus join requires session_id, role, and pub_key_hex (or key_ref / priv_key_hex)")
		}
		reqBody := map[string]any{
			"session_id":  sessID,
			"role":        role,
			"pub_key_hex": pubHex,
		}
		if popSigHex != "" {
			reqBody["pop_sig_hex"] = popSigHex
		}
		return mcpBusDispatch(server, storeDir, http.MethodPost, "/v1/a2a/session/join", reqBody, 0, 30*time.Second)

	case "send":
		if server == "" {
			canonStore, vErr := s.validateWritePath(storeDir)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			storeDir = canonStore
		}
		sessID := strings.TrimSpace(in.SessionID)
		role := strings.TrimSpace(in.Role)
		if sessID == "" || role == "" {
			return mcpErrResult("bus send requires session_id and role")
		}
		payloadVal, hasPayload, err := mcpDecodeAny(in.Payload)
		if err != nil {
			return mcpErrResult("failed to parse payload: " + err.Error())
		}
		residualVal, hasResidual, err := mcpDecodeAny(in.Residual)
		if err != nil {
			return mcpErrResult("failed to parse residual: " + err.Error())
		}
		keepKnown := false
		if in.KeepKnown != nil && *in.KeepKnown {
			keepKnown = true
		}
		if in.RedactKnown != nil {
			keepKnown = !*in.RedactKnown
		}
		if hasResidual && !keepKnown {
			residualVal = SanitizeResidualKnownAny(residualVal)
		}
		farkasVal, hasFarkas, err := mcpDecodeAny(in.FarkasProof)
		if err != nil {
			return mcpErrResult("failed to parse farkas_proof: " + err.Error())
		}
		ruleInputsVal, err := mcpDecodeRuleInputs(in.RuleInputs)
		if err != nil {
			return mcpErrResult("failed to parse rule_inputs: " + err.Error())
		}
		hasRuleInputs := len(ruleInputsVal) > 0

		reqBody := map[string]any{
			"session_id": sessID,
			"role":       role,
		}
		if s := strings.TrimSpace(in.StepID); s != "" {
			reqBody["step_id"] = s
		}
		if b := strings.TrimSpace(in.Branch); b != "" {
			reqBody["branch"] = b
		}
		perf := strings.TrimSpace(in.Performative)
		if perf != "" {
			reqBody["performative"] = perf
		}
		if hasPayload {
			reqBody["payload"] = payloadVal
		}
		if hasResidual {
			reqBody["residual"] = residualVal
		}
		if hasFarkas {
			reqBody["farkas_proof"] = farkasVal
		}
		if hasRuleInputs {
			reqBody["rule_inputs"] = ruleInputsVal
		}

		privHex, err := s.resolveEffectivePrivHex(in.PrivKeyHex, in.KeyRef)
		if err != nil {
			return mcpErrResult(err.Error())
		}
		if privHex != "" {
			privBytes, err := hex.DecodeString(privHex)
			if err != nil || len(privBytes) != ed25519.PrivateKeySize {
				return mcpErrResult("priv_key_hex must be a 128-hex (64-byte) Ed25519 private key")
			}
			fencing := in.FencingToken
			hasExplicitFencing := fencing > 0
			if !hasExplicitFencing {
				fencing = 1
			}
			protoHashHex := strings.TrimSpace(in.ProtocolHash)
			turnCounter := in.TurnCounter
			hasExplicitTurn := turnCounter > 0

			// Auto-fill omitted protocol_hash, fencing_token, turn_counter, and state_id from inbox only for local store_dir or trusted loopback buses;
			// for non-loopback remote servers, leave turn_counter as 0 when omitted to prevent E_TURN_MISMATCH from turn 2 onward and prevent remote header tampering.
			isTrustedBus := parsedServer == nil || IsLoopbackHost(parsedServer.Host)
			var stateID uint16
			var deadlineMicros uint32
			usedInboxState := false
			needInboxAutoFill := protoHashHex == "" || !hasExplicitFencing || !hasExplicitTurn
			if isTrustedBus && sessID != "" && needInboxAutoFill {
				q := "/v1/a2a/session/inbox?session_id=" + url.QueryEscape(sessID) + "&since_seq=0"
				if stCode, stBytes, stErr := mcpBusRawDispatch(parsedServer, storeDir, http.MethodGet, q, nil, 0, 10*time.Second); stErr == nil && stCode < 400 {
					var snap struct {
						ProtocolHash      string            `json:"protocol_hash"`
						NextFencingByRole map[string]uint64 `json:"next_fencing_by_role"`
						State             *struct {
							TurnCount         int      `json:"turn_count"`
							DeadlineUnixMicro int64    `json:"deadline_unix_micro"`
							History           []string `json:"history"`
						} `json:"state"`
						Messages []struct {
							FromRole         string `json:"from_role"`
							VerifiedEnvelope *struct {
								FencingToken uint64 `json:"fencing_token"`
								ProtocolHash string `json:"protocol_hash"`
							} `json:"verified_envelope"`
						} `json:"messages"`
					}
					if json.Unmarshal(stBytes, &snap) == nil {
						if protoHashHex == "" {
							if strings.TrimSpace(snap.ProtocolHash) != "" {
								protoHashHex = strings.TrimSpace(snap.ProtocolHash)
							} else {
								for i := len(snap.Messages) - 1; i >= 0; i-- {
									if snap.Messages[i].VerifiedEnvelope != nil && strings.TrimSpace(snap.Messages[i].VerifiedEnvelope.ProtocolHash) != "" {
										protoHashHex = strings.TrimSpace(snap.Messages[i].VerifiedEnvelope.ProtocolHash)
										break
									}
								}
							}
						}
						if !hasExplicitFencing {
							if nf, ok := snap.NextFencingByRole[role]; ok && nf > 0 {
								fencing = nf
							} else {
								var maxRoleFencing uint64
								for _, m := range snap.Messages {
									if m.FromRole == role && m.VerifiedEnvelope != nil && m.VerifiedEnvelope.FencingToken > maxRoleFencing {
										maxRoleFencing = m.VerifiedEnvelope.FencingToken
									}
								}
								if maxRoleFencing > 0 {
									fencing = maxRoleFencing + 1
								}
							}
						}
						if snap.State != nil {
							if len(snap.State.History) >= 0 && len(snap.State.History) <= math.MaxUint16 &&
								snap.State.TurnCount >= 0 && snap.State.TurnCount+1 <= math.MaxUint16 {
								stateID = uint16(len(snap.State.History))
								if !hasExplicitTurn {
									turnCounter = uint16(snap.State.TurnCount + 1)
								}
								usedInboxState = true
							}
							if snap.State.DeadlineUnixMicro > 0 {
								rem := snap.State.DeadlineUnixMicro - time.Now().UnixMicro()
								if rem < 0 {
									rem = 0
								}
								if rem > math.MaxUint32 {
									rem = math.MaxUint32
								}
								deadlineMicros = uint32(rem)
							}
						}
					}
				}
				if protoHashHex == "" {
					tq := "/v1/a2a/session/transcript?session_id=" + url.QueryEscape(sessID)
					if trCode, trBytes, trErr := mcpBusRawDispatch(parsedServer, storeDir, http.MethodGet, tq, nil, 0, 10*time.Second); trErr == nil && trCode < 400 {
						var trSnap struct {
							ProtocolHash string `json:"protocol_hash"`
						}
						if json.Unmarshal(trBytes, &trSnap) == nil && strings.TrimSpace(trSnap.ProtocolHash) != "" {
							protoHashHex = strings.TrimSpace(trSnap.ProtocolHash)
						}
					}
				}
			}

			var protoHash [32]byte
			if protoHashHex != "" {
				hb, err := hex.DecodeString(protoHashHex)
				if err != nil || len(hb) != 32 {
					return mcpErrResult("protocol_hash must be a 64-hex (32-byte) SHA-256")
				}
				copy(protoHash[:], hb)
			}
			kind := uint16(0)
			if hasResidual {
				kind = 1
			}
			if in.Kind != nil {
				if *in.Kind > 3 {
					return mcpErrResult("kind must be in 0..3")
				}
				kind = *in.Kind
			}
			if !usedInboxState {
				stateID = kind
			}
			bundle := map[string]any{
				"_al2a_bundle":         true,
				"session_id":           sessID,
				"payload_kind":         kind,
				"timestamp_unix_micro": uint64(time.Now().UnixMicro()),
			}
			if hasPayload {
				bundle["payload"] = payloadVal
			}
			if hasResidual {
				bundle["residual"] = residualVal
			}
			if hasFarkas {
				bundle["farkas_proof"] = farkasVal
			}
			if hasRuleInputs {
				bundle["rule_inputs"] = ruleInputsVal
			}
			if perf != "" {
				bundle["performative"] = perf
			}
			if b := strings.TrimSpace(in.Branch); b != "" {
				bundle["branch"] = b
			}
			if s := strings.TrimSpace(in.StepID); s != "" {
				bundle["step_id"] = s
			}
			var bundleBuf bytes.Buffer
			bEnc := json.NewEncoder(&bundleBuf)
			bEnc.SetEscapeHTML(false)
			if err := bEnc.Encode(bundle); err != nil {
				return mcpErrResult("failed to marshal AL2A bundle: " + err.Error())
			}
			env := A2AEnvelope{
				FencingToken:   fencing,
				ProtocolHash:   protoHash,
				StateID:        stateID,
				TurnCounter:    turnCounter,
				DeadlineMicros: deadlineMicros,
				AncestryMask:   ExtractJSONAncestryMask(payloadVal),
				SessionHash:    ComputeSessionHash16(sessID),
				Payload:        bytes.TrimSpace(bundleBuf.Bytes()),
			}
			wire, err := EncodeA2AEnvelope(env, ed25519.PrivateKey(privBytes))
			if err != nil {
				return mcpErrResult("failed to sign AL2A envelope: " + err.Error())
			}
			reqBody["al2a_wire_base64"] = base64.StdEncoding.EncodeToString(wire)
		}

		return mcpBusDispatch(server, storeDir, http.MethodPost, "/v1/a2a/session/step", reqBody, 0, 45*time.Second)

	case "inbox":
		if server == "" {
			canonStore, vErr := s.validateReadPath(storeDir)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			storeDir = canonStore
			if _, stErr := os.Stat(storeDir); os.IsNotExist(stErr) {
				return mcpJSONResult(map[string]any{"ok": false, "error": "session_not_found", "http_status": 404})
			}
		}
		sessID := strings.TrimSpace(in.SessionID)
		if sessID == "" {
			return mcpErrResult("bus inbox requires session_id")
		}
		q := url.Values{}
		q.Set("session_id", sessID)
		if role := strings.TrimSpace(in.Role); role != "" {
			q.Set("role", role)
		}
		if in.SinceSeq > 0 {
			q.Set("since_seq", strconv.Itoa(in.SinceSeq))
		}
		waitMs := in.WaitMs
		if waitMs < 0 {
			waitMs = 0
		}
		if waitMs > maxBusWaitMs {
			waitMs = maxBusWaitMs
		}
		timeout := 45 * time.Second
		if waitMs > 0 {
			q.Set("wait_ms", strconv.Itoa(waitMs))
			t := time.Duration(waitMs)*time.Millisecond + 15*time.Second
			if t > timeout {
				timeout = t
			}
		}
		return mcpBusDispatch(server, storeDir, http.MethodGet, "/v1/a2a/session/inbox?"+q.Encode(), nil, waitMs, timeout)

	case "transcript":
		if server == "" {
			canonStore, vErr := s.validateReadPath(storeDir)
			if vErr != nil {
				return mcpErrResult(vErr.Error())
			}
			storeDir = canonStore
			if _, stErr := os.Stat(storeDir); os.IsNotExist(stErr) {
				return mcpJSONResult(map[string]any{"ok": false, "error": "session_not_found", "http_status": 404})
			}
		}
		sessID := strings.TrimSpace(in.SessionID)
		if sessID == "" {
			return mcpErrResult("bus transcript requires session_id")
		}
		q := url.Values{}
		q.Set("session_id", sessID)
		return mcpBusDispatch(server, storeDir, http.MethodGet, "/v1/a2a/session/transcript?"+q.Encode(), nil, 0, 30*time.Second)

	default:
		return mcpErrResult("unsupported alang_bus op: " + in.Op + " (supported: open | join | send | inbox | transcript)")
	}
}

// readMCPBoundedLine reads a single JSON-RPC message line with a strict size cap to prevent OOM on unbounded newline-free input (SURF-7).
func readMCPBoundedLine(br *bufio.Reader, maxBytes int) (line string, tooLarge bool, err error) {
	var buf []byte
	for {
		frag, rErr := br.ReadSlice('\n')
		if !tooLarge {
			if len(buf)+len(frag) > maxBytes {
				tooLarge = true
				buf = nil // Immediately release accumulated buffer and drain remaining bytes on this line.
			} else {
				buf = append(buf, frag...)
			}
		}
		if rErr == nil {
			if tooLarge {
				return "", true, nil
			}
			return string(buf), false, nil
		}
		if errors.Is(rErr, bufio.ErrBufferFull) {
			continue
		}
		if tooLarge {
			return "", true, rErr
		}
		return string(buf), false, rErr
	}
}

// ServeMCP runs the zero-dependency standard MCP stdio JSON-RPC 2.0 server over stdin/stdout.
func ServeMCP(in io.Reader, out io.Writer, version string) error {
	return ServeMCPWithOptions(in, out, version, MCPServerOptions{})
}

// ServeMCPWithOptions runs the standard MCP stdio JSON-RPC 2.0 server with the specified multi-root workspace isolation and write-permission options (R12).
func ServeMCPWithOptions(in io.Reader, out io.Writer, version string, opts MCPServerOptions) error {
	srv := newMCPServer(version, opts)
	if srv.keyringInitErr != nil {
		return srv.keyringInitErr
	}
	reader := bufio.NewReader(in)
	for {
		line, tooLarge, err := readMCPBoundedLine(reader, maxMCPLineBytes)
		if err != nil && !errors.Is(err, io.EOF) {
			return err
		}
		if tooLarge {
			if wErr := mcpWriteLine(out, rpcResponse{
				JSONRPC: "2.0",
				ID:      json.RawMessage("null"),
				Error:   &rpcError{Code: -32600, Message: fmt.Sprintf("Request exceeds maximum allowed size (%d bytes)", maxMCPLineBytes)},
			}); wErr != nil {
				return wErr
			}
		} else {
			trimmed := strings.TrimSpace(line)
			if trimmed != "" {
				if hErr := srv.handleMessage(trimmed, out); hErr != nil {
					return hErr
				}
			}
		}
		if errors.Is(err, io.EOF) {
			return nil
		}
	}
}

func (s *mcpServer) requestClientRoots(out io.Writer) error {
	s.rootsReqSeq++
	reqID := fmt.Sprintf("alang-roots-%d", s.rootsReqSeq)
	s.pendingRootsReqID = reqID
	return mcpWriteJSONLine(out, rpcServerRequest{
		JSONRPC: "2.0",
		ID:      reqID,
		Method:  "roots/list",
	})
}

func (s *mcpServer) handleMessage(raw string, out io.Writer) (retErr error) {
	trimmedBytes := bytes.TrimSpace([]byte(raw))
	if len(trimmedBytes) > 0 && trimmedBytes[0] != '{' {
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      json.RawMessage("null"),
			Error:   &rpcError{Code: -32600, Message: "Invalid JSON-RPC request: expected JSON object"},
		})
	}
	var req rpcRequest
	if err := json.Unmarshal(trimmedBytes, &req); err != nil {
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      json.RawMessage("null"),
			Error:   &rpcError{Code: -32700, Message: "JSON parse error: " + err.Error()},
		})
	}

	// Handle client responses (e.g. response to a server-initiated roots/list request).
	if req.Method == "" && len(req.ID) > 0 {
		var idStr string
		if json.Unmarshal(req.ID, &idStr) != nil {
			idStr = strings.TrimSpace(string(req.ID))
		}
		if s.pendingRootsReqID != "" && idStr == s.pendingRootsReqID {
			s.pendingRootsReqID = ""
			if req.Error == nil && len(req.Result) > 0 {
				var rootsRes struct {
					Roots []struct {
						URI  string `json:"uri"`
						Name string `json:"name"`
					} `json:"roots"`
				}
				if json.Unmarshal(req.Result, &rootsRes) == nil {
					var parsed []string
					for _, r := range rootsRes.Roots {
						if p, ok := mcpFileURIToPath(r.URI); ok {
							parsed = mcpAddCanonicalRoot(parsed, p)
						}
					}
					s.dynamicRoots = parsed
					s.hasDynamicRoots = true
				}
			}
		}
		return nil
	}

	// JSON-RPC notifications (no id) must not emit an rpcResponse; if the client supports MCP roots/list, proactively query dynamic roots.
	if len(req.ID) == 0 {
		switch req.Method {
		case "notifications/initialized":
			if s.clientSupportsRoots && len(s.explicitRoots) == 0 {
				return s.requestClientRoots(out)
			}
		case "notifications/roots/list_changed":
			if len(s.explicitRoots) == 0 {
				return s.requestClientRoots(out)
			}
		}
		return nil
	}

	// R2-SURF-6: outermost panic recovery ensures a single malformed tool call never crashes the MCP server process.
	defer func() {
		if r := recover(); r != nil {
			retErr = mcpWriteLine(out, rpcResponse{
				JSONRPC: "2.0",
				ID:      req.ID,
				Error:   &rpcError{Code: -32603, Message: fmt.Sprintf("Internal error: %v", r)},
			})
		}
	}()

	switch req.Method {
	case "initialize":
		var p struct {
			ProtocolVersion string `json:"protocolVersion"`
			Capabilities    struct {
				Roots json.RawMessage `json:"roots"`
			} `json:"capabilities"`
		}
		_ = json.Unmarshal(req.Params, &p)
		rootsCap := bytes.TrimSpace(p.Capabilities.Roots)
		if len(rootsCap) > 0 && !bytes.Equal(rootsCap, []byte("null")) && !bytes.Equal(rootsCap, []byte("false")) {
			s.clientSupportsRoots = true
		}
		pv := p.ProtocolVersion
		if pv == "" {
			pv = "2024-11-05"
		}
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      req.ID,
			Result: map[string]any{
				"protocolVersion": pv,
				"capabilities": map[string]any{
					"tools": map[string]any{},
				},
				"serverInfo": map[string]any{
					"name":    "alang",
					"version": s.version,
				},
			},
		})

	case "ping":
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      req.ID,
			Result:  map[string]any{},
		})

	case "tools/list":
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      req.ID,
			Result: map[string]any{
				"tools": mcpToolDefs(),
			},
		})

	case "tools/call":
		var call struct {
			Name      string          `json:"name"`
			Arguments json.RawMessage `json:"arguments"`
		}
		if err := json.Unmarshal(req.Params, &call); err != nil {
			return mcpWriteLine(out, rpcResponse{
				JSONRPC: "2.0",
				ID:      req.ID,
				Error:   &rpcError{Code: -32602, Message: "Invalid tools/call params: " + err.Error()},
			})
		}
		var result mcpCallResult
		switch call.Name {
		case "alang_guide":
			var gIn struct {
				Topic string `json:"topic"`
			}
			if len(call.Arguments) > 0 {
				_ = json.Unmarshal(call.Arguments, &gIn)
			}
			result = mcpCallResult{Content: []mcpTextContent{{Type: "text", Text: AlangGuideTopic(gIn.Topic)}}}
		case "alang_check":
			result = s.runCheck(call.Arguments)
		case "alang_build":
			result = s.runBuild(call.Arguments)
		case "alang_explain":
			result = s.runExplain(call.Arguments)
		case "alang_ir":
			result = s.runIR(call.Arguments)
		case "alang_run":
			result = s.runVM(call.Arguments)
		case "alang_memory":
			result = s.runMemory(call.Arguments)
		case "alang_a2a":
			result = s.runA2A(call.Arguments)
		case "alang_grammar":
			result = s.runGrammar(call.Arguments)
		case "alang_complete":
			result = s.runComplete(call.Arguments)
		case "alang_cert":
			result = s.runCert(call.Arguments)
		case "alang_cas":
			result = s.runCAS(call.Arguments)
		case "alang_bus":
			result = s.runBus(call.Arguments)
		default:
			return mcpWriteLine(out, rpcResponse{
				JSONRPC: "2.0",
				ID:      req.ID,
				Error:   &rpcError{Code: -32601, Message: "Unknown tool: " + call.Name},
			})
		}
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      req.ID,
			Result:  result,
		})

	default:
		return mcpWriteLine(out, rpcResponse{
			JSONRPC: "2.0",
			ID:      req.ID,
			Error:   &rpcError{Code: -32601, Message: "Method not found: " + req.Method},
		})
	}
}
