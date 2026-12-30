package alang

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/url"
	"path"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"unicode/utf8"
)

const (
	maxLSPContentLength   = 16 * 1024 * 1024 // 16 MiB (prevents SURF-7 OOM)
	maxLSPHeaderLineBytes = 64 * 1024        // Max bytes per header line
	maxLSPHeaders         = 64               // Max headers per frame
)

// ---------- JSON-RPC 2.0 / LSP Message Types ----------

type lspIncomingMessage struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Method  string          `json:"method,omitempty"`
	Params  json.RawMessage `json:"params,omitempty"`
}

type lspRPCError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

type lspResponseMessage struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id"`
	Result  json.RawMessage `json:"result,omitempty"`
	Error   *lspRPCError    `json:"error,omitempty"`
}

type lspNotificationMessage struct {
	JSONRPC string `json:"jsonrpc"`
	Method  string `json:"method"`
	Params  any    `json:"params"`
}

type lspPosition struct {
	Line      int `json:"line"`
	Character int `json:"character"`
}

type lspRange struct {
	Start lspPosition `json:"start"`
	End   lspPosition `json:"end"`
}

type lspDiagnostic struct {
	Range    lspRange `json:"range"`
	Severity int      `json:"severity"`
	Code     string   `json:"code,omitempty"`
	Source   string   `json:"source,omitempty"`
	Message  string   `json:"message"`
}

type lspPublishDiagnosticsParams struct {
	URI         string          `json:"uri"`
	Diagnostics []lspDiagnostic `json:"diagnostics"`
}

type lspMarkupContent struct {
	Kind  string `json:"kind"`
	Value string `json:"value"`
}

type lspHover struct {
	Contents lspMarkupContent `json:"contents"`
	Range    *lspRange        `json:"range,omitempty"`
}

type lspCompletionItem struct {
	Label         string `json:"label"`
	Kind          int    `json:"kind,omitempty"`
	Detail        string `json:"detail,omitempty"`
	Documentation string `json:"documentation,omitempty"`
	SortText      string `json:"sortText,omitempty"`
}

type lspCompletionList struct {
	IsIncomplete bool                `json:"isIncomplete"`
	Items        []lspCompletionItem `json:"items"`
}

type lspTextDocumentIdentifier struct {
	URI string `json:"uri"`
}

type lspTextDocumentItem struct {
	URI        string `json:"uri"`
	LanguageID string `json:"languageId"`
	Version    int    `json:"version"`
	Text       string `json:"text"`
}

type lspVersionedTextDocumentIdentifier struct {
	URI     string `json:"uri"`
	Version int    `json:"version"`
}

type lspContentChangeEvent struct {
	Range *lspRange `json:"range,omitempty"`
	Text  string    `json:"text"`
}

// ---------- LSP Server State ----------

type lspDocument struct {
	URI         string
	Version     int
	Text        string
	Ast         ProgramAst
	LastGoodAst ProgramAst
	HasGoodAst  bool
	Diagnostics []Diagnostic
	Proofs      []RuleProof
}

type lspServer struct {
	version           string
	out               io.Writer
	outMu             sync.Mutex
	mu                sync.RWMutex
	docs              map[string]*lspDocument
	projectRoot       string
	shutdownRequested bool
}

func newLSPServer(out io.Writer, version string) *lspServer {
	if strings.TrimSpace(version) == "" {
		version = "2.0.0"
	}
	return &lspServer{
		version: version,
		out:     out,
		docs:    map[string]*lspDocument{},
	}
}

// ---------- Content-Length Frame I/O ----------

func readBoundedHeaderLine(br *bufio.Reader, maxBytes int) (string, error) {
	var buf []byte
	for {
		frag, err := br.ReadSlice('\n')
		if len(buf)+len(frag) > maxBytes {
			return "", fmt.Errorf("LSP header line exceeds maximum allowed %d bytes", maxBytes)
		}
		buf = append(buf, frag...)
		if err == nil {
			return string(buf), nil
		}
		if errors.Is(err, bufio.ErrBufferFull) {
			continue
		}
		return string(buf), err
	}
}

func readLSPFrame(br *bufio.Reader) ([]byte, error) {
	contentLength := -1
	seenContentLength := false
	sawAnyHeader := false
	headerCount := 0

	for {
		line, err := readBoundedHeaderLine(br, maxLSPHeaderLineBytes)
		if err != nil {
			if err == io.EOF && !sawAnyHeader && len(line) == 0 {
				return nil, io.EOF
			}
			return nil, err
		}
		trimmed := strings.TrimRight(line, "\r\n")
		if trimmed == "" {
			if !sawAnyHeader {
				continue
			}
			break
		}
		sawAnyHeader = true
		headerCount++
		if headerCount > maxLSPHeaders {
			return nil, fmt.Errorf("too many LSP headers (%d > %d)", headerCount, maxLSPHeaders)
		}
		colon := strings.IndexByte(trimmed, ':')
		if colon < 0 {
			return nil, fmt.Errorf("malformed LSP header line without ':'")
		}
		key := strings.ToLower(strings.TrimSpace(trimmed[:colon]))
		val := strings.TrimSpace(trimmed[colon+1:])
		if key == "content-length" {
			if seenContentLength {
				return nil, fmt.Errorf("duplicate Content-Length header in LSP frame")
			}
			n, convErr := strconv.Atoi(val)
			if convErr != nil || n < 0 {
				return nil, fmt.Errorf("invalid Content-Length header: %q", val)
			}
			if n > maxLSPContentLength {
				return nil, fmt.Errorf("Content-Length %d exceeds maximum allowed %d bytes", n, maxLSPContentLength)
			}
			contentLength = n
			seenContentLength = true
		}
	}

	if contentLength < 0 {
		return nil, fmt.Errorf("missing Content-Length header in LSP frame")
	}
	payload := make([]byte, contentLength)
	if _, err := io.ReadFull(br, payload); err != nil {
		return nil, err
	}
	return payload, nil
}

func (s *lspServer) writeFrame(v any) error {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(v); err != nil {
		return err
	}
	body := bytes.TrimRight(buf.Bytes(), "\n")
	header := fmt.Sprintf("Content-Length: %d\r\n\r\n", len(body))

	s.outMu.Lock()
	defer s.outMu.Unlock()
	if _, err := io.WriteString(s.out, header); err != nil {
		return err
	}
	_, err := s.out.Write(body)
	return err
}

func (s *lspServer) sendResult(id json.RawMessage, result any) error {
	var raw json.RawMessage
	if result == nil {
		raw = json.RawMessage("null")
	} else {
		var buf bytes.Buffer
		enc := json.NewEncoder(&buf)
		enc.SetEscapeHTML(false)
		if err := enc.Encode(result); err != nil {
			return err
		}
		raw = json.RawMessage(bytes.TrimRight(buf.Bytes(), "\n"))
	}
	return s.writeFrame(lspResponseMessage{
		JSONRPC: "2.0",
		ID:      id,
		Result:  raw,
	})
}

func (s *lspServer) sendError(id json.RawMessage, code int, msg string) error {
	return s.writeFrame(lspResponseMessage{
		JSONRPC: "2.0",
		ID:      id,
		Error:   &lspRPCError{Code: code, Message: msg},
	})
}

func (s *lspServer) sendNotification(method string, params any) error {
	return s.writeFrame(lspNotificationMessage{
		JSONRPC: "2.0",
		Method:  method,
		Params:  params,
	})
}

func lspHasID(id json.RawMessage) bool {
	trimmed := bytes.TrimSpace(id)
	return len(trimmed) > 0 && !bytes.Equal(trimmed, []byte("null"))
}

// ServeLSP starts the A-Lang Omega Language Server over standard JSON-RPC 2.0 Content-Length framing.
// Supports live Z3 diagnostics, type/epistemic/provenance hover, and prefix-automaton completion for .alang and .alir documents.
func ServeLSP(in io.Reader, out io.Writer, version string) error {
	srv := newLSPServer(out, version)
	br := bufio.NewReader(in)

	for {
		payload, err := readLSPFrame(br)
		if err != nil {
			if err == io.EOF {
				return nil
			}
			return err
		}
		shouldExit, handleErr := srv.dispatchFrame(payload)
		if handleErr != nil {
			return handleErr
		}
		if shouldExit {
			return nil
		}
	}
}

func (srv *lspServer) dispatchFrame(payload []byte) (shouldExit bool, retErr error) {
	var msg lspIncomingMessage
	if err := json.Unmarshal(payload, &msg); err != nil {
		// Per JSON-RPC 2.0 §5: Parse error always returns -32700 with id: null (fixes dead code)
		if sendErr := srv.sendError(json.RawMessage("null"), -32700, "Parse error: "+err.Error()); sendErr != nil {
			return false, sendErr
		}
		return false, nil
	}

	// R2-SURF-6: outermost panic isolation so a single malformed input never crashes the long-lived LSP process
	defer func() {
		if r := recover(); r != nil {
			if lspHasID(msg.ID) {
				if sendErr := srv.sendError(msg.ID, -32603, fmt.Sprintf("Internal error: %v", r)); sendErr != nil {
					retErr = sendErr
				}
			}
		}
	}()

	// R2-SURF-6: enforce shutdown state guard (only exit is allowed; all other requests return -32600)
	if srv.shutdownRequested && msg.Method != "exit" {
		if lspHasID(msg.ID) {
			if err := srv.sendError(msg.ID, -32600, "Invalid Request: server is shutting down"); err != nil {
				return false, err
			}
		}
		return false, nil
	}

	switch msg.Method {
	case "initialize":
		var initParams struct {
			RootURI          string `json:"rootUri"`
			RootPath         string `json:"rootPath"`
			WorkspaceFolders []struct {
				URI string `json:"uri"`
			} `json:"workspaceFolders"`
		}
		if len(msg.Params) > 0 && json.Unmarshal(msg.Params, &initParams) == nil {
			var root string
			if len(initParams.WorkspaceFolders) > 0 && strings.TrimSpace(initParams.WorkspaceFolders[0].URI) != "" {
				root = lspDirFromURI(initParams.WorkspaceFolders[0].URI)
			}
			if root == "" && strings.TrimSpace(initParams.RootURI) != "" {
				root = lspDirFromURI(initParams.RootURI)
			}
			if root == "" && strings.TrimSpace(initParams.RootPath) != "" {
				root = filepath.Clean(strings.TrimSpace(initParams.RootPath))
			}
			if root != "" {
				srv.mu.Lock()
				srv.projectRoot = root
				srv.mu.Unlock()
			}
		}
		initResult := map[string]any{
			"capabilities": map[string]any{
				"textDocumentSync": 1,
				"hoverProvider":    true,
				"completionProvider": map[string]any{
					"triggerCharacters": []string{"(", "@", "%", " "},
				},
			},
			"serverInfo": map[string]any{
				"name":    "alang-lsp",
				"version": srv.version,
			},
		}
		if lspHasID(msg.ID) {
			if err := srv.sendResult(msg.ID, initResult); err != nil {
				return false, err
			}
		}

	case "initialized":
		// Notification message; no reply needed

	case "shutdown":
		srv.shutdownRequested = true
		if lspHasID(msg.ID) {
			if err := srv.sendResult(msg.ID, nil); err != nil {
				return false, err
			}
		}

	case "exit":
		return true, nil

	case "textDocument/didOpen":
		var params struct {
			TextDocument lspTextDocumentItem `json:"textDocument"`
		}
		if err := json.Unmarshal(msg.Params, &params); err == nil {
			if err := srv.updateAndPublish(params.TextDocument.URI, params.TextDocument.Version, params.TextDocument.Text); err != nil {
				return false, err
			}
		}

	case "textDocument/didChange":
		var params struct {
			TextDocument   lspVersionedTextDocumentIdentifier `json:"textDocument"`
			ContentChanges []lspContentChangeEvent            `json:"contentChanges"`
		}
		if err := json.Unmarshal(msg.Params, &params); err == nil && len(params.ContentChanges) > 0 {
			docKey := normalizeLSPURI(params.TextDocument.URI)
			srv.mu.RLock()
			curText := ""
			if doc, ok := srv.docs[docKey]; ok {
				curText = doc.Text
			}
			srv.mu.RUnlock()

			for _, ch := range params.ContentChanges {
				if ch.Range == nil {
					curText = ch.Text
				} else {
					curText = applyLSPIncrementalChange(curText, *ch.Range, ch.Text)
				}
			}
			if err := srv.updateAndPublish(params.TextDocument.URI, params.TextDocument.Version, curText); err != nil {
				return false, err
			}
		}

	case "textDocument/didSave":
		var params struct {
			TextDocument lspTextDocumentIdentifier `json:"textDocument"`
			Text         *string                   `json:"text,omitempty"`
		}
		if err := json.Unmarshal(msg.Params, &params); err == nil {
			docKey := normalizeLSPURI(params.TextDocument.URI)
			srv.mu.RLock()
			curText := ""
			curVer := 0
			if doc, ok := srv.docs[docKey]; ok {
				curText = doc.Text
				curVer = doc.Version
			}
			srv.mu.RUnlock()
			if params.Text != nil {
				curText = *params.Text
			}
			if err := srv.updateAndPublish(params.TextDocument.URI, curVer, curText); err != nil {
				return false, err
			}
		}

	case "textDocument/didClose":
		var params struct {
			TextDocument lspTextDocumentIdentifier `json:"textDocument"`
		}
		if err := json.Unmarshal(msg.Params, &params); err == nil {
			docKey := normalizeLSPURI(params.TextDocument.URI)
			srv.mu.Lock()
			delete(srv.docs, docKey)
			srv.mu.Unlock()
			if err := srv.sendNotification("textDocument/publishDiagnostics", lspPublishDiagnosticsParams{
				URI:         params.TextDocument.URI,
				Diagnostics: []lspDiagnostic{},
			}); err != nil {
				return false, err
			}
		}

	case "textDocument/hover":
		var params struct {
			TextDocument lspTextDocumentIdentifier `json:"textDocument"`
			Position     lspPosition               `json:"position"`
		}
		if err := json.Unmarshal(msg.Params, &params); err != nil {
			if lspHasID(msg.ID) {
				if err := srv.sendError(msg.ID, -32602, "Invalid params: "+err.Error()); err != nil {
					return false, err
				}
			}
			return false, nil
		}
		hover := srv.handleHover(params.TextDocument.URI, params.Position)
		if lspHasID(msg.ID) {
			if err := srv.sendResult(msg.ID, hover); err != nil {
				return false, err
			}
		}

	case "textDocument/completion":
		var params struct {
			TextDocument lspTextDocumentIdentifier `json:"textDocument"`
			Position     lspPosition               `json:"position"`
		}
		if err := json.Unmarshal(msg.Params, &params); err != nil {
			if lspHasID(msg.ID) {
				if err := srv.sendError(msg.ID, -32602, "Invalid params: "+err.Error()); err != nil {
					return false, err
				}
			}
			return false, nil
		}
		comp := srv.handleCompletion(params.TextDocument.URI, params.Position)
		if lspHasID(msg.ID) {
			if err := srv.sendResult(msg.ID, comp); err != nil {
				return false, err
			}
		}

	default:
		if lspHasID(msg.ID) {
			if err := srv.sendError(msg.ID, -32601, "Method not found: "+msg.Method); err != nil {
				return false, err
			}
		}
	}
	return false, nil
}

// ---------- Document Sync and Live Diagnostics ----------

func isASCIIAlpha(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z')
}

// normalizeLSPURI normalizes file:// URIs (unifying Windows drive letter casing and %3A encoding) to avoid key mismatches between VS Code and the server document table.
func normalizeLSPURI(rawURI string) string {
	trimmed := strings.TrimSpace(rawURI)
	if trimmed == "" {
		return ""
	}
	u, err := url.Parse(trimmed)
	if err != nil || !strings.EqualFold(u.Scheme, "file") {
		return trimmed
	}
	p := u.Path
	if unesc, err2 := url.PathUnescape(p); err2 == nil {
		p = unesc
	}
	p = strings.ReplaceAll(p, "\\", "/")
	// Normalize Windows drive letter path: /c:/foo -> /C:/foo
	if len(p) >= 3 && p[0] == '/' && isASCIIAlpha(p[1]) && p[2] == ':' {
		p = "/" + strings.ToUpper(p[1:2]) + p[2:]
	}
	p = path.Clean(p)
	if u.Host != "" {
		return "file://" + strings.ToLower(u.Host) + p
	}
	return "file://" + p
}

// lspDirFromURI converts a file:// directory URI or local directory path into a native path (for LSP initialize rootUri / workspaceFolders).
func lspDirFromURI(rawURI string) string {
	trimmed := strings.TrimSpace(rawURI)
	if trimmed == "" {
		return ""
	}
	if len(trimmed) >= 3 && isASCIIAlpha(trimmed[0]) && trimmed[1] == ':' && (trimmed[2] == '\\' || trimmed[2] == '/') {
		return filepath.Clean(filepath.FromSlash(strings.ReplaceAll(trimmed, "\\", "/")))
	}
	u, err := url.Parse(trimmed)
	if err != nil || !strings.EqualFold(u.Scheme, "file") {
		return ""
	}
	p := u.Path
	if unesc, err2 := url.PathUnescape(p); err2 == nil {
		p = unesc
	}
	p = strings.ReplaceAll(p, "\\", "/")
	if p == "" {
		return ""
	}
	if len(p) >= 3 && p[0] == '/' && isASCIIAlpha(p[1]) && p[2] == ':' {
		p = strings.ToUpper(p[1:2]) + p[2:]
	} else if u.Host != "" {
		p = "//" + u.Host + p
	}
	return filepath.Clean(filepath.FromSlash(p))
}

// lspBaseDirFromURI derives the real file's parent directory from a file:// URI for CompileOptions.BaseDir (fixes SURF-12 / F15).
func lspBaseDirFromURI(rawURI string) string {
	trimmed := strings.TrimSpace(rawURI)
	if trimmed == "" {
		return ""
	}
	// Tolerate raw Windows drive paths (e.g. C:\foo\bar.alang)
	if len(trimmed) >= 3 && isASCIIAlpha(trimmed[0]) && trimmed[1] == ':' && (trimmed[2] == '\\' || trimmed[2] == '/') {
		return filepath.Dir(filepath.FromSlash(strings.ReplaceAll(trimmed, "\\", "/")))
	}
	u, err := url.Parse(trimmed)
	if err != nil || !strings.EqualFold(u.Scheme, "file") {
		return ""
	}
	p := u.Path
	if unesc, err2 := url.PathUnescape(p); err2 == nil {
		p = unesc
	}
	p = strings.ReplaceAll(p, "\\", "/")
	if p == "" {
		return ""
	}
	// Windows file:///C:/dir/spec.alang -> C:/dir/spec.alang
	if len(p) >= 3 && p[0] == '/' && isASCIIAlpha(p[1]) && p[2] == ':' {
		p = strings.ToUpper(p[1:2]) + p[2:]
	} else if u.Host != "" {
		p = "//" + u.Host + p
	}
	return filepath.Dir(filepath.FromSlash(p))
}

func lspSourceNameFromURI(uri, text string) string {
	if uri != "" {
		// Handle raw Windows drive paths first (prevents url.Parse from treating "C:" as a scheme)
		if len(uri) >= 3 && isASCIIAlpha(uri[0]) && uri[1] == ':' && (uri[2] == '\\' || uri[2] == '/') {
			if base := path.Base(strings.ReplaceAll(uri, "\\", "/")); base != "" && base != "." && base != "/" {
				return SanitizeSourceName(base)
			}
		}
		if u, err := url.Parse(uri); err == nil && u.Path != "" {
			if unesc, err2 := url.PathUnescape(u.Path); err2 == nil {
				if base := path.Base(strings.ReplaceAll(unesc, "\\", "/")); base != "" && base != "." && base != "/" {
					return SanitizeSourceName(base)
				}
			}
		}
		if base := path.Base(strings.ReplaceAll(uri, "\\", "/")); base != "" && base != "." && base != "/" {
			return SanitizeSourceName(base)
		}
	}
	if IsALIRSource(text) {
		return "untitled.alir"
	}
	return "untitled.alang"
}

func astHasAnyDecls(ast ProgramAst) bool {
	return len(ast.Types) > 0 || len(ast.Rules) > 0 || len(ast.Transforms) > 0 ||
		len(ast.Memories) > 0 || len(ast.Flows) > 0 || len(ast.Protocols) > 0 || len(ast.Worlds) > 0
}

func (s *lspServer) updateAndPublish(uri string, version int, text string) error {
	sourceName := lspSourceNameFromURI(uri, text)
	baseDir := lspBaseDirFromURI(uri)
	s.mu.RLock()
	projectRoot := s.projectRoot
	s.mu.RUnlock()
	res := Compile(text, CompileOptions{
		Z3:          true,
		SourceName:  sourceName,
		BaseDir:     baseDir,
		ProjectRoot: projectRoot,
	})

	docKey := normalizeLSPURI(uri)
	s.mu.Lock()
	doc, exists := s.docs[docKey]
	if !exists {
		doc = &lspDocument{URI: uri}
		s.docs[docKey] = doc
	}
	doc.URI = uri
	doc.Version = version
	doc.Text = text
	doc.Ast = res.Ast
	doc.Diagnostics = res.Diagnostics
	doc.Proofs = res.Proofs
	if astHasAnyDecls(res.Ast) {
		doc.LastGoodAst = res.Ast
		doc.HasGoodAst = true
	}
	s.mu.Unlock()

	lspDiags := mapDiagnosticsToLSP(text, res.Diagnostics)
	return s.sendNotification("textDocument/publishDiagnostics", lspPublishDiagnosticsParams{
		URI:         uri,
		Diagnostics: lspDiags,
	})
}

// utf16ColToUTF8ByteOffset converts LSP 3.17 UTF-16 code unit columns to exact UTF-8 byte offsets without splitting multibyte runes.
func utf16ColToUTF8ByteOffset(line string, utf16Col int) int {
	if utf16Col <= 0 {
		return 0
	}
	curUnits := 0
	byteIdx := 0
	for byteIdx < len(line) {
		if curUnits >= utf16Col {
			return byteIdx
		}
		r, size := utf8.DecodeRuneInString(line[byteIdx:])
		units := 1
		if r > 0xFFFF {
			units = 2
		}
		if curUnits+units > utf16Col {
			return byteIdx
		}
		curUnits += units
		byteIdx += size
	}
	return len(line)
}

// utf8ByteOffsetToUTF16Col converts UTF-8 byte offsets reported by the Go lexer to LSP UTF-16 code unit columns.
func utf8ByteOffsetToUTF16Col(line string, byteOff int) int {
	if byteOff <= 0 {
		return 0
	}
	if byteOff > len(line) {
		byteOff = len(line)
	}
	col := 0
	idx := 0
	for idx < byteOff {
		r, size := utf8.DecodeRuneInString(line[idx:])
		if idx+size > byteOff {
			break
		}
		if r > 0xFFFF {
			col += 2
		} else {
			col++
		}
		idx += size
	}
	return col
}

func mapDiagnosticsToLSP(text string, diags []Diagnostic) []lspDiagnostic {
	lines := strings.Split(strings.ReplaceAll(text, "\r\n", "\n"), "\n")
	out := make([]lspDiagnostic, 0, len(diags))
	for _, d := range diags {
		startLine := d.Line - 1
		if startLine < 0 {
			startLine = 0
		}
		startByte := d.Col - 1
		if startByte < 0 {
			startByte = 0
		}
		startCol := startByte
		endCol := startByte + 1
		if startLine < len(lines) {
			lineStr := lines[startLine]
			if startByte > len(lineStr) {
				startByte = len(lineStr)
			}
			endByte := startByte
			for endByte < len(lineStr) && !isLSPWordBoundary(lineStr[endByte]) {
				_, sz := utf8.DecodeRuneInString(lineStr[endByte:])
				if sz <= 0 {
					sz = 1
				}
				endByte += sz
			}
			if endByte == startByte && startByte < len(lineStr) {
				_, sz := utf8.DecodeRuneInString(lineStr[startByte:])
				if sz <= 0 {
					sz = 1
				}
				endByte = startByte + sz
			}
			startCol = utf8ByteOffsetToUTF16Col(lineStr, startByte)
			endCol = utf8ByteOffsetToUTF16Col(lineStr, endByte)
		}

		sev := 1
		switch strings.ToLower(d.Severity) {
		case "error":
			sev = 1
		case "warning":
			sev = 2
		case "info", "information":
			sev = 3
		case "hint":
			sev = 4
		}

		var msgBuilder strings.Builder
		msgBuilder.WriteString(d.Message)
		if d.Counterexample != nil {
			if cexBytes, err := json.Marshal(d.Counterexample); err == nil {
				msgBuilder.WriteString("\nCounterexample: ")
				msgBuilder.Write(cexBytes)
			}
		}
		if d.FixHint != "" {
			msgBuilder.WriteString("\nFix hint: ")
			msgBuilder.WriteString(d.FixHint)
		}

		out = append(out, lspDiagnostic{
			Range: lspRange{
				Start: lspPosition{Line: startLine, Character: startCol},
				End:   lspPosition{Line: startLine, Character: endCol},
			},
			Severity: sev,
			Code:     d.Code,
			Source:   "alang",
			Message:  msgBuilder.String(),
		})
	}
	return out
}

func applyLSPIncrementalChange(text string, rng lspRange, replacement string) string {
	norm := strings.ReplaceAll(text, "\r\n", "\n")
	startOff := lspPosToOffset(norm, rng.Start)
	endOff := lspPosToOffset(norm, rng.End)
	if startOff > endOff {
		startOff, endOff = endOff, startOff
	}
	return norm[:startOff] + replacement + norm[endOff:]
}

func lspPosToOffset(normText string, pos lspPosition) int {
	targetLine := pos.Line
	if targetLine < 0 {
		targetLine = 0
	}
	line := 0
	off := 0
	for off < len(normText) && line < targetLine {
		if normText[off] == '\n' {
			line++
		}
		off++
	}
	lineStart := off
	lineEnd := off
	for lineEnd < len(normText) && normText[lineEnd] != '\n' {
		lineEnd++
	}
	if line < targetLine {
		return len(normText)
	}
	lineStr := normText[lineStart:lineEnd]
	byteInLine := utf16ColToUTF8ByteOffset(lineStr, pos.Character)
	return lineStart + byteInLine
}

func lspPrefixUpToPosition(text string, pos lspPosition) string {
	norm := strings.ReplaceAll(strings.TrimPrefix(text, "\uFEFF"), "\r\n", "\n")
	off := lspPosToOffset(norm, pos)
	return norm[:off]
}

func isLSPWordBoundary(b byte) bool {
	return b == ' ' || b == '\t' || b == '\r' || b == '\n' || b == '(' || b == ')' || b == '"' || b == ';' || b == ','
}

func isLSPIdentChar(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') ||
		b == '_' || b == '-' || b == '@' || b == '%' || b == ':'
}

func extractWordAtPosition(text string, pos lspPosition) (string, int, int) {
	lines := strings.Split(strings.ReplaceAll(text, "\r\n", "\n"), "\n")
	if pos.Line < 0 || pos.Line >= len(lines) {
		return "", 0, 0
	}
	line := lines[pos.Line]
	if len(line) == 0 {
		return "", 0, 0
	}
	col := utf16ColToUTF8ByteOffset(line, pos.Character)
	if col >= len(line) {
		col = len(line) - 1
	}
	// If the cursor sits right after a word (e.g. on whitespace or closing paren), step back one character to check for an adjacent identifier
	if !isLSPIdentChar(line[col]) && col > 0 && isLSPIdentChar(line[col-1]) {
		col--
	}
	if isLSPIdentChar(line[col]) {
		start := col
		for start > 0 && isLSPIdentChar(line[start-1]) {
			start--
		}
		end := col + 1
		for end < len(line) && isLSPIdentChar(line[end]) {
			end++
		}
		return line[start:end], utf8ByteOffsetToUTF16Col(line, start), utf8ByteOffsetToUTF16Col(line, end)
	}
	// Check two-character or single-character operators (<=, >=, !=, =, <, >, +, -)
	isOpCh := func(b byte) bool {
		return b == '=' || b == '!' || b == '<' || b == '>' || b == '+' || b == '-'
	}
	if isOpCh(line[col]) {
		start := col
		for start > 0 && isOpCh(line[start-1]) {
			start--
		}
		end := col + 1
		for end < len(line) && isOpCh(line[end]) {
			end++
		}
		return line[start:end], utf8ByteOffsetToUTF16Col(line, start), utf8ByteOffsetToUTF16Col(line, end)
	}
	return "", 0, 0
}

func isALIRDocument(uri, text string) bool {
	return strings.HasSuffix(strings.ToLower(uri), ".alir") || IsALIRSource(text)
}

func findEnclosingUnitName(text string, lineZeroBased int) (kind, name string) {
	lines := strings.Split(strings.ReplaceAll(text, "\r\n", "\n"), "\n")
	if lineZeroBased >= len(lines) {
		lineZeroBased = len(lines) - 1
	}
	for i := lineZeroBased; i >= 0; i-- {
		tr := strings.TrimSpace(lines[i])
		if tr == "" {
			continue
		}
		// .alir block
		if strings.HasPrefix(tr, "ENDUNIT") || strings.HasPrefix(tr, "ENDFLOW") || strings.HasPrefix(tr, "ENDPROTO") {
			if i < lineZeroBased {
				return "", ""
			}
		}
		if strings.HasPrefix(tr, "UNIT ") {
			f := splitALIRFields(tr)
			if len(f) >= 3 {
				return f[1], f[2]
			}
		}
		if strings.HasPrefix(tr, "FLOW ") {
			f := splitALIRFields(tr)
			if len(f) >= 2 {
				return "flow", f[1]
			}
		}
		if strings.HasPrefix(tr, "PROTO ") {
			f := splitALIRFields(tr)
			if len(f) >= 2 {
				return "protocol", f[1]
			}
		}
		// .alang top-level block
		for _, k := range []string{"rule", "transform", "memory", "flow", "protocol", "world"} {
			prefix := "(" + k + " "
			if strings.HasPrefix(tr, prefix) {
				rest := strings.TrimSpace(tr[len(prefix):])
				end := 0
				for end < len(rest) && !isLSPWordBoundary(rest[end]) {
					end++
				}
				if end > 0 {
					return k, rest[:end]
				}
			}
		}
	}
	return "", ""
}

// ---------- Hover (Types, Epistemic Lattice, and Provenance) ----------

func formatBoundedRTypeMarkdown(rt *RType, ref *TypeRef) string {
	if rt != nil {
		switch rt.Kind {
		case TyInt:
			return fmt.Sprintf("`(int %d %d)`", rt.Min, rt.Max)
		case TyDecimal:
			if ref != nil && !ref.IsNamed && ref.Spec.Kind == TyDecimal && ref.Spec.MinRaw != "" {
				return fmt.Sprintf("`(decimal %s %s %d)` (scaled `[%d..%d]`)", ref.Spec.MinRaw, ref.Spec.MaxRaw, rt.Scale, rt.Min, rt.Max)
			}
			return fmt.Sprintf("`(decimal %d %d scale=%d)`", rt.Min, rt.Max, rt.Scale)
		case TyStr:
			return fmt.Sprintf("`(str %d %d)`", rt.Min, rt.Max)
		case TyBool:
			return "`bool`"
		case TyDate:
			return "`date`"
		case TyOpinion:
			return "`opinion` (Jøsang simplex `b+d+u=1_000_000`)"
		case TyEnum:
			quoted := make([]string, len(rt.Values))
			for i, v := range rt.Values {
				quoted[i] = fmt.Sprintf("%q", v)
			}
			if rt.Name != "" {
				return fmt.Sprintf("`%s` = `(enum %s)`", rt.Name, strings.Join(quoted, " "))
			}
			return fmt.Sprintf("`(enum %s)`", strings.Join(quoted, " "))
		case TyVec:
			elem := "unknown"
			if rt.Elem != nil {
				elem = strings.Trim(formatBoundedRTypeMarkdown(rt.Elem, nil), "`")
			}
			return fmt.Sprintf("`(vec %s %d %d)`", elem, rt.Min, rt.Max)
		case TyRecord:
			fields := make([]string, len(rt.Fields))
			for i, f := range rt.Fields {
				fields[i] = fmt.Sprintf("(%s %s)", f.Name, strings.Trim(formatBoundedRTypeMarkdown(&f.Ty, nil), "`"))
			}
			if rt.Name != "" {
				return fmt.Sprintf("`%s` = `(record %s)`", rt.Name, strings.Join(fields, " "))
			}
			return fmt.Sprintf("`(record %s)`", strings.Join(fields, " "))
		}
	}
	if ref != nil {
		return "`" + formatTypeRefSExpr(*ref) + "`"
	}
	return "`unknown`"
}

func formatFieldHoverMarkdown(unitKind, unitName, role string, decl InputDecl, resolved *RType, provenanceLines []string) string {
	ep := decl.Epistemic
	if resolved != nil && resolved.ExplicitEpistemic {
		ep = resolved.Epistemic
	}
	var sb strings.Builder
	fmt.Fprintf(&sb, "### `%s` (%s of %s `%s`)\n\n", decl.Name, role, unitKind, unitName)
	fmt.Fprintf(&sb, "- **Bounded Type**: %s\n", formatBoundedRTypeMarkdown(resolved, &decl.Type))
	fmt.Fprintf(&sb, "- **Epistemic Level**: `%s`", ep.String())
	if decl.ExplicitEpistemic || (resolved != nil && resolved.ExplicitEpistemic) {
		sb.WriteString(" (explicit)")
	} else {
		sb.WriteString(" (default lattice level)")
	}
	sb.WriteByte('\n')
	if len(provenanceLines) > 0 {
		sb.WriteString("- **Provenance**: ")
		sb.WriteString(strings.Join(provenanceLines, "; "))
		sb.WriteByte('\n')
	}
	return strings.TrimSpace(sb.String())
}

func collectClauseProvenance(clauses []RequireClause) []string {
	var parts []string
	seen := map[string]bool{}
	for _, c := range clauses {
		if c.Author != "" && !seen["author:"+c.Author] {
			seen["author:"+c.Author] = true
			parts = append(parts, fmt.Sprintf("author=%q", c.Author))
		}
		if c.Note != "" && !seen["note:"+c.Note] {
			seen["note:"+c.Note] = true
			parts = append(parts, fmt.Sprintf("note=%q", c.Note))
		}
	}
	return parts
}

func (s *lspServer) handleHover(uri string, pos lspPosition) *lspHover {
	docKey := normalizeLSPURI(uri)
	s.mu.RLock()
	doc, ok := s.docs[docKey]
	if !ok {
		s.mu.RUnlock()
		return nil
	}
	text := doc.Text
	ast := doc.Ast
	if !astHasAnyDecls(ast) && doc.HasGoodAst {
		ast = doc.LastGoodAst
	}
	proofs := doc.Proofs
	s.mu.RUnlock()

	word, startCol, endCol := extractWordAtPosition(text, pos)
	if word == "" {
		return nil
	}
	rng := &lspRange{
		Start: lspPosition{Line: pos.Line, Character: startCol},
		End:   lspPosition{Line: pos.Line, Character: endCol},
	}

	// .alir SSA node @<id> live type and epistemic level inference
	if isALIRDocument(uri, text) && strings.HasPrefix(word, "@") {
		lines := strings.Split(strings.ReplaceAll(strings.TrimPrefix(text, "\uFEFF"), "\r\n", "\n"), "\n")
		endLine := pos.Line + 1
		if endLine > len(lines) {
			endLine = len(lines)
		}
		prefixWithLine := strings.Join(lines[:endLine], "\n") + "\n"
		st, _ := analyzeALIRPrefixState(prefixWithLine)
		if id, okID := st.parseSSAID(word); okID {
			if tk, has := st.ssaTypes[id]; has {
				full := st.ssaFullTypes[id]
				ep := st.ssaEpistemic[id]
				typeStr := string(tk)
				if full.Spec.Kind != "" {
					typeStr = formatTypeRefSExpr(full)
				}
				md := fmt.Sprintf("### SSA Node `%s` (in %s `%s`)\n\n- **Inferred Type**: `%s`\n- **Epistemic Level**: `%s`\n- **Provenance**: linear SSA register in `%s`",
					word, st.unitKind, st.unitName, typeStr, ep.String(), st.unitName)
				return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
			}
		}
	}

	sym := strings.TrimPrefix(strings.TrimPrefix(word, "%"), "ref:")
	enclosingKind, enclosingName := findEnclosingUnitName(text, pos.Line)

	findResolved := func(list []ResolvedField, name string) *RType {
		for i := range list {
			if list[i].Name == name {
				cp := list[i].Ty
				return &cp
			}
		}
		return nil
	}

	// 1. Prefer inputs / outputs of the block containing the cursor
	if md := lookupUnitSymbolHover(ast, enclosingKind, enclosingName, sym, findResolved); md != "" {
		return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
	}

	// 2. Search inputs / outputs across all rule / transform / memory units in the file
	if md := lookupUnitSymbolHover(ast, "", "", sym, findResolved); md != "" {
		return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
	}

	// 3. Search named types (type ...)
	for _, td := range ast.Types {
		if td.Name == sym {
			md := fmt.Sprintf("### Type `%s`\n\n- **Bounded Type**: `%s`\n- **Epistemic Level**: `%s`\n- **Provenance**: module `%s` (line %d)",
				td.Name, formatTypeRefSExpr(td.Ref), td.Ref.Epistemic.String(), ast.Module, td.Span.Line)
			return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
		}
	}

	// 4. Search Memory / Rule / Transform unit names themselves
	for _, m := range ast.Memories {
		if m.Name == sym {
			var sb strings.Builder
			fmt.Fprintf(&sb, "### Memory `%s`\n\n", m.Name)
			fmt.Fprintf(&sb, "- **Epoch**: `%d`\n", m.Epoch)
			fmt.Fprintf(&sb, "- **Evolution Policy**: `%s`\n", m.Evolution)
			fmt.Fprintf(&sb, "- **Provenance (Parent Hash)**: `%s`\n", m.ParentHash)
			if prov := collectClauseProvenance(m.Invariants); len(prov) > 0 {
				fmt.Fprintf(&sb, "- **Invariant Provenance**: %s\n", strings.Join(prov, "; "))
			}
			fmt.Fprintf(&sb, "- **Inputs**: %d, **Invariants**: %d\n", len(m.Inputs), len(m.Invariants))
			if pf := findProofSummary(proofs, m.Name); pf != "" {
				fmt.Fprintf(&sb, "- **Z3 Proofs**: %s\n", pf)
			}
			return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: strings.TrimSpace(sb.String())}, Range: rng}
		}
	}
	for _, r := range ast.Rules {
		if r.Name == sym {
			var sb strings.Builder
			fmt.Fprintf(&sb, "### Rule `%s`\n\n", r.Name)
			fmt.Fprintf(&sb, "- **Inputs**: %d, **Requires**: %d\n", len(r.Inputs), len(r.Requires))
			if prov := collectClauseProvenance(r.Requires); len(prov) > 0 {
				fmt.Fprintf(&sb, "- **Provenance**: %s\n", strings.Join(prov, "; "))
			}
			if pf := findProofSummary(proofs, r.Name); pf != "" {
				fmt.Fprintf(&sb, "- **Z3 Proofs**: %s\n", pf)
			}
			return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: strings.TrimSpace(sb.String())}, Range: rng}
		}
	}
	for _, tr := range ast.Transforms {
		if tr.Name == sym {
			var sb strings.Builder
			fmt.Fprintf(&sb, "### Transform `%s`\n\n", tr.Name)
			fmt.Fprintf(&sb, "- **Inputs**: %d, **Outputs**: %d, **Requires**: %d, **Ensures**: %d\n",
				len(tr.Inputs), len(tr.Outputs), len(tr.Requires), len(tr.Ensures))
			if pf := findProofSummary(proofs, tr.Name); pf != "" {
				fmt.Fprintf(&sb, "- **Z3 Proofs**: %s\n", pf)
			}
			return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: strings.TrimSpace(sb.String())}, Range: rng}
		}
	}

	// 5. Search Flows and their states / gates / effects / budgets
	for _, fl := range ast.Flows {
		if fl.Name == sym {
			md := fmt.Sprintf("### Flow `%s`\n\n- **Start**: `%s` → **Ends**: `%s`\n- **States**: %d, **Gates**: %d, **Edges**: %d\n- **Provenance**: module `%s`",
				fl.Name, fl.Start, strings.Join(fl.Ends, ", "), len(fl.States), len(fl.Gates), len(fl.Edges), ast.Module)
			return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
		}
		if pr, okG := fl.GatePrincipals[sym]; okG {
			if pr == "" {
				pr = "any"
			}
			md := fmt.Sprintf("### Gate `%s` (in flow `%s`)\n\n- **Required Principal**: `%s`\n- **Epistemic / Capability Enforcement**: Ed25519 Capability Token + Monotonic Fencing Token",
				sym, fl.Name, pr)
			return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
		}
		if _, okS := fl.StateSpans[sym]; okS && (enclosingName == "" || enclosingName == fl.Name) {
			md := fmt.Sprintf("### State `%s` (in flow `%s`)\n\n- **Start State**: `%v`\n- **Terminal State**: `%v`",
				sym, fl.Name, fl.Start == sym, containsStr(fl.Ends, sym))
			return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
		}
		for _, b := range fl.Budgets {
			if b.Name == sym {
				md := fmt.Sprintf("### Budget `%s` (in flow `%s`)\n\n- **Limit**: `%d`", b.Name, fl.Name, b.Limit)
				return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
			}
		}
	}

	// 6. Search Protocols and roles
	for _, pr := range ast.Protocols {
		if pr.Name == sym {
			md := fmt.Sprintf("### Protocol `%s`\n\n- **Roles**: `%s`\n- **Deadline**: `%d ms`\n- **Budgets**: %d",
				pr.Name, strings.Join(pr.Roles, ", "), pr.DeadlineMs, len(pr.Budgets))
			return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
		}
		if containsStr(pr.Roles, sym) && (enclosingName == "" || enclosingName == pr.Name) {
			md := fmt.Sprintf("### Role `%s` (in protocol `%s`)\n\n- **Participants**: `%s`", sym, pr.Name, strings.Join(pr.Roles, ", "))
			return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
		}
	}

	// 6b. Search Worlds and their Entity / Fact / Thread / Handoff / Rel (F15)
	for _, w := range ast.Worlds {
		if w.Name == sym {
			md := fmt.Sprintf("### World `%s`\n\n- **Epoch**: `%d`\n- **Parent**: `%s`\n- **Entities**: %d, **Facts**: %d, **Threads**: %d, **Handoffs**: %d",
				w.Name, w.Epoch, w.ParentHash, len(w.Entities), len(w.Facts), len(w.Threads), len(w.Handoffs))
			return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
		}
		for _, ent := range w.Entities {
			if ent.ID == sym {
				var sb strings.Builder
				fmt.Fprintf(&sb, "### Entity `%s` (in world `%s`)\n\n", ent.ID, w.Name)
				if ent.Kind != "" {
					fmt.Fprintf(&sb, "- **Kind**: `%s`\n", ent.Kind)
				}
				for _, a := range ent.Attrs {
					fmt.Fprintf(&sb, "- **Attr `%s`**: `%s`\n", a.Key, a.Value)
				}
				for _, ln := range w.Lenses {
					if ln.Entity == ent.ID {
						if len(ln.Knows) > 0 {
							fmt.Fprintf(&sb, "- **Knows**: `%s`\n", strings.Join(ln.Knows, ", "))
						}
						if len(ln.BlindTo) > 0 {
							fmt.Fprintf(&sb, "- **Blind To**: `%s`\n", strings.Join(ln.BlindTo, ", "))
						}
					}
				}
				return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: strings.TrimSpace(sb.String())}, Range: rng}
			}
		}
		for _, f := range w.Facts {
			if f.ID == sym {
				md := fmt.Sprintf("### Fact `%s` (in world `%s`)\n\n- **Summary**: %s", f.ID, w.Name, f.Summary)
				if len(f.Keywords) > 0 {
					md += fmt.Sprintf("\n- **Keywords**: `%s`", strings.Join(f.Keywords, ", "))
				}
				return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
			}
		}
		for _, th := range w.Threads {
			if th.ID == sym {
				var sb strings.Builder
				fmt.Fprintf(&sb, "### Thread `%s` (in world `%s`)\n\n- **Status**: `%s`\n", th.ID, w.Name, th.Status)
				if th.HasDeadline {
					fmt.Fprintf(&sb, "- **Must Resolve By**: epoch `%d`\n", th.MustResolveBy)
				}
				if th.Owner != "" {
					fmt.Fprintf(&sb, "- **Owner**: `%s`\n", th.Owner)
				}
				if th.Note != "" {
					fmt.Fprintf(&sb, "- **Note**: %s\n", th.Note)
				}
				return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: strings.TrimSpace(sb.String())}, Range: rng}
			}
		}
		for _, ho := range w.Handoffs {
			if ho.ID == sym {
				md := fmt.Sprintf("### Handoff `%s` (in world `%s`)\n\n- **Target**: `%s`\n- **Goal**: %s",
					ho.ID, w.Name, ho.Target, ho.Goal)
				return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
			}
		}
		for _, rel := range w.Rels {
			if rel.Kind == sym {
				md := fmt.Sprintf("### Relation `%s` (in world `%s`)\n\n- **Edge**: `%s` → `%s`", rel.Kind, w.Name, rel.From, rel.To)
				return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
			}
		}
	}

	// 7. Built-in operator documentation
	if docText, okOp := alangBuiltinDocs[sym]; okOp {
		md := fmt.Sprintf("### Built-in `%s`\n\n%s", sym, docText)
		return &lspHover{Contents: lspMarkupContent{Kind: "markdown", Value: md}, Range: rng}
	}

	return nil
}

func lookupUnitSymbolHover(
	ast ProgramAst,
	filterKind, filterName, sym string,
	findResolved func([]ResolvedField, string) *RType,
) string {
	match := func(k, n string) bool {
		if filterName == "" {
			return true
		}
		return k == filterKind && n == filterName
	}
	for _, r := range ast.Rules {
		if !match("rule", r.Name) {
			continue
		}
		prov := append([]string{fmt.Sprintf("rule %s (module %s)", r.Name, ast.Module)}, collectClauseProvenance(r.Requires)...)
		for _, in := range r.Inputs {
			if in.Name == sym {
				return formatFieldHoverMarkdown("rule", r.Name, "input", in, findResolved(r.Resolved, in.Name), prov)
			}
		}
	}
	for _, tr := range ast.Transforms {
		if !match("transform", tr.Name) {
			continue
		}
		prov := append([]string{fmt.Sprintf("transform %s (module %s)", tr.Name, ast.Module)}, collectClauseProvenance(tr.Requires)...)
		for _, in := range tr.Inputs {
			if in.Name == sym {
				return formatFieldHoverMarkdown("transform", tr.Name, "input", in, findResolved(tr.ResolvedInputs, in.Name), prov)
			}
		}
		for _, out := range tr.Outputs {
			if out.Name == sym {
				return formatFieldHoverMarkdown("transform", tr.Name, "output", out, findResolved(tr.ResolvedOutputs, out.Name), prov)
			}
		}
	}
	for _, m := range ast.Memories {
		if !match("memory", m.Name) {
			continue
		}
		prov := []string{
			fmt.Sprintf("memory %s", m.Name),
			fmt.Sprintf("epoch=%d", m.Epoch),
			fmt.Sprintf("parent_hash=%s", m.ParentHash),
			fmt.Sprintf("evolution=%s", m.Evolution),
		}
		prov = append(prov, collectClauseProvenance(m.Invariants)...)
		for _, in := range m.Inputs {
			if in.Name == sym {
				return formatFieldHoverMarkdown("memory", m.Name, "input", in, findResolved(m.Resolved, in.Name), prov)
			}
		}
	}
	return ""
}

func findProofSummary(proofs []RuleProof, unit string) string {
	for _, p := range proofs {
		if p.Unit == unit && len(p.ProvenProperties) > 0 {
			return strings.Join(p.ProvenProperties, ", ")
		}
	}
	return ""
}

// ---------- Completion (.alir Automaton Token Completion & .alang Syntax/Scope Completion) ----------

func (s *lspServer) handleCompletion(uri string, pos lspPosition) lspCompletionList {
	docKey := normalizeLSPURI(uri)
	s.mu.RLock()
	doc, ok := s.docs[docKey]
	if !ok {
		s.mu.RUnlock()
		return lspCompletionList{IsIncomplete: false, Items: []lspCompletionItem{}}
	}
	text := doc.Text
	ast := doc.Ast
	if !astHasAnyDecls(ast) && doc.HasGoodAst {
		ast = doc.LastGoodAst
	}
	s.mu.RUnlock()

	prefix := lspPrefixUpToPosition(text, pos)

	// Delegate .alir documents directly to the type-stack prefix automaton ValidateAndCompleteALIRPrefix
	if isALIRDocument(uri, text) {
		pv := ValidateAndCompleteALIRPrefix(prefix)
		st, _ := analyzeALIRPrefixState(prefix)
		items := make([]lspCompletionItem, 0, len(pv.AllowedTokens))
		for idx, tok := range pv.AllowedTokens {
			item := lspCompletionItem{
				Label:    tok,
				Kind:     alirTokenCompletionKind(tok, pv.ExpectedCategory),
				Detail:   alirTokenCompletionDetail(tok, pv.ExpectedCategory, st),
				SortText: fmt.Sprintf("%04d_%s", idx, tok),
			}
			items = append(items, item)
		}
		return lspCompletionList{IsIncomplete: false, Items: items}
	}

	// .alang documents: provide top-level forms, operators, and in-scope variable completions based on cursor prefix and enclosing scope
	return buildAlangCompletions(text, prefix, pos, ast)
}

func alirTokenCompletionKind(tok, category string) int {
	switch {
	case strings.HasPrefix(tok, "%"), strings.HasPrefix(tok, "@"):
		return 6 // Variable
	case strings.HasPrefix(tok, "ref:"):
		return 22 // Struct / Type
	case category == "opcode":
		return 3 // Function
	case category == "output_field", category == "record_field":
		return 5 // Field
	default:
		return 14 // Keyword
	}
}

func alirTokenCompletionDetail(tok, category string, st *alirAutomatonState) string {
	if st != nil {
		if strings.HasPrefix(tok, "@") {
			if id, ok := st.parseSSAID(tok); ok {
				if tk, has := st.ssaTypes[id]; has {
					return fmt.Sprintf("%s (%s, epistemic=%s)", category, tk, st.ssaEpistemic[id].String())
				}
			}
		}
		if strings.HasPrefix(tok, "%") {
			vn := strings.TrimPrefix(tok, "%")
			if tk, has := st.varTypes[vn]; has {
				return fmt.Sprintf("input %s (epistemic=%s)", tk, st.varEpistemic[vn].String())
			}
		}
	}
	return category
}

func buildAlangCompletions(text, prefix string, pos lspPosition, ast ProgramAst) lspCompletionList {
	// Extract the token prefix currently being typed before the cursor
	curStart := len(prefix)
	for curStart > 0 && !isLSPWordBoundary(prefix[curStart-1]) {
		curStart--
	}
	curWord := prefix[curStart:]
	afterLParen := curStart > 0 && prefix[curStart-1] == '('

	items := make([]lspCompletionItem, 0, 64)
	seen := map[string]bool{}
	addItem := func(label string, kind int, detail, sortGroup string) {
		if seen[label] {
			return
		}
		if curWord != "" && !strings.HasPrefix(label, curWord) {
			return
		}
		seen[label] = true
		items = append(items, lspCompletionItem{
			Label:    label,
			Kind:     kind,
			Detail:   detail,
			SortText: sortGroup + "_" + label,
		})
	}

	// 1. In-scope input and output variables (highest priority when cursor is not immediately after '(')
	enclosingKind, enclosingName := findEnclosingUnitName(text, pos.Line)
	varGroup := "0"
	if afterLParen {
		varGroup = "4"
	}
	addUnitVars := func(inputs, outputs []InputDecl, resolvedIn, resolvedOut []ResolvedField, unitLabel string) {
		rMapIn := map[string]RType{}
		for _, rf := range resolvedIn {
			rMapIn[rf.Name] = rf.Ty
		}
		for _, in := range inputs {
			detail := fmt.Sprintf("input %s (epistemic=%s) [%s]", formatTypeRefSExpr(in.Type), in.Epistemic.String(), unitLabel)
			if rt, ok := rMapIn[in.Name]; ok {
				detail = fmt.Sprintf("input %s (epistemic=%s) [%s]", strings.Trim(formatBoundedRTypeMarkdown(&rt, &in.Type), "`"), rt.Epistemic.String(), unitLabel)
			}
			addItem(in.Name, 6, detail, varGroup)
		}
		rMapOut := map[string]RType{}
		for _, rf := range resolvedOut {
			rMapOut[rf.Name] = rf.Ty
		}
		for _, out := range outputs {
			detail := fmt.Sprintf("output %s (epistemic=%s) [%s]", formatTypeRefSExpr(out.Type), out.Epistemic.String(), unitLabel)
			if rt, ok := rMapOut[out.Name]; ok {
				detail = fmt.Sprintf("output %s (epistemic=%s) [%s]", strings.Trim(formatBoundedRTypeMarkdown(&rt, &out.Type), "`"), rt.Epistemic.String(), unitLabel)
			}
			addItem(out.Name, 6, detail, varGroup)
		}
	}

	matchedEnclosing := false
	for _, r := range ast.Rules {
		if enclosingKind == "rule" && enclosingName == r.Name {
			addUnitVars(r.Inputs, nil, r.Resolved, nil, "rule "+r.Name)
			matchedEnclosing = true
		}
	}
	for _, tr := range ast.Transforms {
		if enclosingKind == "transform" && enclosingName == tr.Name {
			addUnitVars(tr.Inputs, tr.Outputs, tr.ResolvedInputs, tr.ResolvedOutputs, "transform "+tr.Name)
			matchedEnclosing = true
		}
	}
	for _, m := range ast.Memories {
		if enclosingKind == "memory" && enclosingName == m.Name {
			addUnitVars(m.Inputs, nil, m.Resolved, nil, "memory "+m.Name)
			matchedEnclosing = true
		}
	}
	if !matchedEnclosing {
		for _, r := range ast.Rules {
			addUnitVars(r.Inputs, nil, r.Resolved, nil, "rule "+r.Name)
		}
		for _, tr := range ast.Transforms {
			addUnitVars(tr.Inputs, tr.Outputs, tr.ResolvedInputs, tr.ResolvedOutputs, "transform "+tr.Name)
		}
		for _, m := range ast.Memories {
			addUnitVars(m.Inputs, nil, m.Resolved, nil, "memory "+m.Name)
		}
	}

	// 2. Declared named types and World symbols
	for _, td := range ast.Types {
		addItem(td.Name, 22, "type "+formatTypeRefSExpr(td.Ref), "1")
	}
	for _, w := range ast.Worlds {
		addItem(w.Name, 22, fmt.Sprintf("world %s (epoch=%d)", w.Name, w.Epoch), "1")
		for _, ent := range w.Entities {
			addItem(ent.ID, 6, fmt.Sprintf("entity %s (%s) [world %s]", ent.ID, ent.Kind, w.Name), "1")
		}
		for _, f := range w.Facts {
			addItem(f.ID, 6, fmt.Sprintf("fact %s [world %s]", f.ID, w.Name), "1")
		}
		for _, th := range w.Threads {
			addItem(th.ID, 6, fmt.Sprintf("thread %s (%s) [world %s]", th.ID, th.Status, w.Name), "1")
		}
	}

	// 3. Top-level declaration forms
	topForms := []struct {
		name   string
		detail string
	}{
		{"module", "Top-level module declaration"},
		{"import", "Modular DAG file import with optional SHA-256 pin"},
		{"skill", "Top-level Dual-Brain Agent Skill declaration"},
		{"type", "Named bounded type declaration"},
		{"rule", "Formal verification rule unit"},
		{"transform", "128-bit deterministic computation & epistemic promotion unit"},
		{"memory", "Crystallized memory ledger unit with Merkle provenance"},
		{"flow", "Principal-bound product automaton workflow"},
		{"protocol", "Multiparty Session Type (MPST) A2A protocol"},
		{"world", "Non-numeric semantic state graph, epistemic lens & handoff contract"},
	}
	for _, tf := range topForms {
		addItem(tf.name, 14, tf.detail, "2")
	}

	// 4. Built-in operators
	opNames := make([]string, 0, len(ops))
	for k := range ops {
		opNames = append(opNames, k)
	}
	sort.Strings(opNames)
	for _, op := range opNames {
		detail := "A-Lang operator"
		if d, ok := alangBuiltinDocs[op]; ok {
			detail = d
		}
		addItem(op, 3, detail, "3")
	}

	// 5. Block clauses, types, and epistemic lattice keywords
	clauseKws := []string{
		"inputs", "outputs", "require", "emit", "ensures", "invariant",
		"epoch", "parent_hash", "parent", "evolution", "epistemic", "note", "author", "sha256",
		"states", "start", "ends", "effects", "gates", "budget",
		"require_gate", "require_rule", "edge", "action", "passes",
		"clears_gates", "clears_rules", "requires_rule", "uses_budget", "max_loops",
		"roles", "deadline_ms", "step", "choice", "branch", "loop_to",
		"entity", "kind", "attr", "since", "fact", "keywords", "rel",
		"lens", "knows", "suspects", "blind_to", "thread", "status",
		"planted", "active", "advanced", "resolved", "abandoned",
		"planted_at", "must_resolve_by", "owner", "handoff", "target",
		"goal", "must_advance", "must_keep", "forbid", "forbid_leak", "sticky",
		"int", "decimal", "str", "bool", "date", "enum", "record", "vec", "opinion",
		"axiom", "verified", "grounded", "claim", "untrusted",
		"tighten", "relax", "round_floor", "round_ceil", "round_half_even",
		"true", "false",
	}
	for _, kw := range clauseKws {
		addItem(kw, 14, "A-Lang keyword", "5")
	}

	sort.SliceStable(items, func(i, j int) bool {
		return items[i].SortText < items[j].SortText
	})
	return lspCompletionList{IsIncomplete: false, Items: items}
}

var alangBuiltinDocs = map[string]string{
	"=":                "Strict equality `(= a b) -> bool` (no implicit cast).",
	"!=":               "Strict inequality `(!= a b) -> bool` (no implicit cast).",
	"<":                "Strict less-than `(< a b) -> bool` over `(int, int)`, `(decimal, decimal)`, or `(date, date)`.",
	"<=":               "Strict less-or-equal `(<= a b) -> bool` over `(int, int)`, `(decimal, decimal)`, or `(date, date)`.",
	">":                "Strict greater-than `(> a b) -> bool` over `(int, int)`, `(decimal, decimal)`, or `(date, date)`.",
	">=":               "Strict greater-or-equal `(>= a b) -> bool` over `(int, int)`, `(decimal, decimal)`, or `(date, date)`.",
	"+":                "Exact addition `(+ a b)` over `(int, int)` or same-scale `(decimal, decimal)`.",
	"-":                "Exact subtraction `(- a b)` over `(int, int)` or same-scale `(decimal, decimal)`.",
	"and":              "Logical conjunction `(and b1 b2 ...) -> bool`.",
	"or":               "Logical disjunction `(or b1 b2 ...) -> bool`.",
	"not":              "Logical negation `(not b) -> bool`.",
	"implies":          "Logical implication `(implies p q) -> bool`.",
	"if":               "Typed conditional `(if cond then_val else_val) -> T`.",
	"in":               "Set membership `(in x v1 v2 ...) -> bool`.",
	"len":              "Length `(len s_or_vec) -> int`.",
	"min":              "Minimum `(min a b)` over `(int, int)` or `(decimal, decimal)`.",
	"max":              "Maximum `(max a b)` over `(int, int)` or `(decimal, decimal)`.",
	"abs":              "Absolute value `(abs x)` over `int` or `decimal`.",
	"trim":             "Trim whitespace `(trim s) -> str`.",
	"upper":            "Uppercase `(upper s) -> str`.",
	"lower":            "Lowercase `(lower s) -> str`.",
	"date":             "ISO date literal `(date \"YYYY-MM-DD\") -> date`.",
	"date_diff":        "Days between two dates `(date_diff d1 d2) -> int`.",
	"get":              "Record field projection `(get rec field) -> FieldType`.",
	"record_lit":       "Record literal constructor `(record_lit TypeName (f1 v1) ...) -> TypeName`.",
	"scale_mul":        "Deterministic fixed-point linear scaling `(scale_mul val num denom round_mode)` with constant `num`/`denom`.",
	"mul_bounded":      "Safe bounded multiplication `(mul_bounded a b)` over `(int, int)`, `(decimal, int)`, or `(int, decimal)` with int64 overflow verification.",
	"let":              "Local lexical binding `(let ((x expr) ...) body)` supporting sequential bindings and shadowing.",
	"opinion":          "Jøsang subjective logic opinion `(opinion b d u a) -> opinion` (`b+d+u=1_000_000`).",
	"belief":           "Extract belief mass `(belief op) -> int` (`0..1_000_000`).",
	"disbelief":        "Extract disbelief mass `(disbelief op) -> int` (`0..1_000_000`).",
	"uncertainty":      "Extract uncertainty mass `(uncertainty op) -> int` (`0..1_000_000`).",
	"expected_prob":    "Projected probability `(expected_prob op) -> int` (`b + floor(u*a/1_000_000)`).",
	"consensus":        "Jøsang cumulative fusion `(consensus op1 op2) -> opinion` (forbids shared evidence ancestry).",
	"decay":            "Evidence decay `(decay op factor_ppm) -> opinion` (shifts mass back to uncertainty).",
	"promote_quorum":   "Epistemic promotion to `grounded` `(promote_quorum val op min_b max_u)` (Z3-verified obligation).",
	"promote_verified": "Epistemic promotion to `verified` `(promote_verified val guard_bool)` (Z3-verified obligation).",
}
