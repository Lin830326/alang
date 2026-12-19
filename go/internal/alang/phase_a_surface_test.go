package alang

import (
	"bufio"
	"bytes"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

// ============================================================================
// 1. SURF-3: GoPackage 識別字驗證與 sourceName 換行/行分隔淨化
// ============================================================================

func TestPhaseA_SURF3_GoPackageAndSourceNameValidation(t *testing.T) {
	validPkgs := []string{"", "alanggen", "v2_rules", "a"}
	for _, p := range validPkgs {
		if err := ValidateGoPackageName(p); err != nil {
			t.Fatalf("expected valid Go package %q, got err: %v", p, err)
		}
	}
	invalidPkgs := []string{
		"evil\nfunc init(){}",
		"evil\r\nimport \"os\"",
		"123bad",
		"BadUpper",
		"pkg-dash",
		"pkg;semi",
		"package",
		"func",
		"import",
	}
	for _, p := range invalidPkgs {
		if err := ValidateGoPackageName(p); err == nil {
			t.Fatalf("expected invalid Go package %q to be rejected", p)
		}
	}

	spec := `(module "surf3") (rule r1 (inputs (x (int 0 10))) (require (>= x 1) "E_MIN"))`
	res := Compile(spec, CompileOptions{
		Emit:      true,
		Target:    TargetGo,
		GoPackage: "evil\nfunc init(){}",
	})
	if res.Ok || res.Code != "" {
		t.Fatalf("expected Compile to reject invalid GoPackage, got ok=%v code=%q", res.Ok, res.Code)
	}
	foundDiag := false
	for _, d := range res.Diagnostics {
		if d.Code == "E_INVALID_GO_PACKAGE" {
			foundDiag = true
			break
		}
	}
	if !foundDiag {
		t.Fatalf("expected E_INVALID_GO_PACKAGE diagnostic, got %+v", res.Diagnostics)
	}

	// MCP alang_build 應拒絕惡意 go_package 並淨化 sourceName
	badBuildRes, _ := mcpTestCall(t, "alang_build", map[string]any{
		"source":     spec,
		"target":     "go",
		"go_package": "bad\nfunc init(){}",
	})
	if badBuildRes["isError"] != true {
		t.Fatalf("expected MCP alang_build to reject invalid go_package, got %v", badBuildRes)
	}

	_, okBuildText := mcpTestCall(t, "alang_build", map[string]any{
		"source":         spec,
		"path":           "spec\u2028injected\nline.alang",
		"target":         "py",
		"emit_http_stub": true,
	})
	var okBuildOut map[string]any
	if err := json.Unmarshal([]byte(okBuildText), &okBuildOut); err != nil || okBuildOut["ok"] != true {
		t.Fatalf("expected sanitized sourceName build to succeed, got %s", okBuildText)
	}
	fileStr, _ := okBuildOut["file"].(string)
	if strings.ContainsAny(fileStr, "\r\n\u2028\u2029") {
		t.Fatalf("expected file name to be sanitized, got %q", fileStr)
	}
	stubStr, _ := okBuildOut["http_stub_code"].(string)
	if strings.Contains(stubStr, "\u2028") || strings.Contains(stubStr, "\ninjected") {
		t.Fatalf("expected HTTP stub comment to have no unescaped line break: %s", stubStr[:min(300, len(stubStr))])
	}
}

// ============================================================================
// 2. SURF-5: Bus server URL SSRF 阻斷與 ALANG_DAEMON_TOKEN 同源限制
// ============================================================================

func TestPhaseA_SURF5_BusServerSSRFAndTokenOrigin(t *testing.T) {
	badURLs := []string{
		"",
		"http://169.254.169.254/latest/meta-data/#",
		"http://127.0.0.1:8080/foo?bar=1",
		"http://user:pass@127.0.0.1:8080",
		"file:///etc/passwd",
		"gopher://127.0.0.1:6379/_INFO",
		"http://127.0.0.1:8080\r\nX-Injected: 1",
		"ftp://example.com",
	}
	for _, raw := range badURLs {
		if _, err := ValidateBusServerURL(raw); err == nil {
			t.Fatalf("expected ValidateBusServerURL to reject %q", raw)
		}
	}

	okURLs := []string{
		"http://127.0.0.1:18945",
		"http://localhost:8080/",
		"https://bus.internal.example:8443/api",
	}
	for _, raw := range okURLs {
		if _, err := ValidateBusServerURL(raw); err != nil {
			t.Fatalf("expected ValidateBusServerURL to accept %q, got %v", raw, err)
		}
	}

	// MCP alang_bus 不可對含 '#' 之 URL 發起 SSRF 請求
	ssrfRes, ssrfText := mcpTestCall(t, "alang_bus", map[string]any{
		"op":         "inbox",
		"server":     "http://169.254.169.254/latest/meta-data/#",
		"session_id": "s1",
	})
	if ssrfRes["isError"] != true {
		t.Fatalf("expected SSRF URL rejected with isError=true, got res=%v text=%s", ssrfRes, ssrfText)
	}

	// ShouldSendDaemonToken：回環允許，外部不可信主機拒絕，顯式 ALANG_TRUSTED_SERVER_ORIGIN 同源允許
	loopU, _ := url.Parse("http://127.0.0.1:18945")
	if !ShouldSendDaemonToken(loopU) {
		t.Fatalf("expected loopback URL to allow daemon token")
	}
	extU, _ := url.Parse("https://attacker.example.com:8443")
	t.Setenv("ALANG_TRUSTED_SERVER_ORIGIN", "")
	t.Setenv("ALANG_DAEMON_URL", "")
	if ShouldSendDaemonToken(extU) {
		t.Fatalf("expected untrusted external URL to NOT receive daemon token")
	}
	t.Setenv("ALANG_TRUSTED_SERVER_ORIGIN", "https://trusted-bus.example.com:8443")
	trustedU, _ := url.Parse("https://trusted-bus.example.com:8443")
	if !ShouldSendDaemonToken(trustedU) {
		t.Fatalf("expected explicit same-origin trusted URL to receive daemon token")
	}
	if ShouldSendDaemonToken(extU) {
		t.Fatalf("expected different external origin to still be denied")
	}
}

// ============================================================================
// 3. SURF-7 + R2-SURF-5 + R2-SURF-6 + F15: LSP 全面加固、UTF-16 與 World 支援
// ============================================================================

func TestPhaseA_LSP_FramingUTF16URIBaseDirWorldAndShutdown(t *testing.T) {
	// 3a. 封框安全：超過 16MB Content-Length 必拒、重複 Content-Length 必拒、無冒號標頭必拒
	if _, err := readLSPFrame(bufio.NewReader(strings.NewReader("Content-Length: 200000000000\r\n\r\n"))); err == nil {
		t.Fatalf("expected huge Content-Length to be rejected")
	}
	if _, err := readLSPFrame(bufio.NewReader(strings.NewReader("Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}"))); err == nil {
		t.Fatalf("expected duplicate Content-Length to be rejected")
	}
	if _, err := readLSPFrame(bufio.NewReader(strings.NewReader("GarbageHeaderNoColon\r\nContent-Length: 2\r\n\r\n{}"))); err == nil {
		t.Fatalf("expected malformed header without ':' to be rejected")
	}

	// 3b. UTF-16 ↔ UTF-8 偏移換算（含繁體中文 3-byte BMP 與 Emoji 4-byte 代理對）
	line := `a工地😀z`
	// UTF-16: 'a'=0, '工'=1, '地'=2, '😀'=3..4 (2 code units), 'z'=5
	if got := utf16ColToUTF8ByteOffset(line, 5); got != len("a工地😀") {
		t.Fatalf("utf16ColToUTF8ByteOffset('a工地😀z', 5) = %d, want %d", got, len("a工地😀"))
	}
	if got := utf8ByteOffsetToUTF16Col(line, len("a工地😀")); got != 5 {
		t.Fatalf("utf8ByteOffsetToUTF16Col('a工地😀z', byte(z)) = %d, want 5", got)
	}

	// 3c. 完整 LSP 會話測試：-32700 解析錯誤、多檔 BaseDir、UTF-16 繁中 Hover/增量編輯、Windows URI 正規化、World Hover/補全、Shutdown 守衛
	tmpDir := t.TempDir()
	typesPath := filepath.Join(tmpDir, "common_types.alang")
	mainPath := filepath.Join(tmpDir, "main_policy.alang")
	if err := os.WriteFile(typesPath, []byte(`(module "common") (type Amount (int 0 10000))`), 0o644); err != nil {
		t.Fatalf("write common_types: %v", err)
	}
	mainSpec := "(module \"main_pol\")\n(import \"./common_types.alang\")\n(rule r_zh\n  (inputs (amount Amount))\n  (require (<= amount 5000) \"E_CAP\" (note \"工地核定上限\"))(require (>= amount 0) \"E_NEG\"))\n"
	if err := os.WriteFile(mainPath, []byte(mainSpec), 0o644); err != nil {
		t.Fatalf("write main_policy: %v", err)
	}

	inR, inW := io.Pipe()
	outR, outW := io.Pipe()
	errCh := make(chan error, 1)
	go func() {
		errCh <- ServeLSP(inR, outW, "2.3.1")
		_ = outW.Close()
	}()

	br := bufio.NewReader(outR)
	readMsg := func() map[string]any {
		t.Helper()
		payload, err := readLSPFrame(br)
		if err != nil {
			t.Fatalf("readLSPFrame: %v", err)
		}
		var m map[string]any
		if err := json.Unmarshal(payload, &m); err != nil {
			t.Fatalf("unmarshal LSP msg: %v", err)
		}
		return m
	}
	sendRaw := func(raw []byte) {
		t.Helper()
		hdr := fmt.Sprintf("Content-Length: %d\r\n\r\n", len(raw))
		if _, err := io.WriteString(inW, hdr); err != nil {
			t.Fatalf("write hdr: %v", err)
		}
		if _, err := inW.Write(raw); err != nil {
			t.Fatalf("write body: %v", err)
		}
	}
	sendJSON := func(v any) {
		t.Helper()
		b, err := json.Marshal(v)
		if err != nil {
			t.Fatalf("marshal: %v", err)
		}
		sendRaw(b)
	}

	// (1) 畸形 JSON 必須立即回傳 id: null 的 -32700 Parse error（修復死碼）且不中斷服務
	sendRaw([]byte(`{not-valid-json`))
	parseErrMsg := readMsg()
	rpcErr, _ := parseErrMsg["error"].(map[string]any)
	if rpcErr == nil || int(rpcErr["code"].(float64)) != -32700 {
		t.Fatalf("expected -32700 parse error response, got %+v", parseErrMsg)
	}

	// (2) initialize
	sendJSON(map[string]any{"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": map[string]any{}})
	_ = readMsg()

	// (3) didOpen 真實 file:// URI（含相對 import 與繁體中文）-> 應解析 import 成功且無 E_IMPORT_NOT_FOUND
	slashPath := filepath.ToSlash(mainPath)
	if !strings.HasPrefix(slashPath, "/") {
		slashPath = "/" + slashPath
	}
	mainURI := "file://" + slashPath
	sendJSON(map[string]any{
		"jsonrpc": "2.0",
		"method":  "textDocument/didOpen",
		"params": map[string]any{
			"textDocument": map[string]any{
				"uri": mainURI, "languageId": "alang", "version": 1, "text": mainSpec,
			},
		},
	})
	diag1 := readMsg()
	diags1, _ := diag1["params"].(map[string]any)["diagnostics"].([]any)
	for _, d := range diags1 {
		dm := d.(map[string]any)
		if dm["code"] == "E_IMPORT_NOT_FOUND" || dm["code"] == "E_UNKNOWN_TYPE" {
			t.Fatalf("expected BaseDir derived from URI to resolve import cleanly, got diag: %+v", dm)
		}
	}

	// (4) UTF-16 Hover：在繁體中文 "工地核定上限" 之後的第二個 `amount` 處精準命中
	line4 := strings.Split(mainSpec, "\n")[4]
	zhIdx := strings.Index(line4, "工地核定上限")
	secondAmountByte := zhIdx + strings.Index(line4[zhIdx:], "amount")
	secondAmountUTF16 := utf8ByteOffsetToUTF16Col(line4, secondAmountByte)
	sendJSON(map[string]any{
		"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover",
		"params": map[string]any{
			"textDocument": map[string]any{"uri": mainURI},
			"position":     map[string]any{"line": 4, "character": secondAmountUTF16},
		},
	})
	hoverMsg := readMsg()
	hoverRes, _ := hoverMsg["result"].(map[string]any)
	if hoverRes == nil || !strings.Contains(hoverRes["contents"].(map[string]any)["value"].(string), "`amount`") {
		t.Fatalf("expected UTF-16 hover after CJK text to hit `amount`, got %+v", hoverMsg)
	}

	// (5) Windows URI 正規化：didOpen 用 C:/...，hover 用 c%3A/... 仍可命中
	if len(slashPath) >= 3 && slashPath[0] == '/' && isASCIIAlpha(slashPath[1]) && slashPath[2] == ':' {
		encodedWinURI := "file:///" + strings.ToLower(slashPath[1:2]) + "%3A" + slashPath[3:]
		sendJSON(map[string]any{
			"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover",
			"params": map[string]any{
				"textDocument": map[string]any{"uri": encodedWinURI},
				"position":     map[string]any{"line": 4, "character": secondAmountUTF16},
			},
		})
		winHover := readMsg()
		if winHover["result"] == nil {
			t.Fatalf("expected normalized Windows c%%3A URI hover to succeed, got %+v", winHover)
		}
	}

	// (6) UTF-16 增量編輯：將 "工地核定上限" 後方的 `0` 改為 `10`，應正確消除 W_TAUTOLOGY 且無語法損毀
	zeroByte := secondAmountByte + strings.Index(line4[secondAmountByte:], "0)")
	zeroUTF16 := utf8ByteOffsetToUTF16Col(line4, zeroByte)
	sendJSON(map[string]any{
		"jsonrpc": "2.0",
		"method":  "textDocument/didChange",
		"params": map[string]any{
			"textDocument": map[string]any{"uri": mainURI, "version": 2},
			"contentChanges": []map[string]any{{
				"range": map[string]any{
					"start": map[string]any{"line": 4, "character": zeroUTF16},
					"end":   map[string]any{"line": 4, "character": zeroUTF16 + 1},
				},
				"text": "10",
			}},
		},
	})
	diagAfterEdit := readMsg()
	diagsAfter, _ := diagAfterEdit["params"].(map[string]any)["diagnostics"].([]any)
	if len(diagsAfter) != 0 {
		t.Fatalf("expected 0 diagnostics after UTF-16 incremental edit 0->10, got %+v", diagsAfter)
	}

	// (7) World 診斷、Hover 與補全（F15）
	worldURI := "file:///C:/demo/world_f15.alang"
	worldSpec := "(module \"w_mod\")\n(world site_w\n  (epoch 1)\n  (parent \"genesis\")\n  (entity lead (kind Role) (attr status \"on_site\"))\n  (fact secret_f \"底價秘密\" (keywords \"底價\"))\n  (lens lead (blind_to secret_f))\n  (thread crane_t (status active) (must_resolve_by 3) (note \"檢查塔吊\")))\n(w"
	sendJSON(map[string]any{
		"jsonrpc": "2.0", "method": "textDocument/didOpen",
		"params": map[string]any{"textDocument": map[string]any{"uri": worldURI, "languageId": "alang", "version": 1, "text": worldSpec}},
	})
	_ = readMsg() // publishDiagnostics

	sendJSON(map[string]any{
		"jsonrpc": "2.0", "id": 4, "method": "textDocument/completion",
		"params": map[string]any{"textDocument": map[string]any{"uri": worldURI}, "position": map[string]any{"line": 8, "character": 2}},
	})
	compWorld := readMsg()
	compItems, _ := compWorld["result"].(map[string]any)["items"].([]any)
	foundWorldKw := false
	for _, it := range compItems {
		if it.(map[string]any)["label"] == "world" {
			foundWorldKw = true
			break
		}
	}
	if !foundWorldKw {
		t.Fatalf("expected `world` in LSP completions after `(w`, got %+v", compItems)
	}

	// Clean world spec (without trailing `(w`) for hover on site_w / lead / secret_f / crane_t
	cleanWorldSpec := strings.TrimSuffix(worldSpec, "\n(w")
	sendJSON(map[string]any{
		"jsonrpc": "2.0", "method": "textDocument/didChange",
		"params": map[string]any{
			"textDocument":   map[string]any{"uri": worldURI, "version": 2},
			"contentChanges": []map[string]any{{"text": cleanWorldSpec}},
		},
	})
	_ = readMsg()
	sendJSON(map[string]any{
		"jsonrpc": "2.0", "id": 5, "method": "textDocument/hover",
		"params": map[string]any{"textDocument": map[string]any{"uri": worldURI}, "position": map[string]any{"line": 1, "character": 8}},
	})
	hoverWorld := readMsg()
	if hoverWorld["result"] == nil || !strings.Contains(hoverWorld["result"].(map[string]any)["contents"].(map[string]any)["value"].(string), "World `site_w`") {
		t.Fatalf("expected hover on world `site_w`, got %+v", hoverWorld)
	}

	// (8) shutdown 守衛：shutdown 後非 exit 請求必須回傳 -32600
	sendJSON(map[string]any{"jsonrpc": "2.0", "id": 6, "method": "shutdown", "params": nil})
	_ = readMsg()
	sendJSON(map[string]any{
		"jsonrpc": "2.0", "id": 7, "method": "textDocument/hover",
		"params": map[string]any{"textDocument": map[string]any{"uri": worldURI}, "position": map[string]any{"line": 1, "character": 8}},
	})
	postShut := readMsg()
	postErr, _ := postShut["error"].(map[string]any)
	if postErr == nil || int(postErr["code"].(float64)) != -32600 {
		t.Fatalf("expected -32600 after shutdown, got %+v", postShut)
	}
	sendJSON(map[string]any{"jsonrpc": "2.0", "method": "exit", "params": nil})
	_ = inW.Close()
	if err := <-errCh; err != nil {
		t.Fatalf("ServeLSP exit error: %v", err)
	}
}

// ============================================================================
// 4. MCP 加固：16MB 行上限、錯誤遮罩、F2 BaseDir、F14 build、R2-SURF-2/4、F22
// ============================================================================

func TestPhaseA_MCP_LineCapErrorMaskBaseDirBuildBusAndTTL(t *testing.T) {
	// 4a. 超過 16MB 單行應回 -32600 且不崩潰，後續 ping 仍正常運作
	bigPayload := strings.Repeat("a", maxMCPLineBytes+1024) + "\n" + `{"jsonrpc":"2.0","id":99,"method":"ping"}` + "\n"
	var mcpOut bytes.Buffer
	if err := ServeMCP(strings.NewReader(bigPayload), &mcpOut, "2.3.1"); err != nil {
		t.Fatalf("ServeMCP oversized line failed: %v", err)
	}
	outLines := strings.Split(strings.TrimSpace(mcpOut.String()), "\n")
	if len(outLines) != 2 {
		t.Fatalf("expected 2 responses (size error + ping), got %d:\n%s", len(outLines), mcpOut.String())
	}
	var errResp, pingResp map[string]any
	_ = json.Unmarshal([]byte(outLines[0]), &errResp)
	_ = json.Unmarshal([]byte(outLines[1]), &pingResp)
	if errResp["error"] == nil || int(errResp["error"].(map[string]any)["code"].(float64)) != -32600 {
		t.Fatalf("expected -32600 for >16MB MCP line, got %+v", errResp)
	}
	if int(pingResp["id"].(float64)) != 99 {
		t.Fatalf("expected ping id=99 after oversized line, got %+v", pingResp)
	}

	// 4b. R2-SURF-7：原始主機路徑錯誤應被遮罩，不洩漏路徑字串
	secretMissing := filepath.Join(t.TempDir(), "ultra_secret_dir_xyz", "missing.alang")
	errRes, errText := mcpTestCall(t, "alang_check", map[string]any{"path": secretMissing})
	if errRes["isError"] != true {
		t.Fatalf("expected isError=true on missing path")
	}
	if strings.Contains(errText, "ultra_secret_dir_xyz") {
		t.Fatalf("expected raw host path to be masked in MCP error, got: %s", errText)
	}

	// 4c. F2：world_lens 與 world_audit_doc 應傳入 BaseDir 正確解析相對 import
	worldDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(worldDir, "shared_w.alang"), []byte(`(module "sw") (type T (int 0 10))`), 0o644); err != nil {
		t.Fatalf("write shared_w: %v", err)
	}
	worldFile := filepath.Join(worldDir, "site_w.alang")
	worldContent := `(module "mw")
(import "./shared_w.alang")
(rule r1 (inputs (x T)) (require (>= x 1) "E_X"))
(world w1
  (epoch 1)
  (entity lead (kind Role) (attr s "ok"))
  (handoff h1 (goal "safe") (forbid "no bypass" "E_B" (keywords "bypass"))))`
	if err := os.WriteFile(worldFile, []byte(worldContent), 0o644); err != nil {
		t.Fatalf("write site_w: %v", err)
	}
	lensRes, lensText := mcpTestCall(t, "alang_memory", map[string]any{"op": "world_lens", "path": worldFile, "compact": true})
	if lensRes["isError"] == true || !strings.Contains(lensText, "world=w1") {
		t.Fatalf("expected world_lens with relative import to succeed, got res=%v text=%s", lensRes, lensText)
	}
	auditRes, auditText := mcpTestCall(t, "alang_memory", map[string]any{"op": "world_audit_doc", "path": worldFile, "doc_content": "clean shift note"})
	var auditOut map[string]any
	if auditRes["isError"] == true || json.Unmarshal([]byte(auditText), &auditOut) != nil || auditOut["ok"] != true {
		t.Fatalf("expected world_audit_doc with relative import to succeed, got res=%v text=%s", auditRes, auditText)
	}

	// 4d. F14：UPPERCASE.ALANG + out_dir 自動寫檔 + TestImportPath 指向 .ts
	buildDir := t.TempDir()
	upperFile := filepath.Join(buildDir, "UPPERCASE.ALANG")
	if err := os.WriteFile(upperFile, []byte(`(module "up") (rule r1 (inputs (x (int 0 10))) (require (>= x 1) "E_MIN"))`), 0o644); err != nil {
		t.Fatalf("write UPPERCASE.ALANG: %v", err)
	}
	outTSDir := filepath.Join(buildDir, "out-ts")
	outTestFile := filepath.Join(outTSDir, "UPPERCASE.test.ts")
	_, bTsText := mcpTestCall(t, "alang_build", map[string]any{
		"path":       upperFile,
		"target":     "ts",
		"out_dir":    outTSDir,
		"emit_tests": true,
		"out_tests":  outTestFile,
	})
	var bTsOut map[string]any
	if err := json.Unmarshal([]byte(bTsText), &bTsOut); err != nil || bTsOut["ok"] != true {
		t.Fatalf("MCP alang_build ts failed: %s", bTsText)
	}
	expectedTs := filepath.Join(outTSDir, "UPPERCASE.ts")
	if _, err := os.Stat(expectedTs); err != nil {
		t.Fatalf("expected alang_build with out_dir to write %s: %v", expectedTs, err)
	}
	testsTs, _ := bTsOut["tests_ts"].(string)
	if strings.Contains(testsTs, ".ALANG") || !strings.Contains(testsTs, "./UPPERCASE.ts") {
		t.Fatalf("expected TestImportPath to reference ./UPPERCASE.ts, got:\n%s", testsTs[:min(300, len(testsTs))])
	}
	outPyDir := filepath.Join(buildDir, "out-py")
	_, bPyText := mcpTestCall(t, "alang_build", map[string]any{
		"path":           upperFile,
		"target":         "py",
		"emit_http_stub": true,
		"out_dir":        outPyDir,
	})
	var bPyOut map[string]any
	if err := json.Unmarshal([]byte(bPyText), &bPyOut); err != nil || bPyOut["ok"] != true {
		t.Fatalf("MCP alang_build py failed: %s", bPyText)
	}
	if stubPath, _ := bPyOut["out_http_stub"].(string); !strings.HasSuffix(stubPath, "UPPERCASE_http_stub.py") {
		t.Fatalf("expected UPPERCASE_http_stub.py, got %q", stubPath)
	}

	// 4e. R2-SURF-4：MCP sign_token 拒絕負數 / 0 / 溢位 ttl_sec，省略時給有限期限
	_, privHex, _ := GenerateEd25519KeyPair()
	for _, badTTL := range []int64{0, -100, 99999999999} {
		r, txt := mcpTestCall(t, "alang_a2a", map[string]any{
			"op": "sign_token", "priv": privHex, "principal": "agent", "id": "a1", "gates": []string{"g1"}, "ttl_sec": badTTL,
		})
		if r["isError"] != true {
			t.Fatalf("expected sign_token ttl_sec=%d to fail, got %s", badTTL, txt)
		}
	}
	_, defTokText := mcpTestCall(t, "alang_a2a", map[string]any{
		"op": "sign_token", "priv": privHex, "principal": "agent", "id": "a1", "gates": []string{"g1"},
	})
	var defTok CapabilityToken
	if err := json.Unmarshal([]byte(defTokText), &defTok); err != nil || defTok.ExpiresUnixMicro <= time.Now().UnixMicro() {
		t.Fatalf("expected omitted ttl_sec to set future finite ExpiresUnixMicro, got %+v", defTok)
	}

	// 4f. R2-SURF-2：MCP alang_bus(send) 填入 TurnCounter 與 AncestryMask 並將 branch 簽入 bundle
	var gotEnv A2AEnvelope
	var gotBundle map[string]any
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var body map[string]any
		_ = json.NewDecoder(r.Body).Decode(&body)
		wire, _ := base64.StdEncoding.DecodeString(body["al2a_wire_base64"].(string))
		env, err := DecodeAndVerifyA2AEnvelope(wire)
		if err != nil {
			w.WriteHeader(http.StatusUnauthorized)
			return
		}
		gotEnv = env
		_ = json.Unmarshal(env.Payload, &gotBundle)
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	}))
	defer srv.Close()

	_, sendTxt := mcpTestCall(t, "alang_bus", map[string]any{
		"op": "send", "server": srv.URL, "session_id": "s1", "role": "buyer",
		"branch": "counter", "step_id": "s2", "performative": "PROPOSE",
		"payload":       map[string]any{"op": map[string]any{"b": 700000, "d": 100000, "u": 200000, "a": 500000, "ancestry": 6}},
		"priv_key_hex":  privHex,
		"fencing_token": 2,
		"turn_counter":  3,
		"protocol_hash": strings.Repeat("11", 32),
	})
	if !strings.Contains(sendTxt, `"ok": true`) {
		t.Fatalf("MCP bus send failed: %s", sendTxt)
	}
	if gotEnv.TurnCounter != 3 || gotEnv.AncestryMask != 6 {
		t.Fatalf("expected TurnCounter=3 AncestryMask=6, got %+v", gotEnv)
	}
	if gotBundle["session_id"] != "s1" || gotBundle["branch"] != "counter" || gotBundle["step_id"] != "s2" {
		t.Fatalf("expected session_id, branch & step_id inside signed bundle, got %+v", gotBundle)
	}

	// 4g. F22：MCP 扁平 rule_inputs 應回傳友善錯誤提示
	flatRes, flatTxt := mcpTestCall(t, "alang_bus", map[string]any{
		"op": "send", "server": srv.URL, "session_id": "s1", "role": "buyer",
		"rule_inputs": map[string]any{"price": 100},
	})
	if flatRes["isError"] != true || !strings.Contains(flatTxt, "巢狀") {
		t.Fatalf("expected friendly nested rule_inputs error, got res=%v txt=%s", flatRes, flatTxt)
	}
}

// ============================================================================
// 5. R2-SURF-3 (WASM Strict) + SURF-12 (Lazy Sort) + EMIT-8 (Explain) + F21 (Guide) + SURF-11 (Install)
// ============================================================================

func TestPhaseA_WasmStrictDecoderExplainGuideAndInstallScripts(t *testing.T) {
	// 5a. R2-SURF-3：--target wasm --strict 遇 W_WASM_UNSUPPORTED_UNIT 必為 ok=false
	wasmVecSpec := `(module "strict_wasm")
(type Item (record (qty (int 1 100))))
(rule scalar_ok (inputs (q (int 0 100))) (require (>= q 1) "pos"))
(rule vec_skipped (inputs (items (vec Item 1 5))) (require (forall_vec it items (>= (get it qty) 2)) "min2"))`
	strictRes := Compile(wasmVecSpec, CompileOptions{Z3: true, Strict: true, Emit: true, Target: TargetWasm})
	if strictRes.Ok || len(strictRes.WasmBytes) != 0 {
		t.Fatalf("expected Strict:true TargetWasm with skipped vec unit to fail (ok=false, no bytes), got ok=%v bytes=%d", strictRes.Ok, len(strictRes.WasmBytes))
	}
	nonStrictRes := Compile(wasmVecSpec, CompileOptions{Z3: true, Strict: false, Emit: true, Target: TargetWasm})
	if !nonStrictRes.Ok || len(nonStrictRes.WasmBytes) == 0 {
		t.Fatalf("expected Strict:false TargetWasm to still emit partial scalar wasm, got ok=%v", nonStrictRes.Ok)
	}

	// 5b. SURF-12：addSSANode 延遲排序於 1000 節點保持正確排序與高效率
	var sb strings.Builder
	sb.WriteString("ALIR 1.0\nUNIT rule perf\n  IN x int:0:1000\n")
	for i := 999; i >= 0; i-- {
		fmt.Fprintf(&sb, "  @%d int %d\n", i, i)
	}
	sb.WriteString("  @1000 add ")
	pv := ValidateAndCompleteALIRPrefix(sb.String())
	if !pv.ValidPrefix || len(pv.AllowedTokens) != 1000 || pv.AllowedTokens[0] != "@0" || pv.AllowedTokens[999] != "@999" {
		t.Fatalf("expected sorted @0..@999 tokens, valid=%v len=%d", pv.ValidPrefix, len(pv.AllowedTokens))
	}

	// 5c. EMIT-8：explain.go 應跳脫三反引號圍欄與 ~~~
	fenceSpec := "(module \"demo```evil\")\n(rule r1 (inputs (x (int 0 10))) (require (>= x 1) \"E_MIN\" (note \"close ``` fence ~~~ here\") (author \"bot```evil\")))"
	expRes := Compile(fenceSpec, CompileOptions{Z3: false, Strict: false, SourceName: "a```b.alang"})
	if !expRes.Ok {
		t.Fatalf("fenceSpec compile failed: %+v", expRes.Diagnostics)
	}
	md := EmitExplain(expRes, "a```b.alang")
	// 規格中不含 flow/protocol，故整個輸出不得出現任何未跳脫的三反引號或 ~~~
	if strings.Contains(md, "```") || strings.Contains(md, "~~~") {
		t.Fatalf("expected EmitExplain to escape all triple-backtick/tilde fences, got:\n%s", md)
	}

	// 5d. F21：guide.go 正確記載 --since（非 --since-seq）、--branch 與 a2a --out
	busHelp := AlangSubcommandHelp("bus")
	busInboxHelp := AlangSubcommandHelp("bus inbox")
	a2aHelp := AlangSubcommandHelp("a2a")
	if strings.Contains(busHelp, "--since-seq") || !strings.Contains(busHelp, "--since") || !strings.Contains(busHelp, "--branch") {
		t.Fatalf("expected bus help to document --since and --branch, got:\n%s", busHelp)
	}
	if strings.Contains(busInboxHelp, "--since-seq") || !strings.Contains(busInboxHelp, "--since") {
		t.Fatalf("expected bus inbox help to document --since, got:\n%s", busInboxHelp)
	}
	if !strings.Contains(a2aHelp, "keygen [--out") || !strings.Contains(a2aHelp, "[--out <token.json>]") {
		t.Fatalf("expected a2a help to document --out for keygen/sign-token, got:\n%s", a2aHelp)
	}

	// 5e. SURF-11：install.ps1 與 install.sh 加固檢查
	ps1Bytes, err := os.ReadFile(filepath.Join("..", "..", "..", "scripts", "install.ps1"))
	if err != nil {
		t.Fatalf("read install.ps1: %v", err)
	}
	ps1 := string(ps1Bytes)
	for _, want := range []string{"-Depth 64", "ReparsePoint", "Write-FileAtomicUtf8NoBom", "Go toolchain not found"} {
		if !strings.Contains(ps1, want) {
			t.Fatalf("install.ps1 missing hardening marker %q", want)
		}
	}
	shBytes, err := os.ReadFile(filepath.Join("..", "..", "..", "scripts", "install.sh"))
	if err != nil {
		t.Fatalf("read install.sh: %v", err)
	}
	sh := string(shBytes)
	for _, want := range []string{"assert_not_symlink", "safe_copy_atomic", "ERROR: Go toolchain not found"} {
		if !strings.Contains(sh, want) {
			t.Fatalf("install.sh missing hardening marker %q", want)
		}
	}
}

// ============================================================================
// 6. CLI End-to-End 實測（main.go：前置旗標、批次衝突、F20/F21/F22、R2-SURF-1/2/4/8）
// ============================================================================

func TestPhaseA_CLI_EndToEndSurfaceFixes(t *testing.T) {
	tmpDir := t.TempDir()
	binName := "alang_test_bin"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}
	binPath := filepath.Join(tmpDir, binName)
	buildCmd := exec.Command("go", "build", "-o", binPath, "../../cmd/alang")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("build CLI failed: %v\n%s", err, string(out))
	}

	runCLI := func(args ...string) (int, string) {
		t.Helper()
		cmd := exec.Command(binPath, args...)
		out, err := cmd.CombinedOutput()
		rc := 0
		if err != nil {
			if ee, ok := err.(*exec.ExitError); ok {
				rc = ee.ExitCode()
			} else {
				rc = -1
			}
		}
		return rc, string(out)
	}

	// 6a. 前置旗標：alang check --z3 <file>（SURF-12）
	specFile := filepath.Join(tmpDir, "simple.alang")
	specSrc := `(module "cli_e2e")
(type Bid (record (price (int 100 10000))))
(rule price_ok (inputs (price (int 100 10000))) (require (<= price 5000) "E_CAP"))
(protocol deal
  (roles buyer seller)
  (budget max_turns 4)
  (deadline_ms 60000)
  (step s1 (from buyer) (to seller) (msg PROPOSE Bid) (requires_rule price_ok))
  (step s2 (from seller) (to buyer) (msg ACCEPT Bid) (requires_rule price_ok))
  (step s3 (from buyer) (to seller) (msg COMMIT_RECEIPT Bid)))`
	if err := os.WriteFile(specFile, []byte(specSrc), 0o644); err != nil {
		t.Fatalf("write spec: %v", err)
	}
	if rc, out := runCLI("check", "--z3", "--strict", specFile); rc != 0 || !strings.Contains(out, `"ok": true`) {
		t.Fatalf("expected leading flag `check --z3 --strict <file>` to succeed, rc=%d out=%s", rc, out)
	}

	// 6b. SURF-3 CLI --go-pkg 注入必拒
	if rc, out := runCLI("build", specFile, "--target", "go", "--go-pkg", "evil\nfunc init(){}", "--out", filepath.Join(tmpDir, "bad.go")); rc != 2 || !strings.Contains(out, "invalid_go_package") {
		t.Fatalf("expected invalid --go-pkg rejected with rc=2, rc=%d out=%s", rc, out)
	}

	// 6c. SURF-12 explain --out <dir> 不可吞寫檔錯誤
	if rc, out := runCLI("explain", specFile, "--out", tmpDir); rc == 0 || !strings.Contains(out, "write_failed") {
		t.Fatalf("expected explain --out <existing_dir> to fail with write_failed, rc=%d out=%s", rc, out)
	}

	// 6d. R2-SURF-1：批次建置衝突偵測（dup.alang vs dup.alir）、禁止單檔 stub 旗標、安全處理 UPPER.ALANG
	collDir := filepath.Join(tmpDir, "batch_coll")
	_ = os.MkdirAll(collDir, 0o755)
	minSpec := `(module "m1") (rule r1 (inputs (x (int 0 10))) (require (>= x 1) "E_MIN"))`
	_ = os.WriteFile(filepath.Join(collDir, "dup.alang"), []byte(minSpec), 0o644)
	_ = os.WriteFile(filepath.Join(collDir, "dup.alir"), []byte("ALIR 1.0\nMODULE \"m1\"\nUNIT rule r1\n  IN x int:0:10\n  @0 var %x\n  @1 int 1\n  @2 ge @0 @1\n  REQ @2 \"E_MIN\"\nENDUNIT\n"), 0o644)
	if rc, out := runCLI("build", collDir, "--out-dir", filepath.Join(tmpDir, "out_coll")); rc != 2 || !strings.Contains(out, "output_path_collision") {
		t.Fatalf("expected batch multi-extension collision to fail with rc=2, rc=%d out=%s", rc, out)
	}
	upperDir := filepath.Join(tmpDir, "batch_upper")
	_ = os.MkdirAll(upperDir, 0o755)
	_ = os.WriteFile(filepath.Join(upperDir, "UPPER.ALANG"), []byte(minSpec), 0o644)
	if rc, out := runCLI("build", upperDir, "--out-dir", filepath.Join(tmpDir, "out_upper"), "--emit-http-stub", filepath.Join(tmpDir, "single.ts")); rc != 2 || !strings.Contains(out, "invalid_batch_flag") {
		t.Fatalf("expected single-file --emit-http-stub in batch mode to fail, rc=%d out=%s", rc, out)
	}
	outUpperDir := filepath.Join(tmpDir, "out_upper_ok")
	if rc, out := runCLI("build", upperDir, "--out-dir", outUpperDir); rc != 0 {
		t.Fatalf("expected batch UPPER.ALANG build ok, rc=%d out=%s", rc, out)
	}
	if _, err := os.Stat(filepath.Join(outUpperDir, "UPPER.ts")); err != nil {
		t.Fatalf("expected UPPER.ts in batch output dir: %v", err)
	}

	// 6e. F20 + R2-SURF-4：a2a keygen --out（無 BOM）、sign-token --ttl-sec 驗證與 --out、UTF-8 BOM 相容
	buyerKeyFile := filepath.Join(tmpDir, "buyer.key.json")
	sellerKeyFile := filepath.Join(tmpDir, "seller.key.json")
	if rc, out := runCLI("a2a", "keygen", "--out", buyerKeyFile); rc != 0 {
		t.Fatalf("keygen --out buyer failed: rc=%d out=%s", rc, out)
	}
	if rc, out := runCLI("a2a", "keygen", "--out", sellerKeyFile); rc != 0 {
		t.Fatalf("keygen --out seller failed: rc=%d out=%s", rc, out)
	}
	rawBuyerKey, err := os.ReadFile(buyerKeyFile)
	if err != nil || bytes.HasPrefix(rawBuyerKey, []byte{0xEF, 0xBB, 0xBF}) {
		t.Fatalf("expected BOM-free key file, err=%v", err)
	}
	// 故意加上 PowerShell UTF-8 BOM 測試讀取相容性（F20）
	bomBuyerKeyFile := filepath.Join(tmpDir, "buyer_bom.key.json")
	_ = os.WriteFile(bomBuyerKeyFile, append([]byte{0xEF, 0xBB, 0xBF}, rawBuyerKey...), 0o600)

	// R2-SURF-4 CLI --ttl-sec 拒絕負數、0、溢位
	for _, badTTL := range []string{"0", "-10", "99999999999"} {
		if rc, out := runCLI("a2a", "sign-token", "--key-file", bomBuyerKeyFile, "--principal", "human", "--id", "cfo", "--gates", "g1", "--ttl-sec", badTTL); rc != 2 || !strings.Contains(out, "invalid_ttl_sec") {
			t.Fatalf("expected sign-token --ttl-sec %s to fail, rc=%d out=%s", badTTL, rc, out)
		}
	}
	tokFile := filepath.Join(tmpDir, "cap.token.json")
	if rc, out := runCLI("a2a", "sign-token", "--key-file", bomBuyerKeyFile, "--principal", "human", "--id", "cfo", "--gates", "relax_memory", "--ttl-sec", "600", "--out", tokFile); rc != 0 {
		t.Fatalf("sign-token --out failed: rc=%d out=%s", rc, out)
	}

	// F20：run --token 驗證必要欄位
	flowFile := filepath.Join(tmpDir, "flow.alang")
	_ = os.WriteFile(flowFile, []byte(`(module "fl") (flow f1 (states a b) (start a) (ends b) (gates (g human)) (effects e) (require_gate e g) (edge a b (action "go") (passes g) (effects e)))`), 0o644)
	if rc, out := runCLI("run", flowFile, "--unit", "f1", "--action", "go", "--token", `{"bad":"token"}`); rc != 2 || !strings.Contains(out, "缺少必要欄位") {
		t.Fatalf("expected run --token missing fields validation error, rc=%d out=%s", rc, out)
	}

	// F20 + R2-SURF-8：cas commit --cap-token 裸檔名（不帶 @）須可讀取
	casStore := filepath.Join(tmpDir, "cas_bare_tok")
	memV1 := filepath.Join(tmpDir, "mem_v1.alang")
	_ = os.WriteFile(memV1, []byte(`(module "m") (memory m1 (epoch 1) (parent_hash "genesis") (evolution tighten) (inputs (x (int 0 100))) (invariant (<= x 50) "E_X"))`), 0o644)
	if rc, out := runCLI("cas", "commit", "--store", casStore, "--file", memV1, "--cap-token", tokFile, "--author", "cfo"); rc != 0 || !strings.Contains(out, `"ok": true`) {
		t.Fatalf("expected cas commit --cap-token bare path to succeed, rc=%d out=%s", rc, out)
	}

	// 6f. SURF-5 + R2-SURF-2 + F21 + F22：Bus SSRF 拒、--key-file 缺私鑰 Fail-Closed、扁平 --rule-inputs 友善提示、自動補 proto_hash/fencing
	if rc, out := runCLI("bus", "inbox", "--server", "http://127.0.0.1:9999/meta#", "--session", "s1"); rc != 2 || !strings.Contains(out, "invalid_server_url") {
		t.Fatalf("expected CLI bus SSRF URL rejected, rc=%d out=%s", rc, out)
	}
	pubOnlyFile := filepath.Join(tmpDir, "pub_only.json")
	_ = os.WriteFile(pubOnlyFile, []byte(`{"pub_key":"`+hex.EncodeToString(make([]byte, 32))+`"}`), 0o600)
	if rc, out := runCLI("bus", "send", "--store", casStore, "--session", "s1", "--role", "buyer", "--key-file", pubOnlyFile); rc != 2 || !strings.Contains(out, "missing_priv_key_in_key_file") {
		t.Fatalf("expected bus send --key-file without priv_key to fail closed, rc=%d out=%s", rc, out)
	}
	if rc, out := runCLI("bus", "send", "--store", casStore, "--session", "s1", "--role", "buyer", "--rule-inputs", `{"price":100}`); rc != 2 || !strings.Contains(out, "巢狀") {
		t.Fatalf("expected friendly nested --rule-inputs error, rc=%d out=%s", rc, out)
	}

	// 完整本機簽章 Bus 往返：測試 BOM key-file、省略 --proto-hash 與 --fencing 自動補齊（F21）與 transcript --out
	busStore := filepath.Join(tmpDir, "bus_e2e_store")
	rcOpen, outOpen := runCLI("bus", "open", "--store", busStore, "--file", specFile, "--protocol", "deal", "--require-signed")
	if rcOpen != 0 {
		t.Fatalf("bus open failed: rc=%d out=%s", rcOpen, outOpen)
	}
	var openResp struct {
		SessionID string `json:"session_id"`
	}
	if err := json.Unmarshal([]byte(outOpen), &openResp); err != nil || openResp.SessionID == "" {
		t.Fatalf("parse openResp: %v out=%s", err, outOpen)
	}
	if rc, out := runCLI("bus", "join", "--store", busStore, "--session", openResp.SessionID, "--role", "buyer", "--key-file", bomBuyerKeyFile); rc != 0 {
		t.Fatalf("bus join buyer (BOM key) failed: rc=%d out=%s", rc, out)
	}
	if rc, out := runCLI("bus", "join", "--store", busStore, "--session", openResp.SessionID, "--role", "seller", "--key-file", sellerKeyFile); rc != 0 {
		t.Fatalf("bus join seller failed: rc=%d out=%s", rc, out)
	}
	// s1: buyer 送出（不傳 --proto-hash 與 --fencing，測試自動帶入）
	if rc, out := runCLI("bus", "send", "--store", busStore, "--session", openResp.SessionID, "--role", "buyer", "--performative", "PROPOSE", "--payload", `{"price":3000}`, "--key-file", bomBuyerKeyFile); rc != 0 {
		t.Fatalf("bus send s1 (auto proto_hash/fencing) failed: rc=%d out=%s", rc, out)
	}
	// s2: seller 送出（不傳 --proto-hash 與 --fencing）
	if rc, out := runCLI("bus", "send", "--store", busStore, "--session", openResp.SessionID, "--role", "seller", "--performative", "ACCEPT_WITNESS", "--payload", `{"price":3000}`, "--key-file", sellerKeyFile); rc != 0 {
		t.Fatalf("bus send s2 failed: rc=%d out=%s", rc, out)
	}
	// s3: buyer 第二次發話（省略 --fencing，應自動推算 fencing=2 不撞 E_STALE_FENCING_TOKEN！）
	if rc, out := runCLI("bus", "send", "--store", busStore, "--session", openResp.SessionID, "--role", "buyer", "--performative", "COMMIT_RECEIPT", "--payload", `{"price":3000}`, "--key-file", bomBuyerKeyFile); rc != 0 {
		t.Fatalf("bus send s3 (auto next fencing=2) failed: rc=%d out=%s", rc, out)
	}
	// inbox --since 2 與 transcript --out
	if rc, out := runCLI("bus", "inbox", "--store", busStore, "--session", openResp.SessionID, "--since", "2"); rc != 0 || !strings.Contains(out, `"latest_seq": 3`) {
		t.Fatalf("bus inbox --since 2 failed: rc=%d out=%s", rc, out)
	}
	trOut := filepath.Join(tmpDir, "transcript.json")
	if rc, out := runCLI("bus", "transcript", "--store", busStore, "--session", openResp.SessionID, "--out", trOut); rc != 0 {
		t.Fatalf("bus transcript --out failed: rc=%d out=%s", rc, out)
	}
	if _, err := os.Stat(trOut); err != nil {
		t.Fatalf("expected transcript written at %s: %v", trOut, err)
	}

	// CRYPTO-7 跨工區同步驗證：CLI bus send 簽章 _al2a_bundle 須包含 session_id 與 branch（非空時）
	var cliBundle map[string]any
	cliBusSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method == http.MethodGet {
			_ = json.NewEncoder(w).Encode(map[string]any{"ok": true, "protocol_hash": strings.Repeat("22", 32)})
			return
		}
		var body map[string]any
		_ = json.NewDecoder(r.Body).Decode(&body)
		wire, _ := base64.StdEncoding.DecodeString(body["al2a_wire_base64"].(string))
		env, err := DecodeAndVerifyA2AEnvelope(wire)
		if err != nil {
			w.WriteHeader(http.StatusUnauthorized)
			return
		}
		_ = json.Unmarshal(env.Payload, &cliBundle)
		_ = json.NewEncoder(w).Encode(map[string]any{"ok": true})
	}))
	defer cliBusSrv.Close()
	if rc, out := runCLI("bus", "send", "--server", cliBusSrv.URL, "--session", "sess_cli_7", "--role", "buyer", "--branch", "counter", "--step-id", "s2", "--performative", "PROPOSE", "--payload", `{"price":3000}`, "--key-file", buyerKeyFile); rc != 0 {
		t.Fatalf("cli bus send to mock server failed: rc=%d out=%s", rc, out)
	}
	if cliBundle["session_id"] != "sess_cli_7" || cliBundle["branch"] != "counter" || cliBundle["step_id"] != "s2" {
		t.Fatalf("expected session_id, branch & step_id inside CLI signed bundle, got %+v", cliBundle)
	}
}

// ============================================================================
// 7. R2-SURF-6: MCP & LSP Panic 隔離回歸測試（單筆畸形 ALIR 不得擊殺進程）
// ============================================================================

func TestPhaseA_R2SURF6_PanicIsolationInMCPAndLSP(t *testing.T) {
	// 7a. MCP: 觸發畸形 ALIR 前綴（若底層未修 parseTypeRefFlat 會 panic）後，後續 ping 仍須正常回應
	reqs := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"alang_complete","arguments":{"prefix":"TYPE t int:0\n"}}}`,
		`{"jsonrpc":"2.0","id":2,"method":"ping"}`,
	}, "\n") + "\n"
	var mcpOut bytes.Buffer
	if err := ServeMCP(strings.NewReader(reqs), &mcpOut, "2.3.1"); err != nil {
		t.Fatalf("ServeMCP crashed instead of isolating panic: %v", err)
	}
	lines := strings.Split(strings.TrimSpace(mcpOut.String()), "\n")
	if len(lines) != 2 {
		t.Fatalf("expected 2 MCP responses (survived malformed ALIR + ping), got %d:\n%s", len(lines), mcpOut.String())
	}
	var pingResp map[string]any
	if err := json.Unmarshal([]byte(lines[1]), &pingResp); err != nil || int(pingResp["id"].(float64)) != 2 || pingResp["error"] != nil {
		t.Fatalf("expected MCP server alive for id=2 ping, got %s", lines[1])
	}

	// 7b. LSP: 觸發畸形 .alir 檔案補全後，後續 shutdown/exit 仍須正常回應
	inR, inW := io.Pipe()
	outR, outW := io.Pipe()
	errCh := make(chan error, 1)
	go func() {
		errCh <- ServeLSP(inR, outW, "2.3.1")
		_ = outW.Close()
	}()
	br := bufio.NewReader(outR)
	send := func(v any) {
		b, _ := json.Marshal(v)
		_, _ = io.WriteString(inW, fmt.Sprintf("Content-Length: %d\r\n\r\n", len(b)))
		_, _ = inW.Write(b)
	}
	read := func() map[string]any {
		p, err := readLSPFrame(br)
		if err != nil {
			t.Fatalf("readLSPFrame: %v", err)
		}
		var m map[string]any
		_ = json.Unmarshal(p, &m)
		return m
	}

	send(map[string]any{"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": map[string]any{}})
	_ = read()
	send(map[string]any{
		"jsonrpc": "2.0", "method": "textDocument/didOpen",
		"params": map[string]any{"textDocument": map[string]any{"uri": "file:///tmp/bad.alir", "languageId": "alir", "version": 1, "text": "ALIR 1.0\nTYPE t int:0\n"}},
	})
	// 若 didOpen 觸發 panic 則被 recover 隔離不發通知；接著送 shutdown 驗證伺服器仍存活
	send(map[string]any{"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": nil})
	gotShutdown := false
	for i := 0; i < 3; i++ {
		msg := read()
		if idVal, ok := msg["id"].(float64); ok && int(idVal) == 2 {
			gotShutdown = true
			break
		}
	}
	if !gotShutdown {
		t.Fatalf("expected LSP server to stay alive and answer shutdown after malformed .alir")
	}
	send(map[string]any{"jsonrpc": "2.0", "method": "exit", "params": nil})
	_ = inW.Close()
	if err := <-errCh; err != nil {
		t.Fatalf("ServeLSP exit err: %v", err)
	}
}

