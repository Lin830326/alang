package alang

import (
	"bufio"
	"bytes"
	"crypto/ed25519"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

func phaseBMCPCallWithOptions(t *testing.T, opts MCPServerOptions, name string, args map[string]any) (map[string]any, string) {
	t.Helper()
	reqObj := map[string]any{
		"jsonrpc": "2.0",
		"id":      1,
		"method":  "tools/call",
		"params": map[string]any{
			"name":      name,
			"arguments": args,
		},
	}
	raw, err := json.Marshal(reqObj)
	if err != nil {
		t.Fatalf("marshal request: %v", err)
	}
	var out bytes.Buffer
	if err := ServeMCPWithOptions(strings.NewReader(string(raw)+"\n"), &out, "2.3.1", opts); err != nil {
		t.Fatalf("ServeMCPWithOptions(%s) error: %v", name, err)
	}
	var resp map[string]any
	if err := json.Unmarshal(bytes.TrimSpace(out.Bytes()), &resp); err != nil {
		t.Fatalf("unmarshal response for %s: %v\nraw: %s", name, err, out.String())
	}
	if resp["error"] != nil {
		t.Fatalf("unexpected RPC error for %s: %v", name, resp["error"])
	}
	res := resp["result"].(map[string]any)
	content := res["content"].([]any)
	text := content[0].(map[string]any)["text"].(string)
	return res, text
}

func phaseBBuildTestCLI(t *testing.T) string {
	t.Helper()
	binName := "alang_phaseb_test"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}
	binPath := filepath.Join(t.TempDir(), binName)
	buildCmd := exec.Command("go", "build", "-o", binPath, "../../cmd/alang")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("build CLI failed: %v\n%s", err, string(out))
	}
	return binPath
}

func phaseBRunCLI(t *testing.T, binPath string, extraEnv []string, args ...string) (int, string) {
	t.Helper()
	cmd := exec.Command(binPath, args...)
	if len(extraEnv) > 0 {
		cmd.Env = append(os.Environ(), extraEnv...)
	}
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

// ============================================================================
// R12 (SURF-1, SURF-2, F18): MCP trust boundaries, multi-root workspace isolation, and read-only CAS zero-dir creation
// ============================================================================

func TestPhaseB_R12_MCPTrustBoundary_NoInitTrustAndAgentOnlyTokens(t *testing.T) {
	// 1) Inspect tools/list schema: alang_cas omits init_trust/pub_hex; alang_a2a principal allows only agent.
	var listOut bytes.Buffer
	if err := ServeMCP(strings.NewReader(`{"jsonrpc":"2.0","id":1,"method":"tools/list"}`+"\n"), &listOut, "2.3.1"); err != nil {
		t.Fatalf("ServeMCP tools/list failed: %v", err)
	}
	var listResp struct {
		Result struct {
			Tools []struct {
				Name        string         `json:"name"`
				InputSchema map[string]any `json:"inputSchema"`
			} `json:"tools"`
		} `json:"result"`
	}
	if err := json.Unmarshal(bytes.TrimSpace(listOut.Bytes()), &listResp); err != nil {
		t.Fatalf("unmarshal tools/list: %v", err)
	}
	foundCAS, foundA2A := false, false
	for _, tool := range listResp.Result.Tools {
		props, _ := tool.InputSchema["properties"].(map[string]any)
		switch tool.Name {
		case "alang_cas":
			foundCAS = true
			opSchema, _ := props["op"].(map[string]any)
			for _, v := range opSchema["enum"].([]any) {
				if v.(string) == "init_trust" {
					t.Fatalf("SURF-1 violation: alang_cas schema must not expose init_trust")
				}
			}
			if _, hasPubHex := props["pub_hex"]; hasPubHex {
				t.Fatalf("SURF-1 violation: alang_cas schema must not expose pub_hex")
			}
		case "alang_a2a":
			foundA2A = true
			prSchema, _ := props["principal"].(map[string]any)
			prEnum := prSchema["enum"].([]any)
			if len(prEnum) != 1 || prEnum[0].(string) != "agent" {
				t.Fatalf("SURF-1 violation: alang_a2a principal enum must be [agent], got %v", prEnum)
			}
		}
	}
	if !foundCAS || !foundA2A {
		t.Fatalf("expected alang_cas and alang_a2a in tools/list")
	}

	// 2) Calling alang_cas(init_trust) directly must be rejected.
	pubHex, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	casDir := filepath.Join(t.TempDir(), "cas-no-init-trust")
	initRes, initTxt := mcpTestCall(t, "alang_cas", map[string]any{
		"op":        "init_trust",
		"store_dir": casDir,
		"pub_hex":   pubHex,
	})
	if initRes["isError"] != true || !strings.Contains(initTxt, "E_MCP_FORBIDDEN_OP") {
		t.Fatalf("expected alang_cas(init_trust) rejected with E_MCP_FORBIDDEN_OP, got res=%v txt=%s", initRes, initTxt)
	}
	if _, statErr := os.Stat(casDir); !os.IsNotExist(statErr) {
		t.Fatalf("expected rejected init_trust to NOT create %s", casDir)
	}

	// 3) alang_a2a(sign_token) rejects human and verifier, allowing only agent.
	for _, forbidden := range []string{"human", "verifier"} {
		res, txt := mcpTestCall(t, "alang_a2a", map[string]any{
			"op":        "sign_token",
			"priv":      privHex,
			"principal": forbidden,
			"id":        "u1",
			"gates":     []string{"g1"},
		})
		if res["isError"] != true || !strings.Contains(txt, "E_MCP_FORBIDDEN_PRINCIPAL") {
			t.Fatalf("expected sign_token(%s) rejected with E_MCP_FORBIDDEN_PRINCIPAL, got res=%v txt=%s", forbidden, res, txt)
		}
	}
	agRes, agTxt := mcpTestCall(t, "alang_a2a", map[string]any{
		"op":        "sign_token",
		"priv":      privHex,
		"principal": "agent",
		"id":        "bot-1",
		"gates":     []string{"g1"},
	})
	if agRes["isError"] == true || !strings.Contains(agTxt, `"principal_kind": "agent"`) {
		t.Fatalf("expected sign_token(agent) to succeed, got res=%v txt=%s", agRes, agTxt)
	}
}

func TestPhaseB_R12_MCPMultiRootConfinement_EnvRootsListAndWriteGuards(t *testing.T) {
	base := t.TempDir()
	projA := filepath.Join(base, "proj-a")
	projB := filepath.Join(base, "proj-b")
	projC := filepath.Join(base, "proj-c")
	for _, d := range []string{projA, projB, projC} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	validSpec := `(module "ok") (rule r1 (inputs (x (int 0 100))) (require (>= x 1) "E_MIN"))`
	specA := filepath.Join(projA, "a.alang")
	specB := filepath.Join(projB, "b.alang")
	specC := filepath.Join(projC, "c.alang")
	secretLibC := filepath.Join(projC, "secret_lib.alang")
	_ = os.WriteFile(specA, []byte(validSpec), 0o644)
	_ = os.WriteFile(specB, []byte(validSpec), 0o644)
	_ = os.WriteFile(specC, []byte(validSpec), 0o644)
	_ = os.WriteFile(secretLibC, []byte(`(module "sec") (type SecretInt (int 1 9))`), 0o644)

	// 1) ALANG_ALLOWED_ROOTS multi-root isolation (DX: proj-a + proj-b both allowed, proj-c rejected).
	t.Setenv("ALANG_ALLOWED_ROOTS", projA+string(os.PathListSeparator)+projB)

	resA, txtA := mcpTestCall(t, "alang_check", map[string]any{"path": specA, "z3": false})
	if resA["isError"] == true || !strings.Contains(txtA, `"ok": true`) {
		t.Fatalf("expected proj-a allowed under ALANG_ALLOWED_ROOTS, got res=%v txt=%s", resA, txtA)
	}
	resB, txtB := mcpTestCall(t, "alang_check", map[string]any{"path": specB, "z3": false})
	if resB["isError"] == true || !strings.Contains(txtB, `"ok": true`) {
		t.Fatalf("expected proj-b allowed under ALANG_ALLOWED_ROOTS, got res=%v txt=%s", resB, txtB)
	}
	resC, txtC := mcpTestCall(t, "alang_check", map[string]any{"path": specC, "z3": false})
	if resC["isError"] != true || !strings.Contains(txtC, "E_MCP_PATH_FORBIDDEN") {
		t.Fatalf("expected proj-c rejected under ALANG_ALLOWED_ROOTS, got res=%v txt=%s", resC, txtC)
	}

	// 2) SURF-2: inline source must never borrow an unauthorized path as BaseDir for resolving imports.
	inlineImportSpec := `(module "inline_test") (import "./secret_lib.alang") (rule r1 (inputs (x SecretInt)) (require (>= x 1) "E_X"))`
	inlineRes, inlineTxt := mcpTestCall(t, "alang_check", map[string]any{
		"source": inlineImportSpec,
		"path":   filepath.Join(projC, "main.alang"),
		"z3":     false,
	})
	if inlineRes["isError"] != true && strings.Contains(inlineTxt, `"ok": true`) {
		t.Fatalf("SURF-2 violation: inline source borrowed untrusted path BaseDir and loaded proj-c/secret_lib.alang: %s", inlineTxt)
	}

	// 3) SURF-2: implicit file path fallbacks in residual / cert_json / proof_json / doc_path must be rejected outside allowed roots.
	outsideResidual := filepath.Join(projC, "res.json")
	_ = os.WriteFile(outsideResidual, []byte(`{"unit":"r1","residual_alang":""}`), 0o644)
	outsideCert := filepath.Join(projC, "cert.json")
	_ = os.WriteFile(outsideCert, []byte(`[]`), 0o644)
	outsideProof := filepath.Join(projC, "proof.json")
	_ = os.WriteFile(outsideProof, []byte(`{}`), 0o644)
	outsideDoc := filepath.Join(projC, "draft.md")
	_ = os.WriteFile(outsideDoc, []byte("secret draft"), 0o644)

	rRes, rTxt := mcpTestCall(t, "alang_a2a", map[string]any{
		"op":          "solve",
		"peer_source": validSpec,
		"unit":        "r1",
		"residual":    outsideResidual,
	})
	if rRes["isError"] != true || !strings.Contains(rTxt, "E_MCP_PATH_FORBIDDEN") {
		t.Fatalf("expected outside residual file path rejected, got res=%v txt=%s", rRes, rTxt)
	}
	cRes, cTxt := mcpTestCall(t, "alang_cert", map[string]any{
		"op":        "verify",
		"source":    validSpec,
		"cert_json": outsideCert,
	})
	if cRes["isError"] != true || !strings.Contains(cTxt, "E_MCP_PATH_FORBIDDEN") {
		t.Fatalf("expected outside cert_json file path rejected, got res=%v txt=%s", cRes, cTxt)
	}
	pRes, pTxt := mcpTestCall(t, "alang_cas", map[string]any{
		"op":         "verify_proof",
		"proof_json": outsideProof,
	})
	if pRes["isError"] != true || !strings.Contains(pTxt, "E_MCP_PATH_FORBIDDEN") {
		t.Fatalf("expected outside proof_json file path rejected, got res=%v txt=%s", pRes, pTxt)
	}
	worldSpec := `(module "w") (world w1 (epoch 1) (entity e (kind Role)) (handoff h1 (goal "ok")))`
	dRes, dTxt := mcpTestCall(t, "alang_memory", map[string]any{
		"op":       "world_audit_doc",
		"source":   worldSpec,
		"doc_path": outsideDoc,
	})
	if dRes["isError"] != true || !strings.Contains(dTxt, "E_MCP_PATH_FORBIDDEN") {
		t.Fatalf("expected outside doc_path rejected, got res=%v txt=%s", dRes, dTxt)
	}

	// 4) Write protection: even with AllowWrite=true, .git / .ssh / trust/ are always forbidden.
	allowW := true
	optsAllowWrite := MCPServerOptions{AllowedRoots: []string{projA}, AllowWrite: &allowW}
	for _, forbiddenTarget := range []string{
		filepath.Join(projA, ".git", "hooks", "pre-commit"),
		filepath.Join(projA, ".ssh", "authorized_keys"),
		filepath.Join(projA, ".alang-cas", "trust", "human.pub"),
	} {
		wRes, wTxt := phaseBMCPCallWithOptions(t, optsAllowWrite, "alang_build", map[string]any{
			"source":   validSpec,
			"target":   "ts",
			"z3":       false,
			"out_path": forbiddenTarget,
		})
		if wRes["isError"] != true || !strings.Contains(wTxt, "E_MCP_FORBIDDEN_WRITE_TARGET") {
			t.Fatalf("expected write to %s rejected with E_MCP_FORBIDDEN_WRITE_TARGET, got res=%v txt=%s", forbiddenTarget, wRes, wTxt)
		}
	}
	// Normal allowed path write must succeed.
	okOut := filepath.Join(projA, "generated", "a.ts")
	okWRes, okWTxt := phaseBMCPCallWithOptions(t, optsAllowWrite, "alang_build", map[string]any{
		"source":   validSpec,
		"target":   "ts",
		"z3":       false,
		"out_path": okOut,
	})
	if okWRes["isError"] == true || !strings.Contains(okWTxt, `"ok": true`) {
		t.Fatalf("expected normal allowed write to succeed, got res=%v txt=%s", okWRes, okWTxt)
	}

	// 5) MCP dynamic roots/list handshake (clear ALANG_ALLOWED_ROOTS to test dynamic client-declared roots).
	t.Setenv("ALANG_ALLOWED_ROOTS", "")
	toFileURI := func(p string) string {
		s := filepath.ToSlash(p)
		if !strings.HasPrefix(s, "/") {
			s = "/" + s
		}
		return "file://" + s
	}

	inR, inW := io.Pipe()
	outR, outW := io.Pipe()
	errCh := make(chan error, 1)
	go func() {
		errCh <- ServeMCPWithOptions(inR, outW, "2.3.1", MCPServerOptions{DisableDefaultRoots: true})
		_ = outW.Close()
	}()
	br := bufio.NewReader(outR)
	sendJSON := func(v any) {
		t.Helper()
		b, _ := json.Marshal(v)
		_, _ = inW.Write(append(b, '\n'))
	}
	readJSON := func() map[string]any {
		t.Helper()
		line, err := br.ReadString('\n')
		if err != nil {
			t.Fatalf("read MCP line: %v", err)
		}
		var m map[string]any
		if err := json.Unmarshal([]byte(line), &m); err != nil {
			t.Fatalf("unmarshal MCP line %q: %v", line, err)
		}
		return m
	}

	sendJSON(map[string]any{
		"jsonrpc": "2.0", "id": 1, "method": "initialize",
		"params": map[string]any{
			"protocolVersion": "2024-11-05",
			"capabilities":    map[string]any{"roots": map[string]any{"listChanged": true}},
		},
	})
	_ = readJSON() // initialize result

	sendJSON(map[string]any{"jsonrpc": "2.0", "method": "notifications/initialized"})
	rootsReq := readJSON()
	if rootsReq["method"] != "roots/list" {
		t.Fatalf("expected server to request roots/list after notifications/initialized, got %+v", rootsReq)
	}
	sendJSON(map[string]any{
		"jsonrpc": "2.0",
		"id":      rootsReq["id"],
		"result": map[string]any{
			"roots": []map[string]any{
				{"uri": toFileURI(projA), "name": "proj-a"},
				{"uri": toFileURI(projB), "name": "proj-b"},
			},
		},
	})

	// proj-a & proj-b allowed, proj-c rejected.
	sendJSON(map[string]any{
		"jsonrpc": "2.0", "id": 2, "method": "tools/call",
		"params": map[string]any{"name": "alang_check", "arguments": map[string]any{"path": specA, "z3": false}},
	})
	r2 := readJSON()["result"].(map[string]any)
	if r2["isError"] == true {
		t.Fatalf("expected proj-a allowed via roots/list, got %+v", r2)
	}
	sendJSON(map[string]any{
		"jsonrpc": "2.0", "id": 3, "method": "tools/call",
		"params": map[string]any{"name": "alang_check", "arguments": map[string]any{"path": specB, "z3": false}},
	})
	r3 := readJSON()["result"].(map[string]any)
	if r3["isError"] == true {
		t.Fatalf("expected proj-b allowed via roots/list, got %+v", r3)
	}
	sendJSON(map[string]any{
		"jsonrpc": "2.0", "id": 4, "method": "tools/call",
		"params": map[string]any{"name": "alang_check", "arguments": map[string]any{"path": specC, "z3": false}},
	})
	r4 := readJSON()["result"].(map[string]any)
	if r4["isError"] != true {
		t.Fatalf("expected proj-c denied via roots/list, got %+v", r4)
	}
	_ = inW.Close()
	if err := <-errCh; err != nil {
		t.Fatalf("ServeMCPWithOptions exit err: %v", err)
	}

	// 6) CLI `alang mcp --allow-root ...` is read-only by default; requires `--allow-write` to write.
	binPath := phaseBBuildTestCLI(t)
	runMCPSubprocess := func(extraArgs []string, reqLine string) map[string]any {
		t.Helper()
		args := append([]string{"mcp"}, extraArgs...)
		cmd := exec.Command(binPath, args...)
		cmd.Stdin = strings.NewReader(reqLine + "\n")
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("CLI mcp %v failed: %v\nout: %s", args, err, string(out))
		}
		var m map[string]any
		if err := json.Unmarshal(bytes.TrimSpace(out), &m); err != nil {
			t.Fatalf("unmarshal CLI mcp out: %v\nraw: %s", err, string(out))
		}
		return m["result"].(map[string]any)
	}
	writeReq, _ := json.Marshal(map[string]any{
		"jsonrpc": "2.0", "id": 1, "method": "tools/call",
		"params": map[string]any{
			"name":      "alang_build",
			"arguments": map[string]any{"path": specA, "target": "ts", "z3": false, "out_path": filepath.Join(projA, "cli_out.ts")},
		},
	})
	roRes := runMCPSubprocess([]string{"--allow-root", projA, "--allow-root", projB}, string(writeReq))
	roText := roRes["content"].([]any)[0].(map[string]any)["text"].(string)
	if roRes["isError"] != true || !strings.Contains(roText, "E_MCP_WRITE_FORBIDDEN") {
		t.Fatalf("expected CLI `alang mcp` without --allow-write to reject writes, got res=%v txt=%s", roRes, roText)
	}
	rwRes := runMCPSubprocess([]string{"--allow-root", projA, "--allow-write"}, string(writeReq))
	if rwRes["isError"] == true {
		t.Fatalf("expected CLI `alang mcp --allow-write` to allow write under allowed root, got %+v", rwRes)
	}
}

func TestPhaseB_R12_F18_CASReadOnlyNeverCreatesStoreDir(t *testing.T) {
	base := t.TempDir()
	ghostMCP := filepath.Join(base, "ghost-mcp-cas")
	ghostCLI := filepath.Join(base, "ghost-cli-cas")

	// 1) Read-only MCP operations must never create a directory for a missing store.
	for _, call := range []map[string]any{
		{"op": "status", "store_dir": ghostMCP},
		{"op": "status", "store_dir": ghostMCP, "compact": true},
		{"op": "history", "store_dir": ghostMCP},
		{"op": "audit", "store_dir": ghostMCP},
		{"op": "audit", "store_dir": ghostMCP, "diff": true},
	} {
		res, txt := mcpTestCall(t, "alang_cas", call)
		if res["isError"] == true {
			t.Fatalf("expected read-only alang_cas(%v) to succeed without error, got %s", call, txt)
		}
		if _, err := os.Stat(ghostMCP); !os.IsNotExist(err) {
			t.Fatalf("F18 violation: MCP alang_cas(%v) created %s on disk!", call, ghostMCP)
		}
	}

	// 2) Read-only CLI operations must never create a directory for a missing store.
	binPath := phaseBBuildTestCLI(t)
	for _, cliArgs := range [][]string{
		{"cas", "status", "--store", ghostCLI},
		{"cas", "status", "--store", ghostCLI, "--compact"},
		{"cas", "history", "--store", ghostCLI},
		{"cas", "audit", "--store", ghostCLI},
		{"cas", "audit", "--store", ghostCLI, "--diff"},
	} {
		rc, out := phaseBRunCLI(t, binPath, nil, cliArgs...)
		if rc != 0 {
			t.Fatalf("expected CLI %v rc=0, got rc=%d out=%s", cliArgs, rc, out)
		}
		if _, err := os.Stat(ghostCLI); !os.IsNotExist(err) {
			t.Fatalf("F18 violation: CLI %v created %s on disk!", cliArgs, ghostCLI)
		}
	}
	// audit --index 0 on an empty store must return non-zero and also create no directory.
	rcIdx, _ := phaseBRunCLI(t, binPath, nil, "cas", "audit", "--store", ghostCLI, "--index", "0")
	if rcIdx == 0 {
		t.Fatalf("expected cas audit --index 0 on missing store to exit non-zero")
	}
	if _, err := os.Stat(ghostCLI); !os.IsNotExist(err) {
		t.Fatalf("F18 violation: CLI cas audit --index 0 created %s on disk!", ghostCLI)
	}
}

// ============================================================================
// R13 (SURF-4, EMIT-2, F16): Remove CWD hijacking and legacy TS CLI fallback; harden TS/Py comment sanitization
// ============================================================================

func TestPhaseB_R13_TSCliNoCwdHijackAndFlowDelegationAndCommentSanitize(t *testing.T) {
	repoRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}

	// 1) Static assertion that src/cli.ts removed process.cwd()/dist hijacking and V1_V2_MARKERS split logic.
	cliTSBytes, err := os.ReadFile(filepath.Join(repoRoot, "src", "cli.ts"))
	if err != nil {
		t.Fatalf("read src/cli.ts: %v", err)
	}
	cliTS := string(cliTSBytes)
	if strings.Contains(cliTS, "V1_V2_MARKERS") {
		t.Fatalf("F16 violation: src/cli.ts still contains legacy V1_V2_MARKERS fallback")
	}
	if strings.Contains(cliTS, "join(process.cwd(), 'dist'") || strings.Contains(cliTS, `join(process.cwd(), "dist"`) {
		t.Fatalf("SURF-4 violation: src/cli.ts still probes CWD ./dist/")
	}

	// 2) Ensure bundled dist/alang(.exe) exists (for live node src/cli.ts verification).
	binName := "alang"
	if runtime.GOOS == "windows" {
		binName = "alang.exe"
	}
	pkgDistBin := filepath.Join(repoRoot, "dist", binName)
	if _, statErr := os.Stat(pkgDistBin); os.IsNotExist(statErr) {
		bCmd := exec.Command("go", "build", "-o", pkgDistBin, "../../cmd/alang")
		if bOut, bErr := bCmd.CombinedOutput(); bErr != nil {
			t.Fatalf("build package dist binary failed: %v\n%s", bErr, string(bOut))
		}
	}

	// If node is available, verify a decoy ./dist/alang(.exe) in CWD does not hijack execution and node src/cli.ts check accepts v2.3.1 flow.
	if nodePath, lookErr := exec.LookPath("node"); lookErr == nil {
		decoyDir := t.TempDir()
		decoyDist := filepath.Join(decoyDir, "dist")
		_ = os.MkdirAll(decoyDist, 0o755)
		// Place fake ./dist/alang(.exe) and ./alang(.exe) decoy files.
		_ = os.WriteFile(filepath.Join(decoyDist, binName), []byte("NOT_A_REAL_BINARY_HIJACK_DECOY"), 0o755)
		_ = os.WriteFile(filepath.Join(decoyDir, binName), []byte("NOT_A_REAL_BINARY_HIJACK_DECOY"), 0o755)

		flowSpec := filepath.Join(decoyDir, "v231_flow.alang")
		_ = os.WriteFile(flowSpec, []byte(`(module "r13_flow")
(flow approval
  (states draft approved)
  (start draft)
  (ends approved)
  (gates (cfo_sign human))
  (effects payout)
  (require_gate payout cfo_sign)
  (edge draft approved (action "approve") (passes cfo_sign) (effects payout)))`), 0o644)

		cmd := exec.Command(nodePath, filepath.Join(repoRoot, "src", "cli.ts"), "check", "--z3", "--strict", flowSpec)
		cmd.Dir = decoyDir
		out, runErr := cmd.CombinedOutput()
		if runErr != nil || !strings.Contains(string(out), `"ok": true`) {
			t.Fatalf("expected `node src/cli.ts check` from decoy CWD to delegate to package Go binary and accept v2.3.1 flow, err=%v out=%s", runErr, string(out))
		}

		// EMIT-2: live test src/emitter_ts.ts and src/emitter_py.ts newline and U+2028 comment sanitization.
		checkEmitScript := `import { parseProgram } from './src/parser.ts'; import { checkProgram } from './src/checker.ts'; import { emitTypeScript } from './src/emitter_ts.ts'; import { emitPython } from './src/emitter_py.ts'; const src = '(module "mod\ninjected") (rule r1 (inputs (x (int 0 10))) (require (>= x 1) "E_MIN"))'; const { ast } = parseProgram(src); checkProgram(ast); const badName = 'spec\u2028evil\nconsole.log(1).alang'; const ts = emitTypeScript(ast, badName); const py = emitPython(ast, badName); if (ts.includes('\u2028') || ts.includes('\nconsole.log(1)') || ts.includes('\ninjected')) { throw new Error('TS comment injection escaped: ' + ts.slice(0, 200)); } if (py.includes('\u2028') || py.includes('\nconsole.log(1)') || py.includes('\ninjected')) { throw new Error('Py comment injection escaped: ' + py.slice(0, 200)); } console.log('EMIT2_OK');`
		emitCmd := exec.Command(nodePath, "--input-type=module", "-e", checkEmitScript)
		emitCmd.Dir = repoRoot
		emitOut, emitErr := emitCmd.CombinedOutput()
		if emitErr != nil || !strings.Contains(string(emitOut), "EMIT2_OK") {
			t.Fatalf("EMIT-2 TS/Py emitter comment sanitization check failed: err=%v out=%s", emitErr, string(emitOut))
		}
	}
}

// ============================================================================
// R14 (SURF-9): MCP alang_run server-authoritative flow session and explicit simulate mode
// ============================================================================

func TestPhaseB_R14_MCPAlangRunAuthoritativeSessionsAndSimulateMode(t *testing.T) {
	flowSpec := `(module "r14_flow")
(rule precheck (inputs (ok bool)) (require ok "E_PRECHECK"))
(flow payout_flow
  (states draft reviewed approved)
  (start draft)
  (ends approved)
  (gates (cfo_sign human))
  (effects wire_transfer)
  (require_gate wire_transfer cfo_sign)
  (require_rule wire_transfer precheck)
  (edge draft reviewed (action "submit") (requires_rule precheck))
  (edge reviewed approved (action "approve") (passes cfo_sign) (effects wire_transfer)))`

	otherFlowSpec := `(module "r14_other")
(flow payout_flow
  (states draft approved)
  (start draft)
  (ends approved)
  (effects wire_transfer)
  (edge draft approved (action "approve") (effects wire_transfer)))`

	_, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	humanTok, err := SignCapabilityToken(CapabilityToken{
		Version:          1,
		PrincipalKind:    "human",
		PrincipalID:      "cfo-1",
		AllowedGates:     []string{"cfo_sign"},
		FencingToken:     1,
		ExpiresUnixMicro: time.Now().Add(time.Hour).UnixMicro(),
	}, privHex)
	if err != nil {
		t.Fatal(err)
	}

	inR, inW := io.Pipe()
	outR, outW := io.Pipe()
	errCh := make(chan error, 1)
	go func() {
		errCh <- ServeMCPWithOptions(inR, outW, "2.3.1", MCPServerOptions{})
		_ = outW.Close()
	}()
	br := bufio.NewReader(outR)
	reqID := 0
	callRun := func(args map[string]any) (bool, map[string]any, string) {
		t.Helper()
		reqID++
		b, _ := json.Marshal(map[string]any{
			"jsonrpc": "2.0", "id": reqID, "method": "tools/call",
			"params": map[string]any{"name": "alang_run", "arguments": args},
		})
		_, _ = inW.Write(append(b, '\n'))
		line, err := br.ReadString('\n')
		if err != nil {
			t.Fatalf("read response: %v", err)
		}
		var resp map[string]any
		_ = json.Unmarshal([]byte(line), &resp)
		res := resp["result"].(map[string]any)
		isErr, _ := res["isError"].(bool)
		txt := res["content"].([]any)[0].(map[string]any)["text"].(string)
		var payload map[string]any
		_ = json.Unmarshal([]byte(txt), &payload)
		return isErr, payload, txt
	}

	// 1) Default authoritative mode rejects forged inline passed_gates / passedGates / passed_rules / non-start state.
	for name, forgedCtx := range map[string]map[string]any{
		"snake_passed_gates": {"state": "reviewed", "passed_gates": []string{"cfo_sign"}, "passed_rules": []string{"precheck"}},
		"camel_passedGates":  {"state": "draft", "passedGates": []string{"cfo_sign"}},
		"camel_passedRules":  {"state": "draft", "passedRules": []string{"precheck"}},
		"non_start_state":    {"state": "reviewed"},
		"forged_loop_counts": {"state": "draft", "loop_counts": map[string]any{"submit": 1}},
	} {
		isErr, payload, txt := callRun(map[string]any{
			"source": flowSpec,
			"unit":   "payout_flow",
			"action": "approve",
			"ctx":    forgedCtx,
		})
		if isErr || payload["ok"] != false || !strings.Contains(txt, "E_FORBIDDEN_CTX_OVERRIDE") {
			t.Fatalf("[%s] expected E_FORBIDDEN_CTX_OVERRIDE in authoritative mode, got isErr=%v txt=%s", name, isErr, txt)
		}
	}

	// 2) Authoritative session_id multi-step progression (draft -> reviewed -> approved) and cross-spec binding check.
	_, initPayload, initTxt := callRun(map[string]any{"source": flowSpec, "unit": "payout_flow"})
	sid, _ := initPayload["session_id"].(string)
	if initPayload["ok"] != true || sid == "" || initPayload["simulated"] != false {
		t.Fatalf("expected authoritative session creation with simulated=false, got: %s", initTxt)
	}

	// Cannot supply both session_id and ctx override.
	_, ovPayload, ovTxt := callRun(map[string]any{
		"source":     flowSpec,
		"unit":       "payout_flow",
		"session_id": sid,
		"action":     "submit",
		"ctx":        map[string]any{"state": "draft"},
	})
	if ovPayload["ok"] != false || !strings.Contains(ovTxt, "E_FORBIDDEN_CTX_OVERRIDE") {
		t.Fatalf("expected session_id + ctx rejected with E_FORBIDDEN_CTX_OVERRIDE, got: %s", ovTxt)
	}

	// Step 1: submit (requires_rule precheck)
	_, s1Payload, s1Txt := callRun(map[string]any{
		"source":      flowSpec,
		"unit":        "payout_flow",
		"session_id":  sid,
		"action":      "submit",
		"rule_inputs": map[string]any{"precheck": map[string]any{"ok": true}},
	})
	if s1Payload["ok"] != true || s1Payload["simulated"] != false || s1Payload["ctx"].(map[string]any)["state"] != "reviewed" {
		t.Fatalf("expected step 1 submit -> reviewed, got: %s", s1Txt)
	}

	// Cross-spec swap attack: reusing existing session_id with gateless otherFlowSpec -> must reject E_FLOW_SESSION_MISMATCH.
	_, swapPayload, swapTxt := callRun(map[string]any{
		"source":     otherFlowSpec,
		"unit":       "payout_flow",
		"session_id": sid,
		"action":     "approve",
	})
	if swapPayload["ok"] != false || !strings.Contains(swapTxt, "E_FLOW_SESSION_MISMATCH") {
		t.Fatalf("expected spec swap on existing session_id rejected with E_FLOW_SESSION_MISMATCH, got: %s", swapTxt)
	}

	// Step 2 (no token): must be blocked with E_PRINCIPAL_UNAUTHORIZED while state remains reviewed.
	_, noTokPayload, noTokTxt := callRun(map[string]any{
		"source":     flowSpec,
		"unit":       "payout_flow",
		"session_id": sid,
		"action":     "approve",
	})
	if noTokPayload["ok"] != false || !strings.Contains(noTokTxt, "E_PRINCIPAL_UNAUTHORIZED") {
		t.Fatalf("expected approve without token rejected, got: %s", noTokTxt)
	}

	// Step 2 (valid offline-signed human token): reaches approved with simulated=false and wire_transfer effect.
	_, s2Payload, s2Txt := callRun(map[string]any{
		"source":     flowSpec,
		"unit":       "payout_flow",
		"session_id": sid,
		"action":     "approve",
		"token":      humanTok,
	})
	if s2Payload["ok"] != true || s2Payload["simulated"] != false || s2Payload["ctx"].(map[string]any)["state"] != "approved" {
		t.Fatalf("expected authoritative approve -> approved with simulated=false, got: %s", s2Txt)
	}

	// 3) Explicit mode="simulate": allows stateless dry-run with arbitrary ctx and always returns simulated=true.
	_, simPayload, simTxt := callRun(map[string]any{
		"source": flowSpec,
		"unit":   "payout_flow",
		"mode":   "simulate",
		"action": "approve",
		"ctx":    map[string]any{"state": "reviewed", "passed_rules": []string{"precheck"}},
		"token":  humanTok,
	})
	if simPayload["ok"] != true || simPayload["simulated"] != true || simPayload["ctx"].(map[string]any)["state"] != "approved" {
		t.Fatalf("expected mode=simulate preview to succeed with simulated=true, got: %s", simTxt)
	}

	_ = inW.Close()
	if err := <-errCh; err != nil {
		t.Fatalf("ServeMCPWithOptions exit err: %v", err)
	}
}

// ============================================================================
// R15 (SURF-10): MCP alang_cert full signature schema, all-unit issuance, strict default, and status separation
// ============================================================================

func TestPhaseB_R15_CertSchemaIssueAllStrictDefaultAndDistinctStatus(t *testing.T) {
	// 1) Verify tools/list exposes require_signature / trusted_pub_keys / strict_complete / strict on alang_cert.
	var listOut bytes.Buffer
	if err := ServeMCP(strings.NewReader(`{"jsonrpc":"2.0","id":1,"method":"tools/list"}`+"\n"), &listOut, "2.3.1"); err != nil {
		t.Fatalf("tools/list failed: %v", err)
	}
	var listResp struct {
		Result struct {
			Tools []struct {
				Name        string         `json:"name"`
				InputSchema map[string]any `json:"inputSchema"`
			} `json:"tools"`
		} `json:"result"`
	}
	_ = json.Unmarshal(bytes.TrimSpace(listOut.Bytes()), &listResp)
	certProps := map[string]any(nil)
	for _, tool := range listResp.Result.Tools {
		if tool.Name == "alang_cert" {
			certProps, _ = tool.InputSchema["properties"].(map[string]any)
		}
	}
	for _, reqField := range []string{"require_signature", "trusted_pub_keys", "strict_complete", "strict"} {
		if _, ok := certProps[reqField]; !ok {
			t.Fatalf("SURF-10 violation: alang_cert schema missing %q", reqField)
		}
	}

	// 2) MCP alang_cert(issue) uses IssueAllProofCertificates (covering rule + protocol + world).
	fullSpec := `(module "r15_all")
(type Bid (record (price (int 10 1000))))
(rule r_cap (inputs (p (int 10 1000))) (require (<= p 500) "E_CAP"))
(protocol deal
  (roles buyer seller)
  (budget max_turns 2)
  (deadline_ms 30000)
  (step s1 (from buyer) (to seller) (msg PROPOSE Bid)))
(world w_rel
  (epoch 1)
  (entity alice (kind Agent)))`

	pubA, privA, _ := GenerateEd25519KeyPair()
	pubB, _, _ := GenerateEd25519KeyPair()

	_, issueUnsignedTxt := mcpTestCall(t, "alang_cert", map[string]any{"op": "issue", "source": fullSpec})
	var issueUnsigned struct {
		Ok           bool               `json:"ok"`
		Count        int                `json:"count"`
		Certificates []ProofCertificate `json:"certificates"`
	}
	if err := json.Unmarshal([]byte(issueUnsignedTxt), &issueUnsigned); err != nil || !issueUnsigned.Ok {
		t.Fatalf("MCP cert issue (unsigned) failed: %s", issueUnsignedTxt)
	}
	seenKinds := map[string]bool{}
	for _, c := range issueUnsigned.Certificates {
		seenKinds[c.Kind] = true
	}
	for _, k := range []string{"rule", "protocol", "world"} {
		if !seenKinds[k] {
			t.Fatalf("expected IssueAllProofCertificates to emit %q cert, got kinds=%v", k, seenKinds)
		}
	}

	// 3) Separate integrity_ok and signature_verified booleans (A: unsigned optional / B: unsigned required / C: trusted sig / D: untrusted key / E: tampered digest).
	// A: unsigned, require_signature=false -> ok=true, integrity_ok=true, signature_verified=false
	_, verATxt := mcpTestCall(t, "alang_cert", map[string]any{
		"op": "verify", "source": fullSpec, "cert_json": issueUnsigned.Certificates,
	})
	var verA map[string]any
	_ = json.Unmarshal([]byte(verATxt), &verA)
	if verA["ok"] != true || verA["integrity_ok"] != true || verA["signature_verified"] != false {
		t.Fatalf("Case A mismatch (want ok=true integrity=true sig=false): %s", verATxt)
	}

	// B: unsigned, require_signature=true -> ok=false, integrity_ok=true, signature_verified=false
	_, verBTxt := mcpTestCall(t, "alang_cert", map[string]any{
		"op": "verify", "source": fullSpec, "cert_json": issueUnsigned.Certificates, "require_signature": true,
	})
	var verB map[string]any
	_ = json.Unmarshal([]byte(verBTxt), &verB)
	if verB["ok"] != false || verB["integrity_ok"] != true || verB["signature_verified"] != false {
		t.Fatalf("Case B mismatch (want ok=false integrity=true sig=false): %s", verBTxt)
	}

	// C: signed by key A + trusted_pub_keys=[pubA] -> ok=true, integrity_ok=true, signature_verified=true
	_, issueSignedTxt := mcpTestCall(t, "alang_cert", map[string]any{"op": "issue", "source": fullSpec, "priv_hex": privA})
	var issueSigned struct {
		Ok           bool               `json:"ok"`
		Certificates []ProofCertificate `json:"certificates"`
	}
	_ = json.Unmarshal([]byte(issueSignedTxt), &issueSigned)
	_, verCTxt := mcpTestCall(t, "alang_cert", map[string]any{
		"op": "verify", "source": fullSpec, "cert_json": issueSigned.Certificates,
		"require_signature": true, "trusted_pub_keys": []string{pubA}, "strict_complete": true,
	})
	var verC map[string]any
	_ = json.Unmarshal([]byte(verCTxt), &verC)
	if verC["ok"] != true || verC["integrity_ok"] != true || verC["signature_verified"] != true {
		t.Fatalf("Case C mismatch (want ok=true integrity=true sig=true): %s", verCTxt)
	}

	// D: signed by key A + trusted_pub_keys=[pubB] -> ok=false, integrity_ok=true, signature_verified=false
	_, verDTxt := mcpTestCall(t, "alang_cert", map[string]any{
		"op": "verify", "source": fullSpec, "cert_json": issueSigned.Certificates,
		"trusted_pub_keys": []string{pubB},
	})
	var verD map[string]any
	_ = json.Unmarshal([]byte(verDTxt), &verD)
	if verD["ok"] != false || verD["integrity_ok"] != true || verD["signature_verified"] != false {
		t.Fatalf("Case D mismatch (want ok=false integrity=true sig=false): %s", verDTxt)
	}

	// E: tampered digest -> ok=false, integrity_ok=false, signature_verified=false
	tampered := issueSigned.Certificates[0]
	tampered.Digest = strings.Repeat("0", 64)
	_, verETxt := mcpTestCall(t, "alang_cert", map[string]any{
		"op": "verify", "source": fullSpec, "cert_json": tampered,
	})
	var verE map[string]any
	_ = json.Unmarshal([]byte(verETxt), &verE)
	if verE["ok"] != false || verE["integrity_ok"] != false || verE["signature_verified"] != false {
		t.Fatalf("Case E mismatch (want ok=false integrity=false sig=false): %s", verETxt)
	}

	// 4) Strict=true default: specs with warnings fail by default in MCP and CLI cert issue unless explicitly relaxed.
	warnSpec := `(module "r15_warn")
(rule r_warn (inputs (x (int 0 100)))
  (require (>= x 10) "E_GE10")
  (require (>= x 5) "E_REDUNDANT"))`

	_, mcpStrictFailTxt := mcpTestCall(t, "alang_cert", map[string]any{"op": "issue", "source": warnSpec})
	if !strings.Contains(mcpStrictFailTxt, `"ok": false`) {
		t.Fatalf("expected MCP cert issue default strict=true to reject warning spec, got: %s", mcpStrictFailTxt)
	}
	_, mcpRelaxOkTxt := mcpTestCall(t, "alang_cert", map[string]any{"op": "issue", "source": warnSpec, "strict": false})
	if !strings.Contains(mcpRelaxOkTxt, `"ok": true`) {
		t.Fatalf("expected MCP cert issue strict=false to allow warning spec, got: %s", mcpRelaxOkTxt)
	}

	binPath := phaseBBuildTestCLI(t)
	tmpDir := t.TempDir()
	warnFile := filepath.Join(tmpDir, "warn.alang")
	fullFile := filepath.Join(tmpDir, "full.alang")
	certOut := filepath.Join(tmpDir, "full.cert.json")
	_ = os.WriteFile(warnFile, []byte(warnSpec), 0o644)
	_ = os.WriteFile(fullFile, []byte(fullSpec), 0o644)

	if rc, out := phaseBRunCLI(t, binPath, nil, "cert", "issue", warnFile); rc == 0 {
		t.Fatalf("expected CLI `cert issue` default strict=true to reject warning spec, out=%s", out)
	}
	if rc, out := phaseBRunCLI(t, binPath, nil, "cert", "issue", warnFile, "--allow-warnings"); rc != 0 || !strings.Contains(out, `"ok": true`) {
		t.Fatalf("expected CLI `cert issue --allow-warnings` to succeed, rc=%d out=%s", rc, out)
	}
	if rc, out := phaseBRunCLI(t, binPath, nil, "cert", "issue", fullFile, "--out", certOut); rc != 0 {
		t.Fatalf("CLI cert issue fullFile failed: rc=%d out=%s", rc, out)
	}
	if rc, out := phaseBRunCLI(t, binPath, nil, "cert", "verify", fullFile, "--cert", certOut); rc != 0 || !strings.Contains(out, `"integrity_ok": true`) || !strings.Contains(out, `"signature_verified": false`) {
		t.Fatalf("expected CLI cert verify to report distinct integrity_ok=true and signature_verified=false, rc=%d out=%s", rc, out)
	}
}

// ============================================================================
// R11 (Join PoP) + R3 (--root) + R10 (--audience) integration tests
// ============================================================================

func TestPhaseB_R11_BusJoinAutoPoP_CLIAndMCP(t *testing.T) {
	buyerPub, buyerPriv, _ := GenerateEd25519KeyPair()
	sellerPub, sellerPriv, _ := GenerateEd25519KeyPair()

	var lastJoin map[string]any
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/v1/a2a/session/join" {
			w.WriteHeader(http.StatusNotFound)
			return
		}
		lastJoin = nil
		_ = json.NewDecoder(r.Body).Decode(&lastJoin)
		_ = json.NewEncoder(w).Encode(map[string]any{
			"ok":          true,
			"session_id":  lastJoin["session_id"],
			"role":        lastJoin["role"],
			"pub_key_hex": lastJoin["pub_key_hex"],
		})
	}))
	defer srv.Close()

	verifyJoinPoP := func(t *testing.T, body map[string]any, wantSession, wantRole, wantPub string) {
		t.Helper()
		if body["session_id"] != wantSession || body["role"] != wantRole {
			t.Fatalf("unexpected join body: %+v", body)
		}
		gotPub, _ := body["pub_key_hex"].(string)
		if !strings.EqualFold(gotPub, wantPub) {
			t.Fatalf("pub_key_hex mismatch: got %q want %q", gotPub, wantPub)
		}
		popHex, _ := body["pop_sig_hex"].(string)
		sigBytes, err := hex.DecodeString(popHex)
		if err != nil || len(sigBytes) != ed25519.SignatureSize {
			t.Fatalf("expected valid 128-hex pop_sig_hex, got %q (err=%v)", popHex, err)
		}
		pubBytes, _ := hex.DecodeString(wantPub)
		msg := []byte("ALANG_JOIN_POP_V1:" + wantSession + "|" + wantRole + "|" + strings.ToLower(wantPub))
		if !ed25519.Verify(ed25519.PublicKey(pubBytes), msg, sigBytes) {
			t.Fatalf("Ed25519 Join PoP verification failed for msg %q", string(msg))
		}
	}

	// 1) CLI `bus join --key-file` auto-signs and attaches pop_sig_hex with zero extra flags.
	binPath := phaseBBuildTestCLI(t)
	keyFile := filepath.Join(t.TempDir(), "buyer.key.json")
	keyJSON, _ := json.Marshal(map[string]any{"pub_key": buyerPub, "priv_key": buyerPriv})
	_ = os.WriteFile(keyFile, keyJSON, 0o600)

	rc, out := phaseBRunCLI(t, binPath, nil, "bus", "join", "--server", srv.URL, "--session", "sess-pop-cli", "--role", "buyer", "--key-file", keyFile)
	if rc != 0 {
		t.Fatalf("CLI bus join failed: rc=%d out=%s", rc, out)
	}
	verifyJoinPoP(t, lastJoin, "sess-pop-cli", "buyer", buyerPub)

	// 2) MCP `alang_bus(op="join", priv_key_hex=...)` auto-derives pub_key_hex and attaches pop_sig_hex even if pub_key_hex is omitted.
	res, txt := mcpTestCall(t, "alang_bus", map[string]any{
		"op":           "join",
		"server":       srv.URL,
		"session_id":   "sess-pop-mcp",
		"role":         "seller",
		"priv_key_hex": sellerPriv,
	})
	if res["isError"] == true || !strings.Contains(txt, `"ok": true`) {
		t.Fatalf("MCP alang_bus(join) with priv_key_hex failed: res=%v txt=%s", res, txt)
	}
	verifyJoinPoP(t, lastJoin, "sess-pop-mcp", "seller", sellerPub)
}

func TestPhaseB_R3_R10_ProjectRootAndAudienceHooks(t *testing.T) {
	binPath := phaseBBuildTestCLI(t)
	rootDir := t.TempDir()
	specFile := filepath.Join(rootDir, "rule.alang")
	_ = os.WriteFile(specFile, []byte(`(module "r3") (rule r1 (inputs (x (int 0 10))) (require (>= x 1) "E_MIN"))`), 0o644)

	// R3: CLI check/build --root
	if rc, out := phaseBRunCLI(t, binPath, nil, "check", "--root", rootDir, specFile); rc != 0 || !strings.Contains(out, `"ok": true`) {
		t.Fatalf("CLI check --root failed: rc=%d out=%s", rc, out)
	}
	if rc, out := phaseBRunCLI(t, binPath, nil, "build", "--root", rootDir, specFile, "--out", filepath.Join(rootDir, "rule.ts")); rc != 0 || !strings.Contains(out, `"ok": true`) {
		t.Fatalf("CLI build --root failed: rc=%d out=%s", rc, out)
	}
	if rc, out := phaseBRunCLI(t, binPath, nil, "check", "--root", filepath.Join(rootDir, "no-such-root"), specFile); rc != 2 || !strings.Contains(out, "invalid_project_root") {
		t.Fatalf("expected invalid --root rejected with rc=2, rc=%d out=%s", rc, out)
	}

	// R10: CLI lens --audit-doc --audience and MCP world_audit_doc audience.
	worldFile := filepath.Join(rootDir, "world.alang")
	docFile := filepath.Join(rootDir, "draft.md")
	worldSrc := `(module "r10_w")
(world chronicles
  (epoch 1)
  (entity alice (kind Character))
  (handoff h1 (goal "safe") (forbid "no spoiler" "E_SPOILER" (keywords "secret_code"))))`
	_ = os.WriteFile(worldFile, []byte(worldSrc), 0o644)
	_ = os.WriteFile(docFile, []byte("clean public chapter draft"), 0o644)

	for _, aud := range []string{"internal", "external"} {
		if rc, out := phaseBRunCLI(t, binPath, nil, "lens", worldFile, "--audit-doc", docFile, "--audience", aud); rc != 0 || !strings.Contains(out, fmt.Sprintf(`"audience": "%s"`, aud)) {
			t.Fatalf("CLI lens --audience %s failed: rc=%d out=%s", aud, rc, out)
		}
		res, txt := mcpTestCall(t, "alang_memory", map[string]any{
			"op":          "world_audit_doc",
			"path":        worldFile,
			"doc_path":    docFile,
			"audience":    aud,
		})
		if res["isError"] == true || !strings.Contains(txt, fmt.Sprintf(`"audience": "%s"`, aud)) {
			t.Fatalf("MCP world_audit_doc audience=%s failed: res=%v txt=%s", aud, res, txt)
		}
	}
	if rc, out := phaseBRunCLI(t, binPath, nil, "lens", worldFile, "--audit-doc", docFile, "--audience", "bogus"); rc != 2 || !strings.Contains(out, "invalid_audience") {
		t.Fatalf("expected invalid CLI --audience rejected with rc=2, rc=%d out=%s", rc, out)
	}
	badAudRes, _ := mcpTestCall(t, "alang_memory", map[string]any{
		"op":          "world_audit_doc",
		"source":      worldSrc,
		"doc_content": "clean",
		"audience":    "bogus",
	})
	if badAudRes["isError"] != true {
		t.Fatalf("expected invalid MCP audience rejected, got %+v", badAudRes)
	}

	// Guide documentation check.
	for _, pair := range [][2]string{
		{"check", "--root"},
		{"lens", "--audience"},
		{"cert", "--allow-warnings"},
		{"mcp", "--allow-root"},
		{"bus", "pop_sig_hex"},
	} {
		h := AlangSubcommandHelp(pair[0])
		if !strings.Contains(h, pair[1]) {
			t.Fatalf("expected help(%q) to document %q, got:\n%s", pair[0], pair[1], h)
		}
	}
}
