package alang

import (
	"bytes"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func mcpTestCall(t *testing.T, name string, args map[string]any) (map[string]any, string) {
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
		t.Fatalf("marshal request failed: %v", err)
	}
	var out bytes.Buffer
	if err := ServeMCP(strings.NewReader(string(raw)+"\n"), &out, "2.6.0"); err != nil {
		t.Fatalf("ServeMCP(%s) failed: %v", name, err)
	}
	var resp map[string]any
	if err := json.Unmarshal(bytes.TrimSpace(out.Bytes()), &resp); err != nil {
		t.Fatalf("invalid JSON response for %s: %v\n%s", name, err, out.String())
	}
	if resp["error"] != nil {
		t.Fatalf("unexpected JSON-RPC error for %s: %v", name, resp["error"])
	}
	res := resp["result"].(map[string]any)
	content := res["content"].([]any)[0].(map[string]any)
	return res, content["text"].(string)
}

func TestMCPServer(t *testing.T) {
	reqLines := []string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"test","version":"1.0"}}}`,
		`{"jsonrpc":"2.0","method":"notifications/initialized"}`,
		`{"jsonrpc":"2.0","id":2,"method":"ping"}`,
		`{"jsonrpc":"2.0","id":3,"method":"tools/list"}`,
		`{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"alang_guide","arguments":{}}}`,
		`{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"alang_check","arguments":{"source":"(rule pos (inputs (x (int 1 100))) (require (> x 0) \"must_pos\"))","z3":true,"strict":false}}}`,
		`{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"alang_check","arguments":{"source":"(rule bad (inputs (x (int 1 10)) (y (str 1 5))) (require (= x y) \"bad\"))"}}}`,
		`{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"alang_build","arguments":{"source":"(rule pos (inputs (x (int 1 100))) (require (> x 1) \"gt_one\"))","target":"go"}}}`,
		`{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"alang_explain","arguments":{"source":"(module \"demo\") (rule pos (inputs (x (int 1 100))) (require (> x 1) \"gt_one\"))"}}}`,
		`{"jsonrpc":"2.0","id":9,"method":"unknown/method"}`,
	}

	var out bytes.Buffer
	err := ServeMCP(strings.NewReader(strings.Join(reqLines, "\n")+"\n"), &out, "2.6.0")
	if err != nil {
		t.Fatalf("ServeMCP failed: %v", err)
	}

	lines := strings.Split(strings.TrimSpace(out.String()), "\n")
	// 10 messages minus 1 notification = 9 responses
	if len(lines) != 9 {
		t.Fatalf("expected 9 JSON-RPC responses, got %d:\n%s", len(lines), out.String())
	}

	var resps []map[string]any
	for i, l := range lines {
		var m map[string]any
		if err := json.Unmarshal([]byte(l), &m); err != nil {
			t.Fatalf("line %d invalid json: %v\n%s", i, err, l)
		}
		resps = append(resps, m)
	}

	// id=1 initialize
	initRes := resps[0]["result"].(map[string]any)
	if initRes["protocolVersion"] != "2024-11-05" {
		t.Fatalf("unexpected protocolVersion: %v", initRes)
	}
	serverInfo := initRes["serverInfo"].(map[string]any)
	if serverInfo["name"] != "alang" || serverInfo["version"] != "2.6.0" {
		t.Fatalf("unexpected serverInfo: %v", serverInfo)
	}

	// id=2 ping (ensures notifications/initialized produced zero lines)
	if int(resps[1]["id"].(float64)) != 2 {
		t.Fatalf("expected id=2 after notification, got %v", resps[1])
	}

	// id=3 tools/list -> all 13 v2.1.0 tools
	tools := resps[2]["result"].(map[string]any)["tools"].([]any)
	if len(tools) != 13 {
		t.Fatalf("expected 13 tools, got %d", len(tools))
	}
	expectedTools := map[string]bool{
		"alang_guide":    false,
		"alang_check":    false,
		"alang_build":    false,
		"alang_explain":  false,
		"alang_ir":       false,
		"alang_run":      false,
		"alang_memory":   false,
		"alang_a2a":      false,
		"alang_grammar":  false,
		"alang_complete": false,
		"alang_cert":     false,
		"alang_cas":      false,
		"alang_bus":      false,
	}
	for _, item := range tools {
		name := item.(map[string]any)["name"].(string)
		if _, ok := expectedTools[name]; !ok {
			t.Fatalf("unexpected tool in tools/list: %s", name)
		}
		expectedTools[name] = true
	}
	for name, seen := range expectedTools {
		if !seen {
			t.Fatalf("missing tool in tools/list: %s", name)
		}
	}

	// id=4 alang_guide
	guideText := resps[3]["result"].(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(guideText, "A-Lang Omega") || !strings.Contains(guideText, "2.6.0") || !strings.Contains(guideText, "alang_bus") {
		t.Fatalf("unexpected guide output: %s", guideText)
	}

	// id=5 valid alang_check
	okText := resps[4]["result"].(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	var okReport map[string]any
	if err := json.Unmarshal([]byte(okText), &okReport); err != nil || okReport["ok"] != true {
		t.Fatalf("expected ok=true report, got: %s", okText)
	}

	// id=6 invalid alang_check -> isError=false, ok=false with E_IMPLICIT_CAST_FORBIDDEN
	badCall := resps[5]["result"].(map[string]any)
	if badCall["isError"] == true {
		t.Fatalf("validation failure should keep isError=false so AI receives fix_hint: %v", badCall)
	}
	badText := badCall["content"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(badText, "E_IMPLICIT_CAST_FORBIDDEN") {
		t.Fatalf("expected E_IMPLICIT_CAST_FORBIDDEN in diagnostics: %s", badText)
	}

	// id=7 alang_build go
	buildText := resps[6]["result"].(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	var buildOut map[string]any
	if err := json.Unmarshal([]byte(buildText), &buildOut); err != nil || buildOut["ok"] != true {
		t.Fatalf("expected build ok=true, got: %s", buildText)
	}
	if !strings.Contains(buildOut["code"].(string), "func CheckPos") {
		t.Fatalf("expected Go CheckPos function, got: %s", buildOut["code"])
	}

	// id=8 alang_explain
	expText := resps[7]["result"].(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(expText, "demo") || !strings.Contains(expText, "Z3") {
		t.Fatalf("unexpected explain output:\n%s", expText)
	}

	// id=9 unknown method -> JSON-RPC -32601
	rpcErr := resps[8]["error"].(map[string]any)
	if int(rpcErr["code"].(float64)) != -32601 {
		t.Fatalf("expected -32601 error, got %v", rpcErr)
	}

	// ---------- End-to-End Tests for New v1.0.0 MCP Tools ----------

	specSrc := `(module "mcp_omega")
(skill "mcp-omega" (when "MCP end-to-end test skill"))
(rule check_price
  (inputs (price (int 10 500)) (cost (int 10 500)))
  (require (>= price cost) "below_cost"))
(transform add_tax
  (inputs (price (int 10 500)))
  (outputs (total (int 10 600)))
  (require (>= price 20) "min_price")
  (emit total (+ price 5))
  (ensures (> total price) "tax_positive"))
(flow approval_flow
  (states draft approved done)
  (start draft)
  (ends done)
  (effects ship)
  (gates (cfo_sign human))
  (require_gate ship cfo_sign)
  (edge draft approved (action "approve") (passes cfo_sign))
  (edge approved done (action "ship_now") (effects ship)))`

	// 1) alang_ir (.alang -> .alir with stats) + alang_check on .alir + alang_ir (.alir -> .alang)
	_, irText := mcpTestCall(t, "alang_ir", map[string]any{
		"source": specSrc,
		"to":     "alir",
		"stats":  true,
	})
	var irOut map[string]any
	if err := json.Unmarshal([]byte(irText), &irOut); err != nil || irOut["ok"] != true {
		t.Fatalf("alang_ir alir failed: %s", irText)
	}
	alirOutStr, _ := irOut["output"].(string)
	if !strings.HasPrefix(alirOutStr, "ALIR 1.0") {
		t.Fatalf("expected ALIR 1.0 output, got:\n%s", alirOutStr)
	}
	statsObj := irOut["stats"].(map[string]any)
	if int(statsObj["alir_max_bracket_depth"].(float64)) != 0 {
		t.Fatalf("expected alir_max_bracket_depth=0, got %v", statsObj)
	}

	// alang_check directly on .alir
	_, checkAlirText := mcpTestCall(t, "alang_check", map[string]any{
		"source": alirOutStr,
		"z3":     true,
		"strict": true,
	})
	var checkAlirOut map[string]any
	if err := json.Unmarshal([]byte(checkAlirText), &checkAlirOut); err != nil || checkAlirOut["ok"] != true {
		t.Fatalf("alang_check on .alir failed: %s", checkAlirText)
	}

	// alang_ir back to .alang
	_, irBackText := mcpTestCall(t, "alang_ir", map[string]any{
		"source": alirOutStr,
		"to":     "alang",
		"stats":  false,
	})
	var irBackOut map[string]any
	if err := json.Unmarshal([]byte(irBackText), &irBackOut); err != nil || irBackOut["ok"] != true {
		t.Fatalf("alang_ir back to alang failed: %s", irBackText)
	}
	if !strings.Contains(irBackOut["output"].(string), "(rule check_price") {
		t.Fatalf("expected projected alang to contain rule check_price: %s", irBackOut["output"])
	}

	// 2) alang_build target=alir, target=albc, target=skill (writing to TempDir)
	_, bAlirText := mcpTestCall(t, "alang_build", map[string]any{
		"source": specSrc,
		"target": "alir",
	})
	var bAlirOut map[string]any
	if err := json.Unmarshal([]byte(bAlirText), &bAlirOut); err != nil || bAlirOut["ok"] != true || !strings.HasPrefix(bAlirOut["code"].(string), "ALIR 1.0") {
		t.Fatalf("alang_build target=alir failed: %s", bAlirText)
	}

	_, bAlbcText := mcpTestCall(t, "alang_build", map[string]any{
		"source": specSrc,
		"target": "albc",
	})
	var bAlbcOut map[string]any
	if err := json.Unmarshal([]byte(bAlbcText), &bAlbcOut); err != nil || bAlbcOut["ok"] != true {
		t.Fatalf("alang_build target=albc failed: %s", bAlbcText)
	}
	rawAlbc, err := base64.StdEncoding.DecodeString(bAlbcOut["albc_base64"].(string))
	if err != nil || len(rawAlbc) < 44 {
		t.Fatalf("invalid albc_base64: err=%v len=%d", err, len(rawAlbc))
	}
	if _, _, err := DecodeALBC(rawAlbc); err != nil {
		t.Fatalf("DecodeALBC failed on MCP albc output: %v", err)
	}

	tmpSkillRoot := t.TempDir()
	_, bSkillText := mcpTestCall(t, "alang_build", map[string]any{
		"source":  specSrc,
		"target":  "skill",
		"out_dir": tmpSkillRoot,
	})
	var bSkillOut map[string]any
	if err := json.Unmarshal([]byte(bSkillText), &bSkillOut); err != nil || bSkillOut["ok"] != true {
		t.Fatalf("alang_build target=skill failed: %s", bSkillText)
	}
	if bSkillOut["skill_name"] != "mcp-omega" || bSkillOut["albc_hash"] == "" {
		t.Fatalf("unexpected skill output metadata: %v", bSkillOut)
	}
	for _, rel := range []string{"SKILL.md", "memory.alang", "memory.alir", "memory.albc", filepath.Join("scripts", "guard.mjs")} {
		p := filepath.Join(tmpSkillRoot, "mcp-omega", rel)
		if _, err := os.Stat(p); err != nil {
			t.Fatalf("expected skill file %s to exist: %v", p, err)
		}
	}

	// 3) alang_a2a keygen + sign_token + alang_run (rule, transform, flow with token)
	_, kgText := mcpTestCall(t, "alang_a2a", map[string]any{"op": "keygen"})
	var kgOut map[string]any
	if err := json.Unmarshal([]byte(kgText), &kgOut); err != nil || kgOut["ok"] != true || kgOut["priv_key"] == "" {
		t.Fatalf("alang_a2a keygen failed: %s", kgText)
	}

	// SURF-1 / R12: MCP alang_a2a(sign_token) forbids signing human tokens (agent only); human tokens must be signed offline.
	humanTokRes, humanTokText := mcpTestCall(t, "alang_a2a", map[string]any{
		"op":        "sign_token",
		"priv":      kgOut["priv_key"],
		"principal": "human",
		"id":        "cfo",
		"gates":     []string{"cfo_sign"},
		"fencing":   1,
	})
	if humanTokRes["isError"] != true || !strings.Contains(humanTokText, "E_MCP_FORBIDDEN_PRINCIPAL") {
		t.Fatalf("expected MCP sign_token(human) rejected with E_MCP_FORBIDDEN_PRINCIPAL, got res=%v text=%s", humanTokRes, humanTokText)
	}

	_, agentTokText := mcpTestCall(t, "alang_a2a", map[string]any{
		"op":        "sign_token",
		"priv":      kgOut["priv_key"],
		"principal": "agent",
		"id":        "worker-1",
		"gates":     []string{"agent_step"},
		"fencing":   1,
	})
	var agentTokOut map[string]any
	if err := json.Unmarshal([]byte(agentTokText), &agentTokOut); err != nil || agentTokOut["sig"] == "" || agentTokOut["principal_kind"] != "agent" {
		t.Fatalf("alang_a2a sign_token(agent) failed: %s", agentTokText)
	}

	// Offline-sign human CFO capability token for subsequent approval_flow verification.
	signedHumanTok, sErr := SignCapabilityToken(CapabilityToken{
		Version:          1,
		PrincipalKind:    "human",
		PrincipalID:      "cfo",
		AllowedGates:     []string{"cfo_sign"},
		FencingToken:     1,
		ExpiresUnixMicro: time.Now().Add(time.Hour).UnixMicro(),
	}, kgOut["priv_key"].(string))
	if sErr != nil {
		t.Fatalf("offline SignCapabilityToken(human) failed: %v", sErr)
	}
	tokOut := signedHumanTok

	// alang_run rule
	_, runRuleText := mcpTestCall(t, "alang_run", map[string]any{
		"source": specSrc,
		"unit":   "check_price",
		"input":  map[string]any{"price": 120, "cost": 100},
	})
	var runRuleOut map[string]any
	if err := json.Unmarshal([]byte(runRuleText), &runRuleOut); err != nil || runRuleOut["ok"] != true {
		t.Fatalf("alang_run rule failed: %s", runRuleText)
	}

	// alang_run transform
	_, runTrText := mcpTestCall(t, "alang_run", map[string]any{
		"source": specSrc,
		"unit":   "add_tax",
		"input":  map[string]any{"price": 100},
	})
	var runTrOut map[string]any
	if err := json.Unmarshal([]byte(runTrText), &runTrOut); err != nil || runTrOut["ok"] != true {
		t.Fatalf("alang_run transform failed: %s", runTrText)
	}
	if int(runTrOut["value"].(map[string]any)["total"].(float64)) != 105 {
		t.Fatalf("expected transform total=105, got: %s", runTrText)
	}

	// alang_run flow without token -> unauthorized
	_, runFlowFailText := mcpTestCall(t, "alang_run", map[string]any{
		"source": specSrc,
		"unit":   "approval_flow",
		"action": "approve",
	})
	if !strings.Contains(runFlowFailText, "E_PRINCIPAL_UNAUTHORIZED") {
		t.Fatalf("expected E_PRINCIPAL_UNAUTHORIZED without token, got: %s", runFlowFailText)
	}

	// alang_run flow with signed human token -> approved
	_, runFlowOkText := mcpTestCall(t, "alang_run", map[string]any{
		"source": specSrc,
		"unit":   "approval_flow",
		"action": "approve",
		"token":  tokOut,
	})
	var runFlowOkOut map[string]any
	if err := json.Unmarshal([]byte(runFlowOkText), &runFlowOkOut); err != nil || runFlowOkOut["ok"] != true {
		t.Fatalf("alang_run flow with token failed: %s", runFlowOkText)
	}
	if runFlowOkOut["ctx"].(map[string]any)["state"] != "approved" {
		t.Fatalf("expected state=approved, got: %s", runFlowOkText)
	}

	// 4) alang_memory: evolve, merge, query, synthesize
	memV1 := `(memory pricing_mem
  (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (discount (int 0 50)))
  (invariant (<= discount 30) "cap_30"))`
	memV2Tight := `(memory pricing_mem
  (epoch 2) (parent_hash "v1") (evolution tighten)
  (inputs (discount (int 0 50)))
  (invariant (<= discount 20) "cap_20"))`
	memV2Relax := `(memory pricing_mem
  (epoch 2) (parent_hash "v1") (evolution tighten)
  (inputs (discount (int 0 50)))
  (invariant (<= discount 40) "cap_40"))`

	_, evoTightText := mcpTestCall(t, "alang_memory", map[string]any{
		"op":         "evolve",
		"old_source": memV1,
		"new_source": memV2Tight,
	})
	var evoTightOut map[string]any
	if err := json.Unmarshal([]byte(evoTightText), &evoTightOut); err != nil || evoTightOut["ok"] != true || evoTightOut["status"] != string(MemEvoTighten) {
		t.Fatalf("alang_memory evolve tighten failed: %s", evoTightText)
	}

	_, evoRelaxText := mcpTestCall(t, "alang_memory", map[string]any{
		"op":         "evolve",
		"old_source": memV1,
		"new_source": memV2Relax,
	})
	var evoRelaxOut map[string]any
	if err := json.Unmarshal([]byte(evoRelaxText), &evoRelaxOut); err != nil || evoRelaxOut["ok"] != false || evoRelaxOut["error_code"] != "E_MEMORY_ILLEGAL_RELAXATION" {
		t.Fatalf("alang_memory evolve illegal relax failed: %s", evoRelaxText)
	}

	_, mergeText := mcpTestCall(t, "alang_memory", map[string]any{
		"op":       "merge",
		"a_source": memV1,
		"b_source": memV2Tight,
	})
	var mergeOut map[string]any
	if err := json.Unmarshal([]byte(mergeText), &mergeOut); err != nil || mergeOut["ok"] != true {
		t.Fatalf("alang_memory merge failed: %s", mergeText)
	}
	if !strings.Contains(mergeText, "cap_30") {
		t.Fatalf("expected cap_30 in pruned_redundant: %s", mergeText)
	}

	_, queryText := mcpTestCall(t, "alang_memory", map[string]any{
		"op":     "query",
		"source": memV1,
		"obs":    map[string]any{"discount": 15},
	})
	var queryOut map[string]any
	if err := json.Unmarshal([]byte(queryText), &queryOut); err != nil || queryOut["ok"] != true || int(queryOut["count"].(float64)) != 1 {
		t.Fatalf("alang_memory query failed: %s", queryText)
	}

	synthSrc := `(rule r1 (inputs (a (int 0 100)) (b (int 0 100))) (require (>= (+ a 0) b) "c1"))
(rule r2 (inputs (x (int 0 100)) (y (int 0 100))) (require (>= (+ x 0) y) "c2"))`
	_, synthText := mcpTestCall(t, "alang_memory", map[string]any{
		"op":     "synthesize",
		"source": synthSrc,
	})
	var synthOut map[string]any
	if err := json.Unmarshal([]byte(synthText), &synthOut); err != nil || synthOut["ok"] != true {
		t.Fatalf("alang_memory synthesize failed: %s", synthText)
	}
	if int(synthOut["rewrites_applied"].(float64)) < 1 {
		t.Fatalf("expected E-Graph rewrites_applied >= 1, got: %s", synthText)
	}

	// 5) alang_a2a partial_eval + solve
	buyerSrc := `(rule buyer_policy
  (inputs (cost (int 10 500)) (price (int 10 500)))
  (require (>= price cost) "above_cost")
  (require (<= price (+ cost 80)) "buyer_budget"))`
	sellerSrc := `(rule seller_policy
  (inputs (price (int 10 500)))
  (require (>= price 130) "seller_floor"))`

	_, peText := mcpTestCall(t, "alang_a2a", map[string]any{
		"op":     "partial_eval",
		"source": buyerSrc,
		"unit":   "buyer_policy",
		"known":  map[string]any{"cost": 100},
	})
	var peOut map[string]any
	if err := json.Unmarshal([]byte(peText), &peOut); err != nil || peOut["unsat_immediately"] != false {
		t.Fatalf("alang_a2a partial_eval failed: %s", peText)
	}

	_, solveText := mcpTestCall(t, "alang_a2a", map[string]any{
		"op":          "solve",
		"peer_source": sellerSrc,
		"unit":        "seller_policy",
		"residual":    peOut,
		"objective":   map[string]string{"price": "minimize"},
	})
	var solveOut map[string]any
	if err := json.Unmarshal([]byte(solveText), &solveOut); err != nil || solveOut["ok"] != true || solveOut["status"] != "optimal" {
		t.Fatalf("alang_a2a solve failed: %s", solveText)
	}
	if int(solveOut["witness"].(map[string]any)["price"].(float64)) != 130 {
		t.Fatalf("expected optimal price=130, got: %s", solveText)
	}

	// ---------- End-to-End Tests for New v2.0.0 MCP Tools ----------

	// 6) alang_build target=wasm (returns base64 + wasm_exports + writes out_path)
	wasmOutPath := filepath.Join(t.TempDir(), "mcp_omega.wasm")
	_, bWasmText := mcpTestCall(t, "alang_build", map[string]any{
		"source":   specSrc,
		"target":   "wasm",
		"out_path": wasmOutPath,
	})
	var bWasmOut map[string]any
	if err := json.Unmarshal([]byte(bWasmText), &bWasmOut); err != nil || bWasmOut["ok"] != true {
		t.Fatalf("alang_build target=wasm failed: %s", bWasmText)
	}
	wasmRaw, err := base64.StdEncoding.DecodeString(bWasmOut["wasm_base64"].(string))
	if err != nil || len(wasmRaw) < 8 || !bytes.Equal(wasmRaw[:4], []byte{0x00, 0x61, 0x73, 0x6D}) {
		t.Fatalf("invalid wasm_base64 magic: err=%v len=%d", err, len(wasmRaw))
	}
	if int(bWasmOut["wasm_bytes"].(float64)) != len(wasmRaw) {
		t.Fatalf("wasm_bytes mismatch: %v vs %d", bWasmOut["wasm_bytes"], len(wasmRaw))
	}
	if !strings.Contains(bWasmText, "check_check_price") || !strings.Contains(bWasmText, "transform_add_tax__total") {
		t.Fatalf("expected wasm_exports to include check_check_price and transform_add_tax__total: %s", bWasmText)
	}
	if fileBytes, err := os.ReadFile(wasmOutPath); err != nil || !bytes.Equal(fileBytes, wasmRaw) {
		t.Fatalf("expected written wasm file to match wasm_base64: err=%v", err)
	}

	// 7) alang_grammar (gbnf, lark, json_schema + specialized)
	for _, fmtName := range []string{"gbnf", "lark", "json_schema"} {
		_, grText := mcpTestCall(t, "alang_grammar", map[string]any{
			"format": fmtName,
			"source": specSrc,
		})
		var grOut map[string]any
		if err := json.Unmarshal([]byte(grText), &grOut); err != nil || grOut["ok"] != true || grOut["specialized"] != true {
			t.Fatalf("alang_grammar(%s) failed: %s", fmtName, grText)
		}
		gramStr, _ := grOut["grammar"].(string)
		if !strings.Contains(gramStr, "%price") {
			t.Fatalf("expected specialized %s grammar to contain %%price", fmtName)
		}
	}

	// 8) alang_complete (Type-Stack Prefix Automaton)
	alirPrefix := "ALIR 1.0\nUNIT rule demo\n  IN x int:0:100\n  IN flag bool\n  @0 var %x\n  @1 var %flag\n  @2 add "
	_, compText := mcpTestCall(t, "alang_complete", map[string]any{
		"prefix": alirPrefix,
	})
	var compOut map[string]any
	if err := json.Unmarshal([]byte(compText), &compOut); err != nil || compOut["valid_prefix"] != true {
		t.Fatalf("alang_complete valid prefix failed: %s", compText)
	}
	allowedRaw := compOut["allowed_tokens"].([]any)
	foundAt0, foundAt1 := false, false
	for _, tok := range allowedRaw {
		if tok.(string) == "@0" {
			foundAt0 = true
		}
		if tok.(string) == "@1" {
			foundAt1 = true
		}
	}
	if !foundAt0 || foundAt1 {
		t.Fatalf("expected @0 allowed and bool @1 filtered out for add, got: %s", compText)
	}

	// Invalid prefix -> valid_prefix=false
	_, badCompText := mcpTestCall(t, "alang_complete", map[string]any{
		"prefix": alirPrefix + "@1 ",
	})
	var badCompOut map[string]any
	if err := json.Unmarshal([]byte(badCompText), &badCompOut); err != nil || badCompOut["valid_prefix"] != false {
		t.Fatalf("expected valid_prefix=false for bool operand to add, got: %s", badCompText)
	}

	// 9) alang_cert (issue with Ed25519 + Farkas dual proofs, then verify + tamper detection)
	_, certIssueText := mcpTestCall(t, "alang_cert", map[string]any{
		"op":       "issue",
		"source":   specSrc,
		"priv_hex": kgOut["priv_key"],
	})
	var certIssueOut map[string]any
	if err := json.Unmarshal([]byte(certIssueText), &certIssueOut); err != nil || certIssueOut["ok"] != true {
		t.Fatalf("alang_cert issue failed: %s", certIssueText)
	}
	certsList := certIssueOut["certificates"].([]any)
	if len(certsList) < 2 {
		t.Fatalf("expected >= 2 certificates (check_price + add_tax), got: %s", certIssueText)
	}

	_, certVerifyText := mcpTestCall(t, "alang_cert", map[string]any{
		"op":        "verify",
		"source":    specSrc,
		"cert_json": certsList,
	})
	var certVerifyOut map[string]any
	if err := json.Unmarshal([]byte(certVerifyText), &certVerifyOut); err != nil || certVerifyOut["ok"] != true || certVerifyOut["integrity_ok"] != true || certVerifyOut["signature_verified"] != true {
		t.Fatalf("alang_cert verify failed: %s", certVerifyText)
	}

	// Tamper digest -> verify must fail
	tamperedCert := certsList[0].(map[string]any)
	tamperedCert["digest"] = "0000000000000000000000000000000000000000000000000000000000000000"
	_, certBadText := mcpTestCall(t, "alang_cert", map[string]any{
		"op":        "verify",
		"source":    specSrc,
		"cert_json": tamperedCert,
	})
	var certBadOut map[string]any
	if err := json.Unmarshal([]byte(certBadText), &certBadOut); err != nil || certBadOut["ok"] != false {
		t.Fatalf("expected tampered cert verify ok=false, got: %s", certBadText)
	}

	// 10) alang_cas (commit -> audit list -> audit index proof -> verify_proof -> tamper check)
	casDir := filepath.Join(t.TempDir(), "cas-store")
	_, casCommitText := mcpTestCall(t, "alang_cas", map[string]any{
		"op":        "commit",
		"store_dir": casDir,
		"source":    specSrc,
		"author":    "mcp-tester",
		"priv_hex":  kgOut["priv_key"],
	})
	var casCommitOut map[string]any
	if err := json.Unmarshal([]byte(casCommitText), &casCommitOut); err != nil || casCommitOut["ok"] != true {
		t.Fatalf("alang_cas commit failed: %s", casCommitText)
	}

	_, casAuditListText := mcpTestCall(t, "alang_cas", map[string]any{
		"op":        "audit",
		"store_dir": casDir,
	})
	var casAuditListOut map[string]any
	if err := json.Unmarshal([]byte(casAuditListText), &casAuditListOut); err != nil || casAuditListOut["ok"] != true || int(casAuditListOut["tree_size"].(float64)) != 1 {
		t.Fatalf("alang_cas audit list failed: %s", casAuditListText)
	}

	_, casProofText := mcpTestCall(t, "alang_cas", map[string]any{
		"op":        "audit",
		"store_dir": casDir,
		"index":     0,
	})
	var casProofOut map[string]any
	if err := json.Unmarshal([]byte(casProofText), &casProofOut); err != nil || casProofOut["ok"] != true {
		t.Fatalf("alang_cas audit index=0 failed: %s", casProofText)
	}
	inclProof := casProofOut["inclusion_proof"].(map[string]any)

	_, casVerifyText := mcpTestCall(t, "alang_cas", map[string]any{
		"op":         "verify_proof",
		"proof_json": inclProof,
	})
	var casVerifyOut map[string]any
	if err := json.Unmarshal([]byte(casVerifyText), &casVerifyOut); err != nil || casVerifyOut["ok"] != true {
		t.Fatalf("alang_cas verify_proof failed: %s", casVerifyText)
	}

	// Tamper root_hash -> verify_proof must fail
	inclProof["root_hash"] = "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
	_, casVerifyBadText := mcpTestCall(t, "alang_cas", map[string]any{
		"op":         "verify_proof",
		"proof_json": inclProof,
	})
	var casVerifyBadOut map[string]any
	if err := json.Unmarshal([]byte(casVerifyBadText), &casVerifyBadOut); err != nil || casVerifyBadOut["ok"] != false {
		t.Fatalf("expected tampered merkle proof ok=false, got: %s", casVerifyBadText)
	}
}

func TestMCPBusTool(t *testing.T) {
	pubHex, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatalf("GenerateEd25519KeyPair failed: %v", err)
	}
	protoHashHex := strings.Repeat("ab", 32)

	var seenOpenBody, seenJoinBody, seenStepBody map[string]any
	var seenInboxQuery, seenTranscriptQuery string
	var verifiedWireEnv A2AEnvelope
	var verifiedBundle map[string]any

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		switch r.URL.Path {
		case "/v1/a2a/session/open":
			if r.Method != http.MethodPost {
				t.Errorf("open expected POST, got %s", r.Method)
			}
			_ = json.NewDecoder(r.Body).Decode(&seenOpenBody)
			_ = json.NewEncoder(w).Encode(map[string]any{
				"ok":                  true,
				"session_id":          "sess-mock-1",
				"protocol":            "deal_proto",
				"protocol_hash":       protoHashHex,
				"require_signed_al2a": true,
			})
		case "/v1/a2a/session/join":
			if r.Method != http.MethodPost {
				t.Errorf("join expected POST, got %s", r.Method)
			}
			_ = json.NewDecoder(r.Body).Decode(&seenJoinBody)
			if seenJoinBody["role"] == "impostor" {
				w.WriteHeader(http.StatusForbidden)
				_ = json.NewEncoder(w).Encode(map[string]any{
					"error": "role already bound",
					"code":  "E_ROLE_ALREADY_BOUND",
				})
				return
			}
			_ = json.NewEncoder(w).Encode(map[string]any{
				"ok":          true,
				"session_id":  seenJoinBody["session_id"],
				"role":        seenJoinBody["role"],
				"pub_key_hex": seenJoinBody["pub_key_hex"],
			})
		case "/v1/a2a/session/step":
			if r.Method != http.MethodPost {
				t.Errorf("step expected POST, got %s", r.Method)
			}
			_ = json.NewDecoder(r.Body).Decode(&seenStepBody)
			b64, _ := seenStepBody["al2a_wire_base64"].(string)
			wire, err := base64.StdEncoding.DecodeString(b64)
			if err != nil {
				w.WriteHeader(http.StatusBadRequest)
				_ = json.NewEncoder(w).Encode(map[string]any{"ok": false, "code": "E_BAD_WIRE"})
				return
			}
			env, err := DecodeAndVerifyA2AEnvelope(wire)
			if err != nil {
				w.WriteHeader(http.StatusUnauthorized)
				_ = json.NewEncoder(w).Encode(map[string]any{"ok": false, "code": "E_INVALID_A2A_SIGNATURE", "error": err.Error()})
				return
			}
			verifiedWireEnv = env
			_ = json.Unmarshal(env.Payload, &verifiedBundle)
			_ = json.NewEncoder(w).Encode(map[string]any{
				"ok":         true,
				"session_id": seenStepBody["session_id"],
				"seq":        1,
			})
		case "/v1/a2a/session/inbox":
			seenInboxQuery = r.URL.RawQuery
			_ = json.NewEncoder(w).Encode(map[string]any{
				"ok":         true,
				"session_id": r.URL.Query().Get("session_id"),
				"role":       r.URL.Query().Get("role"),
				"latest_seq": 1,
				"messages":   []any{},
			})
		case "/v1/a2a/session/transcript":
			seenTranscriptQuery = r.URL.RawQuery
			_ = json.NewEncoder(w).Encode(map[string]any{
				"ok":                   true,
				"session_id":           r.URL.Query().Get("session_id"),
				"total_turns":          1,
				"transcript_merkle_root": strings.Repeat("cd", 32),
			})
		default:
			w.WriteHeader(http.StatusNotFound)
		}
	}))
	defer srv.Close()

	// 1. open (from file to test base_dir auto-population)
	tmpSpec := filepath.Join(t.TempDir(), "proto.alang")
	if err := os.WriteFile(tmpSpec, []byte(`(module "bus_mock")`), 0o644); err != nil {
		t.Fatalf("write tmp spec: %v", err)
	}
	_, openText := mcpTestCall(t, "alang_bus", map[string]any{
		"op":                  "open",
		"server":              srv.URL,
		"file":                tmpSpec,
		"protocol_name":       "deal_proto",
		"require_signed_al2a": true,
		"role_pub_keys":       map[string]string{"buyer": pubHex},
	})
	var openOut map[string]any
	if err := json.Unmarshal([]byte(openText), &openOut); err != nil || openOut["ok"] != true || openOut["session_id"] != "sess-mock-1" {
		t.Fatalf("alang_bus open failed: %s", openText)
	}
	if seenOpenBody["base_dir"] != filepath.Dir(tmpSpec) || seenOpenBody["require_signed_al2a"] != true {
		t.Fatalf("unexpected open request body: %v", seenOpenBody)
	}

	// 2. join
	_, joinText := mcpTestCall(t, "alang_bus", map[string]any{
		"op":          "join",
		"server":      srv.URL,
		"session_id":  "sess-mock-1",
		"role":        "buyer",
		"pub_key_hex": pubHex,
	})
	var joinOut map[string]any
	if err := json.Unmarshal([]byte(joinText), &joinOut); err != nil || joinOut["ok"] != true || seenJoinBody["pub_key_hex"] != pubHex {
		t.Fatalf("alang_bus join failed: %s", joinText)
	}

	// 3. send (with Ed25519 AL2A signing + _al2a_bundle verification)
	_, sendText := mcpTestCall(t, "alang_bus", map[string]any{
		"op":            "send",
		"server":        srv.URL,
		"session_id":    "sess-mock-1",
		"role":          "buyer",
		"branch":        "propose_branch",
		"performative":  "PROPOSE",
		"payload":       map[string]any{"price": 150},
		"rule_inputs":   map[string]any{"r1": map[string]any{"price": 150}},
		"priv_key_hex":  privHex,
		"fencing_token": 7,
		"protocol_hash": protoHashHex,
	})
	var sendOut map[string]any
	if err := json.Unmarshal([]byte(sendText), &sendOut); err != nil || sendOut["ok"] != true {
		t.Fatalf("alang_bus send failed: %s", sendText)
	}
	if verifiedWireEnv.FencingToken != 7 {
		t.Fatalf("expected fencing_token=7 in AL2A header, got %d", verifiedWireEnv.FencingToken)
	}
	if hex.EncodeToString(verifiedWireEnv.ProtocolHash[:]) != protoHashHex {
		t.Fatalf("protocol_hash mismatch in AL2A header: %x", verifiedWireEnv.ProtocolHash)
	}
	if hex.EncodeToString(verifiedWireEnv.PubKey) != pubHex {
		t.Fatalf("pub_key mismatch in AL2A header: %x vs %s", verifiedWireEnv.PubKey, pubHex)
	}
	if verifiedBundle["_al2a_bundle"] != true || verifiedBundle["performative"] != "PROPOSE" {
		t.Fatalf("expected signed _al2a_bundle with performative PROPOSE, got: %v", verifiedBundle)
	}
	if int(verifiedBundle["payload"].(map[string]any)["price"].(float64)) != 150 {
		t.Fatalf("expected signed payload price=150, got: %v", verifiedBundle["payload"])
	}

	// 4. inbox
	_, inboxText := mcpTestCall(t, "alang_bus", map[string]any{
		"op":         "inbox",
		"server":     srv.URL,
		"session_id": "sess-mock-1",
		"role":       "seller",
		"since_seq":  2,
		"wait_ms":    500,
	})
	var inboxOut map[string]any
	if err := json.Unmarshal([]byte(inboxText), &inboxOut); err != nil || inboxOut["ok"] != true {
		t.Fatalf("alang_bus inbox failed: %s", inboxText)
	}
	if !strings.Contains(seenInboxQuery, "session_id=sess-mock-1") || !strings.Contains(seenInboxQuery, "role=seller") || !strings.Contains(seenInboxQuery, "since_seq=2") || !strings.Contains(seenInboxQuery, "wait_ms=500") {
		t.Fatalf("unexpected inbox query: %s", seenInboxQuery)
	}

	// 5. transcript
	_, trText := mcpTestCall(t, "alang_bus", map[string]any{
		"op":         "transcript",
		"server":     srv.URL,
		"session_id": "sess-mock-1",
	})
	var trOut map[string]any
	if err := json.Unmarshal([]byte(trText), &trOut); err != nil || trOut["ok"] != true || trOut["transcript_merkle_root"] == "" {
		t.Fatalf("alang_bus transcript failed: %s", trText)
	}
	if !strings.Contains(seenTranscriptQuery, "session_id=sess-mock-1") {
		t.Fatalf("unexpected transcript query: %s", seenTranscriptQuery)
	}

	// 6. HTTP 403 structured error passthrough (ok=false + http_status=403 + code preserved)
	errRes, errText := mcpTestCall(t, "alang_bus", map[string]any{
		"op":          "join",
		"server":      srv.URL,
		"session_id":  "sess-mock-1",
		"role":        "impostor",
		"pub_key_hex": pubHex,
	})
	if errRes["isError"] == true {
		t.Fatalf("HTTP 403 JSON error should keep isError=false so agent reads error code: %v", errRes)
	}
	var errOut map[string]any
	if err := json.Unmarshal([]byte(errText), &errOut); err != nil || errOut["ok"] != false || errOut["code"] != "E_ROLE_ALREADY_BOUND" || int(errOut["http_status"].(float64)) != 403 {
		t.Fatalf("unexpected 403 passthrough: %s", errText)
	}

	// 7. Serverless Local Bus mode (no server arg -> uses store_dir) + CAS status + invalid op
	localBusStore := t.TempDir()
	localSpec := `(module "mcp_local_bus")
(protocol ping_pong
  (roles a b)
  (budget max_turns 4)
  (deadline_ms 60000)
  (step s1 (from a) (to b) (msg Ping (int 1 100)))
  (step s2 (from b) (to a) (msg Pong (int 1 100))))`

	_, lOpenText := mcpTestCall(t, "alang_bus", map[string]any{
		"op":            "open",
		"store_dir":     localBusStore,
		"source":        localSpec,
		"protocol_name": "ping_pong",
	})
	var lOpenOut map[string]any
	if err := json.Unmarshal([]byte(lOpenText), &lOpenOut); err != nil || lOpenOut["ok"] != true || lOpenOut["session_id"] == "" {
		t.Fatalf("serverless alang_bus open failed: %s", lOpenText)
	}
	lSessID := lOpenOut["session_id"].(string)

	_, lSend1Text := mcpTestCall(t, "alang_bus", map[string]any{
		"op":           "send",
		"store_dir":    localBusStore,
		"session_id":   lSessID,
		"role":         "a",
		"performative": "PROPOSE",
		"payload":      42,
	})
	var lSend1Out map[string]any
	if err := json.Unmarshal([]byte(lSend1Text), &lSend1Out); err != nil || lSend1Out["ok"] != true {
		t.Fatalf("serverless alang_bus send s1 failed: %s", lSend1Text)
	}

	_, lInboxText := mcpTestCall(t, "alang_bus", map[string]any{
		"op":         "inbox",
		"store_dir":  localBusStore,
		"session_id": lSessID,
		"role":       "b",
		"since_seq":  0,
	})
	var lInboxOut map[string]any
	if err := json.Unmarshal([]byte(lInboxText), &lInboxOut); err != nil || lInboxOut["ok"] != true || lInboxOut["your_turn"] != true {
		t.Fatalf("serverless alang_bus inbox failed: %s", lInboxText)
	}

	_, lStatusText := mcpTestCall(t, "alang_cas", map[string]any{
		"op":        "status",
		"store_dir": localBusStore,
	})
	var lStatusOut map[string]any
	if err := json.Unmarshal([]byte(lStatusText), &lStatusOut); err != nil || lStatusOut["ok"] != true || lStatusOut["integrity_ok"] != true {
		t.Fatalf("alang_cas status failed: %s", lStatusText)
	}

	badOpRes, _ := mcpTestCall(t, "alang_bus", map[string]any{"op": "bogus", "server": srv.URL})
	if badOpRes["isError"] != true {
		t.Fatalf("expected isError=true for unknown op, got %v", badOpRes)
	}
}
