package alang

import (
	"bytes"
	"encoding/json"
	"strings"
	"testing"
)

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
	err := ServeMCP(strings.NewReader(strings.Join(reqLines, "\n")+"\n"), &out, "0.6.1")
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
	if serverInfo["name"] != "alang" || serverInfo["version"] != "0.6.1" {
		t.Fatalf("unexpected serverInfo: %v", serverInfo)
	}

	// id=2 ping (ensures notifications/initialized produced zero lines)
	if int(resps[1]["id"].(float64)) != 2 {
		t.Fatalf("expected id=2 after notification, got %v", resps[1])
	}

	// id=3 tools/list
	tools := resps[2]["result"].(map[string]any)["tools"].([]any)
	if len(tools) != 4 {
		t.Fatalf("expected 4 tools, got %d", len(tools))
	}

	// id=4 alang_guide
	guideText := resps[3]["result"].(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(guideText, "A-Lang 快速指南") {
		t.Fatalf("unexpected guide output: %s", guideText)
	}

	// id=5 valid alang_check (note: (> x 0) on (int 1 100) is W_TAUTOLOGY warning, allowed because strict=false)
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
	if !strings.Contains(expText, "# 規格驗收說明：demo") || !strings.Contains(expText, "Z3 實例驗收表") {
		t.Fatalf("unexpected explain output:\n%s", expText)
	}

	// id=9 unknown method -> JSON-RPC -32601
	rpcErr := resps[8]["error"].(map[string]any)
	if int(rpcErr["code"].(float64)) != -32601 {
		t.Fatalf("expected -32601 error, got %v", rpcErr)
	}
}
