package alang

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// ============================================================================
// Enhancement #1: PartialEvalResidual redacts private known by default + Bus defense-in-depth tests
// ============================================================================

func TestPartialEvalDefaultKnownRedactionAndBusDefense(t *testing.T) {
	sellerSrc := `(module "secret_procurement")
(rule seller_floor
  (inputs (secret_cost_cents (int 1000 50000)) (offer_price_cents (int 1000 80000)))
  (require (>= offer_price_cents (+ secret_cost_cents 1500)) "below_seller_margin"))`

	buyerSrc := `(module "buyer_procurement")
(rule buyer_cap
  (inputs (offer_price_cents (int 1000 80000)))
  (require (<= offer_price_cents 9500) "above_buyer_cap"))`

	t.Run("default_redacts_known_and_prevents_secret_leak_in_json_and_world_hash", func(t *testing.T) {
		pktRedacted, err := PartialEvalResidual(sellerSrc, "seller_floor", map[string]any{
			"secret_cost_cents": int64(6900),
		})
		if err != nil {
			t.Fatalf("PartialEvalResidual default: %v", err)
		}
		if len(pktRedacted.Known) != 0 {
			t.Fatalf("expected empty Known by default, got %+v", pktRedacted.Known)
		}
		rawRedacted, err := json.Marshal(pktRedacted)
		if err != nil {
			t.Fatalf("marshal redacted packet: %v", err)
		}
		rawStr := string(rawRedacted)
		if strings.Contains(rawStr, "secret_cost_cents") || strings.Contains(rawStr, "6900") {
			t.Fatalf("secret leaked into redacted ResidualPacket JSON: %s", rawStr)
		}
		if !strings.Contains(pktRedacted.ResidualAlang, "8400") {
			t.Fatalf("expected folded constant 8400 in ResidualAlang, got: %s", pktRedacted.ResidualAlang)
		}

		// KeepKnown=true explicitly retains known, and WorldHash differs from the redacted version (prevents hash dictionary attacks)
		pktKept, err := PartialEvalResidualWithOptions(sellerSrc, "seller_floor", map[string]any{
			"secret_cost_cents": int64(6900),
		}, PartialEvalOptions{KeepKnown: true})
		if err != nil {
			t.Fatalf("PartialEvalResidualWithOptions KeepKnown: %v", err)
		}
		if len(pktKept.Known) != 1 || pktKept.Known["secret_cost_cents"] != int64(6900) {
			t.Fatalf("expected KeepKnown to preserve secret_cost_cents=6900, got %+v", pktKept.Known)
		}
		if pktRedacted.WorldHash == pktKept.WorldHash {
			t.Fatalf("expected redacted WorldHash to differ from unredacted WorldHash to avoid hash preimage guessing")
		}

		// SanitizeResidualKnownAny clears known on an unredacted map and recomputes world_hash
		var keptMap map[string]any
		keptBytes, _ := json.Marshal(pktKept)
		_ = json.Unmarshal(keptBytes, &keptMap)
		sanitized := SanitizeResidualKnownAny(keptMap).(map[string]any)
		if km, ok := sanitized["known"].(map[string]any); !ok || len(km) != 0 {
			t.Fatalf("expected SanitizeResidualKnownAny to clear known, got %+v", sanitized["known"])
		}
		if sanitized["world_hash"] != pktRedacted.WorldHash {
			t.Fatalf("expected sanitized world_hash=%s to match redacted world_hash=%s", sanitized["world_hash"], pktRedacted.WorldHash)
		}

		// Redacted ResidualPacket still solves the optimal intersection with zero tokens
		sol, err := SolveResidualA2A(buyerSrc, "buyer_cap", pktRedacted, map[string]string{"offer_price_cents": "minimize"})
		if err != nil {
			t.Fatalf("SolveResidualA2A: %v", err)
		}
		if !sol.Ok || sol.Status != "optimal" || sol.Witness["offer_price_cents"] != int64(8400) {
			t.Fatalf("expected optimal offer_price_cents=8400, got %+v", sol)
		}
	})

	t.Run("mcp_a2a_partial_eval_and_bus_send_defense_in_depth", func(t *testing.T) {
		// 1) MCP alang_a2a partial_eval redacts known by default
		_, peDefaultText := mcpTestCall(t, "alang_a2a", map[string]any{
			"op":     "partial_eval",
			"source": sellerSrc,
			"unit":   "seller_floor",
			"known":  map[string]any{"secret_cost_cents": 6900},
		})
		if strings.Contains(peDefaultText, "secret_cost_cents") || strings.Contains(peDefaultText, "6900") {
			t.Fatalf("MCP alang_a2a partial_eval leaked secret by default: %s", peDefaultText)
		}

		// 2) MCP alang_a2a partial_eval keep_known=true retains known
		_, peKeptText := mcpTestCall(t, "alang_a2a", map[string]any{
			"op":         "partial_eval",
			"source":     sellerSrc,
			"unit":       "seller_floor",
			"known":      map[string]any{"secret_cost_cents": 6900},
			"keep_known": true,
		})
		if !strings.Contains(peKeptText, "secret_cost_cents") {
			t.Fatalf("expected keep_known=true to preserve secret_cost_cents: %s", peKeptText)
		}

		// 3) redact_known=true takes precedence over keep_known=true (fail-closed)
		_, peOverrideText := mcpTestCall(t, "alang_a2a", map[string]any{
			"op":           "partial_eval",
			"source":       sellerSrc,
			"unit":         "seller_floor",
			"known":        map[string]any{"secret_cost_cents": 6900},
			"keep_known":   true,
			"redact_known": true,
		})
		if strings.Contains(peOverrideText, "secret_cost_cents") {
			t.Fatalf("expected redact_known=true to override keep_known=true: %s", peOverrideText)
		}

		// 4) MCP alang_bus send defense-in-depth: even if given unredacted residual JSON, outbound inbox and signed envelope strip known
		protoSrc := `(module "bus_redact_proto")
(rule buyer_cap
  (inputs (offer_price_cents (int 1000 80000)))
  (require (<= offer_price_cents 9500) "above_buyer_cap"))
(protocol neg_proto
  (roles seller buyer)
  (step s1 (from seller) (to buyer) (msg offer (int 1000 80000)))
  (step s2 (from buyer) (to seller) (msg ack (str 1 32))))`

		busStore := t.TempDir()
		_, keyText := mcpTestCall(t, "alang_a2a", map[string]any{"op": "keygen"})
		var sellerKey map[string]any
		_ = json.Unmarshal([]byte(keyText), &sellerKey)

		_, openText := mcpTestCall(t, "alang_bus", map[string]any{
			"op":                  "open",
			"store_dir":           busStore,
			"source":              protoSrc,
			"protocol_name":       "neg_proto",
			"require_signed_al2a": true,
			"role_pub_keys":       map[string]string{"seller": sellerKey["pub_key"].(string)},
		})
		var openOut map[string]any
		if err := json.Unmarshal([]byte(openText), &openOut); err != nil || openOut["ok"] != true {
			t.Fatalf("bus open failed: %s", openText)
		}

		var unredactedResidual map[string]any
		_ = json.Unmarshal([]byte(peKeptText), &unredactedResidual)
		_, sendText := mcpTestCall(t, "alang_bus", map[string]any{
			"op":            "send",
			"store_dir":     busStore,
			"session_id":    openOut["session_id"].(string),
			"role":          "seller",
			"performative":  "ASK_RESIDUAL",
			"residual":      unredactedResidual,
			"priv_key_hex":  sellerKey["priv_key"].(string),
			"fencing_token": 1,
			"protocol_hash": openOut["protocol_hash"].(string),
		})
		var sendOut map[string]any
		if err := json.Unmarshal([]byte(sendText), &sendOut); err != nil || sendOut["ok"] != true {
			t.Fatalf("bus send failed: %s", sendText)
		}
		if strings.Contains(sendText, "secret_cost_cents") || strings.Contains(sendText, "6900") {
			t.Fatalf("bus send leaked secret_cost_cents in response/mailbox: %s", sendText)
		}

		_, inboxText := mcpTestCall(t, "alang_bus", map[string]any{
			"op":         "inbox",
			"store_dir":  busStore,
			"session_id": openOut["session_id"].(string),
			"role":       "buyer",
		})
		if strings.Contains(inboxText, "secret_cost_cents") || strings.Contains(inboxText, "6900") {
			t.Fatalf("bus inbox leaked secret_cost_cents to peer: %s", inboxText)
		}
	})
}

// ============================================================================
// Enhancement #2: End-to-end live execution tests for HTTP and MCP stubs (Python / TypeScript / Go)
// ============================================================================

func TestEmitHTTPAndMCPStubsEndToEnd_Py_TS_Go(t *testing.T) {
	richSpec := `(module "ttc_booking_stub")
(type Money (decimal 0.00 100000.00 2))
(type LineItem (record (sku (str 2 16)) (qty (int 1 50)) (unit_price Money)))

(rule order_guard
  (inputs (items (vec LineItem 1 5)) (discount_bps (int 0 5000)))
  (require (forall_vec it items (>= (get it unit_price) 10.00)) "item_below_min")
  (require (<= discount_bps 2200) "discount_cap"))

(memory discount_policy
  (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (discount_bps (int 0 5000)))
  (invariant (<= discount_bps 2200) "policy_max_discount"))

(transform net_quote
  (inputs (gross Money) (fee Money))
  (outputs (discounted Money) (payable Money))
  (require (>= gross 10.00) "min_gross")
  (require (<= (+ gross fee) 100000.00) "max_total")
  (emit discounted (scale_mul gross 7800 10000 round_half_even))
  (emit payable (+ (scale_mul gross 7800 10000 round_half_even) fee))
  (ensures (<= discounted gross) "discounted_le_gross"))

(flow booking_flow
  (states draft submitted approved verified issued)
  (start draft)
  (ends issued)
  (effects issue_voucher)
  (gates (supervisor_ok human) (audit_ok verifier))
  (budget revisions 3)
  (require_gate issue_voucher supervisor_ok)
  (require_gate issue_voucher audit_ok)
  (require_memory issue_voucher discount_policy)
  (edge draft submitted (action "submit") (requires_memory discount_policy))
  (edge submitted approved (action "approve") (passes supervisor_ok))
  (edge approved verified (action "audit") (passes audit_ok))
  (edge verified issued (action "issue") (effects issue_voucher))
  (edge submitted draft (action "revise") (uses_budget revisions) (clears_gates supervisor_ok) (clears_memories discount_policy)))`

	// 1) Python 3.12 live execution test (HTTP dispatcher + principal anti-spoofing + MCP JSON-RPC stdio)
	t.Run("python_http_and_mcp_stubs_live", func(t *testing.T) {
		pyCmd := "python"
		if _, err := exec.LookPath(pyCmd); err != nil {
			t.Skip("python not found in PATH")
		}
		tmp := t.TempDir()
		res := Compile(richSpec, CompileOptions{
			Z3: true, Strict: true, Emit: true, Target: TargetPy,
			EmitHTTPStub: true, HTTPStubImportPath: "./booking_core.py",
			EmitMCPStub: true, MCPStubImportPath: "./booking_core.py",
			SourceName: "booking_core.alang",
		})
		if !res.Ok || res.Code == "" || res.HTTPStubCode == "" || res.MCPStubCode == "" {
			t.Fatalf("python stub build failed: ok=%v diags=%+v", res.Ok, res.Diagnostics)
		}
		if err := os.WriteFile(filepath.Join(tmp, "booking_core.py"), []byte(res.Code), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(tmp, "booking_http_stub.py"), []byte(res.HTTPStubCode), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(tmp, "booking_mcp_stub.py"), []byte(res.MCPStubCode), 0o644); err != nil {
			t.Fatal(err)
		}

		pyTestScript := `
import io, json, sys
sys.path.insert(0, sys.argv[1])
import booking_http_stub as hs
import booking_mcp_stub as ms

# 1. HTTP manifest
st, body = hs.dispatch_alang_http("GET", "/api/manifest", prefix="/api")
assert st == 200 and body["ok"] is True and body["module"] == "ttc_booking_stub", (st, body)

# 2. HTTP rule valid / invalid
st, body = hs.dispatch_alang_http("POST", "/api/rule/order_guard", {"items": [{"sku": "A1", "qty": 2, "unit_price": 50.0}], "discount_bps": 2000}, prefix="/api")
assert st == 200 and body["ok"] is True, (st, body)
st, body = hs.dispatch_alang_http("POST", "/api/rule/order_guard", {"items": [{"sku": "A1", "qty": 2, "unit_price": 5.0}], "discount_bps": 2000}, prefix="/api")
assert st == 422 and body["ok"] is False and "item_below_min" in body["errors"], (st, body)

# 3. HTTP memory valid / invalid
st, body = hs.dispatch_alang_http("POST", "/api/memory/discount_policy", {"discount_bps": 2200}, prefix="/api")
assert st == 200 and body["ok"] is True, (st, body)
st, body = hs.dispatch_alang_http("POST", "/api/memory/discount_policy", {"discount_bps": 2500}, prefix="/api")
assert st == 422 and "policy_max_discount" in body["errors"], (st, body)

# 4. HTTP transform (banker's rounding 100.05 * 0.78 = 78.039 -> 78.04)
st, body = hs.dispatch_alang_http("POST", "/api/transform/net_quote", {"gross": 100.05, "fee": 10.00}, prefix="/api")
assert st == 200 and body["ok"] is True and body["value"]["discounted"] == 78.04 and body["value"]["payable"] == 88.04, (st, body)

# 5. HTTP flow: create -> submit -> forged agent approve (403) -> human approve (200) -> verifier audit (200) -> issue (200) -> illegal (409)
st, body = hs.dispatch_alang_http("POST", "/api/flow/booking_flow", {}, prefix="/api")
assert st == 200 and body["ctx"]["state"] == "draft", (st, body)
sid = body["session_id"]

st, body = hs.dispatch_alang_http("POST", "/api/flow/booking_flow", {"session_id": sid, "action": "submit", "rule_inputs": {"discount_policy": {"discount_bps": 2000}}}, prefix="/api")
assert st == 200 and body["ctx"]["state"] == "submitted", (st, body)

st, body = hs.dispatch_alang_http("POST", "/api/flow/booking_flow", {"session_id": sid, "action": "approve", "principal_kind": "agent"}, prefix="/api")
assert st == 403 and body["error"] == "principal_forbidden:supervisor_ok:requires_human", (st, body)

# R14: Without principal_verifier configured, even a claimed X-Alang-Principal-Kind: human must fail-closed
st, body = hs.dispatch_alang_http("POST", "/api/flow/booking_flow", {"session_id": sid, "action": "approve"}, headers={"X-Alang-Principal-Kind": "human"}, prefix="/api")
assert st == 403 and body["error"] == "principal_forbidden:supervisor_ok:requires_human", (st, body)

def _verify_principal(gate, required, req_body, hdrs):
    if required == "human":
        return hdrs.get("X-Alang-Principal-Kind") == "human"
    if required == "verifier":
        return req_body.get("principal_kind") == "verifier"
    return True

st, body = hs.dispatch_alang_http("POST", "/api/flow/booking_flow", {"session_id": sid, "action": "approve"}, headers={"X-Alang-Principal-Kind": "human"}, prefix="/api", principal_verifier=_verify_principal)
assert st == 200 and body["ctx"]["state"] == "approved", (st, body)

st, body = hs.dispatch_alang_http("POST", "/api/flow/booking_flow", {"session_id": sid, "action": "audit", "principal_kind": "verifier"}, prefix="/api", principal_verifier=_verify_principal)
assert st == 200 and body["ctx"]["state"] == "verified", (st, body)

st, body = hs.dispatch_alang_http("POST", "/api/flow/booking_flow", {"session_id": sid, "action": "issue"}, prefix="/api")
assert st == 200 and body["ctx"]["state"] == "issued" and body["effects"] == ["issue_voucher"], (st, body)

st, body = hs.dispatch_alang_http("GET", f"/api/flow/booking_flow?session_id={sid}", prefix="/api")
assert st == 200 and body["ctx"]["state"] == "issued", (st, body)

st, body = hs.dispatch_alang_http("POST", "/api/flow/booking_flow", {"session_id": sid, "action": "submit"}, prefix="/api")
assert st == 409 and body["error"] == "illegal_transition", (st, body)

# 6. MCP JSON-RPC Stdio
req_lines = "\n".join([
    json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}),
    json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}}),
    json.dumps({"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "transform_net_quote", "arguments": {"gross": 100.05, "fee": 10.00}}}),
    json.dumps({"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {"name": "step_booking_flow", "arguments": {"session_id": "mcp1", "action": "__create__"}}}),
    json.dumps({"jsonrpc": "2.0", "id": 5, "method": "tools/call", "params": {"name": "step_booking_flow", "arguments": {"session_id": "mcp1", "action": "submit", "rule_inputs": {"discount_policy": {"discount_bps": 1500}}}}}),
    json.dumps({"jsonrpc": "2.0", "id": 6, "method": "tools/call", "params": {"name": "step_booking_flow", "arguments": {"session_id": "mcp1", "action": "approve", "principal_kind": "agent"}}}),
]) + "\n"
out_buf = io.StringIO()
ms.serve_mcp_stdio(io.StringIO(req_lines), out_buf)
resps = [json.loads(line) for line in out_buf.getvalue().strip().splitlines()]
assert len(resps) == 6, resps
tools = resps[1]["result"]["tools"]
tool_names = [x["name"] for x in tools]
assert tool_names == ["check_order_guard", "check_discount_policy", "transform_net_quote", "step_booking_flow"], tool_names
og_schema = tools[0]["inputSchema"]
assert og_schema["properties"]["discount_bps"]["maximum"] == 5000, og_schema
tr_res = json.loads(resps[2]["result"]["content"][0]["text"])
assert tr_res["ok"] is True and tr_res["value"]["discounted"] == 78.04, tr_res
forged_res = json.loads(resps[5]["result"]["content"][0]["text"])
assert forged_res["ok"] is False and forged_res["error"] == "principal_forbidden:supervisor_ok:requires_human", forged_res
print("PYTHON_STUBS_OK")
`
		cmd := exec.Command(pyCmd, "-c", pyTestScript, tmp)
		out, err := cmd.CombinedOutput()
		if err != nil || !strings.Contains(string(out), "PYTHON_STUBS_OK") {
			t.Fatalf("python stub execution failed: err=%v\noutput:\n%s", err, string(out))
		}
	})

	// 2) TypeScript live execution test (Node native .ts: Fetch handler + MCP JSON-RPC)
	t.Run("typescript_http_and_mcp_stubs_live", func(t *testing.T) {
		nodeCmd := "node"
		if _, err := exec.LookPath(nodeCmd); err != nil {
			t.Skip("node not found in PATH")
		}
		tmp := t.TempDir()
		res := Compile(richSpec, CompileOptions{
			Z3: true, Strict: true, Emit: true, Target: TargetTS,
			EmitHTTPStub: true, HTTPStubImportPath: "./booking_core.ts",
			EmitMCPStub: true, MCPStubImportPath: "./booking_core.ts",
			SourceName: "booking_core.alang",
		})
		if !res.Ok || res.Code == "" || res.HTTPStubCode == "" || res.MCPStubCode == "" {
			t.Fatalf("ts stub build failed: ok=%v diags=%+v", res.Ok, res.Diagnostics)
		}
		if err := os.WriteFile(filepath.Join(tmp, "booking_core.ts"), []byte(res.Code), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(tmp, "booking_core.http.ts"), []byte(res.HTTPStubCode), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(tmp, "booking_core.mcp.ts"), []byte(res.MCPStubCode), 0o644); err != nil {
			t.Fatal(err)
		}

		tsDriver := `
import assert from 'node:assert/strict';
import * as hs from './booking_core.http.ts';
import * as ms from './booking_core.mcp.ts';

const fetchHandlerDefault = hs.createFetchHandler('/api');
const fetchHandler = hs.createFetchHandler('/api', {
  principalVerifier: (_gate, required, reqBody, hdrs) => {
    if (required === 'human') return hdrs['x-alang-principal-kind'] === 'human';
    if (required === 'verifier') return reqBody.principal_kind === 'verifier';
    return true;
  },
});

const rManifest = await fetchHandler(new Request('http://local/api/manifest'));
assert.equal(rManifest.status, 200);
assert.equal((await rManifest.json()).module, 'ttc_booking_stub');

const rTr = await fetchHandler(new Request('http://local/api/transform/net_quote', {
  method: 'POST',
  body: JSON.stringify({ gross: 100.05, fee: 10.00 }),
}));
assert.equal(rTr.status, 200);
const trBody = await rTr.json();
assert.equal(trBody.ok, true);
assert.equal(trBody.value.discounted, 78.04);
assert.equal(trBody.value.payable, 88.04);

const rCreate = await fetchHandler(new Request('http://local/api/flow/booking_flow', { method: 'POST', body: '{}' }));
assert.equal(rCreate.status, 200);
const sid = (await rCreate.json()).session_id;

const rSub = await fetchHandler(new Request('http://local/api/flow/booking_flow', {
  method: 'POST',
  body: JSON.stringify({ session_id: sid, action: 'submit', rule_inputs: { discount_policy: { discount_bps: 2000 } } }),
}));
assert.equal(rSub.status, 200);

const rForge = await fetchHandler(new Request('http://local/api/flow/booking_flow', {
  method: 'POST',
  body: JSON.stringify({ session_id: sid, action: 'approve', principal_kind: 'agent' }),
}));
assert.equal(rForge.status, 403);
assert.equal((await rForge.json()).error, 'principal_forbidden:supervisor_ok:requires_human');

// R14: Without principalVerifier configured, self-asserted headers must fail-closed (403)
const rDefaultDeny = await fetchHandlerDefault(new Request('http://local/api/flow/booking_flow', {
  method: 'POST',
  headers: { 'x-alang-principal-kind': 'human' },
  body: JSON.stringify({ session_id: sid, action: 'approve' }),
}));
assert.equal(rDefaultDeny.status, 403);
assert.equal((await rDefaultDeny.json()).error, 'principal_forbidden:supervisor_ok:requires_human');

const rHuman = await fetchHandler(new Request('http://local/api/flow/booking_flow', {
  method: 'POST',
  headers: { 'x-alang-principal-kind': 'human' },
  body: JSON.stringify({ session_id: sid, action: 'approve' }),
}));
assert.equal(rHuman.status, 200);

const rVer = await fetchHandler(new Request('http://local/api/flow/booking_flow', {
  method: 'POST',
  body: JSON.stringify({ session_id: sid, action: 'audit', principal_kind: 'verifier' }),
}));
assert.equal(rVer.status, 200);

const rIssue = await fetchHandler(new Request('http://local/api/flow/booking_flow', {
  method: 'POST',
  body: JSON.stringify({ session_id: sid, action: 'issue' }),
}));
assert.equal(rIssue.status, 200);
assert.deepEqual((await rIssue.json()).effects, ['issue_voucher']);

// MCP
const listResp = ms.handleMcpJsonRpc({ jsonrpc: '2.0', id: 1, method: 'tools/list' });
assert.equal(listResp.result.tools.length, 4);
const callResp = ms.handleMcpJsonRpc({
  jsonrpc: '2.0', id: 2, method: 'tools/call',
  params: { name: 'check_discount_policy', arguments: { discount_bps: 3000 } },
});
const parsed = JSON.parse(callResp.result.content[0].text);
assert.equal(parsed.ok, false);
assert.ok(parsed.errors.includes('policy_max_discount'));
console.log('TS_STUBS_OK');
`
		driverPath := filepath.Join(tmp, "driver.mjs")
		if err := os.WriteFile(driverPath, []byte(tsDriver), 0o644); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command(nodeCmd, driverPath)
		cmd.Dir = tmp
		out, err := cmd.CombinedOutput()
		if err != nil || !strings.Contains(string(out), "TS_STUBS_OK") {
			t.Fatalf("typescript stub execution failed: err=%v\noutput:\n%s", err, string(out))
		}
	})

	// 3) Go live execution test + multi-file same-package zero-collision and zero-unused-import verification
	t.Run("go_http_and_mcp_stubs_live_and_multi_file_same_package", func(t *testing.T) {
		tmp := t.TempDir()
		if err := os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module stubverify\n\ngo 1.27\n"), 0o644); err != nil {
			t.Fatal(err)
		}

		// Spec 1: full richSpec (rule / memory / transform / flow)
		res1 := Compile(richSpec, CompileOptions{
			Z3: true, Strict: true, Emit: true, Target: TargetGo,
			EmitHTTPStub: true, EmitMCPStub: true,
			SourceName: "ttc_booking.alang", GoPackage: "stubverify",
		})
		if !res1.Ok {
			t.Fatalf("go compile richSpec failed: %+v", res1.Diagnostics)
		}

		// Spec 2: single transform only (verifies no unused imports and zero symbol collisions with Spec 1 in same package)
		secondSpec := `(module "extra_fee")
(transform add_surcharge
  (inputs (base (int 0 10000)))
  (outputs (total (int 0 10500)))
  (emit total (+ base 500)))`
		res2 := Compile(secondSpec, CompileOptions{
			Z3: true, Strict: true, Emit: true, Target: TargetGo,
			EmitHTTPStub: true, EmitMCPStub: true,
			SourceName: "extra_fee.alang", GoPackage: "stubverify",
		})
		if !res2.Ok {
			t.Fatalf("go compile secondSpec failed: %+v", res2.Diagnostics)
		}

		// Spec 3: flow without requires_rules (verifies empty ruleInputs decode branch has no unused variables)
		thirdSpec := `(module "simple_gate")
(flow simple_flow
  (states init done)
  (start init)
  (ends done)
  (effects ship)
  (gates (boss human))
  (require_gate ship boss)
  (edge init done (action "finish") (passes boss) (effects ship)))`
		res3 := Compile(thirdSpec, CompileOptions{
			Z3: true, Strict: true, Emit: true, Target: TargetGo,
			EmitHTTPStub: true, EmitMCPStub: true,
			SourceName: "simple_gate.alang", GoPackage: "stubverify",
		})
		if !res3.Ok {
			t.Fatalf("go compile thirdSpec failed: %+v", res3.Diagnostics)
		}

		files := map[string]string{
			"ttc_booking.go":           res1.Code,
			"ttc_booking_http_stub.go": res1.HTTPStubCode,
			"ttc_booking_mcp_stub.go":  res1.MCPStubCode,
			"extra_fee.go":             res2.Code,
			"extra_fee_http_stub.go":   res2.HTTPStubCode,
			"extra_fee_mcp_stub.go":    res2.MCPStubCode,
			"simple_gate.go":           res3.Code,
			"simple_gate_http_stub.go": res3.HTTPStubCode,
			"simple_gate_mcp_stub.go":  res3.MCPStubCode,
		}
		for name, content := range files {
			if err := os.WriteFile(filepath.Join(tmp, name), []byte(content), 0o644); err != nil {
				t.Fatal(err)
			}
		}

		goDriver := `package stubverify

import (
	"bytes"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
)

func TestGeneratedGoHTTPAndMCPStubs(t *testing.T) {
	verifier := func(gate, required string, body map[string]json.RawMessage, headers map[string]string) bool {
		if required == "human" {
			return strings.EqualFold(headers["X-Alang-Principal-Kind"], "human")
		}
		if required == "verifier" {
			var pk string
			return json.Unmarshal(body["principal_kind"], &pk) == nil && pk == "verifier"
		}
		return true
	}
	mux := http.NewServeMux()
	RegisterTtcBookingStubHTTPRoutes(mux, "/api", verifier)
	RegisterTtcBookingStubHTTPRoutes(mux, "/api-default", nil)
	RegisterExtraFeeHTTPRoutes(mux, "/extra", nil)
	RegisterSimpleGateHTTPRoutes(mux, "/simple", nil)
	srv := httptest.NewServer(mux)
	defer srv.Close()

	post := func(path string, body any, hdrs map[string]string) (int, map[string]any) {
		raw, _ := json.Marshal(body)
		req, _ := http.NewRequest(http.MethodPost, srv.URL+path, bytes.NewReader(raw))
		req.Header.Set("Content-Type", "application/json")
		for k, v := range hdrs {
			req.Header.Set(k, v)
		}
		resp, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatalf("POST %s: %v", path, err)
		}
		defer resp.Body.Close()
		var out map[string]any
		_ = json.NewDecoder(resp.Body).Decode(&out)
		return resp.StatusCode, out
	}

	// 1. manifest & missing field strictness
	resp, err := http.Get(srv.URL + "/api/manifest")
	if err != nil || resp.StatusCode != 200 {
		t.Fatalf("GET /api/manifest failed: err=%v status=%v", err, resp)
	}
	resp.Body.Close()

	st, out := post("/extra/transform/add_surcharge", map[string]any{}, nil)
	if st != 422 || out["ok"] != false {
		t.Fatalf("expected 422 on missing required field base, got %d %+v", st, out)
	}
	st, out = post("/extra/transform/add_surcharge", map[string]any{"base": 1000}, nil)
	if st != 200 || out["ok"] != true {
		t.Fatalf("expected 200 on add_surcharge, got %d %+v", st, out)
	}

	// 2. transform banker's rounding
	st, out = post("/api/transform/net_quote", map[string]any{"gross": 100.05, "fee": 10.00}, nil)
	if st != 200 || out["ok"] != true {
		t.Fatalf("net_quote failed: %d %+v", st, out)
	}
	val := out["value"].(map[string]any)
	if val["discounted"].(float64) != 78.04 || val["payable"].(float64) != 88.04 {
		t.Fatalf("unexpected net_quote value: %+v", val)
	}

	// 3. flow + principal gate enforcement
	st, out = post("/api/flow/booking_flow", map[string]any{}, nil)
	if st != 200 {
		t.Fatalf("flow create failed: %d %+v", st, out)
	}
	sid := out["session_id"].(string)

	st, out = post("/api/flow/booking_flow", map[string]any{
		"session_id":  sid,
		"action":      "submit",
		"rule_inputs": map[string]any{"discount_policy": map[string]any{"discount_bps": 2000}},
	}, nil)
	if st != 200 {
		t.Fatalf("flow submit failed: %d %+v", st, out)
	}

	st, out = post("/api/flow/booking_flow", map[string]any{
		"session_id": sid, "action": "approve", "principal_kind": "agent",
	}, nil)
	if st != 403 || out["error"] != "principal_forbidden:supervisor_ok:requires_human" {
		t.Fatalf("expected 403 principal_forbidden, got %d %+v", st, out)
	}

	// R14: Without verifier configured (/api-default), self-asserted X-Alang-Principal-Kind: human must fail-closed (403)
	stDefC, outDefC := post("/api-default/flow/booking_flow", map[string]any{}, nil)
	if stDefC != 200 {
		t.Fatalf("default flow create failed: %d %+v", stDefC, outDefC)
	}
	defSid := outDefC["session_id"].(string)
	stDefS, _ := post("/api-default/flow/booking_flow", map[string]any{
		"session_id":  defSid,
		"action":      "submit",
		"rule_inputs": map[string]any{"discount_policy": map[string]any{"discount_bps": 2000}},
	}, nil)
	if stDefS != 200 {
		t.Fatalf("default flow submit failed: %d", stDefS)
	}
	stDefDeny, outDefDeny := post("/api-default/flow/booking_flow", map[string]any{
		"session_id": defSid, "action": "approve",
	}, map[string]string{"X-Alang-Principal-Kind": "human"})
	if stDefDeny != 403 || outDefDeny["error"] != "principal_forbidden:supervisor_ok:requires_human" {
		t.Fatalf("expected 403 fail-closed without verifier, got %d %+v", stDefDeny, outDefDeny)
	}

	st, out = post("/api/flow/booking_flow", map[string]any{
		"session_id": sid, "action": "approve",
	}, map[string]string{"X-Alang-Principal-Kind": "human"})
	if st != 200 {
		t.Fatalf("human approve failed: %d %+v", st, out)
	}

	st, out = post("/api/flow/booking_flow", map[string]any{
		"session_id": sid, "action": "audit", "principal_kind": "verifier",
	}, nil)
	if st != 200 {
		t.Fatalf("verifier audit failed: %d %+v", st, out)
	}

	st, out = post("/api/flow/booking_flow", map[string]any{
		"session_id": sid, "action": "issue",
	}, nil)
	if st != 200 || out["ok"] != true {
		t.Fatalf("issue failed: %d %+v", st, out)
	}

	// 4. MCP Stdio
	inLines := strings.Join([]string{
		` + "`" + `{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}` + "`" + `,
		` + "`" + `{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}` + "`" + `,
		` + "`" + `{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"transform_net_quote","arguments":{"gross":100.05,"fee":10.00}}}` + "`" + `,
	}, "\n") + "\n"
	var outBuf bytes.Buffer
	if err := ServeTtcBookingStubMCPStdio(strings.NewReader(inLines), &outBuf); err != nil {
		t.Fatalf("ServeTtcBookingStubMCPStdio: %v", err)
	}
	lines := strings.Split(strings.TrimSpace(outBuf.String()), "\n")
	if len(lines) != 3 {
		t.Fatalf("expected 3 JSON-RPC responses, got %d: %s", len(lines), outBuf.String())
	}
	if !strings.Contains(lines[2], "78.04") {
		t.Fatalf("expected 78.04 in MCP tool response: %s", lines[2])
	}
}
`
		if err := os.WriteFile(filepath.Join(tmp, "stub_test.go"), []byte(goDriver), 0o644); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command("go", "test", "-v", "./...")
		cmd.Dir = tmp
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("go test on generated stubs failed: err=%v\noutput:\n%s", err, string(out))
		}
	})
}
