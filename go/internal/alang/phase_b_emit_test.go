package alang

import (
	"encoding/json"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"
)

// ============================================================================
// Phase B W3 test suite: R14, R16, R17, R18, R19, R20, R21 + CHAIN-2B 7-target convergence
// ============================================================================

func evalRuleALIRTest(t *testing.T, prog *AlirProgram, ast ProgramAst, unitName string, input map[string]any) VMEvalResult {
	t.Helper()
	bc, err := CompileBytecodeFromALIR(prog, ast, unitName)
	if err != nil {
		t.Fatalf("CompileBytecodeFromALIR(%s): %v", unitName, err)
	}
	return ExecBytecodeRule(bc, input)
}

func evalTransformALIRTest(t *testing.T, prog *AlirProgram, ast ProgramAst, unitName string, input map[string]any) VMTransformResult {
	t.Helper()
	bc, err := CompileBytecodeFromALIR(prog, ast, unitName)
	if err != nil {
		t.Fatalf("CompileBytecodeFromALIR(%s): %v", unitName, err)
	}
	return ExecBytecodeTransform(bc, input)
}

// 1. R14 (EMIT-3, EMIT-4): Core TS/Py/Go/Rust + Skill guard.mjs + EmitTests principal gate fail-closed and authorized pass
func TestPhaseB_R14_PrincipalGatesCoreAndSkill(t *testing.T) {
	spec := `(module "phaseb_r14_core")
(rule amt_ok
  (inputs (amount (int 1 10000)))
  (require (>= amount 10) "amt_too_small"))

(flow payout_flow
  (states draft open verified approved paid)
  (start draft)
  (ends paid)
  (effects disburse)
  (gates (basic_ok any) (fin_verify verifier) (cfo_sign human))
  (require_gate disburse fin_verify)
  (require_gate disburse cfo_sign)
  (require_rule disburse amt_ok)
  (edge draft open (action "open") (passes basic_ok) (requires_rule amt_ok))
  (edge open verified (action "verify") (passes fin_verify))
  (edge verified approved (action "approve") (passes cfo_sign))
  (edge approved paid (action "pay") (effects disburse)))
`
	res := Compile(spec, CompileOptions{Z3: true, Strict: true, Emit: true, Target: TargetTS, SourceName: "payout.alang"})
	if !res.Ok {
		t.Fatalf("compile failed: %+v", res.Diagnostics)
	}

	// 1a. TypeScript core + EmitTests generated suite live via node
	t.Run("ts_core_and_emitted_tests", func(t *testing.T) {
		if _, err := exec.LookPath("node"); err != nil {
			t.Skip("node not installed")
		}
		tmp := t.TempDir()
		if err := os.WriteFile(filepath.Join(tmp, "payout.ts"), []byte(EmitTypeScript(res.Ast, "payout.alang")), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(tmp, "payout.test.ts"), []byte(EmitTests(res.Ast, res.Proofs, "./payout.ts")), 0o644); err != nil {
			t.Fatal(err)
		}
		driver := `import assert from 'node:assert/strict';
import * as m from './payout.ts';

const c0 = m.create_payout_flow();
// "any" gate stays 100% backward-compatible (4th argument not required)
const s1 = m.step_payout_flow(c0, 'open', { amt_ok: { amount: 100 } });
assert.equal(s1.ok, true);

// verifier gate fails closed by default
const denyVer = m.step_payout_flow(s1.ctx, 'verify');
assert.equal(denyVer.ok, false);
assert.equal(denyVer.error, 'principal_forbidden:fin_verify:requires_verifier');

// Passing principal: 'verifier' succeeds
const s2 = m.step_payout_flow(s1.ctx, 'verify', undefined, { principal: 'verifier' });
assert.equal(s2.ok, true);

// human gate fails closed by default
const denyHum = m.step_payout_flow(s2.ctx, 'approve');
assert.equal(denyHum.ok, false);
assert.equal(denyHum.error, 'principal_forbidden:cfo_sign:requires_human');

// Passing authorizeGate callback succeeds
const s3 = m.step_payout_flow(s2.ctx, 'approve', undefined, { authorizeGate: (g, p) => g === 'cfo_sign' && p === 'human' });
assert.equal(s3.ok, true);

const s4 = m.step_payout_flow(s3.ctx, 'pay');
assert.equal(s4.ok, true);
assert.deepEqual(s4.effects, ['disburse']);
console.log('TS_R14_OK');
`
		driverPath := filepath.Join(tmp, "driver.ts")
		_ = os.WriteFile(driverPath, []byte(driver), 0o644)
		if out, err := exec.Command("node", driverPath).CombinedOutput(); err != nil || !strings.Contains(string(out), "TS_R14_OK") {
			t.Fatalf("TS R14 core failed: err=%v\n%s", err, out)
		}
		cmdTest := exec.Command("node", "--test", filepath.Join(tmp, "payout.test.ts"))
		if out, err := cmdTest.CombinedOutput(); err != nil {
			t.Fatalf("EmitTests generated suite failed on principal-bound flow: err=%v\n%s", err, out)
		}
	})

	// 1b. Python core live via python
	t.Run("python_core", func(t *testing.T) {
		if _, err := exec.LookPath("python"); err != nil {
			t.Skip("python not installed")
		}
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "payout.py"), []byte(EmitPython(res.Ast, "payout.alang")), 0o644)
		pyDriver := `import payout as m
c0 = m.create_payout_flow()
s1 = m.step_payout_flow(c0, "open", {"amt_ok": {"amount": 100}})
assert s1["ok"] is True, s1

deny_v = m.step_payout_flow(s1["ctx"], "verify")
assert deny_v["ok"] is False and deny_v["error"] == "principal_forbidden:fin_verify:requires_verifier", deny_v

s2 = m.step_payout_flow(s1["ctx"], "verify", principal="verifier")
assert s2["ok"] is True, s2

deny_h = m.step_payout_flow(s2["ctx"], "approve")
assert deny_h["ok"] is False and deny_h["error"] == "principal_forbidden:cfo_sign:requires_human", deny_h

s3 = m.step_payout_flow(s2["ctx"], "approve", authorize_gate=lambda g, p: g == "cfo_sign" and p == "human")
assert s3["ok"] is True, s3

s4 = m.step_payout_flow(s3["ctx"], "pay")
assert s4["ok"] is True and s4["effects"] == ["disburse"], s4
print("PY_R14_OK")
`
		cmd := exec.Command("python", "-c", pyDriver)
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "PY_R14_OK") {
			t.Fatalf("Python R14 core failed: err=%v\n%s", err, out)
		}
	})

	// 1c. Go core live via go test
	t.Run("go_core", func(t *testing.T) {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module r14go\n\ngo 1.24\n"), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "payout.go"), []byte(EmitGo(res.Ast, "payout.alang", "r14go")), 0o644)
		goTest := `package r14go
import "testing"
func TestR14Go(t *testing.T) {
	c0 := CreatePayoutFlow()
	s1 := StepPayoutFlow(c0, "open", map[string]any{"amt_ok": AmtOkInput{Amount: 100}})
	if !s1.Ok { t.Fatalf("any gate failed: %+v", s1) }
	if deny := StepPayoutFlow(s1.Ctx, "verify", nil); deny.Ok || deny.Error != "principal_forbidden:fin_verify:requires_verifier" {
		t.Fatalf("expected fail-closed on verifier gate, got %+v", deny)
	}
	s2 := StepPayoutFlowWithPrincipal(s1.Ctx, "verify", nil, "verifier", nil)
	if !s2.Ok { t.Fatalf("verifier step failed: %+v", s2) }
	if deny := StepPayoutFlow(s2.Ctx, "approve", nil); deny.Ok || deny.Error != "principal_forbidden:cfo_sign:requires_human" {
		t.Fatalf("expected fail-closed on human gate, got %+v", deny)
	}
	s3 := StepPayoutFlowWithPrincipal(s2.Ctx, "approve", nil, "agent", func(g, p string) bool { return g == "cfo_sign" && p == "human" })
	if !s3.Ok { t.Fatalf("authorizeGate step failed: %+v", s3) }
	s4 := StepPayoutFlow(s3.Ctx, "pay", nil)
	if !s4.Ok || len(s4.Effects) != 1 || s4.Effects[0] != "disburse" { t.Fatalf("pay failed: %+v", s4) }
}
`
		_ = os.WriteFile(filepath.Join(tmp, "payout_test.go"), []byte(goTest), 0o644)
		cmd := exec.Command("go", "test", "-v", "./...")
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("Go R14 core failed: err=%v\n%s", err, out)
		}
	})

	// 1d. Rust core syntax & principal metadata checks
	t.Run("rust_core", func(t *testing.T) {
		rs := EmitRust(res.Ast, "payout.alang")
		assertRustSyntaxSanity(t, "payout_r14", rs)
		for _, want := range []string{
			"fn alang_payout_flow_gate_principal(",
			`"fin_verify" => "verifier"`,
			`"cfo_sign" => "human"`,
			"pub fn step_payout_flow_with_principal(",
			`principal_forbidden:{}:requires_{}`,
		} {
			if !strings.Contains(rs, want) {
				t.Errorf("Rust R14 missing %q", want)
			}
		}
	})

	// 1e. Skill guard.mjs: Ed25519 CapabilityToken verification (reject missing token, reject forged signature, accept valid signature)
	t.Run("skill_guard_ed25519", func(t *testing.T) {
		if _, err := exec.LookPath("node"); err != nil {
			t.Skip("node not installed")
		}
		tmp := t.TempDir()
		bundle, err := EmitSkillBundle(res, spec)
		if err != nil {
			t.Fatalf("EmitSkillBundle: %v", err)
		}
		skillDir, err := WriteSkillBundle(bundle, tmp)
		if err != nil {
			t.Fatalf("WriteSkillBundle: %v", err)
		}
		guardPath := filepath.Join(skillDir, "scripts", "guard.mjs")
		runG := func(args ...string) (string, int) {
			cmd := exec.Command("node", append([]string{guardPath}, args...)...)
			out, err := cmd.CombinedOutput()
			code := 0
			if err != nil {
				if ee, ok := err.(*exec.ExitError); ok {
					code = ee.ExitCode()
				} else {
					t.Fatalf("exec guard.mjs: %v", err)
				}
			}
			return strings.TrimSpace(string(out)), code
		}

		// open (any gate) succeeds without token
		out1, code1 := runG("step", "payout_flow", "init", "open", `{"amt_ok":{"amount":100}}`)
		if code1 != 0 {
			t.Fatalf("open failed: code=%d out=%s", code1, out1)
		}
		var step1 struct {
			Ctx json.RawMessage `json:"ctx"`
		}
		_ = json.Unmarshal([]byte(out1), &step1)

		// verify without token -> fail-closed
		outDeny, codeDeny := runG("step", "payout_flow", string(step1.Ctx), "verify")
		if codeDeny == 0 || !strings.Contains(outDeny, "principal_forbidden:fin_verify:requires_verifier") {
			t.Fatalf("expected guard.mjs fail-closed without token, got code=%d out=%s", codeDeny, outDeny)
		}

		// forged token (wrong pubkey / tampered signature) -> fail-closed
		pubHex, privHex, err := GenerateEd25519KeyPair()
		if err != nil {
			t.Fatal(err)
		}
		verTok, err := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "verifier",
			PrincipalID:      "v1",
			AllowedGates:     []string{"fin_verify"},
			FencingToken:     1,
			ExpiresUnixMicro: time.Now().Add(time.Hour).UnixMicro(),
		}, privHex)
		if err != nil {
			t.Fatal(err)
		}
		forged := verTok
		forged.SigHex = strings.Repeat("00", 64)
		forgedPath := filepath.Join(tmp, "forged.json")
		tb, _ := json.Marshal(forged)
		_ = os.WriteFile(forgedPath, tb, 0o644)
		if outF, codeF := runG("step", "payout_flow", string(step1.Ctx), "verify", "--token-file", forgedPath, "--trust-pub", pubHex); codeF == 0 || !strings.Contains(outF, "principal_forbidden") {
			t.Fatalf("expected forged Ed25519 token rejected, got code=%d out=%s", codeF, outF)
		}

		// valid Ed25519 token -> PASS
		verPath := filepath.Join(tmp, "ver.json")
		vb, _ := json.Marshal(verTok)
		_ = os.WriteFile(verPath, vb, 0o644)
		out2, code2 := runG("step", "payout_flow", string(step1.Ctx), "verify", "--token-file", verPath, "--trust-pub", pubHex)
		if code2 != 0 || !strings.Contains(out2, `"state":"verified"`) {
			t.Fatalf("valid Ed25519 token failed: code=%d out=%s", code2, out2)
		}
	})
}

// 2. R14 (SURF-9): All 6 HTTP & MCP stubs (TS/Py/Go) reject bare unsigned ctx, reject tampered/cross-flow ctx_token, fail-closed by default, support signed stateless progression and explicit dev mode
func TestPhaseB_R14_StubsSignedCtxTokenAndFailClosed(t *testing.T) {
	spec := `(module "phaseb_stub_sec")
(flow flow_a
  (states init approved done)
  (start init)
  (ends done)
  (effects ship_a)
  (gates (boss human))
  (require_gate ship_a boss)
  (edge init approved (action "approve") (passes boss))
  (edge approved done (action "ship") (effects ship_a)))

(flow flow_b
  (states init done)
  (start init)
  (ends done)
  (effects ship_b)
  (edge init done (action "finish") (effects ship_b)))
`

	// 2a. TypeScript HTTP & MCP Stubs
	t.Run("ts_http_and_mcp", func(t *testing.T) {
		if _, err := exec.LookPath("node"); err != nil {
			t.Skip("node not installed")
		}
		tmp := t.TempDir()
		res := Compile(spec, CompileOptions{
			Z3: true, Strict: true, Emit: true, Target: TargetTS,
			EmitHTTPStub: true, HTTPStubImportPath: "./core.ts",
			EmitMCPStub: true, MCPStubImportPath: "./core.ts",
			SourceName: "core.alang",
		})
		if !res.Ok {
			t.Fatalf("ts compile: %+v", res.Diagnostics)
		}
		_ = os.WriteFile(filepath.Join(tmp, "core.ts"), []byte(res.Code), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "http.ts"), []byte(res.HTTPStubCode), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "mcp.ts"), []byte(res.MCPStubCode), 0o644)

		driver := `import assert from 'node:assert/strict';
import * as hs from './http.ts';
import * as ms from './mcp.ts';

const secret = 'test-hmac-secret-32-bytes-key-ok!';
const verifier = (_g: string, reqP: string, body: Record<string, unknown>, hdrs: Record<string, string>) =>
  reqP === 'human' && (body.principal_kind === 'human' || hdrs['x-auth'] === 'human-sig');

// 1) Create session & capture signed ctx_token
const cA = hs.dispatchAlangHttp('POST', '/flow/flow_a', { session_id: 's1' }, undefined, { ctxSecret: secret });
assert.equal(cA.status, 200);
assert.equal(typeof cA.body.ctx_token, 'string');
const tokA = String(cA.body.ctx_token);

// 2) Bare unsigned inline ctx MUST be rejected (403 unsigned_ctx_forbidden) and MUST NOT overwrite session s1
const forgeCtx = hs.dispatchAlangHttp('POST', '/flow/flow_a', {
  session_id: 's1',
  action: 'ship',
  ctx: { state: 'approved', passedGates: ['boss'], passedRules: [], loopCounts: {}, history: [] },
}, undefined, { ctxSecret: secret, principalVerifier: verifier });
assert.equal(forgeCtx.status, 403);
assert.equal(forgeCtx.body.error, 'unsigned_ctx_forbidden');

// Verify session s1 is still in 'init'
const getS1 = hs.dispatchAlangHttp('GET', '/flow/flow_a?session_id=s1', undefined, undefined, { ctxSecret: secret });
assert.equal((getS1.body.ctx as any).state, 'init');

// 3) Default (no verifier, no allowInsecureDevMode) MUST fail closed on human gate even with self-asserted header/body
const denyDefault = hs.dispatchAlangHttp('POST', '/flow/flow_a', {
  session_id: 's1', action: 'approve', principal_kind: 'human',
}, { 'X-Alang-Principal-Kind': 'human' }, { ctxSecret: secret });
assert.equal(denyDefault.status, 403);
assert.equal(denyDefault.body.error, 'principal_forbidden:boss:requires_human');

// 4) Tampered ctx_token rejected
const badTok = tokA.slice(0, -2) + (tokA.endsWith('00') ? '11' : '00');
const denyTamper = hs.dispatchAlangHttp('POST', '/flow/flow_a', {
  action: 'approve', ctx_token: badTok, principal_kind: 'human',
}, undefined, { ctxSecret: secret, principalVerifier: verifier });
assert.equal(denyTamper.status, 403);
assert.equal(denyTamper.body.error, 'invalid_ctx_token');

// 5) Cross-flow ctx_token (flow_a token replayed on flow_b) rejected
const denyCross = hs.dispatchAlangHttp('POST', '/flow/flow_b', {
  action: 'finish', ctx_token: tokA,
}, undefined, { ctxSecret: secret });
assert.equal(denyCross.status, 403);
assert.equal(denyCross.body.error, 'invalid_ctx_token');

// 6) Valid stateless ctx_token roundtrip with real principalVerifier succeeds WITHOUT overwriting session s1
const st1 = hs.dispatchAlangHttp('POST', '/flow/flow_a', {
  session_id: 's1', action: 'approve', ctx_token: tokA, principal_kind: 'human',
}, undefined, { ctxSecret: secret, principalVerifier: verifier });
assert.equal(st1.status, 200);
assert.equal((st1.body.ctx as any).state, 'approved');
assert.equal(typeof st1.body.ctx_token, 'string');
// Session s1 must remain untouched ('init') because stateless ctx_token never overwrites server sessions
const getS1After = hs.dispatchAlangHttp('GET', '/flow/flow_a?session_id=s1', undefined, undefined, { ctxSecret: secret });
assert.equal((getS1After.body.ctx as any).state, 'init');

const st2 = hs.dispatchAlangHttp('POST', '/flow/flow_a', {
  action: 'ship', ctx_token: st1.body.ctx_token,
}, undefined, { ctxSecret: secret, principalVerifier: verifier });
assert.equal(st2.status, 200);
assert.deepEqual(st2.body.effects, ['ship_a']);

// 7) Explicit allowInsecureDevMode preserves dev DX
const devRes = hs.dispatchAlangHttp('POST', '/flow/flow_a', {
  session_id: 's1', action: 'approve', principal_kind: 'human',
}, undefined, { ctxSecret: secret, allowInsecureDevMode: true });
assert.equal(devRes.status, 200);

// 8) MCP stub enforces identical guarantees (unsigned ctx blocked, fail-closed default, signed ctx_token works)
const mCreate = ms.callMcpTool('step_flow_a', { action: '__create__' }, { ctxSecret: secret });
assert.equal(mCreate.ok, true);
const mForge = ms.callMcpTool('step_flow_a', { action: 'ship', ctx: { state: 'approved', passedGates: ['boss'] } }, { ctxSecret: secret });
assert.equal(mForge.ok, false);
assert.equal(mForge.error, 'unsigned_ctx_forbidden');
const mDeny = ms.callMcpTool('step_flow_a', { action: 'approve', ctx_token: mCreate.ctx_token, principal_kind: 'human' }, { ctxSecret: secret });
assert.equal(mDeny.ok, false);
assert.equal(mDeny.error, 'principal_forbidden:boss:requires_human');
const mOk = ms.callMcpTool('step_flow_a', { action: 'approve', ctx_token: mCreate.ctx_token, principal_kind: 'human' }, { ctxSecret: secret, principalVerifier: verifier });
assert.equal(mOk.ok, true);
assert.equal((mOk.ctx as any).state, 'approved');

console.log('TS_STUB_R14_OK');
`
		dPath := filepath.Join(tmp, "driver.ts")
		_ = os.WriteFile(dPath, []byte(driver), 0o644)
		if out, err := exec.Command("node", dPath).CombinedOutput(); err != nil || !strings.Contains(string(out), "TS_STUB_R14_OK") {
			t.Fatalf("TS stubs R14 failed: err=%v\n%s", err, out)
		}
	})

	// 2b. Python HTTP & MCP Stubs
	t.Run("py_http_and_mcp", func(t *testing.T) {
		if _, err := exec.LookPath("python"); err != nil {
			t.Skip("python not installed")
		}
		tmp := t.TempDir()
		res := Compile(spec, CompileOptions{
			Z3: true, Strict: true, Emit: true, Target: TargetPy,
			EmitHTTPStub: true, HTTPStubImportPath: "./core.py",
			EmitMCPStub: true, MCPStubImportPath: "./core.py",
			SourceName: "core.alang",
		})
		if !res.Ok {
			t.Fatalf("py compile: %+v", res.Diagnostics)
		}
		_ = os.WriteFile(filepath.Join(tmp, "core.py"), []byte(res.Code), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "http_stub.py"), []byte(res.HTTPStubCode), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "mcp_stub.py"), []byte(res.MCPStubCode), 0o644)

		pyScript := `import http_stub as hs, mcp_stub as ms
secret = "py-test-hmac-secret"
verifier = lambda g, rp, b, h: rp == "human" and b.get("principal_kind") == "human"

st, cA = hs.dispatch_alang_http("POST", "/flow/flow_a", {"session_id": "s1"}, ctx_secret=secret)
assert st == 200 and isinstance(cA.get("ctx_token"), str), (st, cA)
tokA = cA["ctx_token"]

# Bare unsigned ctx rejected & session untouched
st, fRes = hs.dispatch_alang_http("POST", "/flow/flow_a", {"session_id": "s1", "action": "ship", "ctx": {"state": "approved", "passed_gates": ["boss"]}}, principal_verifier=verifier, ctx_secret=secret)
assert st == 403 and fRes["error"] == "unsigned_ctx_forbidden", (st, fRes)

# Fail-closed without verifier
st, dRes = hs.dispatch_alang_http("POST", "/flow/flow_a", {"session_id": "s1", "action": "approve", "principal_kind": "human"}, headers={"X-Alang-Principal-Kind": "human"}, ctx_secret=secret)
assert st == 403 and dRes["error"] == "principal_forbidden:boss:requires_human", (st, dRes)

# Tampered & cross-flow ctx_token rejected
bad_tok = tokA[:-2] + ("11" if tokA.endswith("00") else "00")
st, tRes = hs.dispatch_alang_http("POST", "/flow/flow_a", {"action": "approve", "ctx_token": bad_tok, "principal_kind": "human"}, principal_verifier=verifier, ctx_secret=secret)
assert st == 403 and tRes["error"] == "invalid_ctx_token", (st, tRes)
st, xRes = hs.dispatch_alang_http("POST", "/flow/flow_b", {"action": "finish", "ctx_token": tokA}, ctx_secret=secret)
assert st == 403 and xRes["error"] == "invalid_ctx_token", (st, xRes)

# Valid stateless roundtrip does NOT overwrite s1
st, st1 = hs.dispatch_alang_http("POST", "/flow/flow_a", {"session_id": "s1", "action": "approve", "ctx_token": tokA, "principal_kind": "human"}, principal_verifier=verifier, ctx_secret=secret)
assert st == 200 and st1["ctx"]["state"] == "approved", (st, st1)
_, gs1 = hs.dispatch_alang_http("GET", "/flow/flow_a?session_id=s1", ctx_secret=secret)
assert gs1["ctx"]["state"] == "init", gs1

st, st2 = hs.dispatch_alang_http("POST", "/flow/flow_a", {"action": "ship", "ctx_token": st1["ctx_token"]}, principal_verifier=verifier, ctx_secret=secret)
assert st == 200 and st2["effects"] == ["ship_a"], (st, st2)

# Explicit allow_insecure_dev_mode preserves DX
st, dev = hs.dispatch_alang_http("POST", "/flow/flow_a", {"session_id": "s1", "action": "approve", "principal_kind": "human"}, ctx_secret=secret, allow_insecure_dev_mode=True)
assert st == 200 and dev["ctx"]["state"] == "approved", (st, dev)

# MCP stub checks
mc = ms.call_mcp_tool("step_flow_a", {"action": "__create__"}, ctx_secret=secret)
assert mc["ok"] is True and isinstance(mc.get("ctx_token"), str), mc
mf = ms.call_mcp_tool("step_flow_a", {"action": "ship", "ctx": {"state": "approved"}}, ctx_secret=secret)
assert mf["ok"] is False and mf["error"] == "unsigned_ctx_forbidden", mf
md = ms.call_mcp_tool("step_flow_a", {"action": "approve", "ctx_token": mc["ctx_token"], "principal_kind": "human"}, ctx_secret=secret)
assert md["ok"] is False and md["error"] == "principal_forbidden:boss:requires_human", md
mo = ms.call_mcp_tool("step_flow_a", {"action": "approve", "ctx_token": mc["ctx_token"], "principal_kind": "human"}, principal_verifier=verifier, ctx_secret=secret)
assert mo["ok"] is True and mo["ctx"]["state"] == "approved", mo
print("PY_STUB_R14_OK")
`
		cmd := exec.Command("python", "-c", pyScript)
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "PY_STUB_R14_OK") {
			t.Fatalf("Python stubs R14 failed: err=%v\n%s", err, out)
		}
	})

	// 2c. Go HTTP & MCP Stubs
	t.Run("go_http_and_mcp", func(t *testing.T) {
		tmp := t.TempDir()
		res := Compile(spec, CompileOptions{
			Z3: true, Strict: true, Emit: true, Target: TargetGo,
			EmitHTTPStub: true, EmitMCPStub: true,
			SourceName: "core.alang", GoPackage: "stubsec",
		})
		if !res.Ok {
			t.Fatalf("go compile: %+v", res.Diagnostics)
		}
		_ = os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module stubsec\n\ngo 1.24\n"), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "core.go"), []byte(res.Code), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "http_stub.go"), []byte(res.HTTPStubCode), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "mcp_stub.go"), []byte(res.MCPStubCode), 0o644)
		goTest := `package stubsec
import (
	"encoding/json"
	"testing"
)
func TestGoStubR14(t *testing.T) {
	verifier := func(gate, reqP string, body map[string]json.RawMessage, hdrs map[string]string) bool {
		var pk string
		return reqP == "human" && json.Unmarshal(body["principal_kind"], &pk) == nil && pk == "human"
	}
	srvDefault := NewPhasebStubSecHTTPServer("", nil).WithCtxSecret("go-hmac-secret")
	srvAuth := NewPhasebStubSecHTTPServer("", verifier).WithCtxSecret("go-hmac-secret")
	srvDev := NewPhasebStubSecHTTPServer("", nil).WithCtxSecret("go-hmac-secret").WithAllowInsecureDevMode(true)

	// 1. Create & get signed ctx_token
	st, cA := srvAuth.Dispatch("POST", "/flow/flow_a", []byte(` + "`" + `{"session_id":"s1"}` + "`" + `), nil)
	if st != 200 || cA["ctx_token"] == "" { t.Fatalf("create failed: %d %+v", st, cA) }
	tokA := cA["ctx_token"].(string)

	// 2. Unsigned inline ctx rejected (403)
	st, fRes := srvAuth.Dispatch("POST", "/flow/flow_a", []byte(` + "`" + `{"session_id":"s1","action":"ship","ctx":{"state":"approved","passed_gates":["boss"]}}` + "`" + `), nil)
	if st != 403 || fRes["error"] != "unsigned_ctx_forbidden" { t.Fatalf("expected unsigned_ctx_forbidden, got %d %+v", st, fRes) }

	// 3. Default (nil verifier) fails closed
	st, dRes := srvDefault.Dispatch("POST", "/flow/flow_a", []byte(` + "`" + `{"action":"approve","ctx_token":` + "`" + `+"\""+tokA+"\""+` + "`" + `,"principal_kind":"human"}` + "`" + `), map[string]string{"X-Alang-Principal-Kind": "human"})
	if st != 403 || dRes["error"] != "principal_forbidden:boss:requires_human" { t.Fatalf("expected fail-closed, got %d %+v", st, dRes) }

	// 4. Tampered & cross-flow ctx_token rejected
	badTok := tokA[:len(tokA)-2] + "ff"
	if badTok == tokA { badTok = tokA[:len(tokA)-2] + "00" }
	st, tRes := srvAuth.Dispatch("POST", "/flow/flow_a", []byte(` + "`" + `{"action":"approve","ctx_token":` + "`" + `+"\""+badTok+"\""+` + "`" + `,"principal_kind":"human"}` + "`" + `), nil)
	if st != 403 || tRes["error"] != "invalid_ctx_token" { t.Fatalf("expected invalid_ctx_token, got %d %+v", st, tRes) }
	st, xRes := srvAuth.Dispatch("POST", "/flow/flow_b", []byte(` + "`" + `{"action":"finish","ctx_token":` + "`" + `+"\""+tokA+"\""+` + "`" + `}` + "`" + `), nil)
	if st != 403 || xRes["error"] != "invalid_ctx_token" { t.Fatalf("expected cross-flow invalid_ctx_token, got %d %+v", st, xRes) }

	// 5. Stateless ctx_token roundtrip succeeds WITHOUT mutating server session s1
	st, st1 := srvAuth.Dispatch("POST", "/flow/flow_a", []byte(` + "`" + `{"session_id":"s1","action":"approve","ctx_token":` + "`" + `+"\""+tokA+"\""+` + "`" + `,"principal_kind":"human"}` + "`" + `), nil)
	if st != 200 || st1["ctx"].(FlowAContext).State != "approved" { t.Fatalf("stateless approve failed: %d %+v", st, st1) }
	_, g1 := srvAuth.Dispatch("GET", "/flow/flow_a?session_id=s1", nil, nil)
	if g1["ctx"].(FlowAContext).State != "init" { t.Fatalf("stateless ctx_token mutated server session s1! %+v", g1) }
	tok2 := st1["ctx_token"].(string)
	st, st2 := srvAuth.Dispatch("POST", "/flow/flow_a", []byte(` + "`" + `{"action":"ship","ctx_token":` + "`" + `+"\""+tok2+"\""+` + "`" + `}` + "`" + `), nil)
	if st != 200 || len(st2["effects"].([]string)) != 1 || st2["effects"].([]string)[0] != "ship_a" { t.Fatalf("stateless ship failed: %d %+v", st, st2) }

	// 6. Explicit dev mode works
	st, devRes := srvDev.Dispatch("POST", "/flow/flow_a", []byte(` + "`" + `{"action":"approve","ctx_token":` + "`" + `+"\""+tokA+"\""+` + "`" + `,"principal_kind":"human"}` + "`" + `), nil)
	if st != 200 { t.Fatalf("dev mode failed: %d %+v", st, devRes) }

	// 7. MCP stub identical checks
	mcpDef := NewPhasebStubSecMCPDispatcher(nil).WithCtxSecret("go-hmac-secret")
	mcpAuth := NewPhasebStubSecMCPDispatcher(verifier).WithCtxSecret("go-hmac-secret")
	mC, _ := mcpAuth.CallTool("step_flow_a", json.RawMessage(` + "`" + `{"action":"__create__"}` + "`" + `))
	mTok := mC["ctx_token"].(string)
	mF, _ := mcpAuth.CallTool("step_flow_a", json.RawMessage(` + "`" + `{"action":"ship","ctx":{"state":"approved"}}` + "`" + `))
	if mF["ok"] != false || mF["error"] != "unsigned_ctx_forbidden" { t.Fatalf("MCP unsigned ctx not blocked: %+v", mF) }
	mD, _ := mcpDef.CallTool("step_flow_a", json.RawMessage(` + "`" + `{"action":"approve","ctx_token":` + "`" + `+"\""+mTok+"\""+` + "`" + `,"principal_kind":"human"}` + "`" + `))
	if mD["ok"] != false || mD["error"] != "principal_forbidden:boss:requires_human" { t.Fatalf("MCP default did not fail closed: %+v", mD) }
	mOk, _ := mcpAuth.CallTool("step_flow_a", json.RawMessage(` + "`" + `{"action":"approve","ctx_token":` + "`" + `+"\""+mTok+"\""+` + "`" + `,"principal_kind":"human"}` + "`" + `))
	if mOk["ok"] != true { t.Fatalf("MCP authorized ctx_token failed: %+v", mOk) }
}
`
		_ = os.WriteFile(filepath.Join(tmp, "stub_test.go"), []byte(goTest), 0o644)
		cmd := exec.Command("go", "test", "-v", "./...")
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("Go stubs R14 failed: err=%v\n%s", err, out)
		}
	})
}

// 3. R16 (EMIT-12, F9): ULP float tolerance, Python decimal.Decimal / 10**400 guard, exact decimal string decoding
func TestPhaseB_R16_ULPDecimalAndPythonDecimalAndStrings(t *testing.T) {
	spec := `(module "phaseb_r16_dec")
(type Money (decimal -100000.00 100000.00 2))
(type Item (record (price Money)))
(rule dec_check
  (inputs (amt Money) (item Item))
  (require (>= (+ amt (get item price)) 0.00) "non_neg_sum"))
`
	res := Compile(spec, CompileOptions{Z3: true, Strict: true, Emit: true, Target: TargetTS, SourceName: "dec.alang"})
	if !res.Ok {
		t.Fatalf("compile failed: %+v", res.Diagnostics)
	}

	// 3a. Go AST VM & ALIR VM
	alirMod, err := CompileToALIR(res.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR: %v", err)
	}
	goodVals := []any{0.1 + 0.2, 100.0 - 80.01, 19.99, "19.99", "-0.05", 10}
	for _, gv := range goodVals {
		in := map[string]any{"amt": gv, "item": map[string]any{"price": "1.00"}}
		if vmR := EvalRuleVM(res.Ast, "dec_check", in); !vmR.Ok {
			t.Fatalf("VM rejected valid decimal %#v: %+v", gv, vmR.Errors)
		}
		if alR := evalRuleALIRTest(t, alirMod, res.Ast, "dec_check", in); !alR.Ok {
			t.Fatalf("ALIR VM rejected valid decimal %#v: %+v", gv, alR.Errors)
		}
	}
	badPrecisionVals := []any{9.999999, 1000.0000009, "19.999"}
	for _, bv := range badPrecisionVals {
		in := map[string]any{"amt": bv, "item": map[string]any{"price": 1.0}}
		vmR := EvalRuleVM(res.Ast, "dec_check", in)
		if vmR.Ok || !slices.Contains(vmR.Errors, "amt:bad_precision") {
			t.Fatalf("VM failed to reject imprecise decimal %#v: %+v", bv, vmR)
		}
		alR := evalRuleALIRTest(t, alirMod, res.Ast, "dec_check", in)
		if alR.Ok || !slices.Contains(alR.Errors, "amt:bad_precision") {
			t.Fatalf("ALIR VM failed to reject imprecise decimal %#v: %+v", bv, alR)
		}
	}
	if badStr := EvalRuleVM(res.Ast, "dec_check", map[string]any{"amt": "abc", "item": map[string]any{"price": 1.0}}); badStr.Ok || !slices.Contains(badStr.Errors, "amt:not_number") {
		t.Fatalf("VM failed to reject invalid string: %+v", badStr)
	}

	// 3b. TypeScript live
	if _, err := exec.LookPath("node"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "dec.ts"), []byte(EmitTypeScript(res.Ast, "dec.alang")), 0o644)
		tsDriver := `import assert from 'node:assert/strict';
import { check_dec_check } from './dec.ts';
for (const v of [0.1 + 0.2, 100 - 80.01, 19.99, '19.99', '-0.05']) {
  const r = check_dec_check({ amt: v as any, item: { price: '1.00' as any } });
  assert.equal(r.ok, true, 'expected ok for ' + String(v) + ': ' + JSON.stringify(r));
}
for (const bad of [9.999999, 1000.0000009, '19.999']) {
  const r = check_dec_check({ amt: bad as any, item: { price: 1.0 } });
  assert.equal(r.ok, false);
  assert.ok((r as any).errors.includes('amt:bad_precision'), 'expected bad_precision for ' + String(bad) + ': ' + JSON.stringify(r));
}
const rStr = check_dec_check({ amt: 'abc' as any, item: { price: 1.0 } });
assert.equal(rStr.ok, false);
assert.ok((rStr as any).errors.includes('amt:not_number'));
console.log('TS_R16_OK');
`
		dPath := filepath.Join(tmp, "d.ts")
		_ = os.WriteFile(dPath, []byte(tsDriver), 0o644)
		if out, err := exec.Command("node", dPath).CombinedOutput(); err != nil || !strings.Contains(string(out), "TS_R16_OK") {
			t.Fatalf("TS R16 failed: err=%v\n%s", err, out)
		}
	}

	// 3c. Python live (Decimal + 10**400 OverflowError guard + exact strings + ULP)
	if _, err := exec.LookPath("python"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "dec.py"), []byte(EmitPython(res.Ast, "dec.alang")), 0o644)
		pyDriver := `from decimal import Decimal
import dec as m
for v in [0.1 + 0.2, 100.0 - 80.01, 19.99, Decimal("19.99"), Decimal("-0.05"), "19.99", "-0.05"]:
    r = m.check_dec_check({"amt": v, "item": {"price": Decimal("1.00")}})
    assert r["ok"] is True, (v, r)

for bad in [9.999999, 1000.0000009, Decimal("19.999"), "19.999"]:
    r = m.check_dec_check({"amt": bad, "item": {"price": 1.0}})
    assert r["ok"] is False and "amt:bad_precision" in r["errors"], (bad, r)

# F9: 10**400 must never raise uncaught OverflowError; must return amt:not_number
r_huge = m.check_dec_check({"amt": 10**400, "item": {"price": 1.0}})
assert r_huge["ok"] is False and "amt:not_number" in r_huge["errors"], r_huge

r_nan = m.check_dec_check({"amt": Decimal("NaN"), "item": {"price": 1.0}})
assert r_nan["ok"] is False and "amt:not_number" in r_nan["errors"], r_nan

r_str = m.check_dec_check({"amt": "not_a_dec", "item": {"price": 1.0}})
assert r_str["ok"] is False and "amt:not_number" in r_str["errors"], r_str
print("PY_R16_OK")
`
		cmd := exec.Command("python", "-c", pyDriver)
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "PY_R16_OK") {
			t.Fatalf("Python R16 failed: err=%v\n%s", err, out)
		}
	}

	// 3d. Go live
	{
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module r16go\n\ngo 1.24\n"), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "dec.go"), []byte(EmitGo(res.Ast, "dec.alang", "r16go")), 0o644)
		goTest := `package r16go
import "testing"
func TestR16Go(t *testing.T) {
	for _, v := range []float64{0.1 + 0.2, 100.0 - 80.01, 19.99} {
		if r := CheckDecCheck(DecCheckInput{Amt: v, Item: Item{Price: 1.0}}); !r.Ok {
			t.Fatalf("Go rejected valid float %v: %+v", v, r)
		}
	}
	for _, bad := range []float64{9.999999, 1000.0000009} {
		if r := CheckDecCheck(DecCheckInput{Amt: bad, Item: Item{Price: 1.0}}); r.Ok || len(r.Errors) == 0 || r.Errors[0] != "amt:bad_precision" {
			t.Fatalf("Go failed to reject imprecise float %v: %+v", bad, r)
		}
	}
}
`
		_ = os.WriteFile(filepath.Join(tmp, "dec_test.go"), []byte(goTest), 0o644)
		cmd := exec.Command("go", "test", "-v", "./...")
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("Go R16 failed: err=%v\n%s", err, out)
		}
	}

	// 3e. Rust ULP tolerance check
	rs := EmitRust(res.Ast, "dec.alang")
	assertRustSyntaxSanity(t, "dec_r16", rs)
	if !strings.Contains(rs, "(raw.abs() * 1e-12_f64).max(1e-9_f64)") {
		t.Fatalf("Rust to_decimal missing ULP tolerance formula")
	}
}

// 4. R17 (EMIT-6, R2-EMIT-4): ensures / promote_* / dynamic opinion simplex / V8 default ancestry / opinion equality ignores ancestry
func TestPhaseB_R17_RuntimeGuaranteesAndOpinionEqualityParity(t *testing.T) {
	spec := `(module "phaseb_r17_v8")
(type Money (decimal -10000.00 10000.00 2))
(type OpWrap (record (tag (str 1 10)) (op opinion)))

(transform tr_ensures
  (inputs (x Money))
  (outputs (y Money))
  (emit y (+ x 1.00))
  (ensures (<= y 10.00) "post_cap_exceeded"))

(transform tr_promote
  (inputs (v (int 0 1000)) (flag bool) (op opinion))
  (outputs (pv (int 0 1000)) (pq (int 0 1000)))
  (emit pv (promote_verified v flag))
  (emit pq (promote_quorum v op 800000 150000)))

(transform tr_dyn_op
  (inputs (b (int 0 1000000)))
  (outputs (o opinion))
  (emit o (opinion b b b 500000)))

(transform tr_decay
  (inputs (o opinion))
  (outputs (out opinion))
  (emit out (decay o 900000)))

(transform tr_merge
  (inputs (o1 opinion) (o2 opinion))
  (outputs (merged opinion))
  (emit merged (consensus o1 o2)))

(rule op_eq_check
  (inputs (o1 opinion) (o2 opinion) (w1 OpWrap) (w2 OpWrap) (xs (vec opinion 1 3)) (ys (vec opinion 1 3)))
  (require (= o1 o2) "op_not_eq")
  (require (not (!= o1 o2)) "op_ne_wrong")
  (require (in o1 o2) "op_not_in")
  (require (= w1 w2) "wrap_not_eq")
  (require (= xs ys) "vec_not_eq"))
`
	// Note: Z3: false intentionally exercises dynamic ensures / promote / simplex runtime guards not statically eliminated by Z3.
	res := Compile(spec, CompileOptions{Z3: false, Strict: false, Emit: true, Target: TargetTS, SourceName: "v8.alang"})
	if !res.Ok {
		t.Fatalf("compile failed: %+v", res.Diagnostics)
	}

	// 4a. Go AST VM + ALIR VM
	alirMod, err := CompileToALIR(res.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR: %v", err)
	}
	if r := EvalTransformVM(res.Ast, "tr_ensures", map[string]any{"x": 15.00}); r.Ok || !slices.Contains(r.Errors, "post_cap_exceeded") {
		t.Fatalf("VM ensures failed: %+v", r)
	}
	if r := EvalTransformVM(res.Ast, "tr_promote", map[string]any{"v": 5, "flag": false, "op": OpinionVal{B: 900000, D: 50000, U: 50000, A: 500000}}); r.Ok || !strings.Contains(strings.Join(r.Errors, ","), "E_UNPROVEN_PROMOTION_GATE") {
		t.Fatalf("VM promote_verified failed: %+v", r)
	}
	if r := EvalTransformVM(res.Ast, "tr_dyn_op", map[string]any{"b": 400000}); r.Ok || !strings.Contains(strings.Join(r.Errors, ","), "E_OPINION_SIMPLEX") {
		t.Fatalf("VM dynamic opinion simplex failed: %+v", r)
	}
	// Cross-transform V8 echo chamber
	decR := EvalTransformVM(res.Ast, "tr_decay", map[string]any{"o": map[string]any{"b": 800000, "d": 100000, "u": 100000, "a": 500000}})
	if !decR.Ok {
		t.Fatalf("VM decay failed: %+v", decR)
	}
	if mR := EvalTransformVM(res.Ast, "tr_merge", map[string]any{"o1": decR.Value["out"], "o2": decR.Value["out"]}); mR.Ok || !strings.Contains(strings.Join(mR.Errors, ","), "E_EPISTEMIC_ECHO_CHAMBER") {
		t.Fatalf("VM cross-transform echo chamber not blocked: %+v", mR)
	}
	// Opinion equality ignores ancestry (VM + ALIR VM)
	opA := map[string]any{"b": 700000, "d": 100000, "u": 200000, "a": 500000, "ancestry": 1}
	opB := map[string]any{"b": 700000, "d": 100000, "u": 200000, "a": 500000, "ancestry": 2}
	eqIn := map[string]any{
		"o1": opA, "o2": opB,
		"w1": map[string]any{"tag": "x", "op": opA}, "w2": map[string]any{"tag": "x", "op": opB},
		"xs": []any{opA}, "ys": []any{opB},
	}
	if r := EvalRuleVM(res.Ast, "op_eq_check", eqIn); !r.Ok {
		t.Fatalf("VM opinion equality failed to ignore ancestry: %+v", r)
	}
	if r := evalRuleALIRTest(t, alirMod, res.Ast, "op_eq_check", eqIn); !r.Ok {
		t.Fatalf("ALIR VM opinion equality failed to ignore ancestry: %+v", r)
	}

	// 4b. TypeScript live
	if _, err := exec.LookPath("node"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "v8.ts"), []byte(EmitTypeScript(res.Ast, "v8.alang")), 0o644)
		tsDriver := `import assert from 'node:assert/strict';
import * as m from './v8.ts';

// 1. ensures
const eBad = m.transform_tr_ensures({ x: 15.0 });
assert.equal(eBad.ok, false);
assert.ok((eBad as any).errors.includes('post_cap_exceeded'));
assert.equal(m.transform_tr_ensures({ x: 5.0 }).ok, true);

// 2. promote_verified & promote_quorum
const pvBad = m.transform_tr_promote({ v: 10, flag: false, op: { b: 900000, d: 50000, u: 50000, a: 500000 } });
assert.equal(pvBad.ok, false);
assert.ok((pvBad as any).errors.includes('E_UNPROVEN_PROMOTION_GATE'));
const pqBad = m.transform_tr_promote({ v: 10, flag: true, op: { b: 600000, d: 200000, u: 200000, a: 500000 } });
assert.equal(pqBad.ok, false);
assert.ok((pqBad as any).errors.includes('E_UNPROVEN_PROMOTION_GATE'));

// 3. dynamic opinion simplex
const opBad = m.transform_tr_dyn_op({ b: 400000 });
assert.equal(opBad.ok, false);
assert.ok((opBad as any).errors.includes('E_OPINION_SIMPLEX'));

// 4. V8 default ancestry cross-transform echo chamber + non-mutation
const rawOp = { b: 800000, d: 100000, u: 100000, a: 500000 };
const d1 = m.transform_tr_decay({ o: rawOp });
assert.equal(d1.ok, true);
assert.equal((rawOp as any).ancestry, undefined); // input not mutated
const decayed = (d1 as any).value.out;
assert.equal(decayed.ancestry, 1);
const echo = m.transform_tr_merge({ o1: decayed, o2: decayed });
assert.equal(echo.ok, false);
assert.ok((echo as any).errors.includes('E_EPISTEMIC_ECHO_CHAMBER'));

// 5. Malformed ancestry: 1.5 must cleanly return bad_opinion without V8 BigInt crash
const badAnc = m.transform_tr_decay({ o: { b: 700000, d: 100000, u: 200000, a: 500000, ancestry: 1.5 as any } });
assert.equal(badAnc.ok, false);
assert.ok((badAnc as any).errors.includes('o:bad_opinion'));

// 6. Opinion equality ignores ancestry (direct, nested record, vec)
const a = { b: 700000, d: 100000, u: 200000, a: 500000, ancestry: 1 };
const b = { b: 700000, d: 100000, u: 200000, a: 500000, ancestry: 2 };
const eqR = m.check_op_eq_check({ o1: a, o2: b, w1: { tag: 'x', op: a }, w2: { tag: 'x', op: b }, xs: [a], ys: [b] });
assert.equal(eqR.ok, true, JSON.stringify(eqR));
console.log('TS_R17_OK');
`
		dPath := filepath.Join(tmp, "d.ts")
		_ = os.WriteFile(dPath, []byte(tsDriver), 0o644)
		if out, err := exec.Command("node", dPath).CombinedOutput(); err != nil || !strings.Contains(string(out), "TS_R17_OK") {
			t.Fatalf("TS R17 failed: err=%v\n%s", err, out)
		}
	}

	// 4c. Python live
	if _, err := exec.LookPath("python"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "v8.py"), []byte(EmitPython(res.Ast, "v8.alang")), 0o644)
		pyDriver := `import v8 as m
assert not m.transform_tr_ensures({"x": 15.0})["ok"]
assert "post_cap_exceeded" in m.transform_tr_ensures({"x": 15.0})["errors"]
assert m.transform_tr_ensures({"x": 5.0})["ok"]

pv = m.transform_tr_promote({"v": 10, "flag": False, "op": {"b": 900000, "d": 50000, "u": 50000, "a": 500000}})
assert not pv["ok"] and "E_UNPROVEN_PROMOTION_GATE" in pv["errors"], pv
pq = m.transform_tr_promote({"v": 10, "flag": True, "op": {"b": 600000, "d": 200000, "u": 200000, "a": 500000}})
assert not pq["ok"] and "E_UNPROVEN_PROMOTION_GATE" in pq["errors"], pq

dyn = m.transform_tr_dyn_op({"b": 400000})
assert not dyn["ok"] and "E_OPINION_SIMPLEX" in dyn["errors"], dyn

raw = {"b": 800000, "d": 100000, "u": 100000, "a": 500000}
d1 = m.transform_tr_decay({"o": raw})
assert d1["ok"] and "ancestry" not in raw and d1["value"]["out"]["ancestry"] == 1, d1
echo = m.transform_tr_merge({"o1": d1["value"]["out"], "o2": d1["value"]["out"]})
assert not echo["ok"] and "E_EPISTEMIC_ECHO_CHAMBER" in echo["errors"], echo

# ancestry: None must not raise TypeError
none_anc = m.transform_tr_decay({"o": {"b": 700000, "d": 100000, "u": 200000, "a": 500000, "ancestry": None}})
assert none_anc["ok"] is True, none_anc

a = {"b": 700000, "d": 100000, "u": 200000, "a": 500000, "ancestry": 1}
b = {"b": 700000, "d": 100000, "u": 200000, "a": 500000, "ancestry": 2}
eq_r = m.check_op_eq_check({"o1": a, "o2": b, "w1": {"tag": "x", "op": a}, "w2": {"tag": "x", "op": b}, "xs": [a], "ys": [b]})
assert eq_r["ok"] is True, eq_r
print("PY_R17_OK")
`
		cmd := exec.Command("python", "-c", pyDriver)
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "PY_R17_OK") {
			t.Fatalf("Python R17 failed: err=%v\n%s", err, out)
		}
	}

	// 4d. Go live
	{
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module r17go\n\ngo 1.24\n"), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "v8.go"), []byte(EmitGo(res.Ast, "v8.alang", "r17go")), 0o644)
		goTest := `package r17go
import "testing"
func TestR17Go(t *testing.T) {
	if r := TransformTrEnsures(TrEnsuresInput{X: 15.0}); r.Ok || len(r.Errors) == 0 || r.Errors[0] != "post_cap_exceeded" {
		t.Fatalf("Go ensures failed: %+v", r)
	}
	if r := TransformTrPromote(TrPromoteInput{V: 10, Flag: false, Op: AlangOpinion{B: 900000, D: 50000, U: 50000, A: 500000}}); r.Ok || r.Errors[0] != "E_UNPROVEN_PROMOTION_GATE" {
		t.Fatalf("Go promote_verified failed: %+v", r)
	}
	if r := TransformTrPromote(TrPromoteInput{V: 10, Flag: true, Op: AlangOpinion{B: 600000, D: 200000, U: 200000, A: 500000}}); r.Ok || r.Errors[0] != "E_UNPROVEN_PROMOTION_GATE" {
		t.Fatalf("Go promote_quorum failed: %+v", r)
	}
	if r := TransformTrDynOp(TrDynOpInput{B: 400000}); r.Ok || r.Errors[0] != "E_OPINION_SIMPLEX" {
		t.Fatalf("Go dynamic opinion simplex failed: %+v", r)
	}
	d1 := TransformTrDecay(TrDecayInput{O: AlangOpinion{B: 800000, D: 100000, U: 100000, A: 500000}})
	if !d1.Ok || d1.Value.Out.Ancestry != 1 { t.Fatalf("Go default ancestry failed: %+v", d1) }
	if echo := TransformTrMerge(TrMergeInput{O1: d1.Value.Out, O2: d1.Value.Out}); echo.Ok || echo.Errors[0] != "E_EPISTEMIC_ECHO_CHAMBER" {
		t.Fatalf("Go echo chamber failed: %+v", echo)
	}
	a := AlangOpinion{B: 700000, D: 100000, U: 200000, A: 500000, Ancestry: 1}
	b := AlangOpinion{B: 700000, D: 100000, U: 200000, A: 500000, Ancestry: 2}
	if r := CheckOpEqCheck(OpEqCheckInput{O1: a, O2: b, W1: OpWrap{Tag: "x", Op: a}, W2: OpWrap{Tag: "x", Op: b}, Xs: []AlangOpinion{a}, Ys: []AlangOpinion{b}}); !r.Ok {
		t.Fatalf("Go opinion equality failed: %+v", r)
	}
}
`
		_ = os.WriteFile(filepath.Join(tmp, "v8_test.go"), []byte(goTest), 0o644)
		cmd := exec.Command("go", "test", "-v", "./...")
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("Go R17 failed: err=%v\n%s", err, out)
		}
	}

	// 4e. Rust structural verification (custom PartialEq, alang_make_opinion, alang_check_*, alang_with_default_ancestry, ensures)
	rs := EmitRust(res.Ast, "v8.alang")
	assertRustSyntaxSanity(t, "v8_r17", rs)
	for _, want := range []string{
		"impl ::std::cmp::PartialEq for AlangOpinion",
		"fn alang_make_opinion(",
		"fn alang_check_verified(",
		"fn alang_check_quorum(",
		"fn alang_with_default_ancestry(",
		`"post_cap_exceeded"`,
	} {
		if !strings.Contains(rs, want) {
			t.Errorf("Rust R17 missing %q", want)
		}
	}

	// 4f. WASM runtime checks: promote_quorum / dynamic opinion simplex / ensures return 0 on failure, 1 on pass
	if _, err := exec.LookPath("node"); err == nil {
		wasmR17Spec := `(module "wasm_r17_rt")
(transform w_op
  (inputs (b (int 0 1000000)))
  (outputs (o opinion))
  (emit o (opinion b b b 500000)))
(transform w_pq
  (inputs (v (int 0 1000)) (op opinion))
  (outputs (out (int 0 1000)))
  (emit out (promote_quorum v op 800000 150000))
  (ensures (<= out 500) "cap_500"))
`
		wRes := Compile(wasmR17Spec, CompileOptions{Z3: false, Emit: true, Target: TargetWasm, SourceName: "wr17.alang"})
		if !wRes.Ok || len(wRes.WasmBytes) == 0 {
			t.Fatalf("compile wasm r17 spec failed: %+v", wRes.Diagnostics)
		}
		tmpW := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmpW, "wr17.wasm"), wRes.WasmBytes, 0o644)
		runMjs := `import fs from 'node:fs';
const { instance } = await WebAssembly.instantiate(fs.readFileSync(new URL('./wr17.wasm', import.meta.url)));
const e = instance.exports;
if (e.transform_w_op__ok(400000n) !== 0) { console.error('expected simplex fail'); process.exit(1); }
if (e.transform_w_pq__ok(100n, 850000n, 50000n, 100000n, 500000n) !== 1) { console.error('expected pq pass'); process.exit(2); }
if (e.transform_w_pq__ok(100n, 500000n, 200000n, 300000n, 500000n) !== 0) { console.error('expected pq fail'); process.exit(3); }
if (e.transform_w_pq__ok(600n, 850000n, 50000n, 100000n, 500000n) !== 0) { console.error('expected ensures fail'); process.exit(4); }
console.log('WASM_R17_OK');
`
		mjsPath := filepath.Join(tmpW, "run.mjs")
		_ = os.WriteFile(mjsPath, []byte(runMjs), 0o644)
		if out, err := exec.Command("node", mjsPath).CombinedOutput(); err != nil || !strings.Contains(string(out), "WASM_R17_OK") {
			t.Fatalf("WASM R17 runtime guards failed: err=%v\n%s", err, out)
		}
	}
}

// 5. R18 (EMIT-9, EMIT-11, R2-EMIT-5): abs(MinInt64) + checked 64-bit arithmetic across 7 targets + Smart TS bigint
func TestPhaseB_R18_CheckedInt64AndSmartTSBigInt(t *testing.T) {
	wideSpec := `(module "phaseb_r18_wide")
(type I64 (int -9223372036854775808 9223372036854775807))
(rule abs_guard (inputs (x I64)) (require (>= (abs x) 0) "abs_non_neg"))
(rule add_guard (inputs (a I64) (b I64)) (require (>= (+ a b) 0) "sum_non_neg"))
(rule sub_guard (inputs (a I64) (b I64)) (require (<= (- a b) 0) "diff_non_pos"))
(rule smul_guard (inputs (v I64)) (require (>= (scale_mul v 1000000 1 round_floor) 0) "smul_ok"))
(rule vsum_guard (inputs (xs (vec I64 1 4))) (require (>= (vec_sum xs) 0) "vsum_ok"))
(rule precise_big (inputs (a I64) (b I64)) (require (!= a b) "must_differ"))
`
	wideRes := Compile(wideSpec, CompileOptions{Z3: false, Emit: true, Target: TargetTS, SourceName: "wide.alang"})
	if !wideRes.Ok {
		t.Fatalf("compile wideSpec failed: %+v", wideRes.Diagnostics)
	}

	// 5a. Go AST VM & ALIR VM overflow guards
	alirMod, err := CompileToALIR(wideRes.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR: %v", err)
	}
	vmChecks := []struct {
		rule string
		in   map[string]any
	}{
		{"abs_guard", map[string]any{"x": int64(math.MinInt64)}},
		{"add_guard", map[string]any{"a": int64(math.MaxInt64), "b": int64(1)}},
		{"sub_guard", map[string]any{"a": int64(math.MinInt64), "b": int64(1)}},
		{"smul_guard", map[string]any{"v": int64(10_000_000_000_000)}},
		{"vsum_guard", map[string]any{"xs": []int64{math.MaxInt64, 1}}},
	}
	for _, tc := range vmChecks {
		if r := EvalRuleVM(wideRes.Ast, tc.rule, tc.in); r.Ok || !strings.Contains(strings.Join(r.Errors, ","), "E_INT64_OVERFLOW") {
			t.Fatalf("VM %s did not catch overflow: %+v", tc.rule, r)
		}
		if r := evalRuleALIRTest(t, alirMod, wideRes.Ast, tc.rule, tc.in); r.Ok || !strings.Contains(strings.Join(r.Errors, ","), "E_INT64_OVERFLOW") {
			t.Fatalf("ALIR VM %s did not catch overflow: %+v", tc.rule, r)
		}
	}

	// 5b. WASM overflow guards (live via Node WebAssembly.instantiate)
	if _, err := exec.LookPath("node"); err == nil {
		wasmSpec := `(module "phaseb_r18_wasm")
(type I64 (int -9223372036854775808 9223372036854775807))
(rule abs_g (inputs (x I64)) (require (>= (abs x) 0) "ok"))
(rule add_g (inputs (a I64) (b I64)) (require (>= (+ a b) 0) "ok"))
(rule sub_g (inputs (a I64) (b I64)) (require (<= (- a b) 0) "ok"))
(rule smul_g (inputs (v I64)) (require (>= (scale_mul v 1000000 1 round_floor) 0) "ok"))
`
		wRes := Compile(wasmSpec, CompileOptions{Z3: false, Emit: true, Target: TargetWasm, SourceName: "w18.alang"})
		if !wRes.Ok || len(wRes.WasmBytes) == 0 {
			t.Fatalf("compile wasm R18 failed: %+v", wRes.Diagnostics)
		}
		tmpW := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmpW, "w18.wasm"), wRes.WasmBytes, 0o644)
		runMjs := `import fs from 'node:fs';
const { instance } = await WebAssembly.instantiate(fs.readFileSync(new URL('./w18.wasm', import.meta.url)));
const e = instance.exports;
if (e.check_abs_g(-9223372036854775808n) !== 0) { console.error('abs_g min64'); process.exit(11); }
if (e.check_abs_g(-5n) !== 1) { console.error('abs_g -5'); process.exit(12); }
if (e.check_add_g(9223372036854775807n, 1n) !== 0) { console.error('add_g overflow'); process.exit(13); }
if (e.check_sub_g(-9223372036854775808n, 1n) !== 0) { console.error('sub_g overflow'); process.exit(14); }
if (e.check_smul_g(10000000000000n) !== 0) { console.error('smul_g overflow'); process.exit(15); }
if (e.check_smul_g(100n) !== 1) { console.error('smul_g ok'); process.exit(16); }
console.log('WASM_R18_OK');
`
		mjsPath := filepath.Join(tmpW, "run.mjs")
		_ = os.WriteFile(mjsPath, []byte(runMjs), 0o644)
		if out, err := exec.Command("node", mjsPath).CombinedOutput(); err != nil || !strings.Contains(string(out), "WASM_R18_OK") {
			t.Fatalf("WASM R18 failed: err=%v\n%s", err, out)
		}
	}

	// 5c. TypeScript Smart bigint + Normal int JSON.stringify DX preservation
	if _, err := exec.LookPath("node"); err == nil {
		tmp := t.TempDir()
		normalSpec := `(module "phaseb_r18_normal")
(transform add_one (inputs (n (int 0 100000))) (outputs (out (int 1 100001))) (emit out (+ n 1)))
`
		normRes := Compile(normalSpec, CompileOptions{Z3: true, Emit: true, Target: TargetTS, SourceName: "norm.alang"})
		if !normRes.Ok {
			t.Fatalf("compile normalSpec: %+v", normRes.Diagnostics)
		}
		_ = os.WriteFile(filepath.Join(tmp, "norm.ts"), []byte(normRes.Code), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "wide.ts"), []byte(wideRes.Code), 0o644)
		tsDriver := `import assert from 'node:assert/strict';
import * as norm from './norm.ts';
import * as wide from './wide.ts';

// 1. Normal int stays number + JSON.stringify clean (DX preserved!) + rejects unsafe JS float
const nr = norm.transform_add_one({ n: 42 });
assert.equal(nr.ok, true);
assert.equal(typeof (nr as any).value.out, 'number');
assert.equal(JSON.stringify(nr), '{"ok":true,"value":{"out":43}}');
const nUnsafe = norm.transform_add_one({ n: 9007199254740992 }); // 2^53 not safe int
assert.equal(nUnsafe.ok, false);
assert.ok((nUnsafe as any).errors.includes('n:not_integer'));

// 2. Wide int auto-uses bigint, distinguishes 2^53 vs 2^53+1, accepts exact int strings, rejects overflow
const diffOk = wide.check_precise_big({ a: 9007199254740992n, b: 9007199254740993n });
assert.equal(diffOk.ok, true);
const diffStr = wide.check_precise_big({ a: '9007199254740992' as any, b: '9007199254740993' as any });
assert.equal(diffStr.ok, true);
const outRange = wide.check_precise_big({ a: 9223372036854775808n, b: 0n });
assert.equal(outRange.ok, false);
assert.ok((outRange as any).errors.includes('a:out_of_range'));

// 3. Checked 64-bit overflow guards
for (const r of [
  wide.check_abs_guard({ x: -9223372036854775808n }),
  wide.check_add_guard({ a: 9223372036854775807n, b: 1n }),
  wide.check_sub_guard({ a: -9223372036854775808n, b: 1n }),
  wide.check_smul_guard({ v: 10000000000000n }),
  wide.check_vsum_guard({ xs: [9223372036854775807n, 1n] }),
]) {
  assert.equal(r.ok, false, JSON.stringify(r));
  assert.ok((r as any).errors.includes('E_INT64_OVERFLOW'), JSON.stringify(r));
}
console.log('TS_R18_OK');
`
		dPath := filepath.Join(tmp, "d.ts")
		_ = os.WriteFile(dPath, []byte(tsDriver), 0o644)
		if out, err := exec.Command("node", dPath).CombinedOutput(); err != nil || !strings.Contains(string(out), "TS_R18_OK") {
			t.Fatalf("TS R18 failed: err=%v\n%s", err, out)
		}
	}

	// 5d. Python checked int64 live
	if _, err := exec.LookPath("python"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "wide.py"), []byte(EmitPython(wideRes.Ast, "wide.alang")), 0o644)
		pyDriver := `import wide as m
MIN64 = -9223372036854775808
MAX64 = 9223372036854775807
for r in [
    m.check_abs_guard({"x": MIN64}),
    m.check_add_guard({"a": MAX64, "b": 1}),
    m.check_sub_guard({"a": MIN64, "b": 1}),
    m.check_smul_guard({"v": 10_000_000_000_000}),
    m.check_vsum_guard({"xs": [MAX64, 1]}),
]:
    assert r["ok"] is False and "E_INT64_OVERFLOW" in r["errors"], r
print("PY_R18_OK")
`
		cmd := exec.Command("python", "-c", pyDriver)
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "PY_R18_OK") {
			t.Fatalf("Python R18 failed: err=%v\n%s", err, out)
		}
	}

	// 5e. Go checked int64 live
	{
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module r18go\n\ngo 1.24\n"), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "wide.go"), []byte(EmitGo(wideRes.Ast, "wide.alang", "r18go")), 0o644)
		goTest := `package r18go
import (
	"math"
	"testing"
)
func TestR18Go(t *testing.T) {
	cases := []RuleResult{
		CheckAbsGuard(AbsGuardInput{X: math.MinInt64}),
		CheckAddGuard(AddGuardInput{A: math.MaxInt64, B: 1}),
		CheckSubGuard(SubGuardInput{A: math.MinInt64, B: 1}),
		CheckSmulGuard(SmulGuardInput{V: 10_000_000_000_000}),
		CheckVsumGuard(VsumGuardInput{Xs: []int64{math.MaxInt64, 1}}),
	}
	for i, r := range cases {
		if r.Ok || len(r.Errors) == 0 || r.Errors[0] != "E_INT64_OVERFLOW" {
			t.Fatalf("case %d failed to report E_INT64_OVERFLOW: %+v", i, r)
		}
	}
}
`
		_ = os.WriteFile(filepath.Join(tmp, "wide_test.go"), []byte(goTest), 0o644)
		cmd := exec.Command("go", "test", "-v", "./...")
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("Go R18 failed: err=%v\n%s", err, out)
		}
	}

	// 5f. Rust checked int64 structural verification
	rs := EmitRust(wideRes.Ast, "wide.alang")
	assertRustSyntaxSanity(t, "wide_r18", rs)
	for _, want := range []string{
		"a.checked_add(b).ok_or(\"E_INT64_OVERFLOW\")",
		"a.checked_sub(b).ok_or(\"E_INT64_OVERFLOW\")",
		"v.checked_abs().ok_or(\"E_INT64_OVERFLOW\")",
		"q < (i64::MIN as i128) || q > (i64::MAX as i128)",
	} {
		if !strings.Contains(rs, want) {
			t.Errorf("Rust R18 missing %q", want)
		}
	}
}

// 6. R19 (EMIT-10): In-place safe at bounds checking (preserves multi-error collection, blocks Python xs[-1]) and lazy Go alangIf
func TestPhaseB_R19_SafeAtBoundsAndLazyGoIf(t *testing.T) {
	spec := `(module "phaseb_r19_at")
(rule at_multi
  (inputs (xs (vec (int 0 100) 1 5)) (idx (int -5 10)) (flag bool))
  (require (> (at xs idx) 0) "first_gt_zero")
  (require flag "second_clause_err"))

(rule lazy_if_guard
  (inputs (xs (vec (int 0 100) 1 5)) (idx (int -5 10)) (do_merge bool) (op1 opinion) (op2 opinion))
  (require (>= (if (and (>= idx 0) (< idx (len xs))) (at xs idx) 0) 0) "safe_if_at")
  (require (>= (belief (if do_merge (consensus op1 op2) op1)) 0) "safe_if_cons"))
`
	res := Compile(spec, CompileOptions{Z3: false, Emit: true, Target: TargetTS, SourceName: "at.alang"})
	if !res.Ok {
		t.Fatalf("compile failed: %+v", res.Diagnostics)
	}

	// VM & ALIR VM: idx = -1 produces E_INDEX_OUT_OF_BOUNDS AND still collects second_clause_err
	alirMod, err := CompileToALIR(res.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR: %v", err)
	}
	negIn := map[string]any{"xs": []int64{10, 20}, "idx": int64(-1), "flag": false}
	for label, r := range map[string]VMEvalResult{
		"VM":   EvalRuleVM(res.Ast, "at_multi", negIn),
		"ALIR": evalRuleALIRTest(t, alirMod, res.Ast, "at_multi", negIn),
	} {
		if r.Ok || !strings.Contains(strings.Join(r.Errors, ","), "E_INDEX_OUT_OF_BOUNDS") || !slices.Contains(r.Errors, "second_clause_err") {
			t.Fatalf("%s at_multi failed to collect both errors: %+v", label, r)
		}
	}

	// TypeScript live
	if _, err := exec.LookPath("node"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "at.ts"), []byte(EmitTypeScript(res.Ast, "at.alang")), 0o644)
		tsDriver := `import assert from 'node:assert/strict';
import * as m from './at.ts';
const r = m.check_at_multi({ xs: [10, 20], idx: -1, flag: false });
assert.equal(r.ok, false);
assert.ok((r as any).errors.includes('E_INDEX_OUT_OF_BOUNDS'));
assert.ok((r as any).errors.includes('second_clause_err'));
const rLazy = m.check_lazy_if_guard({ xs: [10], idx: -1, do_merge: false, op1: { b: 700000, d: 100000, u: 200000, a: 500000, ancestry: 1 }, op2: { b: 700000, d: 100000, u: 200000, a: 500000, ancestry: 1 } });
assert.equal(rLazy.ok, true);
const rLazyEcho = m.check_lazy_if_guard({ xs: [10], idx: -1, do_merge: true, op1: { b: 700000, d: 100000, u: 200000, a: 500000, ancestry: 1 }, op2: { b: 700000, d: 100000, u: 200000, a: 500000, ancestry: 1 } });
assert.equal(rLazyEcho.ok, false);
assert.ok((rLazyEcho as any).errors.includes('E_EPISTEMIC_ECHO_CHAMBER'));
console.log('TS_R19_OK');
`
		dPath := filepath.Join(tmp, "d.ts")
		_ = os.WriteFile(dPath, []byte(tsDriver), 0o644)
		if out, err := exec.Command("node", dPath).CombinedOutput(); err != nil || !strings.Contains(string(out), "TS_R19_OK") {
			t.Fatalf("TS R19 failed: err=%v\n%s", err, out)
		}
	}

	// Python live (MUST reject xs[-1] instead of silently reading last element!)
	if _, err := exec.LookPath("python"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "at_mod.py"), []byte(EmitPython(res.Ast, "at.alang")), 0o644)
		pyDriver := `import at_mod as m
r = m.check_at_multi({"xs": [10, 20], "idx": -1, "flag": False})
assert r["ok"] is False and "E_INDEX_OUT_OF_BOUNDS" in r["errors"] and "second_clause_err" in r["errors"], r
r_lazy = m.check_lazy_if_guard({"xs": [10], "idx": -1, "do_merge": False, "op1": {"b": 700000, "d": 100000, "u": 200000, "a": 500000, "ancestry": 1}, "op2": {"b": 700000, "d": 100000, "u": 200000, "a": 500000, "ancestry": 1}})
assert r_lazy["ok"] is True, r_lazy
r_lazy_echo = m.check_lazy_if_guard({"xs": [10], "idx": -1, "do_merge": True, "op1": {"b": 700000, "d": 100000, "u": 200000, "a": 500000, "ancestry": 1}, "op2": {"b": 700000, "d": 100000, "u": 200000, "a": 500000, "ancestry": 1}})
assert r_lazy_echo["ok"] is False and "E_EPISTEMIC_ECHO_CHAMBER" in r_lazy_echo["errors"], r_lazy_echo
print("PY_R19_OK")
`
		cmd := exec.Command("python", "-c", pyDriver)
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "PY_R19_OK") {
			t.Fatalf("Python R19 failed: err=%v\n%s", err, out)
		}
	}

	// Go live (no panic on at -1, collects BOTH errors, lazy alangIf does NOT panic on untaken at/consensus!)
	{
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module r19go\n\ngo 1.24\n"), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "at.go"), []byte(EmitGo(res.Ast, "at.alang", "r19go")), 0o644)
		goTest := `package r19go
import (
	"slices"
	"testing"
)
func TestR19Go(t *testing.T) {
	r := CheckAtMulti(AtMultiInput{Xs: []int64{10, 20}, Idx: -1, Flag: false})
	if r.Ok || !slices.Contains(r.Errors, "E_INDEX_OUT_OF_BOUNDS") || !slices.Contains(r.Errors, "second_clause_err") {
		t.Fatalf("Go at_multi failed: %+v", r)
	}
	rLazy := CheckLazyIfGuard(LazyIfGuardInput{
		Xs: []int64{10}, Idx: -1, DoMerge: false,
		Op1: AlangOpinion{B: 700000, D: 100000, U: 200000, A: 500000, Ancestry: 1},
		Op2: AlangOpinion{B: 700000, D: 100000, U: 200000, A: 500000, Ancestry: 1},
	})
	if !rLazy.Ok {
		t.Fatalf("Go lazy alangIf evaluated untaken branch: %+v", rLazy)
	}
	rLazyEcho := CheckLazyIfGuard(LazyIfGuardInput{
		Xs: []int64{10}, Idx: -1, DoMerge: true,
		Op1: AlangOpinion{B: 700000, D: 100000, U: 200000, A: 500000, Ancestry: 1},
		Op2: AlangOpinion{B: 700000, D: 100000, U: 200000, A: 500000, Ancestry: 1},
	})
	if rLazyEcho.Ok || !slices.Contains(rLazyEcho.Errors, "E_EPISTEMIC_ECHO_CHAMBER") {
		t.Fatalf("Go lazy alangIf failed to trigger echo chamber when branch taken: %+v", rLazyEcho)
	}
}
`
		_ = os.WriteFile(filepath.Join(tmp, "at_test.go"), []byte(goTest), 0o644)
		cmd := exec.Command("go", "test", "-v", "./...")
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("Go R19 failed: err=%v\n%s", err, out)
		}
	}

	// Rust checked alang_at
	rs := EmitRust(res.Ast, "at.alang")
	assertRustSyntaxSanity(t, "at_r19", rs)
	if !strings.Contains(rs, "fn alang_at<T>(xs: &[T], idx: i64) -> ::std::result::Result<&T, &'static str>") {
		t.Fatalf("Rust R19 missing checked alang_at")
	}
}

// 7. R20 (EMIT-19, R2-EMIT-6): Rust std path non-shadowing, struct/field disambiguation + Go collision disambiguation + Python full keyword escaping
func TestPhaseB_R20_RustStdCollisionAndPyKeywords(t *testing.T) {
	// 7a. Rust & Go struct/prelude/field collision torture spec
	collisionSpec := `(module "phaseb_r20_collide")
(type result (record (code (int 0 100))))
(type option (record (flag bool)))
(type string (record (raw (str 1 20))))
(type vec_ (record (count (int 0 100))))
(type b_tree_map (record (k (str 1 10))))
(type rule_result (record (score (int 0 100))))
(type alang_opinion (record (tag (str 1 10))))
(type foo_input (record (x (int 0 100))))
(type foo_bar (record (self (int 0 10)) (self_ (int 0 10))))
(type foo__bar (record (val (int 0 10))))

(rule foo
  (inputs
    (r result)
    (o option)
    (s string)
    (v vec_)
    (m b_tree_map)
    (rr rule_result)
    (ao alang_opinion)
    (fi foo_input)
    (fb foo_bar)
    (f2 foo__bar)
    (op opinion))
  (require (>= (+ (get r code) (+ (get v count) (+ (get rr score) (get fi x)))) 0) "sum_ok")
  (require (= (+ (get fb self) (get fb self_)) (get f2 val)) "self_sum")
  (require (>= (belief op) 0) "op_ok"))

(flow collide_flow
  (states s0 s1)
  (start s0)
  (ends s1)
  (effects done)
  (edge s0 s1 (action "go") (requires_rule foo) (effects done)))
`
	cRes := Compile(collisionSpec, CompileOptions{Z3: false, Emit: true, Target: TargetRust, SourceName: "collide.alang"})
	if !cRes.Ok {
		t.Fatalf("compile collisionSpec failed: %+v", cRes.Diagnostics)
	}

	// Rust checks: syntax sanity, determinism, NO bare `use std::collections::BTreeMap;`, NO duplicate struct/field names
	rs1 := EmitRust(cRes.Ast, "collide.alang")
	rs2 := EmitRust(cRes.Ast, "collide.alang")
	assertRustSyntaxSanity(t, "r20_collide", rs1)
	if rs1 != rs2 {
		t.Fatalf("Rust R20 emission is non-deterministic")
	}
	if strings.Contains(rs1, "use std::collections::BTreeMap;") {
		t.Fatalf("Rust R20 must not emit bare use std::collections::BTreeMap;")
	}
	structRe := regexp.MustCompile(`(?m)^pub struct ([A-Za-z0-9_]+) \{`)
	seenStructs := map[string]bool{}
	for _, m := range structRe.FindAllStringSubmatch(rs1, -1) {
		if seenStructs[m[1]] {
			t.Fatalf("Rust R20 emitted duplicate pub struct %s!\n%s", m[1], rs1)
		}
		seenStructs[m[1]] = true
	}
	for _, must := range []string{"Result", "Option", "String", "Vec", "BTreeMap", "RuleResult", "AlangOpinion", "FooInput", "RuleResultRecord", "AlangOpinionRecord", "FooInputRecord"} {
		if !seenStructs[must] {
			t.Errorf("Rust R20 missing expected struct %s (seen: %v)", must, seenStructs)
		}
	}
	if !strings.Contains(rs1, "pub self_: i64,") || !strings.Contains(rs1, "pub self__2: i64,") {
		t.Fatalf("Rust R20 failed to disambiguate colliding self/self_ fields:\n%s", rs1)
	}

	// Go live compile & test on the exact same collision torture spec!
	{
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module r20go\n\ngo 1.24\n"), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "collide.go"), []byte(EmitGo(cRes.Ast, "collide.alang", "r20go")), 0o644)
		goTest := `package r20go
import "testing"
func TestR20GoCollide(t *testing.T) {
	in := FooInput{
		R: Result{Code: 1}, O: Option{Flag: true}, S: String{Raw: "a"}, V: Vec{Count: 2},
		M: BTreeMap{K: "k"}, Rr: RuleResultRecord{Score: 3}, Ao: AlangOpinionRecord{Tag: "t"},
		Fi: FooInputRecord{X: 4}, Fb: FooBar{Self: 2, Self_2: 3}, F2: FooBarRecord{Val: 5},
		Op: AlangOpinion{B: 700000, D: 100000, U: 200000, A: 500000},
	}
	if r := CheckFoo(in); !r.Ok {
		t.Fatalf("Go R20 collide failed: %+v", r)
	}
}
`
		_ = os.WriteFile(filepath.Join(tmp, "collide_test.go"), []byte(goTest), 0o644)
		cmd := exec.Command("go", "test", "-v", "./...")
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("Go R20 collision spec failed to compile/pass: err=%v\n%s", err, out)
		}
	}

	// 7b. Python keywords torture spec (py_compile + live dict AND dataclass execution)
	pyKwSpec := `(module "phaseb_r20_pykw")
(rule kw_all
  (inputs
    (class (str 1 10))
    (class_ (str 1 10))
    (def (int 0 100))
    (from (str 1 10))
    (import (int 0 100))
    (lambda (int 0 100))
    (return (int 0 100))
    (async bool)
    (await bool)
    (is (int 0 100))
    (pass (int 0 100))
    (raise (int 0 100))
    (with (int 0 100))
    (yield (int 0 100))
    (for (int 0 100))
    (while (int 0 100))
    (try (int 0 100))
    (except (int 0 100))
    (finally (int 0 100))
    (global (int 0 100))
    (nonlocal (int 0 100))
    (del (int 0 100))
    (match (str 1 10))
    (case (str 1 10)))
  (require (= (+ def import) (+ lambda return)) "kw_math")
  (require (= class class_) "kw_str_eq")
  (require (= match case) "kw_soft_eq"))
`
	// Directly verify pyFieldIdentMap safely escapes keywords shared by A-Lang and Python (in/not/and/or/if/assert).
	for _, kw := range []string{"in", "not", "and", "or", "if", "assert", "True", "False", "None"} {
		m := pyFieldIdentMap([]ResolvedField{{Name: kw, Ty: RType{Kind: TyInt}}})
		if m[kw] != kw+"_" {
			t.Fatalf("pyFieldIdentMap(%q) = %q, want %q", kw, m[kw], kw+"_")
		}
	}
	pyRes := Compile(pyKwSpec, CompileOptions{Z3: false, Emit: true, Target: TargetPy, SourceName: "pykw.alang"})
	if !pyRes.Ok {
		t.Fatalf("compile pyKwSpec failed: %+v", pyRes.Diagnostics)
	}
	if _, err := exec.LookPath("python"); err == nil {
		tmp := t.TempDir()
		pyFile := filepath.Join(tmp, "pykw.py")
		_ = os.WriteFile(pyFile, []byte(pyRes.Code), 0o644)
		if out, err := exec.Command("python", "-m", "py_compile", pyFile).CombinedOutput(); err != nil {
			t.Fatalf("Python py_compile failed on keyword spec: err=%v\n%s\n%s", err, out, pyRes.Code)
		}
		pyDriver := `import pykw as m
d = {
    "class": "A", "class_": "A", "def": 10, "from": "x", "import": 20,
    "lambda": 15, "return": 15, "async": True, "await": False,
    "is": 2, "pass": 3, "raise": 4, "with": 5, "yield": 6,
    "for": 1, "while": 2, "try": 3, "except": 4, "finally": 5,
    "global": 6, "nonlocal": 7, "del": 8, "match": "ok", "case": "ok",
}
assert m.check_kw_all(d)["ok"] is True, m.check_kw_all(d)
dc = m.KwAllInput(
    class_2="A", class_="A", def_=10, from_="x", import_=20,
    lambda_=15, return_=15, async_=True, await_=False,
    is_=2, pass_=3, raise_=4, with_=5, yield_=6,
    for_=1, while_=2, try_=3, except_=4, finally_=5,
    global_=6, nonlocal_=7, del_=8, match_="ok", case_="ok",
)
assert m.check_kw_all(dc)["ok"] is True, m.check_kw_all(dc)
print("PY_R20_OK")
`
		cmd := exec.Command("python", "-c", pyDriver)
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "PY_R20_OK") {
			t.Fatalf("Python R20 execution failed: err=%v\n%s", err, out)
		}
	}
}

// 8. R21 (EMIT-18, R2-EMIT-2): ALIR preserves and/or short-circuit order + ALIR VM strict left-to-right error propagation (never swallowing E_OPINION_SIMPLEX)
func TestPhaseB_R21_ShortCircuitALIRAndAlirVM(t *testing.T) {
	// 8a. Roundtrip .alang -> .alir -> .alang preserves bounds guard BEFORE (at xs idx)
	guardSpec := `(module "phaseb_r21_sc")
(rule sc_bounds
  (inputs (xs (vec (int 0 100) 1 5)) (idx (int -5 10)))
  (require (and (>= idx 0) (< idx (len xs)) (> (at xs idx) 0)) "safe_idx"))
`
	res := Compile(guardSpec, CompileOptions{Z3: false})
	if !res.Ok {
		t.Fatalf("compile guardSpec: %+v", res.Diagnostics)
	}
	alirMod, err := CompileToALIR(res.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR: %v", err)
	}
	roundtripAlang := ProjectToAlang(alirMod)
	idxGuard := strings.Index(roundtripAlang, "(>= idx 0)")
	idxAt := strings.Index(roundtripAlang, "(at xs idx)")
	if idxGuard < 0 || idxAt < 0 || idxGuard > idxAt {
		t.Fatalf("ALIR roundtrip reordered short-circuit guard after (at xs idx)!\n%s", roundtripAlang)
	}

	// Verify roundtripped spec returns safe_idx (NOT E_INDEX_OUT_OF_BOUNDS) on idx = -1 across VM, ALIR VM, and Go!
	rtRes := Compile(roundtripAlang, CompileOptions{Z3: false, Emit: true, Target: TargetGo, SourceName: "rt.alang", GoPackage: "r21go"})
	if !rtRes.Ok {
		t.Fatalf("compile roundtripped spec failed: %+v", rtRes.Diagnostics)
	}
	inNeg := map[string]any{"xs": []int64{10, 20}, "idx": int64(-1)}
	if r := EvalRuleVM(rtRes.Ast, "sc_bounds", inNeg); r.Ok || !slices.Equal(r.Errors, []string{"safe_idx"}) {
		t.Fatalf("VM short-circuit failed after ALIR roundtrip: %+v", r)
	}
	if r := evalRuleALIRTest(t, alirMod, res.Ast, "sc_bounds", inNeg); r.Ok || !slices.Equal(r.Errors, []string{"safe_idx"}) {
		t.Fatalf("ALIR VM short-circuit failed: %+v", r)
	}

	// 8b. ALIR VM MUST NOT swallow fatal E_OPINION_SIMPLEX in (or <invalid_opinion> true) or (and <invalid_opinion> false)
	simplexSpec := `(module "phaseb_r21_err")
(rule or_err
  (inputs (b (int 0 1000000)))
  (require (or (= (belief (opinion b b b 500000)) 1) true) "or_fallback"))
(rule and_err
  (inputs (b (int 0 1000000)))
  (require (and (= (belief (opinion b b b 500000)) 1) false) "and_fallback"))
`
	sRes := Compile(simplexSpec, CompileOptions{Z3: false})
	if !sRes.Ok {
		t.Fatalf("compile simplexSpec: %+v", sRes.Diagnostics)
	}
	sAlir, err := CompileToALIR(sRes.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR(simplexSpec): %v", err)
	}
	badB := map[string]any{"b": int64(400000)}
	for _, rName := range []string{"or_err", "and_err"} {
		vmR := EvalRuleVM(sRes.Ast, rName, badB)
		alR := evalRuleALIRTest(t, sAlir, sRes.Ast, rName, badB)
		if vmR.Ok || !strings.Contains(strings.Join(vmR.Errors, ","), "E_OPINION_SIMPLEX") {
			t.Fatalf("VM %s did not fail with E_OPINION_SIMPLEX: %+v", rName, vmR)
		}
		if alR.Ok || !strings.Contains(strings.Join(alR.Errors, ","), "E_OPINION_SIMPLEX") {
			t.Fatalf("ALIR VM %s swallowed E_OPINION_SIMPLEX: %+v", rName, alR)
		}
	}
}

// 9. CHAIN-2B: 7-Target Convergence (Go AST VM / ALIR Bytecode VM / WASM / TS / Python / Go / Rust)
func TestPhaseB_CHAIN2B_SevenTargetConvergence(t *testing.T) {
	spec := `(module "phaseb_chain2b")
(type Money (decimal -100000.00 100000.00 2))

(rule chain2b_guard
  (inputs (a Money) (b Money) (op1 opinion) (op2 opinion))
  (require (= (+ a b) 0.30) "sum_point_30")
  (require (= op1 op2) "op_eq_ignore_anc"))

(transform chain2b_settle
  (inputs (amt Money) (op opinion))
  (outputs (net Money))
  (emit net (promote_quorum (scale_mul amt 9 10 round_half_even) op 800000 150000))
  (ensures (<= net 1000.00) "net_cap"))
`
	res := Compile(spec, CompileOptions{Z3: false, Emit: true, Target: TargetWasm, SourceName: "chain2b.alang"})
	if !res.Ok {
		t.Fatalf("compile chain2b failed: %+v", res.Diagnostics)
	}
	alirMod, err := CompileToALIR(res.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR: %v", err)
	}

	op1 := map[string]any{"b": int64(850000), "d": int64(50000), "u": int64(100000), "a": int64(500000), "ancestry": uint64(1)}
	op2 := map[string]any{"b": int64(850000), "d": int64(50000), "u": int64(100000), "a": int64(500000), "ancestry": uint64(2)}
	opLow := map[string]any{"b": int64(500000), "d": int64(200000), "u": int64(300000), "a": int64(500000), "ancestry": uint64(1)}

	// Expected vector of 5 booleans:
	// [0] guard ok (0.1 + 0.2 = 0.30, op1 == op2 ignoring ancestry) -> true
	// [1] guard bad precision (9.999999) -> false
	// [2] settle ok (100.05 * 9/10 = 90.045 -> 90.04 half_even, quorum met, <= 1000) -> true
	// [3] settle quorum fail (opLow) -> false
	// [4] settle ensures fail (2000.00 * 9/10 = 1800.00 > 1000.00) -> false
	wantVec := []bool{true, false, true, false, false}

	// Target 1: Go AST VM
	vmVec := []bool{
		EvalRuleVM(res.Ast, "chain2b_guard", map[string]any{"a": 0.1, "b": 0.2, "op1": op1, "op2": op2}).Ok,
		EvalRuleVM(res.Ast, "chain2b_guard", map[string]any{"a": 9.999999, "b": 0.2, "op1": op1, "op2": op2}).Ok,
		EvalTransformVM(res.Ast, "chain2b_settle", map[string]any{"amt": 100.05, "op": op1}).Ok,
		EvalTransformVM(res.Ast, "chain2b_settle", map[string]any{"amt": 100.05, "op": opLow}).Ok,
		EvalTransformVM(res.Ast, "chain2b_settle", map[string]any{"amt": 2000.00, "op": op1}).Ok,
	}
	if !slices.Equal(vmVec, wantVec) {
		t.Fatalf("Target 1 (VM) mismatch: got %v want %v", vmVec, wantVec)
	}

	// Target 2: ALIR Bytecode VM
	alirVec := []bool{
		evalRuleALIRTest(t, alirMod, res.Ast, "chain2b_guard", map[string]any{"a": 0.1, "b": 0.2, "op1": op1, "op2": op2}).Ok,
		evalRuleALIRTest(t, alirMod, res.Ast, "chain2b_guard", map[string]any{"a": 9.999999, "b": 0.2, "op1": op1, "op2": op2}).Ok,
		evalTransformALIRTest(t, alirMod, res.Ast, "chain2b_settle", map[string]any{"amt": 100.05, "op": op1}).Ok,
		evalTransformALIRTest(t, alirMod, res.Ast, "chain2b_settle", map[string]any{"amt": 100.05, "op": opLow}).Ok,
		evalTransformALIRTest(t, alirMod, res.Ast, "chain2b_settle", map[string]any{"amt": 2000.00, "op": op1}).Ok,
	}
	if !slices.Equal(alirVec, wantVec) {
		t.Fatalf("Target 2 (ALIR VM) mismatch: got %v want %v", alirVec, wantVec)
	}

	// Target 3: WASM (scaled fixed-point checks + promote_quorum + ensures)
	if _, err := exec.LookPath("node"); err == nil && len(res.WasmBytes) > 0 {
		tmpW := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmpW, "c2b.wasm"), res.WasmBytes, 0o644)
		runMjs := `import fs from 'node:fs';
const { instance } = await WebAssembly.instantiate(fs.readFileSync(new URL('./c2b.wasm', import.meta.url)));
const e = instance.exports;
const g1 = e.check_chain2b_guard(10n, 20n, 850000n, 50000n, 100000n, 500000n, 850000n, 50000n, 100000n, 500000n) === 1;
const s1 = e.transform_chain2b_settle__ok(10005n, 850000n, 50000n, 100000n, 500000n) === 1;
const s1v = e.transform_chain2b_settle__net(10005n, 850000n, 50000n, 100000n, 500000n) === 9004n;
const s2 = e.transform_chain2b_settle__ok(10005n, 500000n, 200000n, 300000n, 500000n) === 0;
const s3 = e.transform_chain2b_settle__ok(200000n, 850000n, 50000n, 100000n, 500000n) === 0;
if (!g1 || !s1 || !s1v || !s2 || !s3) { console.error({g1, s1, s1v, s2, s3}); process.exit(1); }
console.log('WASM_CHAIN2B_OK');
`
		mjsPath := filepath.Join(tmpW, "run.mjs")
		_ = os.WriteFile(mjsPath, []byte(runMjs), 0o644)
		if out, err := exec.Command("node", mjsPath).CombinedOutput(); err != nil || !strings.Contains(string(out), "WASM_CHAIN2B_OK") {
			t.Fatalf("Target 3 (WASM) CHAIN-2B failed: err=%v\n%s", err, out)
		}
	}

	// Target 4: TypeScript
	if _, err := exec.LookPath("node"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "c2b.ts"), []byte(EmitTypeScript(res.Ast, "chain2b.alang")), 0o644)
		js := `import assert from 'node:assert/strict';
import * as m from './c2b.ts';
const op1 = { b: 850000, d: 50000, u: 100000, a: 500000, ancestry: 1 };
const op2 = { b: 850000, d: 50000, u: 100000, a: 500000, ancestry: 2 };
const opLow = { b: 500000, d: 200000, u: 300000, a: 500000, ancestry: 1 };
const got = [
  m.check_chain2b_guard({ a: 0.1, b: 0.2, op1, op2 }).ok,
  m.check_chain2b_guard({ a: 9.999999, b: 0.2, op1, op2 }).ok,
  m.transform_chain2b_settle({ amt: 100.05, op: op1 }).ok,
  m.transform_chain2b_settle({ amt: 100.05, op: opLow }).ok,
  m.transform_chain2b_settle({ amt: 2000.00, op: op1 }).ok,
];
assert.deepEqual(got, [true, false, true, false, false]);
assert.equal((m.transform_chain2b_settle({ amt: 100.05, op: op1 }) as any).value.net, 90.04);
console.log('TS_CHAIN2B_OK');
`
		dPath := filepath.Join(tmp, "d.ts")
		_ = os.WriteFile(dPath, []byte(js), 0o644)
		if out, err := exec.Command("node", dPath).CombinedOutput(); err != nil || !strings.Contains(string(out), "TS_CHAIN2B_OK") {
			t.Fatalf("Target 4 (TS) CHAIN-2B failed: err=%v\n%s", err, out)
		}
	}

	// Target 5: Python
	if _, err := exec.LookPath("python"); err == nil {
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "c2b.py"), []byte(EmitPython(res.Ast, "chain2b.alang")), 0o644)
		py := `import c2b as m
op1 = {"b": 850000, "d": 50000, "u": 100000, "a": 500000, "ancestry": 1}
op2 = {"b": 850000, "d": 50000, "u": 100000, "a": 500000, "ancestry": 2}
op_low = {"b": 500000, "d": 200000, "u": 300000, "a": 500000, "ancestry": 1}
got = [
    m.check_chain2b_guard({"a": 0.1, "b": 0.2, "op1": op1, "op2": op2})["ok"],
    m.check_chain2b_guard({"a": 9.999999, "b": 0.2, "op1": op1, "op2": op2})["ok"],
    m.transform_chain2b_settle({"amt": 100.05, "op": op1})["ok"],
    m.transform_chain2b_settle({"amt": 100.05, "op": op_low})["ok"],
    m.transform_chain2b_settle({"amt": 2000.00, "op": op1})["ok"],
]
assert got == [True, False, True, False, False], got
assert m.transform_chain2b_settle({"amt": 100.05, "op": op1})["value"]["net"] == 90.04
print("PY_CHAIN2B_OK")
`
		cmd := exec.Command("python", "-c", py)
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "PY_CHAIN2B_OK") {
			t.Fatalf("Target 5 (Python) CHAIN-2B failed: err=%v\n%s", err, out)
		}
	}

	// Target 6: Go
	{
		tmp := t.TempDir()
		_ = os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module c2bgo\n\ngo 1.24\n"), 0o644)
		_ = os.WriteFile(filepath.Join(tmp, "c2b.go"), []byte(EmitGo(res.Ast, "chain2b.alang", "c2bgo")), 0o644)
		goTest := `package c2bgo
import (
	"slices"
	"testing"
)
func TestChain2BGo(t *testing.T) {
	op1 := AlangOpinion{B: 850000, D: 50000, U: 100000, A: 500000, Ancestry: 1}
	op2 := AlangOpinion{B: 850000, D: 50000, U: 100000, A: 500000, Ancestry: 2}
	opLow := AlangOpinion{B: 500000, D: 200000, U: 300000, A: 500000, Ancestry: 1}
	got := []bool{
		CheckChain2bGuard(Chain2bGuardInput{A: 0.1, B: 0.2, Op1: op1, Op2: op2}).Ok,
		CheckChain2bGuard(Chain2bGuardInput{A: 9.999999, B: 0.2, Op1: op1, Op2: op2}).Ok,
		TransformChain2bSettle(Chain2bSettleInput{Amt: 100.05, Op: op1}).Ok,
		TransformChain2bSettle(Chain2bSettleInput{Amt: 100.05, Op: opLow}).Ok,
		TransformChain2bSettle(Chain2bSettleInput{Amt: 2000.00, Op: op1}).Ok,
	}
	if !slices.Equal(got, []bool{true, false, true, false, false}) {
		t.Fatalf("Go CHAIN-2B mismatch: %v", got)
	}
	if r := TransformChain2bSettle(Chain2bSettleInput{Amt: 100.05, Op: op1}); r.Value.Net != 90.04 {
		t.Fatalf("Go CHAIN-2B net mismatch: %v", r.Value.Net)
	}
}
`
		_ = os.WriteFile(filepath.Join(tmp, "c2b_test.go"), []byte(goTest), 0o644)
		cmd := exec.Command("go", "test", "-v", "./...")
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("Target 6 (Go) CHAIN-2B failed: err=%v\n%s", err, out)
		}
	}

	// Target 7: Rust (syntax sanity + all guarantees present)
	rs := EmitRust(res.Ast, "chain2b.alang")
	assertRustSyntaxSanity(t, "chain2b_rust", rs)
	for _, want := range []string{
		"impl ::std::cmp::PartialEq for AlangOpinion",
		"(raw.abs() * 1e-12_f64).max(1e-9_f64)",
		"fn alang_check_quorum(",
		`"net_cap"`,
	} {
		if !strings.Contains(rs, want) {
			t.Errorf("Target 7 (Rust) CHAIN-2B missing %q", want)
		}
	}
}
