package alang

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

const phaseC3SampleSpec = `
(module "c3_showcase")

(type QuoteLine (record
  (qty (int 1 1000))
  (unit_price (decimal 0 100000 2))))

(rule quote_guard
  (in (qty (int 1 100))
      (total (decimal 0 10000 2))
      (issue_date date)
      (type (str 1 20)))
  (require (>= qty 2) "E_MIN_QTY")
  (require (<= total 5000.00) "E_OVER_CAP"))

(transform price_calc
  (in (qty (int 1 100))
      (unit_price (decimal 1 500 2))
      (flag bool)
      (ev opinion))
  (out (subtotal (decimal 0 50000 2))
       (ev_out opinion))
  (require (>= qty 2) "E_QTY_MIN")
  (emit subtotal (scale_mul unit_price 2 1 round_half_even))
  (emit ev_out ev)
  (ensures (>= subtotal 2.00) "E_SUBTOTAL_MIN"))

(flow quote_approval
  (states draft submitted approved rejected)
  (start draft)
  (ends approved rejected)
  (gates (human_sign human))
  (effects finalize)
  (require_rule finalize quote_guard)
  (edge draft submitted (action "submit") (requires_rule quote_guard))
  (edge submitted approved (action "approve") (passes human_sign) (effects finalize))
  (edge submitted rejected (action "reject")))
`

const phaseC3WasmSpec = `
(module "c3_wasm_demo")

(type Box (record
  (w (int 1 100))
  (h (int 1 100))))

(rule check_box
  (in (box Box)
      (unit_price (decimal 0 1000 2))
      (active bool)
      (start_date date))
  (require (>= (get box w) 5) "E_MIN_W")
  (require (<= unit_price 500.00) "E_PRICE_CAP"))

(transform box_metrics
  (in (box Box)
      (unit_price (decimal 1 500 2))
      (ev opinion))
  (out (area (int 1 10000))
       (doubled (decimal 0 5000 2))
       (ev_copy opinion))
  (require (>= (get box w) 2) "E_W_MIN")
  (emit area (mul_bounded (get box w) (get box h)))
  (emit doubled (scale_mul unit_price 2 1 round_half_even))
  (emit ev_copy ev))
`

func TestPhaseC3_RustSerdeAndIntoResult(t *testing.T) {
	// 1. Default without --rust-serde: must not emit serde::Serialize, but must include .into_result().
	resPlain := Compile(phaseC3SampleSpec, CompileOptions{
		Z3: true, Strict: true, Emit: true, Target: TargetRust, SourceName: "c3.alang",
	})
	if !resPlain.Ok {
		t.Fatalf("plain rust compile failed: %+v", resPlain.Diagnostics)
	}
	if strings.Contains(resPlain.Code, "::serde::Serialize") {
		t.Fatalf("plain rust output should not contain serde derives")
	}
	for _, want := range []string{
		"impl RuleResult {\n    pub fn into_result(self)",
		"impl PriceCalcResult {\n    pub fn into_result(self)",
		"impl QuoteApprovalStepResult {\n    pub fn into_result(self)",
	} {
		if !strings.Contains(resPlain.Code, want) {
			t.Fatalf("plain rust missing %q", want)
		}
	}

	// 2. With --rust-serde: all public structs/enums derive serde, reserved r#type has #[serde(rename = "type")], and AlangOpinion.ancestry has #[serde(default)].
	resSerde := Compile(phaseC3SampleSpec, CompileOptions{
		Z3: true, Strict: true, Emit: true, Target: TargetRust, RustSerde: true, SourceName: "c3.alang",
	})
	if !resSerde.Ok {
		t.Fatalf("serde rust compile failed: %+v", resSerde.Diagnostics)
	}
	for _, want := range []string{
		"::serde::Serialize, ::serde::Deserialize)]",
		"#[serde(default)]\n    pub ancestry: u64,",
		"#[serde(rename = \"type\")]\n    pub r#type: ::std::string::String,",
		"pub enum QuoteApprovalRuleInput {",
	} {
		if !strings.Contains(resSerde.Code, want) {
			t.Fatalf("serde rust missing %q", want)
		}
	}
}

func TestPhaseC3_GoStronglyTypedFlowRuleInput(t *testing.T) {
	res := Compile(phaseC3SampleSpec, CompileOptions{
		Z3: true, Strict: true, Emit: true, Target: TargetGo, GoPackage: "c3go", EmitTests: true, SourceName: "c3.alang",
	})
	if !res.Ok {
		t.Fatalf("go compile failed: %+v", res.Diagnostics)
	}
	for _, want := range []string{
		"type QuoteApprovalRuleInput interface {",
		"isQuoteApprovalRuleInput()",
		"func (QuoteGuardInput) isQuoteApprovalRuleInput() {}",
		"type QuoteApprovalRuleInputs struct {",
		"QuoteGuard *QuoteGuardInput `json:\"quote_guard,omitempty\"`",
		"func StepQuoteApprovalTyped(",
		"func StepQuoteApprovalTypedWithPrincipal(",
		"func StepQuoteApprovalMap(",
	} {
		if !strings.Contains(res.Code, want) {
			t.Fatalf("go output missing strongly typed flow piece %q", want)
		}
	}
	if res.TestsCode == "" || !strings.Contains(res.TestsCode, "StepQuoteApprovalTyped(") {
		t.Fatalf("go generated tests should exercise StepQuoteApprovalTyped, got:\n%s", res.TestsCode)
	}

	// Execute generated .go + _test.go!
	tmp := t.TempDir()
	if err := os.WriteFile(filepath.Join(tmp, "go.mod"), []byte("module c3gotest\n\ngo 1.22\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(tmp, "c3.go"), []byte(res.Code), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(tmp, "c3_test.go"), []byte(res.TestsCode), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "test", "-v", "-buildvcs=false", ".")
	cmd.Dir = tmp
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("generated Go tests failed: %v\n%s", err, string(out))
	}
}

func TestPhaseC3_WasmCompanionsAbiDtsMjsAndNodeRuntime(t *testing.T) {
	res := Compile(phaseC3WasmSpec, CompileOptions{
		Z3: true, Strict: true, Emit: true, Target: TargetWasm, SourceName: "box.alang", WasmFileName: "box.wasm",
	})
	if !res.Ok {
		t.Fatalf("wasm compile failed: %+v", res.Diagnostics)
	}
	if len(res.WasmBytes) == 0 || res.WasmAbiJSON == "" || res.WasmDTS == "" || res.WasmMJS == "" {
		t.Fatalf("expected wasm binary + .abi.json + .d.ts + .wasm.mjs all populated")
	}
	var manifest WasmAbiManifest
	if err := json.Unmarshal([]byte(res.WasmAbiJSON), &manifest); err != nil {
		t.Fatalf("invalid .abi.json: %v", err)
	}
	if manifest.WasmFile != "box.wasm" || len(manifest.Units) != 2 || manifest.WasmSHA256 == "" {
		t.Fatalf("unexpected manifest: %+v", manifest)
	}
	for _, want := range []string{
		"export interface CheckBoxWasmInput",
		"export interface BoxMetricsWasmOutput",
		"check_check_box(input: CheckBoxWasmInput): boolean;",
		"transform_box_metrics(input: BoxMetricsWasmInput): BoxMetricsWasmResult;",
		"export function loadWasm(",
	} {
		if !strings.Contains(res.WasmDTS, want) {
			t.Fatalf(".d.ts missing %q\n%s", want, res.WasmDTS)
		}
	}

	// If node is available, load .wasm + .wasm.mjs and verify record / decimal / date / opinion marshaling.
	nodeBin, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node not available; skipping live WASM .wasm.mjs execution")
	}
	tmp := t.TempDir()
	if err := os.WriteFile(filepath.Join(tmp, "box.wasm"), res.WasmBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(tmp, "box.abi.json"), []byte(res.WasmAbiJSON), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(tmp, "box.d.ts"), []byte(res.WasmDTS), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(tmp, "box.wasm.mjs"), []byte(res.WasmMJS), 0o644); err != nil {
		t.Fatal(err)
	}
	driver := `
import assert from 'node:assert/strict';
import { loadWasm } from './box.wasm.mjs';
const w = await loadWasm();
assert.equal(w.check_check_box({ box: { w: 10, h: 4 }, unit_price: '125.50', active: true, start_date: '2026-06-01' }), true);
assert.equal(w.check_check_box({ box: { w: 2, h: 4 }, unit_price: '125.50', active: true, start_date: '2026-06-01' }), false);
const tr = w.transform_box_metrics({ box: { w: 6, h: 7 }, unit_price: '12.50', ev: { b: 700000, d: 100000, u: 200000, a: 500000 } });
assert.equal(tr.ok, true);
assert.equal(tr.value.area, 42n);
assert.equal(tr.value.doubled, 25);
assert.deepEqual(tr.value.ev_copy, { b: 700000, d: 100000, u: 200000, a: 500000 });
console.log('WASM_MJS_OK');
`
	if err := os.WriteFile(filepath.Join(tmp, "run.mjs"), []byte(driver), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(nodeBin, "run.mjs")
	cmd.Dir = tmp
	out, err := cmd.CombinedOutput()
	if err != nil || !strings.Contains(string(out), "WASM_MJS_OK") {
		t.Fatalf("live .wasm.mjs execution failed: %v\n%s", err, string(out))
	}
}

func TestPhaseC3_EmitTestsPythonAndRustEndToEnd(t *testing.T) {
	// 1. Python --emit-tests: run python3 -m unittest.
	resPy := Compile(phaseC3SampleSpec, CompileOptions{
		Z3: true, Strict: true, Emit: true, Target: TargetPy, EmitTests: true, TestImportPath: "./c3.py", SourceName: "c3.alang",
	})
	if !resPy.Ok || resPy.TestsCode == "" {
		t.Fatalf("py compile/emit-tests failed: %+v", resPy.Diagnostics)
	}
	if pyBin := findTool("python3", "python"); pyBin != "" {
		tmp := t.TempDir()
		if err := os.WriteFile(filepath.Join(tmp, "c3.py"), []byte(resPy.Code), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(tmp, "test_c3.py"), []byte(resPy.TestsCode), 0o644); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command(pyBin, "-m", "unittest", "-v", "test_c3.py")
		cmd.Dir = tmp
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("generated Python tests failed: %v\n%s", err, string(out))
		}
	}

	// 2. Rust --emit-tests: verify generated test code uses .into_result(), and run rustc --test if rustc is available.
	resRs := Compile(phaseC3SampleSpec, CompileOptions{
		Z3: true, Strict: true, Emit: true, Target: TargetRust, EmitTests: true, TestImportPath: "./c3.rs", SourceName: "c3.alang",
	})
	if !resRs.Ok || resRs.TestsCode == "" {
		t.Fatalf("rust compile/emit-tests failed: %+v", resRs.Diagnostics)
	}
	if !strings.Contains(resRs.TestsCode, ".into_result()") || !strings.Contains(resRs.TestsCode, `#[path = "./c3.rs"]`) {
		t.Fatalf("rust tests missing expected .into_result() or #[path]:\n%s", resRs.TestsCode)
	}
	if rustcBin, err := exec.LookPath("rustc"); err == nil {
		tmp := t.TempDir()
		if err := os.WriteFile(filepath.Join(tmp, "c3.rs"), []byte(resRs.Code), 0o644); err != nil {
			t.Fatal(err)
		}
		testRs := filepath.Join(tmp, "c3_test.rs")
		if err := os.WriteFile(testRs, []byte(resRs.TestsCode), 0o644); err != nil {
			t.Fatal(err)
		}
		binOut := filepath.Join(tmp, "c3_test_bin.exe")
		buildCmd := exec.Command(rustcBin, "--edition=2021", "--test", "-D", "warnings", testRs, "-o", binOut)
		buildCmd.Dir = tmp
		if out, err := buildCmd.CombinedOutput(); err != nil {
			t.Fatalf("rustc --test compile failed: %v\n%s", err, string(out))
		}
		runCmd := exec.Command(binOut)
		runCmd.Dir = tmp
		if out, err := runCmd.CombinedOutput(); err != nil {
			t.Fatalf("compiled rust tests failed: %v\n%s", err, string(out))
		}
	}
}

func TestPhaseC3_MCPBuildSupportsAllC3Features(t *testing.T) {
	tmp := t.TempDir()
	allowWrite := true
	srv := newMCPServer("test", MCPServerOptions{AllowedRoots: []string{tmp}, AllowWrite: &allowWrite})

	// 1. MCP target=rust + rust_serde + emit_tests
	rsOut := filepath.Join(tmp, "spec.rs")
	rsTestOut := filepath.Join(tmp, "spec_test.rs")
	argsRs, _ := json.Marshal(map[string]any{
		"source":     phaseC3SampleSpec,
		"target":     "rust",
		"rust_serde": true,
		"emit_tests": true,
		"out_path":   rsOut,
		"out_tests":  rsTestOut,
	})
	resRs := srv.runBuild(argsRs)
	if resRs.IsError {
		t.Fatalf("mcp rust build failed: %+v", resRs.Content)
	}
	var repRs map[string]any
	if err := json.Unmarshal([]byte(resRs.Content[0].Text), &repRs); err != nil {
		t.Fatalf("bad mcp json: %v", err)
	}
	if !strings.Contains(repRs["code"].(string), "::serde::Serialize") || repRs["tests_code"].(string) == "" {
		t.Fatalf("mcp rust missing serde or tests_code")
	}
	if _, err := os.Stat(rsTestOut); err != nil {
		t.Fatalf("mcp rust out_tests not written: %v", err)
	}

	// 2. MCP target=wasm writes .wasm + .abi.json + .d.ts + .wasm.mjs.
	wasmOut := filepath.Join(tmp, "box.wasm")
	argsWasm, _ := json.Marshal(map[string]any{
		"source":   phaseC3WasmSpec,
		"target":   "wasm",
		"out_path": wasmOut,
	})
	resWasm := srv.runBuild(argsWasm)
	if resWasm.IsError {
		t.Fatalf("mcp wasm build failed: %+v", resWasm.Content)
	}
	for _, p := range []string{
		filepath.Join(tmp, "box.wasm"),
		filepath.Join(tmp, "box.abi.json"),
		filepath.Join(tmp, "box.d.ts"),
		filepath.Join(tmp, "box.wasm.mjs"),
	} {
		if _, err := os.Stat(p); err != nil {
			t.Fatalf("expected wasm companion file %s to exist: %v", p, err)
		}
	}
}

func TestPhaseC3_CLIBuildEndToEnd(t *testing.T) {
	tmp := t.TempDir()
	bin := filepath.Join(tmp, "alang_c3_cli.exe")
	buildBin := exec.Command("go", "build", "-buildvcs=false", "-o", bin, "../../cmd/alang")
	if out, err := buildBin.CombinedOutput(); err != nil {
		t.Fatalf("build alang cli failed: %v\n%s", err, string(out))
	}
	specPath := filepath.Join(tmp, "sample.alang")
	if err := os.WriteFile(specPath, []byte(phaseC3SampleSpec), 0o644); err != nil {
		t.Fatal(err)
	}
	wasmSpecPath := filepath.Join(tmp, "box.alang")
	if err := os.WriteFile(wasmSpecPath, []byte(phaseC3WasmSpec), 0o644); err != nil {
		t.Fatal(err)
	}

	// 1. CLI --target rust --rust-serde --emit-tests
	rsOut := filepath.Join(tmp, "out", "sample.rs")
	rsTest := filepath.Join(tmp, "out", "sample_test.rs")
	cmdRs := exec.Command(bin, "build", specPath, "--z3", "--strict", "--target", "rust", "--rust-serde", "--out", rsOut, "--emit-tests", rsTest)
	if out, err := cmdRs.CombinedOutput(); err != nil {
		t.Fatalf("cli rust build failed: %v\n%s", err, string(out))
	}
	rsBytes, err := os.ReadFile(rsOut)
	if err != nil || !strings.Contains(string(rsBytes), "::serde::Serialize") || !strings.Contains(string(rsBytes), "pub fn into_result(self)") {
		t.Fatalf("cli rust output missing serde or into_result: err=%v", err)
	}
	if _, err := os.Stat(rsTest); err != nil {
		t.Fatalf("cli rust test file missing: %v", err)
	}

	// 2. CLI --target wasm automatically writes .abi.json / .d.ts / .wasm.mjs.
	wasmOut := filepath.Join(tmp, "wasm", "box.wasm")
	cmdWasm := exec.Command(bin, "build", wasmSpecPath, "--z3", "--strict", "--target", "wasm", "--out", wasmOut)
	outWasm, err := cmdWasm.CombinedOutput()
	if err != nil {
		t.Fatalf("cli wasm build failed: %v\n%s", err, string(outWasm))
	}
	var wasmRep map[string]any
	if err := json.Unmarshal(outWasm, &wasmRep); err != nil {
		t.Fatalf("invalid cli wasm report json: %v\n%s", err, string(outWasm))
	}
	for _, key := range []string{"out_abi", "out_dts", "out_mjs"} {
		if v, ok := wasmRep[key].(string); !ok || v == "" {
			t.Fatalf("cli wasm report missing %s: %+v", key, wasmRep)
		}
	}
	for _, ext := range []string{".wasm", ".abi.json", ".d.ts", ".wasm.mjs"} {
		p := filepath.Join(tmp, "wasm", "box"+ext)
		if _, err := os.Stat(p); err != nil {
			t.Fatalf("cli wasm companion %s missing: %v", p, err)
		}
	}

	// 3. CLI --target py and --target go with --emit-tests-dir.
	pyDir := filepath.Join(tmp, "pyout")
	cmdPy := exec.Command(bin, "build", specPath, "--z3", "--strict", "--target", "py", "--out-dir", pyDir, "--emit-tests-dir", pyDir)
	if out, err := cmdPy.CombinedOutput(); err != nil {
		t.Fatalf("cli py build failed: %v\n%s", err, string(out))
	}
	if _, err := os.Stat(filepath.Join(pyDir, "test_sample.py")); err != nil {
		t.Fatalf("cli py test_sample.py missing: %v", err)
	}

	goDir := filepath.Join(tmp, "goout")
	cmdGo := exec.Command(bin, "build", specPath, "--z3", "--strict", "--target", "go", "--go-pkg", "c3cli", "--out-dir", goDir, "--emit-tests-dir", goDir)
	if out, err := cmdGo.CombinedOutput(); err != nil {
		t.Fatalf("cli go build failed: %v\n%s", err, string(out))
	}
	if _, err := os.Stat(filepath.Join(goDir, "sample_test.go")); err != nil {
		t.Fatalf("cli go sample_test.go missing: %v", err)
	}
}
