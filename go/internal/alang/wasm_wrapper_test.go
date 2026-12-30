package alang

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

// Dates converted by .wasm.mjs must use the same epoch as the module itself and the VM, including integer inputs.
func TestWasmWrapperDaysMatchModule(t *testing.T) {
	node := parityTool(t, "node")
	src := `(module "days") (transform same (inputs (day date)) (outputs (out date)) (emit out day))`
	res := Compile(src, CompileOptions{Emit: true, Target: TargetWasm, SourceName: "days.alang", WasmFileName: "days.wasm"})
	if !res.Ok {
		t.Fatalf("%+v", res.Diagnostics)
	}
	dir := t.TempDir()
	writeParity(t, dir, "days.wasm", res.WasmBytes)
	writeParity(t, dir, "days.wasm.mjs", []byte(res.WasmMJS))
	writeParity(t, dir, "run.mjs", []byte(`
import assert from 'node:assert/strict';
import { writeFileSync } from 'node:fs';
import { loadWasm } from './days.wasm.mjs';
const w = await loadWasm();
const same = (day) => w.transform_same({ day });
const out = [];
for (let n = -730119; n <= 2921939; n += 97) {
  const iso = same(n).value.out;
  assert.deepEqual([same(BigInt(n)).value.out, same(iso).value.out], [iso, iso]);
  assert.equal(w.exports.transform_same__out(BigInt(n)), BigInt(n));
  out.push(iso);
}
for (const [day, n] of [['0001-01-01', -730119n], ['1970-01-01', -10957n], ['2000-01-01', 0n], ['9999-12-31', 2921939n]]) {
  assert.deepEqual([same(day).value.out, same(n).value.out], [day, day]);
}
for (const day of [-730120, 2921940]) assert.deepEqual(same(day), { ok: false });
for (const day of ['0000-01-01', '2026-02-30', ' 2026-01-01', '2026-1-1', 1.5, 2 ** 64]) assert.throws(() => same(day));
writeFileSync('out.txt', out.join('\n'));
`))
	runParity(t, dir, node, "run.mjs")
	got := strings.Split(readParityFile(t, filepath.Join(dir, "out.txt")), "\n")
	if want := (2921939+730119)/97 + 1; len(got) != want {
		t.Fatalf("got %d days, want %d", len(got), want)
	}
	for i, iso := range got {
		n := i*97 - 730119
		want := time.Date(2000, 1, 1+n, 0, 0, 0, 0, time.UTC).Format("2006-01-02")
		if iso != want || IsoToDay(iso) != int64(n) {
			t.Fatalf("day %d: wrapper says %s, want %s", n, iso, want)
		}
	}
}

// Direct .wasm callers: omitting ancestry behaves as before, setting ancestry applies only to the next call, and failed calls consume it.
func TestWasmSetAncestry(t *testing.T) {
	node := parityTool(t, "node")
	src := `(module "echo")
(rule agree (inputs (n (int 0 9)) (left opinion) (right opinion))
  (require (>= (belief (consensus left right)) 100000) "E_LOW"))
(rule plain (inputs (one opinion)) (require (>= (belief one) 100000) "E_LOW"))`
	res := Compile(src, CompileOptions{Emit: true, Target: TargetWasm, SourceName: "echo.alang", WasmFileName: "echo.wasm"})
	if !res.Ok {
		t.Fatalf("%+v", res.Diagnostics)
	}
	if want := []string{"check_agree", "check_plain", wasmSetAncestry}; !slices.Equal(InspectWasmExports(res.Ast), want) {
		t.Fatalf("exports = %v, want %v", InspectWasmExports(res.Ast), want)
	}
	plain := Compile(`(rule plain (inputs (one opinion)) (require (>= (belief one) 100000) "E_LOW"))`,
		CompileOptions{Emit: true, Target: TargetWasm, SourceName: "plain.alang", WasmFileName: "plain.wasm"})
	if strings.Contains(string(plain.WasmBytes)+plain.WasmDTS+plain.WasmAbiJSON, wasmSetAncestry) {
		t.Fatal("a module without consensus should not export " + wasmSetAncestry)
	}
	dir := t.TempDir()
	writeParity(t, dir, "echo.wasm", res.WasmBytes)
	writeParity(t, dir, "echo.wasm.mjs", []byte(res.WasmMJS))
	writeParity(t, dir, "run.mjs", []byte(`
import assert from 'node:assert/strict';
import { ABI, loadWasm } from './echo.wasm.mjs';
const w = await loadWasm();
const raw = w.exports;
assert.deepEqual(Object.keys(raw), ABI.exports);
const op = [800000n, 100000n, 100000n, 500000n];
const agree = (n = 1n) => raw.check_agree(n, ...op, ...op);
const from = (left, right) => { raw.alang_set_ancestry(0n, left); raw.alang_set_ancestry(1n, right); };
assert.equal(agree(), 1);
from(4n, 4n); assert.equal(agree(), 0);
assert.equal(agree(), 1);
from(4n, 4n); assert.equal(agree(10n), 0); assert.equal(agree(), 1);
from(4n, 8n); assert.equal(agree(), 1);
from(2n ** 63n, 2n ** 63n); assert.equal(agree(), 0);
from(2n, 0n); assert.equal(agree(), 0); // Second input unset, defaults to source 2.
assert.throws(() => raw.alang_set_ancestry(2n, 1n), WebAssembly.RuntimeError);
assert.throws(() => raw.alang_set_ancestry(-1n, 1n), WebAssembly.RuntimeError);
const o = (ancestry) => ({ b: 800000, d: 100000, u: 100000, a: 500000, ancestry });
const check = (left, right) => w.check_agree({ n: 1, left: o(left), right: o(right) });
assert.deepEqual([check(1, 1), check(1n, 2), check(), check(2 ** 63, 2n ** 63n), check()], [false, true, true, false, true]);
for (const bad of [-1, 1.5, 2n ** 64n, '1']) {
  assert.throws(() => check(1, bad), TypeError);
  assert.throws(() => w.check_plain({ one: o(bad) }), TypeError);
}
`))
	runParity(t, dir, node, "run.mjs")
}
