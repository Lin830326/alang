package alang

import (
	"path/filepath"
	"strings"
	"testing"
)

// .wasm.mjs 換算的日期必須和模組本身、VM 使用同一個起算日；直接傳整數也一樣。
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
for (let n = 0; n <= 36524; n++) {
  const iso = same(n).value.out;
  assert.deepEqual([same(BigInt(n)).value.out, same(iso).value.out], [iso, iso]);
  assert.equal(w.exports.transform_same__out(BigInt(n)), BigInt(n));
  out.push(iso);
}
for (const day of [-1, 36525, '1999-12-31', '2100-01-01', '0099-01-01', '9999-12-31']) assert.deepEqual(same(day), { ok: false });
for (const day of ['0000-01-01', '2026-02-30', ' 2026-01-01', '2026-1-1', 1.5, 2 ** 64]) assert.throws(() => same(day));
writeFileSync('out.txt', out.join('\n'));
`))
	runParity(t, dir, node, "run.mjs")
	got := strings.Split(readParityFile(t, filepath.Join(dir, "out.txt")), "\n")
	if int64(len(got)) != dayMax+1 {
		t.Fatalf("got %d days", len(got))
	}
	for i, iso := range got {
		if want := DayToIso(int64(i)); iso != want {
			t.Fatalf("day %d: wrapper says %s, VM says %s", i, iso, want)
		}
	}
}
