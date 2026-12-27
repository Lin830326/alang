package alang

import (
	"path/filepath"
	"strings"
	"testing"
	"time"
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
