package alang

import (
	"context"
	"encoding/json"
	"fmt"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"
	"unicode"
	"unicode/utf8"
)

// Every target language compiles and runs the same random inputs and is compared against the built-in VM.
// Inspecting generated text alone cannot catch compile errors (e.g., the Rust "=" bug).
// Comparison covers rule, memory, and transform; flow verifies only that generated code loads or compiles.

const (
	parityCorpusCases = 400
	paritySpecCases   = 60
	parityMaxSafeInt  = 1<<53 - 1 // Inputs travel via JSON; TypeScript loses precision above this bound.
)

type parityUnit struct {
	Spec   int              `json:"spec"`
	Fn     string           `json:"fn"`
	Cases  []map[string]any `json:"cases"`
	kind   string
	name   string
	corpus bool
}

type parityResult struct {
	Ok     bool     `json:"ok"`
	Value  any      `json:"value"`
	Errors []string `json:"errors"`
}

type paritySpec struct {
	path string
	res  CompileResult
}

// parityBackend runs all units; unsupported units have a nil entry.
type parityBackend struct {
	name string
	run  func(t *testing.T, specs []paritySpec, units []parityUnit) [][]parityResult
}

var parityBackends = []parityBackend{
	{"alir_albc", runParityALIR},
	{"ts", func(t *testing.T, specs []paritySpec, units []parityUnit) [][]parityResult {
		return runParityNode(t, "ts", specs, units, func(i int, s paritySpec) map[string][]byte {
			return map[string][]byte{fmt.Sprintf("s%d.ts", i): []byte(EmitTypeScript(s.res.Ast, s.path))}
		})
	}},
	{"skill", func(t *testing.T, specs []paritySpec, units []parityUnit) [][]parityResult {
		return runParityNode(t, "skill", specs, units, func(i int, s paritySpec) map[string][]byte {
			bundle, err := EmitSkillBundle(s.res, readParityFile(t, s.path))
			if err != nil {
				t.Fatalf("%s: %v", s.path, err)
			}
			return map[string][]byte{fmt.Sprintf("s%d.guard.mjs", i): []byte(bundle.GuardMJS)}
		})
	}},
	{"wasm", func(t *testing.T, specs []paritySpec, units []parityUnit) [][]parityResult {
		return runParityNode(t, "wasm", specs, units, func(i int, s paritySpec) map[string][]byte {
			bin, err := EmitWasmBinary(s.res.Ast)
			if err != nil {
				t.Fatalf("%s: %v", s.path, err)
			}
			file := fmt.Sprintf("s%d.wasm", i)
			return map[string][]byte{file: bin, file + ".mjs": []byte(EmitWasmMJS(BuildWasmAbiManifest(s.res.Ast, bin, s.path, file)))}
		})
	}},
	{"python", runParityPython},
	{"go", runParityGo},
	{"rust", runParityRust},
}

func TestEveryBackendCompilesAndMatchesVM(t *testing.T) {
	specs := loadParitySpecs(t)
	units := buildParityUnits(t, specs)
	want := parityWant(t, specs, units)
	for i, u := range units {
		passed := 0
		for _, r := range want[i] {
			if r.Ok {
				passed++
			}
		}
		// Inputs that always pass or always fail cannot distinguish behavior.
		if u.corpus && (passed == 0 || passed == len(u.Cases)) {
			t.Fatalf("corpus unit %s: %d of %d cases pass; the random inputs no longer exercise it", u.name, passed, len(u.Cases))
		}
	}
	if missing := unusedOperators(specs); len(missing) > 0 {
		t.Errorf("no spec uses these operators, add them to corpus.alang: %v", missing)
	}
	for _, b := range parityBackends {
		t.Run(b.name, func(t *testing.T) {
			t.Parallel()
			got := b.run(t, specs, units)
			compared := 0
			for i, u := range units {
				if got[i] == nil {
					continue
				}
				bad := 0
				for j, c := range u.Cases {
					compared++
					w, g := parityKey(t, b.name, want[i][j]), parityKey(t, b.name, got[i][j])
					if w == g {
						continue
					}
					if bad++; bad <= 3 {
						in, _ := json.Marshal(c)
						t.Errorf("%s %s\n  input %s\n  vm    %s\n  got   %s", filepath.Base(specs[u.Spec].path), u.Fn, in, w, g)
					}
				}
				if bad > 3 {
					t.Errorf("%s %s: %d of %d cases differ", filepath.Base(specs[u.Spec].path), u.Fn, bad, len(u.Cases))
				}
			}
			if compared == 0 {
				t.Fatal("nothing was compared")
			}
			t.Logf("%d cases compared", compared)
		})
	}
}

// parityCase is a single explicit input case.
type parityCase struct {
	name, kind, unit string
	input            map[string]any
}

func parityText(s string) map[string]any { return map[string]any{"s": s} }

// TestBackendsMatchVMOnEdgeInputs covers previously fixed VM parity edge cases and runs every Unicode code point through trim, upper, and lower.
func TestBackendsMatchVMOnEdgeInputs(t *testing.T) {
	cases := []parityCase{
		{"trim U+FEFF", "transform", "text", parityText("\ufeffa")},
		{"trim U+0085", "transform", "text", parityText("\u0085a")},
		{"trim U+001C", "transform", "text", parityText("\x1ca")},
		{"upper ß", "transform", "text", parityText("ß")},
		{"upper ᾳ", "transform", "text", parityText("ᾳ")},
		{"lower İ", "transform", "text", parityText("İ")},
		{"lower final sigma", "transform", "text", parityText("ΑΣ")},
		{"decimal with too many digits", "rule", "price", map[string]any{"amount": 5.004}},
		{"decimal below the limit with too many digits", "rule", "price", map[string]any{"amount": 4.996}},
		{"decimal with floating-point noise", "rule", "price", map[string]any{"amount": 0.1 + 0.2}},
		{"date before a fixed date", "rule", "deadline", map[string]any{"day": "2026-01-01"}},
		{"date equal to a fixed date", "rule", "deadline", map[string]any{"day": "2026-12-31"}},
		{"date after a fixed date", "rule", "deadline", map[string]any{"day": "2027-01-01"}},
		{"date with spaces around it", "rule", "period", map[string]any{"from": " 2026-01-01", "to": "2026-02-01"}},
		{"date in year 0", "rule", "period", map[string]any{"from": "0000-01-01", "to": "2026-02-01"}},
		{"first and last proven date", "rule", "period", map[string]any{"from": "2000-01-01", "to": "2099-12-31"}},
		{"date before 2000", "rule", "period", map[string]any{"from": "1999-12-31", "to": "2026-02-01"}},
		{"first and last date", "rule", "period", map[string]any{"from": "0001-01-01", "to": "9999-12-31"}},
		{"product of a proven date range", "rule", "span", map[string]any{"from": "2000-01-01", "to": "2099-12-31"}},
		{"product that overflows 64 bits", "rule", "span", map[string]any{"from": "0001-01-01", "to": "9999-12-31"}},
		{"dates in year 99", "rule", "period", map[string]any{"from": "0099-01-02", "to": "0099-01-01"}},
	}
	opinion := func(ancestry any) map[string]any {
		return map[string]any{"b": int64(800000), "d": int64(100000), "u": int64(100000), "a": int64(500000), "ancestry": ancestry}
	}
	for _, pair := range [][2]uint64{{1, 1}, {1, 2}, {3, 2}, {2, 0}, {0, 1}, {0, 0}, {1 << 40, 1 << 40}, {1 << 40, 1 << 41}} {
		cases = append(cases, parityCase{fmt.Sprintf("evidence from %#x and %#x", pair[0], pair[1]), "transform", "fuse",
			map[string]any{"left": opinion(pair[0]), "right": opinion(pair[1])}})
	}
	var solid []string
	var chunk strings.Builder
	flush := func() {
		if chunk.Len() > 0 {
			cases = append(cases, parityCase{fmt.Sprintf("casing, characters up to %+q", solid[len(solid)-1]), "transform", "casing", parityText(chunk.String())})
			chunk.Reset()
		}
	}
	for c := rune(0); c <= unicode.MaxRune; c++ {
		if !utf8.ValidRune(c) {
			continue
		}
		s := string(c)
		if strings.TrimSpace(s) == "" { // Test each whitespace character individually; batch the rest.
			cases = append(cases, parityCase{fmt.Sprintf("trim %+q", s), "transform", "text", parityText(s + "a" + s)})
		} else {
			solid = append(solid, s)
		}
		chunk.WriteRune(c)
		if c%4096 == 4095 {
			flush()
		}
	}
	flush()
	for part := range slices.Chunk(solid, 1024) {
		cases = append(cases, parityCase{fmt.Sprintf("trim, characters from %+q", part[0]), "rule", "solid", map[string]any{"chars": part}})
	}

	for name, differs := range parityDiffs(t, cases) {
		t.Errorf("%s: %v differ from the VM", name, differs)
	}
}

// Decimals may also be passed as strings. Go and Rust input structs accept floats only and are excluded.
func TestDecimalStringsMatchVM(t *testing.T) {
	var cases []parityCase
	for _, s := range []string{
		"4.99", "5.00", "5.000", "5.01", "5.004", "5.0040", "05.00", "5", "-0.00", "-0.01",
		"", " 5.00", "5.00 ", "5.", ".5", "1e0", "+1", "1,000.00", "0x1",
		"92233720368547758.08", "184467440737095516.16", "18446744073709551616", // Exceeds 64 bits; must not wrap around to 0.
	} {
		cases = append(cases, parityCase{strconv.Quote(s), "rule", "price", map[string]any{"amount": s}})
	}
	for name, differs := range parityDiffs(t, cases, "go", "rust") {
		t.Errorf("%s: %v differ from the VM", name, differs)
	}
}

// parityDiffs runs the given inputs in each backend and returns languages that disagree with the VM.
func parityDiffs(t *testing.T, cases []parityCase, skip ...string) map[string][]string {
	t.Helper()
	path := filepath.Join("testdata", "backend_parity", "edge_inputs.alang")
	specs := []paritySpec{{path: path, res: compileParity(t, path)}}
	units := make([]parityUnit, len(cases))
	for i, c := range cases {
		units[i] = newParityUnit(0, c.kind, c.unit)
		units[i].Cases = []map[string]any{c.input}
	}
	want := parityWant(t, specs, units)
	differs := map[string][]string{}
	for _, b := range parityBackends {
		if slices.Contains(skip, b.name) {
			continue
		}
		t.Run(b.name, func(t *testing.T) {
			got := b.run(t, specs, units)
			for i, c := range cases {
				if got[i] != nil && parityKey(t, b.name, got[i][0]) != parityKey(t, b.name, want[i][0]) {
					differs[c.name] = append(differs[c.name], b.name)
				}
			}
		})
	}
	return differs
}

// parityKey normalizes results into a comparable string, stripping irrelevant differences:
//   - VM errors include descriptions ("E_X: note"); compare only codes.
//   - Decimals compare to at most 6 fractional digits to ignore float noise.
//   - When ancestry is unset, Rust emits 0 while other languages omit it.
//   - WASM returns only pass/fail and numeric outputs, without error codes or ancestry.
func parityKey(t *testing.T, backend string, r parityResult) string {
	t.Helper()
	out := map[string]any{"ok": r.Ok}
	if r.Ok {
		out["value"] = tidyParityValue(r.Value, backend == "wasm")
	} else if backend != "wasm" {
		var codes []string
		for _, e := range r.Errors {
			code, _, _ := strings.Cut(e, ": ")
			codes = append(codes, code)
		}
		out["errors"] = codes
	}
	raw, err := json.Marshal(out)
	if err != nil {
		t.Fatal(err)
	}
	return string(raw)
}

func tidyParityValue(v any, dropAncestry bool) any {
	switch x := v.(type) {
	case float64:
		return strconv.FormatFloat(x, 'f', 6, 64)
	case []any:
		out := make([]any, len(x))
		for i := range x {
			out[i] = tidyParityValue(x[i], dropAncestry)
		}
		return out
	case map[string]any:
		out := make(map[string]any, len(x))
		for k, e := range x {
			if k == "ancestry" && (dropAncestry || e == float64(0)) {
				continue
			}
			out[k] = tidyParityValue(e, dropAncestry)
		}
		return out
	}
	return v
}

// ---------- Backends ----------

func runParityALIR(t *testing.T, specs []paritySpec, units []parityUnit) [][]parityResult {
	progs := make([]*AlirProgram, len(specs))
	for i, s := range specs {
		progs[i] = roundTripALIR(t, s)
	}
	got := make([][]parityResult, len(units))
	for i, u := range units {
		bc, err := CompileBytecodeFromALIR(progs[u.Spec], AlirToAst(progs[u.Spec]), u.name)
		if err != nil {
			t.Fatalf("%s %s: %v", specs[u.Spec].path, u.name, err)
		}
		for _, c := range u.Cases {
			if u.kind == "transform" {
				r := ExecBytecodeTransform(bc, c)
				got[i] = append(got[i], normParity(t, r.Ok, r.Value, r.Errors))
			} else {
				r := ExecBytecodeRule(bc, c)
				got[i] = append(got[i], normParity(t, r.Ok, nil, r.Errors))
			}
		}
	}
	return got
}

func runParityNode(t *testing.T, target string, specs []paritySpec, units []parityUnit, files func(i int, s paritySpec) map[string][]byte) [][]parityResult {
	node := parityTool(t, "node")
	dir := parityDir(t, units, "run.mjs")
	for i, s := range specs {
		for name, body := range files(i, s) {
			writeParity(t, dir, name, body)
		}
	}
	runParity(t, dir, node, "--no-warnings", "run.mjs", target, strconv.Itoa(len(specs)))
	return readParity(t, dir, units)
}

func runParityPython(t *testing.T, specs []paritySpec, units []parityUnit) [][]parityResult {
	python := parityTool(t, "python3", "python")
	dir := parityDir(t, units, "run.py")
	for i, s := range specs {
		writeParity(t, dir, fmt.Sprintf("s%d.py", i), []byte(EmitPython(s.res.Ast, s.path)))
	}
	runParity(t, dir, python, "run.py", strconv.Itoa(len(specs)))
	return readParity(t, dir, units)
}

func runParityGo(t *testing.T, specs []paritySpec, units []parityUnit) [][]parityResult {
	goBin := parityTool(t, "go")
	dir := parityDir(t, units, "main.go.txt")
	var imports, table strings.Builder
	used := map[int]bool{}
	for _, u := range units {
		fn := "Check"
		if u.kind == "transform" {
			fn = "Transform"
		}
		fmt.Fprintf(&table, "\trun(s%d.%s%s),\n", u.Spec, fn, pascal(u.name))
		used[u.Spec] = true
	}
	for i, s := range specs {
		pkg := fmt.Sprintf("s%d", i)
		writeParity(t, dir, pkg+"/s.go", []byte(EmitGo(s.res.Ast, s.path, pkg)))
		if !used[i] {
			pkg = "_" // Still compile even when no units are compared.
		}
		fmt.Fprintf(&imports, "\t%s \"parity/s%d\"\n", pkg, i)
	}
	fillParity(t, dir, "main.go.txt", "main.go", "//IMPORTS//\n", imports.String(), "//UNITS//\n", table.String())
	writeParity(t, dir, "go.mod", []byte("module parity\n\ngo 1.24\n"))
	runParity(t, dir, goBin, "run", "-buildvcs=false", ".")
	return readParity(t, dir, units)
}

func runParityRust(t *testing.T, specs []paritySpec, units []parityUnit) [][]parityResult {
	rustc := parityTool(t, "rustc")
	dir := parityDir(t, units, "main.rs.txt")
	var mods, wire, table strings.Builder
	for i, s := range specs {
		code := EmitRust(s.res.Ast, s.path)
		writeParity(t, dir, fmt.Sprintf("s%d.rs", i), []byte(code))
		fmt.Fprintf(&mods, "mod s%d;\n", i)
		wire.WriteString(rustWireImpls(fmt.Sprintf("s%d", i), code))
	}
	for _, u := range units {
		fmt.Fprintf(&table, "        |j| s%d::%s(&Wire::read(j)).show(),\n", u.Spec, u.Fn)
	}
	fillParity(t, dir, "main.rs.txt", "main.rs", "//MODS//\n", mods.String(), "//WIRE//\n", wire.String(), "//UNITS//\n", table.String())
	runParity(t, dir, rustc, "--edition=2021", "-D", "warnings", "main.rs", "-o", "parity.exe")
	runParity(t, dir, filepath.Join(dir, "parity.exe"))
	return readParity(t, dir, units)
}

// ---------- Specs and data ----------

// loadParitySpecs collects the operator corpus and every valid spec in the repository.
func loadParitySpecs(t *testing.T) []paritySpec {
	t.Helper()
	root := filepath.Join("..", "..", "..")
	paths := []string{filepath.Join("testdata", "backend_parity", "corpus.alang")}
	for _, pattern := range []string{"examples/*.alang", "bench/*.alang", "specs/*.alang", "docs/benchmarks/specs/*.alang"} {
		found, err := filepath.Glob(filepath.Join(root, filepath.FromSlash(pattern)))
		if err != nil || len(found) == 0 {
			t.Fatalf("no specs match %s: %v", pattern, err)
		}
		paths = append(paths, found...)
	}
	var specs []paritySpec
	for _, p := range paths {
		if strings.HasPrefix(filepath.Base(p), "bad_") {
			continue // Intentionally invalid example.
		}
		specs = append(specs, paritySpec{path: p, res: compileParity(t, p)})
	}
	return specs
}

func compileParity(t *testing.T, path string) CompileResult {
	t.Helper()
	res := Compile(readParityFile(t, path), CompileOptions{SourceName: filepath.Base(path), BaseDir: filepath.Dir(path)})
	if !res.Ok {
		t.Fatalf("%s: %+v", path, res.Diagnostics)
	}
	return res
}

// readParityFile normalizes line endings so random test data stays identical on Windows and Linux.
func readParityFile(t *testing.T, path string) string {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return strings.ReplaceAll(string(raw), "\r\n", "\n")
}

func newParityUnit(spec int, kind, name string) parityUnit {
	prefix := "check_"
	if kind == "transform" {
		prefix = "transform_"
	}
	return parityUnit{Spec: spec, Fn: prefix + sanitizeCodeIdent(name), kind: kind, name: name}
}

// unusedOperators lists operators not exercised by any spec so new operators are not missed.
func unusedOperators(specs []paritySpec) []string {
	used := map[string]bool{}
	var walk func(e *Expr)
	walk = func(e *Expr) {
		if e.Kind == ExprCall {
			used[e.Op] = true
		}
		for _, a := range e.Args {
			walk(a)
		}
	}
	clauses := func(list []RequireClause) {
		for _, c := range list {
			walk(c.Expr)
		}
	}
	for _, s := range specs {
		for _, r := range s.res.Ast.Rules {
			clauses(r.Requires)
		}
		for _, m := range s.res.Ast.Memories {
			clauses(m.Invariants)
		}
		for _, tr := range s.res.Ast.Transforms {
			clauses(tr.Requires)
			clauses(tr.Ensures)
			for _, e := range tr.Emits {
				walk(e.Expr)
			}
		}
	}
	var missing []string
	for op := range sexprOpToAlir {
		if !used[op] {
			missing = append(missing, op)
		}
	}
	slices.Sort(missing)
	return missing
}

func buildParityUnits(t *testing.T, specs []paritySpec) []parityUnit {
	t.Helper()
	var units []parityUnit
	for i, s := range specs {
		src := readParityFile(t, s.path)
		n := paritySpecCases
		if i == 0 {
			n = parityCorpusCases
		}
		add := func(kind, name string, inputs []ResolvedField) {
			g := newParityGen(name, src)
			u := newParityUnit(i, kind, name)
			u.corpus = i == 0
			for range n {
				u.Cases = append(u.Cases, g.input(inputs))
			}
			units = append(units, u)
		}
		for _, r := range s.res.Ast.Rules {
			add("rule", r.Name, r.Resolved)
		}
		for _, m := range s.res.Ast.Memories {
			add("memory", m.Name, m.Resolved)
		}
		for _, tr := range s.res.Ast.Transforms {
			add("transform", tr.Name, tr.ResolvedInputs)
		}
	}
	return units
}

// parityWant computes the built-in VM reference result for other backends.
func parityWant(t *testing.T, specs []paritySpec, units []parityUnit) [][]parityResult {
	t.Helper()
	want := make([][]parityResult, len(units))
	for i, u := range units {
		ast := specs[u.Spec].res.Ast
		for _, c := range u.Cases {
			switch u.kind {
			case "rule":
				r := EvalRuleVM(ast, u.name, c)
				want[i] = append(want[i], normParity(t, r.Ok, nil, r.Errors))
			case "memory":
				r := EvalMemoryVM(ast, u.name, c)
				want[i] = append(want[i], normParity(t, r.Ok, nil, r.Errors))
			default:
				r := EvalTransformVM(ast, u.name, c)
				want[i] = append(want[i], normParity(t, r.Ok, r.Value, r.Errors))
			}
		}
	}
	return want
}

func roundTripALIR(t *testing.T, s paritySpec) *AlirProgram {
	t.Helper()
	prog, err := CompileToALIR(s.res.Ast)
	if err != nil {
		t.Fatalf("%s: %v", s.path, err)
	}
	_, parsed, diags := ParseALIR(FormatALIR(prog))
	if HasError(diags) {
		t.Fatalf("%s: %+v", s.path, diags)
	}
	raw, _, err := EncodeALBC(parsed)
	if err != nil {
		t.Fatalf("%s: %v", s.path, err)
	}
	decoded, _, err := DecodeALBC(raw)
	if err != nil {
		t.Fatalf("%s: %v", s.path, err)
	}
	return decoded
}

// normParity round-trips through JSON to normalize numeric types and field order across languages.
func normParity(t *testing.T, ok bool, value any, errs []string) parityResult {
	t.Helper()
	r := parityResult{Ok: ok, Errors: errs}
	if ok && value != nil {
		raw, err := json.Marshal(value)
		if err != nil {
			t.Fatal(err)
		}
		if err := json.Unmarshal(raw, &r.Value); err != nil {
			t.Fatal(err)
		}
	}
	return r
}

// ---------- Tool runners ----------

// findTool locates a working executable and returns "" if unavailable.
// On Windows, python3 may be a Microsoft Store alias, so probe it by running it.
func findTool(names ...string) string {
	for _, name := range names {
		arg := "--version"
		if name == "go" {
			arg = "version"
		}
		if p, err := exec.LookPath(name); err == nil {
			ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
			err = exec.CommandContext(ctx, p, arg).Run()
			cancel()
			if err == nil {
				return p
			}
		}
	}
	return ""
}

// parityTool skips locally if a tool is missing, but fails on CI so a backend cannot silently stop being tested.
func parityTool(t *testing.T, names ...string) string {
	t.Helper()
	if p := findTool(names...); p != "" {
		return p
	}
	if os.Getenv("CI") != "" {
		t.Fatalf("%s is required in CI", strings.Join(names, " or "))
	}
	t.Skipf("%s not installed", strings.Join(names, " or "))
	return ""
}

func parityDir(t *testing.T, units []parityUnit, driver string) string {
	t.Helper()
	dir := t.TempDir()
	cases, err := json.Marshal(units)
	if err != nil {
		t.Fatal(err)
	}
	writeParity(t, dir, "cases.json", cases)
	writeParity(t, dir, driver, []byte(readParityFile(t, filepath.Join("testdata", "backend_parity", driver))))
	return dir
}

// fillParity replaces //MARKER// placeholders in the template.
func fillParity(t *testing.T, dir, tmpl, name string, pairs ...string) {
	t.Helper()
	writeParity(t, dir, name, []byte(strings.NewReplacer(pairs...).Replace(readParityFile(t, filepath.Join(dir, tmpl)))))
}

func writeParity(t *testing.T, dir, name string, body []byte) {
	t.Helper()
	p := filepath.Join(dir, filepath.FromSlash(name))
	if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(p, body, 0o644); err != nil {
		t.Fatal(err)
	}
}

func runParity(t *testing.T, dir, bin string, args ...string) {
	t.Helper()
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, bin, args...)
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		if len(out) > 6000 {
			out = out[:6000]
		}
		t.Fatalf("%s %s: %v\n%s", filepath.Base(bin), strings.Join(args, " "), err, out)
	}
}

func readParity(t *testing.T, dir string, units []parityUnit) [][]parityResult {
	t.Helper()
	var out [][]parityResult
	if err := json.Unmarshal([]byte(readParityFile(t, filepath.Join(dir, "out.json"))), &out); err != nil {
		t.Fatal(err)
	}
	if len(out) != len(units) {
		t.Fatalf("got %d units, want %d", len(out), len(units))
	}
	for i, u := range units {
		if out[i] != nil && len(out[i]) != len(u.Cases) {
			t.Fatalf("%s: got %d results, want %d", u.Fn, len(out[i]), len(u.Cases))
		}
	}
	return out
}

var (
	rustStructRe = regexp.MustCompile(`(?ms)^pub struct (\w+) \{\n(.*?)^\}`)
	rustFieldRe  = regexp.MustCompile(`(?m)^    pub ((?:r#)?\w+): (.+),$`)
	rustPathRe   = regexp.MustCompile(`::std::\w+::`)
	rustWordRe   = regexp.MustCompile(`\w+`)
)

// rustWireImpls inspects generated structs and adds JSON serialization; flow structs use Map and are excluded.
func rustWireImpls(mod, code string) string {
	type field struct{ name, ty string }
	structs := map[string][]field{}
	var order []string
	for _, m := range rustStructRe.FindAllStringSubmatch(code, -1) {
		order = append(order, m[1])
		for _, f := range rustFieldRe.FindAllStringSubmatch(m[2], -1) {
			structs[m[1]] = append(structs[m[1]], field{f[1], rustPathRe.ReplaceAllString(f[2], "")})
		}
	}
	basic := map[string]bool{"i64": true, "u64": true, "f64": true, "bool": true, "String": true, "Vec": true, "Option": true}
	for changed := true; changed; {
		changed = false
		for name, fields := range structs {
			for _, f := range fields {
				for _, w := range rustWordRe.FindAllString(f.ty, -1) {
					if _, ok := structs[w]; !ok && !basic[w] {
						delete(structs, name)
						changed = true
					}
				}
			}
		}
	}
	var sb strings.Builder
	for _, name := range order {
		fields, ok := structs[name]
		if !ok {
			continue
		}
		parts := make([]string, len(fields))
		for i, f := range fields {
			parts[i] = fmt.Sprintf("%q: %s", strings.TrimPrefix(f.name, "r#"), f.name)
		}
		fmt.Fprintf(&sb, "wire!(%s::%s { %s });\n", mod, name, strings.Join(parts, ", "))
	}
	return sb.String()
}

// ---------- Random inputs ----------

// parityGen generates typed inputs, biasing toward literals from the spec to hit boundary conditions.
// Fixed seed ensures deterministic runs.
type parityGen struct {
	r     *rand.Rand
	nums  []float64
	strs  []string
	dates []time.Time
	dirty bool // Whether this sample injects an out-of-range value.
}

var (
	parityNumRe = regexp.MustCompile(`-?\d+(?:\.\d+)?`)
	parityStrRe = regexp.MustCompile(`"([^"\\]*)"`)
	parityOdd   = []string{"", " ", " a ", "\t€\n", "\u3000€Ω", "\u00a0ab", "😀", "😀😀", "é", "É", "e\u0301", "ſ", "a\u200b", "\"\\", "AB", "ab ",
		"\ufeffab", "\u0085ab", "\x1cab", "ß", "ŉ", "ᾳ", "İ", "ΑΣ"}
)

func newParityGen(name, src string) *parityGen {
	seed := int64(len(src))
	for _, c := range name {
		seed = seed*31 + int64(c)
	}
	g := &parityGen{r: rand.New(rand.NewSource(seed))}
	for _, m := range parityStrRe.FindAllStringSubmatch(src, -1) {
		if d, err := time.Parse("2006-01-02", m[1]); err == nil {
			g.dates = append(g.dates, d)
		} else {
			g.strs = append(g.strs, m[1])
		}
	}
	for _, m := range parityNumRe.FindAllString(parityStrRe.ReplaceAllString(src, ""), -1) {
		if v, err := strconv.ParseFloat(m, 64); err == nil {
			g.nums = append(g.nums, v)
		}
	}
	g.strs = append(g.strs, parityOdd...)
	g.dates = append(g.dates, time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC), time.Date(2024, 2, 29, 0, 0, 0, 0, time.UTC),
		time.Date(1970, 1, 1, 0, 0, 0, 0, time.UTC), time.Date(99, 12, 31, 0, 0, 0, 0, time.UTC), time.Date(9999, 9, 1, 0, 0, 0, 0, time.UTC))
	return g
}

func (g *parityGen) input(fields []ResolvedField) map[string]any {
	g.dirty = g.r.Intn(4) == 0
	return g.record(fields)
}

func (g *parityGen) record(fields []ResolvedField) map[string]any {
	out := make(map[string]any, len(fields))
	for _, f := range fields {
		out[f.Name] = g.value(f.Ty)
	}
	return out
}

func (g *parityGen) spoil() bool { return g.dirty && g.r.Intn(6) == 0 }

func (g *parityGen) value(ty RType) any {
	switch ty.Kind {
	case TyInt:
		return g.integer(ty.Min, ty.Max, 1)
	case TyDecimal:
		unit := math.Pow10(ty.Scale)
		v := float64(g.integer(ty.Min, ty.Max, unit)) / unit
		if g.spoil() {
			return v + 0.5/unit // Exceeds declared decimal scale.
		}
		if g.r.Intn(8) == 0 {
			return math.Nextafter(v, math.Inf(1)) // Floating-point noise like 0.1+0.2.
		}
		return v
	case TyBool:
		return g.r.Intn(2) == 0
	case TyEnum:
		if g.spoil() {
			return "no_such_value"
		}
		return ty.Values[g.r.Intn(len(ty.Values))]
	case TyDate:
		if g.spoil() {
			return []string{"2026-02-30", "2026-1-1", "0000-01-01", "20260101", " 2026-01-01"}[g.r.Intn(5)]
		}
		return g.dates[g.r.Intn(len(g.dates))].AddDate(0, 0, g.r.Intn(5)*g.r.Intn(120)-120).Format("2006-01-02")
	case TyStr:
		return g.text(ty)
	case TyRecord:
		return g.record(ty.Fields)
	case TyVec:
		n := ty.Min + g.r.Int63n(min(ty.Max-ty.Min, 8)+1)
		if g.spoil() && ty.Max < 64 {
			n = ty.Max + 1
		}
		out := make([]any, n)
		for i := range out {
			out[i] = g.value(*ty.Elem)
		}
		return out
	case TyOpinion:
		b := g.r.Int63n(OpinionScale + 1)
		d := g.r.Int63n(OpinionScale - b + 1)
		u := OpinionScale - b - d
		if g.spoil() {
			u++
		}
		return map[string]any{"b": b, "d": d, "u": u, "a": g.r.Int63n(OpinionScale + 1), "ancestry": uint64(g.r.Intn(16))}
	}
	panic("unsupported input type " + string(ty.Kind))
}

// integer returns an integer in [lo, hi]; unit is the decimal scale factor.
func (g *parityGen) integer(lo, hi int64, unit float64) int64 {
	lo, hi = max(lo, -parityMaxSafeInt+1), min(hi, parityMaxSafeInt-1)
	if g.spoil() {
		return []int64{lo - 1, hi + 1}[g.r.Intn(2)]
	}
	switch g.r.Intn(4) {
	case 0:
		return []int64{lo, hi}[g.r.Intn(2)]
	case 1, 2:
		if len(g.nums) > 0 {
			near := math.Round(g.nums[g.r.Intn(len(g.nums))]*unit) + float64(g.r.Intn(3)-1)
			if near >= float64(lo) && near <= float64(hi) {
				return int64(near)
			}
		}
	}
	return lo + g.r.Int63n(hi-lo+1)
}

func (g *parityGen) text(ty RType) string {
	fits := func(s string) bool { n := int64(utf8.RuneCountInString(s)); return n >= ty.Min && n <= ty.Max }
	if g.spoil() {
		return strings.Repeat("€", int(min(ty.Max, 200))+1)
	}
	pool := slices.DeleteFunc(slices.Clone(g.strs), func(s string) bool { return !fits(s) })
	if len(pool) > 0 && g.r.Intn(5) != 0 {
		return pool[g.r.Intn(len(pool))]
	}
	letters := []rune("abcXYZ019 _-€Ωé😀")
	out := make([]rune, ty.Min+g.r.Int63n(min(ty.Max-ty.Min, 12)+1))
	for i := range out {
		out[i] = letters[g.r.Intn(len(letters))]
	}
	return string(out)
}
