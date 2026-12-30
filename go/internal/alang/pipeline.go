package alang

import (
	"encoding/hex"
	"fmt"
	"math"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"time"
)

var reValidGoPackage = regexp.MustCompile(`^[a-z][a-z0-9_]*$`)

var goReservedKeywords = map[string]bool{
	"break": true, "case": true, "chan": true, "const": true, "continue": true,
	"default": true, "defer": true, "else": true, "fallthrough": true, "for": true,
	"func": true, "go": true, "goto": true, "if": true, "import": true,
	"interface": true, "map": true, "package": true, "range": true, "return": true,
	"select": true, "struct": true, "switch": true, "type": true, "var": true,
}

// ValidateGoPackageName validates that the Go package name matches ^[a-z][a-z0-9_]*$ and is not a Go reserved keyword (prevents SURF-3 code injection).
func ValidateGoPackageName(pkg string) error {
	trimmed := strings.TrimSpace(pkg)
	if trimmed == "" {
		return nil
	}
	if !reValidGoPackage.MatchString(trimmed) || goReservedKeywords[trimmed] {
		return fmt.Errorf("invalid Go package name %q: must match ^[a-z][a-z0-9_]*$ and must not be a Go keyword", pkg)
	}
	return nil
}

// SanitizeSourceName sanitizes a source filename by stripping newlines and Unicode line separators (prevents comment-escape injection).
func SanitizeSourceName(name string) string {
	var sb strings.Builder
	sb.Grow(len(name))
	for _, r := range name {
		switch r {
		case '\r', '\n', '\t', '\u2028', '\u2029', 0:
			sb.WriteByte(' ')
		default:
			if r >= 0x20 && r != 0x7f {
				sb.WriteRune(r)
			}
		}
	}
	cleaned := strings.TrimSpace(sb.String())
	if cleaned == "" {
		return "input.alang"
	}
	return cleaned
}

type TargetLang string

const (
	TargetTS    TargetLang = "ts"
	TargetPy    TargetLang = "py"
	TargetGo    TargetLang = "go"
	TargetRust  TargetLang = "rust"
	TargetWasm  TargetLang = "wasm"
	TargetSkill TargetLang = "skill"
	TargetALIR  TargetLang = "alir"
	TargetALBC  TargetLang = "albc"
)

type CompileOptions struct {
	Z3                 bool
	Strict             bool
	Emit               bool
	Target             TargetLang
	EmitTests          bool
	TestImportPath     string
	EmitHTTPStub       bool
	HTTPStubImportPath string
	EmitMCPStub        bool
	MCPStubImportPath  string
	SourceName         string
	GoPackage          string
	BaseDir            string
	ProjectRoot        string // R3: optional project root directory for post-merge ResolveImportsWithRoot(ast, BaseDir, ProjectRoot)
	RustSerde          bool   // C3: attach #[derive(::serde::Serialize, ::serde::Deserialize)] for Rust target
	WasmFileName       string // C3: .wasm filename referenced when emitting .abi.json / .wasm.mjs
}

type CompileSummary struct {
	Rules      int    `json:"rules"`
	Transforms int    `json:"transforms"`
	Memories   int    `json:"memories,omitempty"`
	Flows      int    `json:"flows"`
	Protocols  int    `json:"protocols,omitempty"`
	Worlds     int    `json:"worlds,omitempty"`
	Errors     int    `json:"errors"`
	Warnings   int    `json:"warnings"`
	Z3         string `json:"z3"`
}

type CompileResult struct {
	Ok          bool           `json:"ok"`
	ElapsedMs   float64        `json:"elapsed_ms"`
	Summary     CompileSummary `json:"summary"`
	Diagnostics []Diagnostic   `json:"diagnostics"`
	Proofs      []RuleProof    `json:"proofs,omitempty"`
	Ast         ProgramAst     `json:"-"`
	Code         string       `json:"-"`
	TestsTs      string       `json:"-"`
	TestsCode    string       `json:"-"`
	HTTPStubCode string       `json:"-"`
	MCPStubCode  string       `json:"-"`
	SkillBundle  *SkillBundle `json:"-"`
	AlbcBytes   []byte         `json:"-"`
	AlbcHashHex string         `json:"-"`
	WasmBytes   []byte         `json:"-"`
	WasmExports []string       `json:"wasm_exports,omitempty"`
	WasmAbiJSON string         `json:"-"`
	WasmDTS     string         `json:"-"`
	WasmMJS     string         `json:"-"`
}

func Compile(source string, opts CompileOptions) CompileResult {
	t0 := time.Now()
	clean := strings.TrimPrefix(source, "\uFEFF")
	var ast ProgramAst
	var diags []Diagnostic
	if IsALIRSource(clean) {
		ast, _, diags = ParseALIR(clean)
	} else {
		ast, diags = ParseProgram(clean)
	}
	if len(ast.Imports) > 0 {
		impBase := opts.BaseDir
		if impBase == "" && strings.TrimSpace(opts.ProjectRoot) != "" {
			impBase = strings.TrimSpace(opts.ProjectRoot)
		}
		diags = append(diags, ResolveImportsWithRoot(&ast, impBase, opts.ProjectRoot)...)
	}
	diags = append(diags, CheckProgram(&ast)...)

	z3 := "off"
	if opts.Z3 {
		z3 = "ok"
	}
	var proofs []RuleProof
	if !HasError(diags) {
		var rDiags []Diagnostic
		rDiags, z3, proofs = VerifyRules(ast, opts.Z3)
		diags = append(diags, rDiags...)
		diags = append(diags, VerifyFlows(ast)...)
	}

	sort.SliceStable(diags, func(i, j int) bool {
		if diags[i].Line != diags[j].Line {
			return diags[i].Line < diags[j].Line
		}
		return diags[i].Col < diags[j].Col
	})
	if diags == nil {
		diags = []Diagnostic{}
	}

	errCnt, warnCnt := 0, 0
	for _, d := range diags {
		if d.Severity == "error" {
			errCnt++
		} else if d.Severity == "warning" {
			warnCnt++
		}
	}
	ok := errCnt == 0 && !(opts.Strict && warnCnt > 0)

	target := opts.Target
	if target == "" {
		target = TargetTS
	}
	sourceName := SanitizeSourceName(opts.SourceName)
	if opts.SourceName == "" {
		sourceName = "input.alang"
	}
	if target == TargetGo && strings.TrimSpace(opts.GoPackage) != "" {
		if pkgErr := ValidateGoPackageName(opts.GoPackage); pkgErr != nil {
			diags = append(diags, makeDiag("E_INVALID_GO_PACKAGE", sourceName, Span{Line: 1, Col: 1}, pkgErr.Error(), "use a valid Go package name made of lowercase letters, digits, and underscores (e.g., alanggen)", "error", nil))
			errCnt++
			ok = false
		}
	}
	var code, testsTs, testsCode, httpStubCode, mcpStubCode string
	var albcBytes []byte
	var albcHashHex string
	var wasmBytes []byte
	var wasmExports []string
	var wasmAbiJSON, wasmDTS, wasmMJS string
	if ok && opts.Emit {
		switch target {
		case TargetPy:
			code = EmitPython(ast, sourceName)
		case TargetGo:
			code = EmitGo(ast, sourceName, opts.GoPackage)
		case TargetRust:
			code = EmitRustWithOptions(ast, sourceName, RustEmitOptions{Serde: opts.RustSerde})
		case TargetWasm:
			raw, err := EmitWasmBinary(ast)
			if err != nil {
				diags = append(diags, makeDiag("E_EMIT_WASM", sourceName, Span{Line: 1, Col: 1}, "WASM compilation failed: "+err.Error(), "", "error", nil))
				errCnt++
				ok = false
			} else {
				wasmBytes = raw
				wasmExports = InspectWasmExports(ast)
				for _, skipped := range InspectWasmSkippedUnits(ast) {
					diags = append(diags, makeDiag("W_WASM_UNSUPPORTED_UNIT", skipped, Span{Line: 1, Col: 1},
						fmt.Sprintf("unit %s uses non-WASM-MVP numeric types (str / enum / vec) and was skipped from .wasm export", skipped),
						"to export this unit in full, use --target ts, py, go, or rust", "warning", nil))
					warnCnt++
				}
				// R2-SURF-3: recompute strict-mode ok after adding W_WASM_UNSUPPORTED_UNIT warnings to avoid silently passing an incomplete .wasm
				if opts.Strict && warnCnt > 0 {
					ok = false
					wasmBytes = nil
					wasmExports = nil
				} else {
					wasmFile := opts.WasmFileName
					if wasmFile == "" {
						wasmFile = strings.TrimSuffix(filepath.Base(sourceName), filepath.Ext(sourceName)) + ".wasm"
					}
					manifest := BuildWasmAbiManifest(ast, wasmBytes, sourceName, wasmFile)
					if abiText, abiErr := EmitWasmAbiJSON(manifest); abiErr == nil {
						wasmAbiJSON = abiText
					}
					wasmDTS = EmitWasmDTS(manifest)
					wasmMJS = EmitWasmMJS(manifest)
				}
			}
		case TargetALIR:
			alirProg, err := CompileToALIR(ast)
			if err != nil {
				diags = append(diags, makeDiag("E_EMIT_ALIR", sourceName, Span{Line: 1, Col: 1}, "ALIR translation failed: "+err.Error(), "", "error", nil))
				errCnt++
				ok = false
			} else {
				code = FormatALIR(alirProg)
			}
		case TargetALBC:
			alirProg, err := CompileToALIR(ast)
			if err != nil {
				diags = append(diags, makeDiag("E_EMIT_ALBC", sourceName, Span{Line: 1, Col: 1}, "ALIR translation failed: "+err.Error(), "", "error", nil))
				errCnt++
				ok = false
			} else if raw, sum, err := EncodeALBC(alirProg); err != nil {
				diags = append(diags, makeDiag("E_EMIT_ALBC", sourceName, Span{Line: 1, Col: 1}, "ALBC encoding failed: "+err.Error(), "", "error", nil))
				errCnt++
				ok = false
			} else {
				albcBytes = raw
				albcHashHex = hex.EncodeToString(sum[:])
			}
		case TargetSkill:
			// EmitSkillBundle is invoked after assembling CompileResult so Proofs are fully injected into SKILL.md
		default:
			code = EmitTypeScript(ast, sourceName)
		}
	}
	if ok && opts.EmitTests {
		switch target {
		case TargetTS:
			imp := opts.TestImportPath
			if imp == "" {
				imp = "./out.ts"
			}
			testsTs = EmitTests(ast, proofs, imp)
			testsCode = testsTs
		case TargetPy:
			imp := opts.TestImportPath
			if imp == "" {
				imp = "./out.py"
			}
			testsCode = EmitPythonTests(ast, proofs, imp)
		case TargetGo:
			testsCode = EmitGoTests(ast, proofs, opts.GoPackage)
		case TargetRust:
			imp := opts.TestImportPath
			if imp == "" {
				imp = "./out.rs"
			}
			testsCode = EmitRustTests(ast, proofs, imp)
		}
	}
	if ok && (target == TargetTS || target == TargetPy || target == TargetGo) {
		if opts.EmitHTTPStub {
			httpStubCode = EmitHTTPStub(ast, target, sourceName, opts.HTTPStubImportPath, opts.GoPackage)
		}
		if opts.EmitMCPStub {
			mcpStubCode = EmitMCPStub(ast, target, sourceName, opts.MCPStubImportPath, opts.GoPackage)
		}
	}

	ms := math.Round(float64(time.Since(t0).Microseconds())/10.0) / 100.0
	res := CompileResult{
		Ok:        ok,
		ElapsedMs: ms,
		Summary: CompileSummary{
			Rules:      len(ast.Rules),
			Transforms: len(ast.Transforms),
			Memories:   len(ast.Memories),
			Flows:      len(ast.Flows),
			Protocols:  len(ast.Protocols),
			Worlds:     len(ast.Worlds),
			Errors:     errCnt,
			Warnings:   warnCnt,
			Z3:         z3,
		},
		Diagnostics: diags,
		Proofs:      proofs,
		Ast:          ast,
		Code:         code,
		TestsTs:      testsTs,
		TestsCode:    testsCode,
		HTTPStubCode: httpStubCode,
		MCPStubCode:  mcpStubCode,
		AlbcBytes:    albcBytes,
		AlbcHashHex:  albcHashHex,
		WasmBytes:    wasmBytes,
		WasmExports:  wasmExports,
		WasmAbiJSON:  wasmAbiJSON,
		WasmDTS:      wasmDTS,
		WasmMJS:      wasmMJS,
	}
	if ok && opts.Emit && target == TargetSkill {
		bundle, err := EmitSkillBundle(res, clean)
		if err != nil {
			res.Diagnostics = append(res.Diagnostics, makeDiag("E_EMIT_SKILL", sourceName, Span{Line: 1, Col: 1}, "Skill Bundle generation failed: "+err.Error(), "", "error", nil))
			res.Summary.Errors++
			res.Ok = false
		} else {
			res.SkillBundle = &bundle
			res.Code = bundle.SkillMD
			res.AlbcBytes = bundle.MemoryAlbc
			res.AlbcHashHex = bundle.AlbcHashHex
		}
	}
	return res
}

func canonicalDirCheckKey(p string) string {
	if abs, err := filepath.Abs(p); err == nil {
		p = abs
	}
	p = filepath.Clean(p)
	if resolved, err := filepath.EvalSymlinks(p); err == nil {
		p = filepath.Clean(resolved)
	}
	if runtime.GOOS == "windows" {
		return strings.ToLower(p)
	}
	return p
}

// SummarizeDirCheck aggregates directory batch check results, deduplicating imported files already present in the batch list (F4)
// so directory-level summaries do not double-count units and diagnostics loaded via (import ...).
func SummarizeDirCheck(files []string, results []CompileResult, z3 bool) CompileSummary {
	checkedSet := make(map[string]bool, len(files))
	for _, f := range files {
		checkedSet[canonicalDirCheckKey(f)] = true
	}
	z3Stat := "off"
	if z3 {
		z3Stat = "ok"
	}
	sum := CompileSummary{Z3: z3Stat}
	n := len(files)
	if len(results) < n {
		n = len(results)
	}
	for i := 0; i < n; i++ {
		baseDir := filepath.Dir(files[i])
		res := results[i]
		isCheckedImport := func(relFile string) bool {
			if relFile == "" {
				return false
			}
			cand := filepath.Join(baseDir, filepath.FromSlash(relFile))
			return checkedSet[canonicalDirCheckKey(cand)]
		}
		for _, r := range res.Ast.Rules {
			if !isCheckedImport(r.SourceFile) {
				sum.Rules++
			}
		}
		for _, tr := range res.Ast.Transforms {
			if !isCheckedImport(tr.SourceFile) {
				sum.Transforms++
			}
		}
		for _, m := range res.Ast.Memories {
			if !isCheckedImport(m.SourceFile) {
				sum.Memories++
			}
		}
		sum.Flows += len(res.Ast.Flows)
		sum.Protocols += len(res.Ast.Protocols)
		sum.Worlds += len(res.Ast.Worlds)
		for _, d := range res.Diagnostics {
			if isCheckedImport(d.File) {
				continue
			}
			if d.Severity == "error" {
				sum.Errors++
			} else if d.Severity == "warning" {
				sum.Warnings++
			}
		}
	}
	return sum
}
