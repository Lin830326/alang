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

// ValidateGoPackageName 驗證 Go 套件名稱必須符合 ^[a-z][a-z0-9_]*$ 且不得為 Go 保留字（防 SURF-3 程式碼注入）。
func ValidateGoPackageName(pkg string) error {
	trimmed := strings.TrimSpace(pkg)
	if trimmed == "" {
		return nil
	}
	if !reValidGoPackage.MatchString(trimmed) || goReservedKeywords[trimmed] {
		return fmt.Errorf("無效的 Go package 名稱 %q：必須符合 ^[a-z][a-z0-9_]*$ 且不可為 Go 關鍵字", pkg)
	}
	return nil
}

// SanitizeSourceName 淨化來源檔名，移除換行與 Unicode 行分隔字元（防註解逃逸注入）。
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
	ProjectRoot        string // R3：選配專案根目錄，供 post-merge 串接 ResolveImportsWithRoot(ast, BaseDir, ProjectRoot)
	RustSerde          bool   // C3：Rust 目標附加 #[derive(::serde::Serialize, ::serde::Deserialize)]
	WasmFileName       string // C3：寫入 .abi.json / .wasm.mjs 時參照的 .wasm 檔名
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
			diags = append(diags, makeDiag("E_INVALID_GO_PACKAGE", sourceName, Span{Line: 1, Col: 1}, pkgErr.Error(), "請使用小寫英數字與底線組成之合法 Go 套件名稱（如 alanggen）", "error", nil))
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
				diags = append(diags, makeDiag("E_EMIT_WASM", sourceName, Span{Line: 1, Col: 1}, "WASM 編譯失敗："+err.Error(), "", "error", nil))
				errCnt++
				ok = false
			} else {
				wasmBytes = raw
				wasmExports = InspectWasmExports(ast)
				for _, skipped := range InspectWasmSkippedUnits(ast) {
					diags = append(diags, makeDiag("W_WASM_UNSUPPORTED_UNIT", skipped, Span{Line: 1, Col: 1},
						fmt.Sprintf("單元 %s 含有 str / enum / vec 等非 WASM MVP 純數值型別，已略過不匯出至 .wasm", skipped),
						"若需完整匯出此單元，請改用 --target ts、py、go 或 rust", "warning", nil))
					warnCnt++
				}
				// R2-SURF-3：追加 W_WASM_UNSUPPORTED_UNIT 警告後重算嚴格模式 ok，避免靜默放行不完整 .wasm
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
				diags = append(diags, makeDiag("E_EMIT_ALIR", sourceName, Span{Line: 1, Col: 1}, "ALIR 轉譯失敗："+err.Error(), "", "error", nil))
				errCnt++
				ok = false
			} else {
				code = FormatALIR(alirProg)
			}
		case TargetALBC:
			alirProg, err := CompileToALIR(ast)
			if err != nil {
				diags = append(diags, makeDiag("E_EMIT_ALBC", sourceName, Span{Line: 1, Col: 1}, "ALIR 轉譯失敗："+err.Error(), "", "error", nil))
				errCnt++
				ok = false
			} else if raw, sum, err := EncodeALBC(alirProg); err != nil {
				diags = append(diags, makeDiag("E_EMIT_ALBC", sourceName, Span{Line: 1, Col: 1}, "ALBC 編碼失敗："+err.Error(), "", "error", nil))
				errCnt++
				ok = false
			} else {
				albcBytes = raw
				albcHashHex = hex.EncodeToString(sum[:])
			}
		case TargetSkill:
			// 於組裝完 CompileResult 後呼叫 EmitSkillBundle，確保 Proofs 完整注入 SKILL.md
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
			res.Diagnostics = append(res.Diagnostics, makeDiag("E_EMIT_SKILL", sourceName, Span{Line: 1, Col: 1}, "Skill Bundle 產出失敗："+err.Error(), "", "error", nil))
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

// SummarizeDirCheck 彙總目錄批次檢查結果，針對已在同批次檢查清單中的匯入檔案去重（F4），
// 避免目錄級 summary 重複計數被其他規格 (import ...) 載入的單元與診斷。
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
