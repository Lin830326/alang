package alang

import (
	"math"
	"sort"
	"strings"
	"time"
)

type TargetLang string

const (
	TargetTS TargetLang = "ts"
	TargetPy TargetLang = "py"
	TargetGo TargetLang = "go"
)

type CompileOptions struct {
	Z3             bool
	Strict         bool
	Emit           bool
	Target         TargetLang
	EmitTests      bool
	TestImportPath string
	SourceName     string
	GoPackage      string
}

type CompileSummary struct {
	Rules      int    `json:"rules"`
	Transforms int    `json:"transforms"`
	Flows      int    `json:"flows"`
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
	Code        string         `json:"-"`
	TestsTs     string         `json:"-"`
}

func Compile(source string, opts CompileOptions) CompileResult {
	t0 := time.Now()
	clean := strings.TrimPrefix(source, "\uFEFF")
	ast, diags := ParseProgram(clean)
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
	sourceName := opts.SourceName
	if sourceName == "" {
		sourceName = "input.alang"
	}
	var code, testsTs string
	if ok && opts.Emit {
		switch target {
		case TargetPy:
			code = EmitPython(ast, sourceName)
		case TargetGo:
			code = EmitGo(ast, sourceName, opts.GoPackage)
		default:
			code = EmitTypeScript(ast, sourceName)
		}
	}
	if ok && opts.EmitTests && target == TargetTS {
		imp := opts.TestImportPath
		if imp == "" {
			imp = "./out.ts"
		}
		testsTs = EmitTests(ast, proofs, imp)
	}

	ms := math.Round(float64(time.Since(t0).Microseconds())/10.0) / 100.0
	return CompileResult{
		Ok:        ok,
		ElapsedMs: ms,
		Summary: CompileSummary{
			Rules:      len(ast.Rules),
			Transforms: len(ast.Transforms),
			Flows:      len(ast.Flows),
			Errors:     errCnt,
			Warnings:   warnCnt,
			Z3:         z3,
		},
		Diagnostics: diags,
		Proofs:      proofs,
		Ast:         ast,
		Code:        code,
		TestsTs:     testsTs,
	}
}
