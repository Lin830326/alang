package main

import (
	"encoding/json"
	"fmt"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"alang/internal/alang"
)

const version = "0.6.1"

func usage() {
	fmt.Fprintln(os.Stderr, `用法：
  alang check   <file_or_dir> [--z3] [--strict]
  alang build   <file_or_dir> (--out <file> | --out-dir <dir>) [--target ts|py|go] [--z3] [--strict] [--emit-tests <file> | --emit-tests-dir <dir>]
  alang explain <file.alang> [--z3] [--strict] [--out <file.md>]
  alang smt     <file.alang>
  alang mermaid <file.alang>
  alang mcp
  alang version`)
	os.Exit(2)
}

func hasFlag(args []string, flag string) bool {
	for _, a := range args {
		if a == flag {
			return true
		}
	}
	return false
}

func argVal(args []string, flag string) string {
	for i := 0; i < len(args); i++ {
		if args[i] == flag {
			if i+1 >= len(args) || strings.HasPrefix(args[i+1], "--") {
				usage()
			}
			return args[i+1]
		}
	}
	return ""
}

func hasSpecExt(name string) bool {
	return strings.HasSuffix(name, ".alang") || strings.HasSuffix(name, ".al")
}

func trimSpecExt(name string) string {
	if strings.HasSuffix(name, ".alang") {
		return strings.TrimSuffix(name, ".alang")
	}
	return strings.TrimSuffix(name, ".al")
}

func collectAlFiles(targetPath string) (bool, []string, error) {
	info, err := os.Stat(targetPath)
	if err != nil {
		return false, nil, err
	}
	if !info.IsDir() {
		return false, []string{targetPath}, nil
	}
	var files []string
	err = filepath.WalkDir(targetPath, func(p string, d fs.DirEntry, wErr error) error {
		if wErr != nil {
			return wErr
		}
		if !d.IsDir() && hasSpecExt(d.Name()) {
			files = append(files, p)
		}
		return nil
	})
	if err != nil {
		return true, nil, err
	}
	sort.Strings(files)
	return true, files, nil
}

func relImport(fromFile, toFile string) string {
	absFrom, _ := filepath.Abs(fromFile)
	absTo, _ := filepath.Abs(toFile)
	rel, err := filepath.Rel(filepath.Dir(absFrom), absTo)
	if err != nil {
		return "./" + filepath.Base(toFile)
	}
	rel = filepath.ToSlash(rel)
	if !strings.HasPrefix(rel, ".") {
		rel = "./" + rel
	}
	return rel
}

func printJSON(v any) {
	enc := json.NewEncoder(os.Stdout)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	_ = enc.Encode(v)
}

func singleReport(file string, res alang.CompileResult, z3 bool, extra map[string]any) map[string]any {
	m := map[string]any{
		"ok":          res.Ok,
		"file":        filepath.ToSlash(file),
		"elapsed_ms":  res.ElapsedMs,
		"summary":     res.Summary,
		"diagnostics": res.Diagnostics,
	}
	if z3 && res.Ok && len(res.Proofs) > 0 {
		m["proofs"] = res.Proofs
	}
	for k, v := range extra {
		m[k] = v
	}
	return m
}

func targetExt(t alang.TargetLang) string {
	switch t {
	case alang.TargetPy:
		return ".py"
	case alang.TargetGo:
		return ".go"
	default:
		return ".ts"
	}
}

func main() {
	args := os.Args[1:]
	if len(args) < 1 {
		usage()
	}
	cmd := args[0]
	if cmd == "version" || cmd == "--version" || cmd == "-v" {
		fmt.Println("alang " + version)
		return
	}
	if cmd == "mcp" {
		if err := alang.ServeMCP(os.Stdin, os.Stdout, version); err != nil {
			fmt.Fprintln(os.Stderr, "alang mcp error:", err)
			os.Exit(1)
		}
		return
	}
	if len(args) < 2 {
		usage()
	}
	targetPath := args[1]

	z3 := hasFlag(args, "--z3")
	strict := hasFlag(args, "--strict")
	targetArg := argVal(args, "--target")
	if targetArg == "" {
		targetArg = "ts"
	}
	if targetArg != "ts" && targetArg != "py" && targetArg != "go" {
		usage()
	}
	target := alang.TargetLang(targetArg)

	isDir, files, err := collectAlFiles(targetPath)
	if err != nil {
		printJSON(map[string]any{"ok": false, "error": "cannot_read_path", "path": targetPath, "message": err.Error()})
		os.Exit(2)
	}
	if isDir && len(files) == 0 {
		printJSON(map[string]any{"ok": false, "error": "no_al_files", "dir": targetPath})
		os.Exit(2)
	}

	switch cmd {
	case "check":
		if !isDir {
			src, err := os.ReadFile(files[0])
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": files[0], "message": err.Error()})
				os.Exit(2)
			}
			res := alang.Compile(string(src), alang.CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(files[0])})
			printJSON(singleReport(files[0], res, z3, nil))
			if !res.Ok {
				os.Exit(1)
			}
			return
		}
		var results []map[string]any
		allOk := true
		var sumRules, sumTr, sumFlows, sumErr, sumWarn int
		var totalMs float64
		for _, f := range files {
			src, err := os.ReadFile(f)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": f, "message": err.Error()})
				os.Exit(2)
			}
			res := alang.Compile(string(src), alang.CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(f)})
			if !res.Ok {
				allOk = false
			}
			totalMs += res.ElapsedMs
			sumRules += res.Summary.Rules
			sumTr += res.Summary.Transforms
			sumFlows += res.Summary.Flows
			sumErr += res.Summary.Errors
			sumWarn += res.Summary.Warnings
			results = append(results, singleReport(f, res, z3, nil))
		}
		z3Stat := "off"
		if z3 {
			z3Stat = "ok"
		}
		printJSON(map[string]any{
			"ok":               allOk,
			"dir":              filepath.ToSlash(targetPath),
			"strict":           strict,
			"files_checked":    len(results),
			"total_elapsed_ms": math.Round(totalMs*100) / 100,
			"summary": alang.CompileSummary{
				Rules: sumRules, Transforms: sumTr, Flows: sumFlows, Errors: sumErr, Warnings: sumWarn, Z3: z3Stat,
			},
			"results": results,
		})
		if !allOk {
			os.Exit(1)
		}

	case "build":
		outFile := argVal(args, "--out")
		outDir := argVal(args, "--out-dir")
		emitTestsFile := argVal(args, "--emit-tests")
		emitTestsDir := argVal(args, "--emit-tests-dir")
		goPkg := argVal(args, "--go-pkg")
		if (emitTestsFile != "" || emitTestsDir != "") && target != alang.TargetTS {
			printJSON(map[string]any{"ok": false, "error": "emit_tests_ts_only", "message": "--emit-tests 目前只支援 --target ts"})
			os.Exit(2)
		}
		ext := targetExt(target)

		if !isDir {
			if outFile == "" && outDir == "" {
				usage()
			}
			f := files[0]
			dest := outFile
			if dest == "" {
				dest = filepath.Join(outDir, trimSpecExt(filepath.Base(f))+ext)
			}
			destTest := emitTestsFile
			if destTest == "" && emitTestsDir != "" {
				destTest = filepath.Join(emitTestsDir, trimSpecExt(filepath.Base(f))+".test.ts")
			}
			src, err := os.ReadFile(f)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": f, "message": err.Error()})
				os.Exit(2)
			}
			imp := ""
			if destTest != "" {
				imp = relImport(destTest, dest)
			}
			res := alang.Compile(string(src), alang.CompileOptions{
				Z3: z3, Strict: strict, Emit: true, Target: target,
				EmitTests: destTest != "", TestImportPath: imp, SourceName: filepath.Base(f), GoPackage: goPkg,
			})
			if res.Ok && res.Code != "" {
				_ = os.MkdirAll(filepath.Dir(dest), 0o755)
				_ = os.WriteFile(dest, []byte(res.Code), 0o644)
				extra := map[string]any{"target": target, "out": filepath.ToSlash(dest)}
				if destTest != "" && res.TestsTs != "" {
					_ = os.MkdirAll(filepath.Dir(destTest), 0o755)
					_ = os.WriteFile(destTest, []byte(res.TestsTs), 0o644)
					extra["out_tests"] = filepath.ToSlash(destTest)
				}
				printJSON(singleReport(f, res, z3, extra))
			} else {
				printJSON(singleReport(f, res, z3, map[string]any{"target": target, "out": nil}))
				os.Exit(1)
			}
			return
		}

		if outDir == "" {
			usage()
		}
		var results []map[string]any
		allOk := true
		var totalMs float64
		for _, f := range files {
			relPath, _ := filepath.Rel(targetPath, f)
			dest := filepath.Join(outDir, trimSpecExt(relPath)+ext)
			destTest := ""
			if emitTestsDir != "" {
				destTest = filepath.Join(emitTestsDir, trimSpecExt(relPath)+".test.ts")
			}
			src, err := os.ReadFile(f)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": f, "message": err.Error()})
				os.Exit(2)
			}
			imp := ""
			if destTest != "" {
				imp = relImport(destTest, dest)
			}
			res := alang.Compile(string(src), alang.CompileOptions{
				Z3: z3, Strict: strict, Emit: true, Target: target,
				EmitTests: destTest != "", TestImportPath: imp, SourceName: filepath.Base(f), GoPackage: goPkg,
			})
			totalMs += res.ElapsedMs
			if res.Ok && res.Code != "" {
				_ = os.MkdirAll(filepath.Dir(dest), 0o755)
				_ = os.WriteFile(dest, []byte(res.Code), 0o644)
				extra := map[string]any{"target": target, "out": filepath.ToSlash(dest)}
				if destTest != "" && res.TestsTs != "" {
					_ = os.MkdirAll(filepath.Dir(destTest), 0o755)
					_ = os.WriteFile(destTest, []byte(res.TestsTs), 0o644)
					extra["out_tests"] = filepath.ToSlash(destTest)
				}
				results = append(results, singleReport(f, res, z3, extra))
			} else {
				allOk = false
				results = append(results, singleReport(f, res, z3, map[string]any{"target": target, "out": nil}))
			}
		}
		printJSON(map[string]any{
			"ok":               allOk,
			"dir":              filepath.ToSlash(targetPath),
			"target":           target,
			"strict":           strict,
			"files_built":      len(results),
			"total_elapsed_ms": math.Round(totalMs*100) / 100,
			"results":          results,
		})
		if !allOk {
			os.Exit(1)
		}

	case "smt":
		if isDir {
			usage()
		}
		src, err := os.ReadFile(files[0])
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": files[0], "message": err.Error()})
			os.Exit(2)
		}
		res := alang.Compile(string(src), alang.CompileOptions{SourceName: filepath.Base(files[0])})
		if !res.Ok {
			printJSON(singleReport(files[0], res, false, nil))
			os.Exit(1)
		}
		for _, r := range res.Ast.Rules {
			fmt.Println(alang.GenerateSmtLib2(r.Name, r.Resolved, r.Requires))
		}
		for _, tr := range res.Ast.Transforms {
			fmt.Println(alang.GenerateSmtLib2(tr.Name, tr.ResolvedInputs, tr.Requires))
		}

	case "mermaid":
		if isDir {
			usage()
		}
		src, err := os.ReadFile(files[0])
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": files[0], "message": err.Error()})
			os.Exit(2)
		}
		res := alang.Compile(string(src), alang.CompileOptions{SourceName: filepath.Base(files[0])})
		if !res.Ok {
			printJSON(singleReport(files[0], res, false, nil))
			os.Exit(1)
		}
		fmt.Println(alang.EmitMermaid(res.Ast))

	case "explain":
		if isDir {
			usage()
		}
		outFile := argVal(args, "--out")
		src, err := os.ReadFile(files[0])
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": files[0], "message": err.Error()})
			os.Exit(2)
		}
		res := alang.Compile(string(src), alang.CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(files[0])})
		if !res.Ok {
			printJSON(singleReport(files[0], res, z3, nil))
			os.Exit(1)
		}
		md := alang.EmitExplain(res, filepath.Base(files[0]))
		if outFile != "" {
			_ = os.MkdirAll(filepath.Dir(outFile), 0o755)
			_ = os.WriteFile(outFile, []byte(md), 0o644)
			printJSON(map[string]any{
				"ok":         true,
				"file":       filepath.ToSlash(files[0]),
				"out":        filepath.ToSlash(outFile),
				"summary":    res.Summary,
				"elapsed_ms": res.ElapsedMs,
			})
		} else {
			fmt.Print(md)
		}

	default:
		usage()
	}
}
