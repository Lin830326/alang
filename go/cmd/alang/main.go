package main

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"io/fs"
	"math"
	"net/http"
	"net/url"
	"os"
	"os/signal"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"syscall"
	"time"

	"alang/internal/alang"
)

const version = "2.6.0"

func wantsHelp(args []string) bool {
	for _, a := range args {
		if a == "--help" || a == "-h" {
			return true
		}
	}
	return false
}

func usage() {
	fmt.Fprintln(os.Stderr, alang.AlangSubcommandHelp(""))
	os.Exit(2)
}

func printHelpAndExit(sub string) {
	fmt.Println(alang.AlangSubcommandHelp(sub))
	os.Exit(0)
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
	prefix := flag + "="
	for i := 0; i < len(args); i++ {
		if args[i] == flag {
			if i+1 >= len(args) || strings.HasPrefix(args[i+1], "--") {
				usage()
			}
			return args[i+1]
		}
		if strings.HasPrefix(args[i], prefix) {
			return strings.TrimPrefix(args[i], prefix)
		}
	}
	return ""
}

func argVals(args []string, flag string) []string {
	prefix := flag + "="
	var out []string
	for i := 0; i < len(args); i++ {
		if args[i] == flag {
			if i+1 >= len(args) || strings.HasPrefix(args[i+1], "--") {
				usage()
			}
			out = append(out, args[i+1])
			i++
		} else if strings.HasPrefix(args[i], prefix) {
			out = append(out, strings.TrimPrefix(args[i], prefix))
		}
	}
	return out
}

func positionalArgs(args []string, valueFlags map[string]bool) []string {
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		if strings.HasPrefix(a, "--") {
			if strings.Contains(a, "=") {
				continue
			}
			if valueFlags[a] && i+1 < len(args) {
				i++
			}
			continue
		}
		pos = append(pos, a)
	}
	return pos
}

func levenshteinDist(a, b string) int {
	ra, rb := []rune(a), []rune(b)
	if len(ra) == 0 {
		return len(rb)
	}
	if len(rb) == 0 {
		return len(ra)
	}
	prev := make([]int, len(rb)+1)
	curr := make([]int, len(rb)+1)
	for j := range prev {
		prev[j] = j
	}
	for i := 1; i <= len(ra); i++ {
		curr[0] = i
		for j := 1; j <= len(rb); j++ {
			cost := 0
			if ra[i-1] != rb[j-1] {
				cost = 1
			}
			m := prev[j] + 1
			if ins := curr[j-1] + 1; ins < m {
				m = ins
			}
			if sub := prev[j-1] + cost; sub < m {
				m = sub
			}
			curr[j] = m
		}
		prev, curr = curr, prev
	}
	return prev[len(rb)]
}

func commonPrefixLen(a, b string) int {
	n := len(a)
	if len(b) < n {
		n = len(b)
	}
	i := 0
	for i < n && a[i] == b[i] {
		i++
	}
	return i
}

// suggestClosestFlag finds the most likely correction for a misspelled or similar CLI flag (e.g. --go-package -> --go-pkg).
func suggestClosestFlag(badFlag string, candidates []string) string {
	norm := func(s string) string {
		s = strings.TrimLeft(strings.ToLower(strings.TrimSpace(s)), "-")
		return strings.ReplaceAll(s, "_", "-")
	}
	badNorm := norm(badFlag)
	if len(badNorm) < 2 {
		return ""
	}
	best := ""
	bestScore := math.MaxInt
	for _, cand := range candidates {
		candNorm := norm(cand)
		d := levenshteinDist(badNorm, candNorm)
		cp := commonPrefixLen(badNorm, candNorm)
		prefixMatch := strings.HasPrefix(badNorm, candNorm+"-") || strings.HasPrefix(candNorm, badNorm+"-")
		if !(d <= 2 || (d <= 4 && cp >= 3) || prefixMatch) {
			continue
		}
		score := d*100 - cp
		if score < bestScore {
			bestScore = score
			best = cand
		}
	}
	return best
}

func unknownFlagPayload(cmd, badFlag string, allowedFlags []string) map[string]any {
	suggestion := suggestClosestFlag(badFlag, allowedFlags)
	msg := fmt.Sprintf("command %s does not support flag %s", cmd, badFlag)
	payload := map[string]any{
		"ok":            false,
		"error":         "unknown_flag",
		"command":       cmd,
		"flag":          badFlag,
		"allowed_flags": allowedFlags,
	}
	if suggestion != "" {
		payload["did_you_mean"] = suggestion
		msg += fmt.Sprintf(" (did you mean %s?)", suggestion)
	}
	payload["message"] = msg
	return payload
}

// parseStrictArgs strictly checks unknown/misspelled flags, boolean flags given =value, and value flags missing arguments, avoiding silent fallback.
func parseStrictArgs(cmd string, args []string, valFlags, boolFlags map[string]bool) ([]string, map[string]any) {
	allFlags := make([]string, 0, len(valFlags)+len(boolFlags))
	for k := range valFlags {
		allFlags = append(allFlags, k)
	}
	for k := range boolFlags {
		if !valFlags[k] {
			allFlags = append(allFlags, k)
		}
	}
	sort.Strings(allFlags)

	var pos []string
	afterDashDash := false
	for i := 0; i < len(args); i++ {
		a := args[i]
		if afterDashDash {
			pos = append(pos, a)
			continue
		}
		if a == "--" {
			afterDashDash = true
			continue
		}
		if strings.HasPrefix(a, "-") && len(a) > 1 {
			if eq := strings.IndexByte(a, '='); eq >= 0 {
				name := a[:eq]
				if valFlags[name] {
					continue
				}
				if boolFlags[name] {
					return nil, map[string]any{
						"ok":      false,
						"error":   "flag_takes_no_value",
						"command": cmd,
						"flag":    name,
						"message": fmt.Sprintf("boolean flag %s for command %s does not accept =value", name, cmd),
					}
				}
				return nil, unknownFlagPayload(cmd, name, allFlags)
			}
			if valFlags[a] {
				if i+1 >= len(args) || strings.HasPrefix(args[i+1], "--") {
					return nil, map[string]any{
						"ok":      false,
						"error":   "missing_flag_value",
						"command": cmd,
						"flag":    a,
						"message": fmt.Sprintf("flag %s for command %s is missing its required value", a, cmd),
					}
				}
				i++
				continue
			}
			if boolFlags[a] {
				continue
			}
			return nil, unknownFlagPayload(cmd, a, allFlags)
		}
		pos = append(pos, a)
	}
	return pos, nil
}

func hasSpecExt(name string) bool {
	low := strings.ToLower(name)
	return strings.HasSuffix(low, ".alang") || strings.HasSuffix(low, ".alir") || strings.HasSuffix(low, ".albc")
}

func trimSpecExt(name string) string {
	low := strings.ToLower(name)
	for _, ext := range []string{".alang", ".alir", ".albc", ".al"} {
		if strings.HasSuffix(low, ext) {
			return name[:len(name)-len(ext)]
		}
	}
	return name
}

func isALBCFile(path string, raw []byte) bool {
	return strings.HasSuffix(strings.ToLower(path), ".albc") || (len(raw) >= 4 && string(raw[:4]) == "ALBC")
}

// readSpecSource reads an .alang / .alir / .albc spec; for .albc it verifies SHA-256 and projects losslessly back to .alang.
func readSpecSource(path string) (string, bool, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return "", false, err
	}
	if isALBCFile(path, raw) {
		prog, _, err := alang.DecodeALBC(raw)
		if err != nil {
			return "", true, err
		}
		return alang.ProjectToAlang(prog), true, nil
	}
	return string(raw), false, nil
}

func stripUTF8BOM(b []byte) []byte {
	return bytes.TrimPrefix(b, []byte{0xEF, 0xBB, 0xBF})
}

// readJSONArg parses a CLI JSON argument uniformly: supports inline JSON, @file, and bare file paths, stripping Windows UTF-8 BOM (F20).
func readJSONArg(raw string) ([]byte, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return nil, nil
	}
	if strings.HasPrefix(trimmed, "@") {
		filePath := strings.TrimSpace(trimmed[1:])
		if filePath == "" {
			return nil, fmt.Errorf("empty @file path")
		}
		b, err := os.ReadFile(filePath)
		if err != nil {
			return nil, err
		}
		return bytes.TrimSpace(stripUTF8BOM(b)), nil
	}
	if trimmed[0] == '{' || trimmed[0] == '[' || trimmed[0] == '"' {
		return bytes.TrimSpace(stripUTF8BOM([]byte(trimmed))), nil
	}
	b, err := os.ReadFile(trimmed)
	if err != nil {
		return nil, err
	}
	return bytes.TrimSpace(stripUTF8BOM(b)), nil
}

func readJSONOrFile(raw string) ([]byte, error) {
	return readJSONArg(raw)
}

func decodeNumberJSON(data []byte, dst any) error {
	dec := json.NewDecoder(bytes.NewReader(stripUTF8BOM(data)))
	dec.UseNumber()
	return dec.Decode(dst)
}

// decodeRuleInputsFriendly decodes nested rule_inputs and reports clear guidance if the user passed a flat JSON object (F22).
func decodeRuleInputsFriendly(data []byte) (map[string]map[string]any, error) {
	clean := bytes.TrimSpace(stripUTF8BOM(data))
	if len(clean) == 0 {
		return nil, nil
	}
	var nested map[string]map[string]any
	if err := decodeNumberJSON(clean, &nested); err != nil {
		var flat map[string]any
		if flatErr := decodeNumberJSON(clean, &flat); flatErr == nil && len(flat) > 0 {
			return nil, fmt.Errorf("--rule-inputs must be a nested JSON object grouped by rule name, e.g. {\"<rule_name>\": {\"field\": 123}} (detected flat object)")
		}
		return nil, err
	}
	return nested, nil
}

// parseAndValidateCapabilityToken supports both direct objects and {"token": {...}} wrappers and validates required fields (F20).
func parseAndValidateCapabilityToken(data []byte) (*alang.CapabilityToken, error) {
	clean := bytes.TrimSpace(stripUTF8BOM(data))
	if len(clean) == 0 {
		return nil, fmt.Errorf("empty CapabilityToken content")
	}
	var wrapper struct {
		Token *alang.CapabilityToken `json:"token"`
	}
	var tok alang.CapabilityToken
	if err := json.Unmarshal(clean, &wrapper); err == nil && wrapper.Token != nil {
		tok = *wrapper.Token
	} else if err := json.Unmarshal(clean, &tok); err != nil {
		return nil, err
	}
	if strings.TrimSpace(tok.PrincipalKind) == "" || strings.TrimSpace(tok.PubKeyHex) == "" || strings.TrimSpace(tok.SigHex) == "" {
		return nil, fmt.Errorf("invalid CapabilityToken: missing required fields (principal_kind / pub_key / sig); ensure you pass the full token JSON produced by alang a2a sign-token")
	}
	return &tok, nil
}

// safeWriteFileNoSymlink refuses to overwrite an existing symlink and ensures parent directories are created safely (R2-SURF-1 / R2-SURF-8).
func safeWriteFileNoSymlink(dest string, data []byte, perm fs.FileMode) error {
	parent := filepath.Dir(dest)
	if parent != "" && parent != "." {
		if info, err := os.Lstat(parent); err == nil && info.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("refusing to write under symlink directory: %s", parent)
		}
		if err := os.MkdirAll(parent, 0o755); err != nil {
			return err
		}
	}
	if info, err := os.Lstat(dest); err == nil {
		if info.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("refusing to overwrite symlink target: %s", dest)
		}
	}
	return os.WriteFile(dest, data, perm)
}

func sameFilePath(a, b string) bool {
	absA, errA := filepath.Abs(a)
	absB, errB := filepath.Abs(b)
	if errA != nil || errB != nil {
		return strings.EqualFold(filepath.Clean(a), filepath.Clean(b))
	}
	return strings.EqualFold(filepath.Clean(absA), filepath.Clean(absB))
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
		// R2-SURF-1: batch directory scan refuses to follow symlinked spec files
		if d.Type()&fs.ModeSymlink != 0 {
			if hasSpecExt(d.Name()) {
				return fmt.Errorf("refusing symlink spec file in directory scan: %s", p)
			}
			return nil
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
	if res.Ok {
		rules := make([]string, 0, len(res.Ast.Rules))
		for _, r := range res.Ast.Rules {
			rules = append(rules, r.Name)
		}
		memories := make([]string, 0, len(res.Ast.Memories))
		for _, mem := range res.Ast.Memories {
			memories = append(memories, mem.Name)
		}
		transforms := make([]string, 0, len(res.Ast.Transforms))
		for _, tr := range res.Ast.Transforms {
			transforms = append(transforms, tr.Name)
		}
		flows := make([]string, 0, len(res.Ast.Flows))
		for _, fl := range res.Ast.Flows {
			flows = append(flows, fl.Name)
		}
		protocols := make([]string, 0, len(res.Ast.Protocols))
		for _, pr := range res.Ast.Protocols {
			protocols = append(protocols, pr.Name)
		}
		worlds := make([]string, 0, len(res.Ast.Worlds))
		for _, w := range res.Ast.Worlds {
			worlds = append(worlds, w.Name)
		}
		m["catalog"] = map[string]any{
			"rules":      rules,
			"memories":   memories,
			"transforms": transforms,
			"flows":      flows,
			"protocols":  protocols,
			"worlds":     worlds,
		}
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
	case alang.TargetRust:
		return ".rs"
	case alang.TargetWasm:
		return ".wasm"
	case alang.TargetALIR:
		return ".alir"
	case alang.TargetALBC:
		return ".albc"
	default:
		return ".ts"
	}
}

func runIRCmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("ir")
	}
	if len(args) < 1 {
		usage()
	}
	valFlags := map[string]bool{"--to": true, "--out": true}
	pos := positionalArgs(args, valFlags)
	if len(pos) < 1 {
		usage()
	}
	filePath := pos[0]
	toArg := strings.ToLower(strings.TrimSpace(argVal(args, "--to")))
	outFile := argVal(args, "--out")
	wantStats := hasFlag(args, "--stats")

	raw, err := os.ReadFile(filePath)
	if err != nil {
		printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": filePath, "message": err.Error()})
		os.Exit(2)
	}

	var alirProg *alang.AlirProgram
	var origAlang string
	var inputIsALIR bool

	if isALBCFile(filePath, raw) {
		p, _, dErr := alang.DecodeALBC(raw)
		if dErr != nil {
			printJSON(map[string]any{"ok": false, "error": "albc_decode_failed", "file": filePath, "message": dErr.Error()})
			os.Exit(1)
		}
		alirProg = p
		origAlang = alang.ProjectToAlang(p)
		inputIsALIR = true
	} else {
		clean := strings.TrimPrefix(string(raw), "\uFEFF")
		inputIsALIR = alang.IsALIRSource(clean)
		res := alang.Compile(clean, alang.CompileOptions{Z3: false, Strict: false, SourceName: filepath.Base(filePath), BaseDir: filepath.Dir(filePath)})
		if !res.Ok {
			printJSON(singleReport(filePath, res, false, nil))
			os.Exit(1)
		}
		p, cErr := alang.CompileToALIR(res.Ast)
		if cErr != nil {
			printJSON(map[string]any{"ok": false, "error": "compile_alir_failed", "file": filePath, "message": cErr.Error()})
			os.Exit(1)
		}
		alirProg = p
		if inputIsALIR {
			origAlang = alang.ProjectToAlang(p)
		} else {
			origAlang = clean
		}
	}

	alirText := alang.FormatALIR(alirProg)
	alangText := alang.ProjectToAlang(alirProg)
	albcBytes, albcSum, err := alang.EncodeALBC(alirProg)
	if err != nil {
		printJSON(map[string]any{"ok": false, "error": "encode_albc_failed", "file": filePath, "message": err.Error()})
		os.Exit(1)
	}
	canonicalHash := hex.EncodeToString(alirProg.Digest[:])
	albcHash := hex.EncodeToString(albcSum[:])

	explicitTo := toArg != ""
	if toArg == "" {
		if inputIsALIR {
			toArg = "alang"
		} else {
			toArg = "alir"
		}
	}
	if toArg != "alir" && toArg != "alang" && toArg != "albc" {
		printJSON(map[string]any{"ok": false, "error": "unsupported_to", "to": toArg, "message": "--to only supports alir | alang | albc"})
		os.Exit(2)
	}

	if outFile != "" {
		var data []byte
		switch toArg {
		case "alir":
			data = []byte(alirText)
		case "alang":
			data = []byte(alangText)
		case "albc":
			data = albcBytes
		}
		if err := safeWriteFileNoSymlink(outFile, data, 0o644); err != nil {
			printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": err.Error()})
			os.Exit(2)
		}
		rep := map[string]any{
			"ok":             true,
			"file":           filepath.ToSlash(filePath),
			"to":             toArg,
			"out":            filepath.ToSlash(outFile),
			"canonical_hash": canonicalHash,
			"albc_hash":      albcHash,
			"albc_bytes":     len(albcBytes),
		}
		if wantStats {
			rep["stats"] = alang.MeasureTokenEfficiency(origAlang, alirText, alirProg.Digest)
		}
		printJSON(rep)
		return
	}

	if wantStats {
		stats := alang.MeasureTokenEfficiency(origAlang, alirText, alirProg.Digest)
		rep := map[string]any{
			"ok":             true,
			"file":           filepath.ToSlash(filePath),
			"canonical_hash": canonicalHash,
			"albc_hash":      albcHash,
			"albc_bytes":     len(albcBytes),
			"stats":          stats,
		}
		if explicitTo {
			rep["to"] = toArg
			switch toArg {
			case "alir":
				rep["output"] = alirText
			case "alang":
				rep["output"] = alangText
			case "albc":
				rep["albc_base64"] = base64.StdEncoding.EncodeToString(albcBytes)
			}
		}
		printJSON(rep)
		return
	}

	switch toArg {
	case "alir":
		fmt.Print(alirText)
	case "alang":
		fmt.Print(alangText)
	case "albc":
		printJSON(map[string]any{
			"ok":             true,
			"file":           filepath.ToSlash(filePath),
			"to":             "albc",
			"canonical_hash": canonicalHash,
			"albc_hash":      albcHash,
			"albc_bytes":     len(albcBytes),
			"albc_base64":    base64.StdEncoding.EncodeToString(albcBytes),
		})
	}
}

func runVMCmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("run")
	}
	valFlags := map[string]bool{
		"--unit": true, "--input": true, "--action": true,
		"--ctx": true, "--rule-inputs": true, "--token": true,
	}
	exitZero := hasFlag(args, "--exit-zero")
	pos := positionalArgs(args, valFlags)
	if len(pos) < 1 {
		usage()
	}
	filePath := pos[0]
	unit := strings.TrimSpace(argVal(args, "--unit"))
	if unit == "" {
		printJSON(map[string]any{"ok": false, "error": "missing_unit", "message": "alang run requires --unit <name>"})
		os.Exit(2)
	}
	inputRaw := argVal(args, "--input")
	action := argVal(args, "--action")
	ctxRaw := argVal(args, "--ctx")
	ruleInputsRaw := argVal(args, "--rule-inputs")
	tokenRaw := argVal(args, "--token")

	src, isAlbc, err := readSpecSource(filePath)
	if err != nil {
		errCode := "cannot_read_file"
		exitCode := 2
		if isAlbc {
			errCode = "albc_decode_failed"
			exitCode = 1
		}
		printJSON(map[string]any{"ok": false, "error": errCode, "file": filePath, "message": err.Error()})
		os.Exit(exitCode)
	}

	res := alang.Compile(src, alang.CompileOptions{Z3: false, Strict: false, SourceName: filepath.Base(filePath), BaseDir: filepath.Dir(filePath)})
	if !res.Ok {
		printJSON(singleReport(filePath, res, false, nil))
		os.Exit(1)
	}

	parseInputMap := func() map[string]any {
		if strings.TrimSpace(inputRaw) == "" {
			return map[string]any{}
		}
		b, rErr := readJSONOrFile(inputRaw)
		if rErr != nil {
			printJSON(map[string]any{"ok": false, "error": "invalid_input", "message": rErr.Error()})
			os.Exit(2)
		}
		var m map[string]any
		if err := decodeNumberJSON(b, &m); err != nil {
			printJSON(map[string]any{"ok": false, "error": "invalid_input_json", "message": err.Error()})
			os.Exit(2)
		}
		if m == nil {
			m = map[string]any{}
		}
		return m
	}

	for _, r := range res.Ast.Rules {
		if r.Name == unit {
			ev := alang.EvalRuleVM(res.Ast, unit, parseInputMap())
			out := map[string]any{"ok": ev.Ok, "kind": "rule", "unit": unit}
			if len(ev.Errors) > 0 {
				out["errors"] = ev.Errors
			}
			printJSON(out)
			if !ev.Ok && !exitZero {
				os.Exit(1)
			}
			return
		}
	}
	for _, m := range res.Ast.Memories {
		if m.Name == unit {
			ev := alang.EvalMemoryVM(res.Ast, unit, parseInputMap())
			out := map[string]any{"ok": ev.Ok, "kind": "memory", "unit": unit}
			if len(ev.Errors) > 0 {
				out["errors"] = ev.Errors
			}
			printJSON(out)
			if !ev.Ok && !exitZero {
				os.Exit(1)
			}
			return
		}
	}
	for _, tr := range res.Ast.Transforms {
		if tr.Name == unit {
			ev := alang.EvalTransformVM(res.Ast, unit, parseInputMap())
			out := map[string]any{"ok": ev.Ok, "kind": "transform", "unit": unit}
			if ev.Value != nil {
				out["value"] = ev.Value
			}
			if len(ev.Errors) > 0 {
				out["errors"] = ev.Errors
			}
			printJSON(out)
			if !ev.Ok && !exitZero {
				os.Exit(1)
			}
			return
		}
	}
	for _, fl := range res.Ast.Flows {
		if fl.Name == unit {
			var ctx alang.FlowRuntimeCtx
			if strings.TrimSpace(ctxRaw) == "" || strings.EqualFold(strings.TrimSpace(ctxRaw), "init") {
				c, cErr := alang.CreateFlowCtxVM(res.Ast, unit)
				if cErr != nil {
					printJSON(map[string]any{"ok": false, "error": cErr.Error()})
					os.Exit(1)
				}
				ctx = c
			} else {
				b, rErr := readJSONOrFile(ctxRaw)
				if rErr != nil {
					printJSON(map[string]any{"ok": false, "error": "invalid_ctx", "message": rErr.Error()})
					os.Exit(2)
				}
				if err := json.Unmarshal(b, &ctx); err != nil {
					printJSON(map[string]any{"ok": false, "error": "invalid_ctx_json", "message": err.Error()})
					os.Exit(2)
				}
				if ctx.LoopCounts == nil {
					ctx.LoopCounts = map[string]int64{}
				}
				if ctx.PassedGates == nil {
					ctx.PassedGates = []string{}
				}
				if ctx.PassedRules == nil {
					ctx.PassedRules = []string{}
				}
			}

			if strings.TrimSpace(action) == "" {
				printJSON(map[string]any{"ok": true, "kind": "flow", "unit": unit, "ctx": ctx})
				return
			}

			var ruleInputs map[string]map[string]any
			if strings.TrimSpace(ruleInputsRaw) != "" {
				b, rErr := readJSONOrFile(ruleInputsRaw)
				if rErr != nil {
					printJSON(map[string]any{"ok": false, "error": "invalid_rule_inputs", "message": rErr.Error()})
					os.Exit(2)
				}
				ri, dErr := decodeRuleInputsFriendly(b)
				if dErr != nil {
					printJSON(map[string]any{"ok": false, "error": "invalid_rule_inputs_json", "message": dErr.Error()})
					os.Exit(2)
				}
				ruleInputs = ri
			}

			var capTok *alang.CapabilityToken
			if strings.TrimSpace(tokenRaw) != "" {
				b, rErr := readJSONOrFile(tokenRaw)
				if rErr != nil {
					printJSON(map[string]any{"ok": false, "error": "invalid_token", "message": rErr.Error()})
					os.Exit(2)
				}
				parsedTok, pErr := parseAndValidateCapabilityToken(b)
				if pErr != nil {
					printJSON(map[string]any{"ok": false, "error": "invalid_token_json", "message": pErr.Error()})
					os.Exit(2)
				}
				capTok = parsedTok
			}

			fencing := alang.NewFencingTracker()
			if ctx.LastFencing > 0 {
				_ = fencing.ValidateAndAdvance(unit, ctx.LastFencing)
			}
			step := alang.StepFlowVM(res.Ast, unit, ctx, action, ruleInputs, capTok, fencing)
			out := map[string]any{"ok": step.Ok, "kind": "flow", "unit": unit}
			if step.Ok {
				out["ctx"] = step.Ctx
				if len(step.Effects) > 0 {
					out["effects"] = step.Effects
				}
			} else {
				out["error"] = step.Error
				if len(step.RuleErrors) > 0 {
					out["ruleErrors"] = step.RuleErrors
				}
			}
			printJSON(out)
			if !step.Ok && !exitZero {
				os.Exit(1)
			}
			return
		}
	}

	printJSON(map[string]any{"ok": false, "error": "unknown_unit:" + unit, "unit": unit})
	os.Exit(1)
}

func runMemoryCmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("memory")
	}
	if len(args) < 1 {
		usage()
	}
	sub := strings.ToLower(strings.TrimSpace(args[0]))
	rest := args[1:]

	switch sub {
	case "evolve":
		valFlags := map[string]bool{"--old": true, "--new": true, "--unit": true}
		pos := positionalArgs(rest, valFlags)
		oldFile := argVal(rest, "--old")
		newFile := argVal(rest, "--new")
		if oldFile == "" && len(pos) >= 1 {
			oldFile = pos[0]
		}
		if newFile == "" && len(pos) >= 2 {
			newFile = pos[1]
		}
		if oldFile == "" || newFile == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_files", "message": "usage: alang memory evolve --old <f1> --new <f2> [--unit <name>] [--human-authorized]"})
			os.Exit(2)
		}
		unit := argVal(rest, "--unit")
		humanAuth := hasFlag(rest, "--human-authorized")

		oldSrc, _, err := readSpecSource(oldFile)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_old", "file": oldFile, "message": err.Error()})
			os.Exit(2)
		}
		newSrc, _, err := readSpecSource(newFile)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_new", "file": newFile, "message": err.Error()})
			os.Exit(2)
		}
		rep, err := alang.EvolveMemoryWithBaseDir(oldSrc, filepath.Dir(oldFile), newSrc, filepath.Dir(newFile), unit, humanAuth)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "evolve_failed", "message": err.Error()})
			os.Exit(1)
		}
		printJSON(rep)
		if !rep.Ok {
			os.Exit(1)
		}

	case "merge":
		valFlags := map[string]bool{"--a": true, "--b": true, "--unit": true, "--out": true}
		pos := positionalArgs(rest, valFlags)
		fileA := argVal(rest, "--a")
		fileB := argVal(rest, "--b")
		if fileA == "" && len(pos) >= 1 {
			fileA = pos[0]
		}
		if fileB == "" && len(pos) >= 2 {
			fileB = pos[1]
		}
		if fileA == "" || fileB == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_files", "message": "usage: alang memory merge --a <f1> --b <f2> [--unit <name>] [--out <file>]"})
			os.Exit(2)
		}
		unit := argVal(rest, "--unit")
		outFile := argVal(rest, "--out")

		srcA, _, err := readSpecSource(fileA)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_a", "file": fileA, "message": err.Error()})
			os.Exit(2)
		}
		srcB, _, err := readSpecSource(fileB)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_b", "file": fileB, "message": err.Error()})
			os.Exit(2)
		}
		rep, err := alang.MergeMemoriesSemilatticeWithBaseDir(srcA, filepath.Dir(fileA), srcB, filepath.Dir(fileB), unit)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "merge_failed", "message": err.Error()})
			os.Exit(1)
		}
		if rep.Ok && outFile != "" {
			writeBytes := []byte(rep.MergedAlang)
			if strings.HasSuffix(strings.ToLower(outFile), ".alir") {
				writeBytes = []byte(rep.MergedAlir)
			}
			if wErr := safeWriteFileNoSymlink(outFile, writeBytes, 0o644); wErr != nil {
				printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": wErr.Error()})
				os.Exit(2)
			}
		}
		printJSON(rep)
		if !rep.Ok {
			os.Exit(1)
		}

	case "query":
		valFlags := map[string]bool{"--file": true, "--obs": true}
		pos := positionalArgs(rest, valFlags)
		filePath := argVal(rest, "--file")
		if filePath == "" && len(pos) >= 1 {
			filePath = pos[0]
		}
		if filePath == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_file", "message": "usage: alang memory query <file> --obs <json>"})
			os.Exit(2)
		}
		obsRaw := argVal(rest, "--obs")
		src, _, err := readSpecSource(filePath)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": filePath, "message": err.Error()})
			os.Exit(2)
		}
		res := alang.Compile(src, alang.CompileOptions{Z3: false, Strict: false, SourceName: filepath.Base(filePath), BaseDir: filepath.Dir(filePath)})
		if !res.Ok {
			printJSON(singleReport(filePath, res, false, nil))
			os.Exit(1)
		}
		obs := map[string]any{}
		if strings.TrimSpace(obsRaw) != "" {
			b, rErr := readJSONOrFile(obsRaw)
			if rErr != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_obs", "message": rErr.Error()})
				os.Exit(2)
			}
			if err := decodeNumberJSON(b, &obs); err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_obs_json", "message": err.Error()})
				os.Exit(2)
			}
		}
		idx := alang.BuildMemoryIndex(res.Ast)
		matched := idx.QueryApplicable(obs)
		printJSON(map[string]any{
			"ok":      true,
			"file":    filepath.ToSlash(filePath),
			"matched": matched,
			"count":   len(matched),
		})

	case "synthesize":
		valFlags := map[string]bool{"--file": true}
		pos := positionalArgs(rest, valFlags)
		filePath := argVal(rest, "--file")
		if filePath == "" && len(pos) >= 1 {
			filePath = pos[0]
		}
		if filePath == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_file", "message": "usage: alang memory synthesize <file>"})
			os.Exit(2)
		}
		src, _, err := readSpecSource(filePath)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": filePath, "message": err.Error()})
			os.Exit(2)
		}
		res := alang.Compile(src, alang.CompileOptions{Z3: false, Strict: false, SourceName: filepath.Base(filePath), BaseDir: filepath.Dir(filePath)})
		if !res.Ok {
			printJSON(singleReport(filePath, res, false, nil))
			os.Exit(1)
		}
		rep, err := alang.CompressAndSynthesize(res.Ast)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "synthesize_failed", "message": err.Error()})
			os.Exit(1)
		}
		printJSON(map[string]any{
			"ok":                 true,
			"file":               filepath.ToSlash(filePath),
			"eclasses":           rep.EClasses,
			"enodes":             rep.ENodes,
			"rewrites_applied":   rep.RewritesApplied,
			"total_saved_tokens": rep.TotalSavedTokens,
			"primitives":         rep.Primitives,
		})

	default:
		usage()
	}
}

func runA2ACmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("a2a")
	}
	if len(args) < 1 {
		usage()
	}
	sub := strings.ReplaceAll(strings.ToLower(strings.TrimSpace(args[0])), "_", "-")
	rest := args[1:]

	switch sub {
	case "partial-eval":
		valFlags := map[string]bool{"--file": true, "--unit": true, "--known": true, "--out": true}
		pos := positionalArgs(rest, valFlags)
		filePath := argVal(rest, "--file")
		if filePath == "" && len(pos) >= 1 {
			filePath = pos[0]
		}
		if filePath == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_file", "message": "usage: alang a2a partial-eval <file> [--unit <name>] --known <json> [--redact-known | --keep-known] [--out <file>]"})
			os.Exit(2)
		}
		unit := argVal(rest, "--unit")
		knownRaw := argVal(rest, "--known")
		outFile := argVal(rest, "--out")
		keepKnown := hasFlag(rest, "--keep-known") && !hasFlag(rest, "--redact-known")

		src, _, err := readSpecSource(filePath)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": filePath, "message": err.Error()})
			os.Exit(2)
		}
		known := map[string]any{}
		if strings.TrimSpace(knownRaw) != "" {
			b, rErr := readJSONOrFile(knownRaw)
			if rErr != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_known", "message": rErr.Error()})
				os.Exit(2)
			}
			if err := decodeNumberJSON(b, &known); err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_known_json", "message": err.Error()})
				os.Exit(2)
			}
		}
		pkt, err := alang.PartialEvalResidualWithOptions(src, unit, known, alang.PartialEvalOptions{KeepKnown: keepKnown, BaseDir: filepath.Dir(filePath)})
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "partial_eval_failed", "message": err.Error()})
			os.Exit(1)
		}
		if outFile != "" {
			var buf bytes.Buffer
			enc := json.NewEncoder(&buf)
			enc.SetEscapeHTML(false)
			enc.SetIndent("", "  ")
			if err := enc.Encode(pkt); err != nil {
				printJSON(map[string]any{"ok": false, "error": "marshal_failed", "message": err.Error()})
				os.Exit(1)
			}
			// R2-SURF-8: residual files may contain negotiation threshold info; write with 0600 and never swallow errors
			if wErr := safeWriteFileNoSymlink(outFile, buf.Bytes(), 0o600); wErr != nil {
				printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": wErr.Error()})
				os.Exit(2)
			}
		}
		printJSON(pkt)

	case "solve":
		valFlags := map[string]bool{"--peer": true, "--unit": true, "--known": true, "--residual": true, "--objective": true, "--priority": true}
		pos := positionalArgs(rest, valFlags)
		peerFile := argVal(rest, "--peer")
		if peerFile == "" && len(pos) >= 1 {
			peerFile = pos[0]
		}
		residualRaw := argVal(rest, "--residual")
		if peerFile == "" || residualRaw == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": `usage: alang a2a solve --peer <file> [--unit <name>] [--known <json>] --residual <json_or_file> [--objective '{"price":"minimize"}'] [--priority price,lead_days]`})
			os.Exit(2)
		}
		unit := argVal(rest, "--unit")
		knownRaw := argVal(rest, "--known")
		objRaw := argVal(rest, "--objective")
		prioRaw := argVal(rest, "--priority")

		peerSrc, _, err := readSpecSource(peerFile)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_peer", "file": peerFile, "message": err.Error()})
			os.Exit(2)
		}
		resBytes, err := readJSONOrFile(residualRaw)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_residual", "message": err.Error()})
			os.Exit(2)
		}
		var pkt alang.ResidualPacket
		if err := decodeNumberJSON(resBytes, &pkt); err != nil {
			printJSON(map[string]any{"ok": false, "error": "invalid_residual_json", "message": err.Error()})
			os.Exit(2)
		}
		var peerKnown map[string]any
		if strings.TrimSpace(knownRaw) != "" {
			kb, rErr := readJSONOrFile(knownRaw)
			if rErr != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_known", "message": rErr.Error()})
				os.Exit(2)
			}
			if err := decodeNumberJSON(kb, &peerKnown); err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_known_json", "message": err.Error()})
				os.Exit(2)
			}
		}
		var obj map[string]string
		if strings.TrimSpace(objRaw) != "" {
			ob, rErr := readJSONOrFile(objRaw)
			if rErr != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_objective", "message": rErr.Error()})
				os.Exit(2)
			}
			if err := json.Unmarshal(ob, &obj); err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_objective_json", "message": err.Error()})
				os.Exit(2)
			}
		}
		var priority []string
		for _, p := range strings.Split(prioRaw, ",") {
			if t := strings.TrimSpace(p); t != "" {
				priority = append(priority, t)
			}
		}
		sol, err := alang.SolveResidualA2AWithBaseDir(peerSrc, filepath.Dir(peerFile), unit, peerKnown, pkt, obj, priority)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "solve_failed", "message": err.Error()})
			os.Exit(1)
		}
		printJSON(sol)
		if !sol.Ok {
			os.Exit(1)
		}

	case "keygen":
		outFile := strings.TrimSpace(argVal(rest, "--out"))
		pubHex, privHex, err := alang.GenerateEd25519KeyPair()
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "keygen_failed", "message": err.Error()})
			os.Exit(1)
		}
		keyObj := map[string]any{
			"ok":       true,
			"pub_key":  pubHex,
			"priv_key": privHex,
		}
		if outFile != "" {
			var buf bytes.Buffer
			enc := json.NewEncoder(&buf)
			enc.SetEscapeHTML(false)
			enc.SetIndent("", "  ")
			if err := enc.Encode(keyObj); err != nil {
				printJSON(map[string]any{"ok": false, "error": "marshal_failed", "message": err.Error()})
				os.Exit(1)
			}
			// F20 + R2-SURF-8: write BOM-free UTF-8 private key JSON with 0600 permissions
			if wErr := safeWriteFileNoSymlink(outFile, buf.Bytes(), 0o600); wErr != nil {
				printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": wErr.Error()})
				os.Exit(2)
			}
			keyObj["out"] = filepath.ToSlash(outFile)
		}
		printJSON(keyObj)

	case "sign-token":
		privHex := argVal(rest, "--priv")
		keyFile := strings.TrimSpace(argVal(rest, "--key-file"))
		if privHex == "" && keyFile != "" {
			_, k, kErr := readBusKeyFile(keyFile)
			if kErr != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_key_file", "file": keyFile, "message": kErr.Error()})
				os.Exit(2)
			}
			if k == "" {
				printJSON(map[string]any{"ok": false, "error": "missing_priv_key_in_key_file", "file": keyFile, "message": "key-file is missing priv_key / priv_hex field"})
				os.Exit(2)
			}
			privHex = k
		}
		principal := argVal(rest, "--principal")
		pid := argVal(rest, "--id")
		gatesRaw := argVal(rest, "--gates")
		fencingRaw := argVal(rest, "--fencing")
		specHash := argVal(rest, "--spec-hash")
		ttlRaw := argVal(rest, "--ttl-sec")
		outFile := strings.TrimSpace(argVal(rest, "--out"))

		if privHex == "" || principal == "" || pid == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang a2a sign-token (--priv <hex> | --key-file <json>) --principal <human|verifier|agent> --id <id> --gates <g1,g2> [--fencing <n>] [--spec-hash <h>] [--ttl-sec <sec>] [--out <token.json>]"})
			os.Exit(2)
		}
		if principal != "human" && principal != "verifier" && principal != "agent" {
			printJSON(map[string]any{"ok": false, "error": "invalid_principal", "message": "--principal must be human | verifier | agent"})
			os.Exit(2)
		}
		var gates []string
		for _, g := range strings.Split(gatesRaw, ",") {
			if t := strings.TrimSpace(g); t != "" {
				gates = append(gates, t)
			}
		}
		var fencing uint64 = 1
		if fencingRaw != "" {
			v, err := strconv.ParseUint(fencingRaw, 10, 64)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_fencing", "message": err.Error()})
				os.Exit(2)
			}
			fencing = v
		}
		// R2-SURF-4: enforce finite TTL, blocking negative / 0 / int64 overflow that would produce immortal tokens
		ttlSec := int64(alang.DefaultCapabilityTTLSec)
		if ttlRaw != "" {
			sec, err := strconv.ParseInt(ttlRaw, 10, 64)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_ttl_sec", "message": err.Error()})
				os.Exit(2)
			}
			if err := alang.ValidateCapabilityTTLSec(sec); err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_ttl_sec", "message": err.Error()})
				os.Exit(2)
			}
			ttlSec = sec
		}
		expires := time.Now().Add(time.Duration(ttlSec) * time.Second).UnixMicro()
		tok := alang.CapabilityToken{
			Version:          1,
			PrincipalKind:    principal,
			PrincipalID:      pid,
			AllowedGates:     gates,
			SpecHash:         specHash,
			FencingToken:     fencing,
			ExpiresUnixMicro: expires,
		}
		signed, err := alang.SignCapabilityToken(tok, privHex)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "sign_token_failed", "message": err.Error()})
			os.Exit(1)
		}
		if outFile != "" {
			var buf bytes.Buffer
			enc := json.NewEncoder(&buf)
			enc.SetEscapeHTML(false)
			enc.SetIndent("", "  ")
			if err := enc.Encode(signed); err != nil {
				printJSON(map[string]any{"ok": false, "error": "marshal_failed", "message": err.Error()})
				os.Exit(1)
			}
			// F20 + R2-SURF-8: write BOM-free UTF-8 token JSON with 0600 permissions
			if wErr := safeWriteFileNoSymlink(outFile, buf.Bytes(), 0o600); wErr != nil {
				printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": wErr.Error()})
				os.Exit(2)
			}
		}
		printJSON(signed)

	case "refute":
		valFlags := map[string]bool{"--file": true, "--peer": true, "--unit": true, "--residual": true, "--out": true}
		pos := positionalArgs(rest, valFlags)
		filePath := strings.TrimSpace(argVal(rest, "--file"))
		if filePath == "" {
			filePath = strings.TrimSpace(argVal(rest, "--peer"))
		}
		if filePath == "" && len(pos) >= 1 {
			filePath = pos[0]
		}
		residualRaw := strings.TrimSpace(argVal(rest, "--residual"))
		if filePath == "" || residualRaw == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang a2a refute <file> [--unit <name>] --residual <json|@file|file> [--out <farkas.json>]"})
			os.Exit(2)
		}
		unit := strings.TrimSpace(argVal(rest, "--unit"))
		outFile := strings.TrimSpace(argVal(rest, "--out"))
		specSrc, _, err := readSpecSource(filePath)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_file", "file": filePath, "message": err.Error()})
			os.Exit(2)
		}
		resBytes, err := readJSONOrFile(residualRaw)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_residual", "message": err.Error()})
			os.Exit(2)
		}
		var pkt alang.ResidualPacket
		if err := decodeNumberJSON(resBytes, &pkt); err != nil {
			printJSON(map[string]any{"ok": false, "error": "invalid_residual_json", "message": err.Error()})
			os.Exit(2)
		}
		fp, err := alang.GenerateFarkasRefutation(specSrc, unit, pkt, filepath.Dir(filePath))
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "refute_failed", "message": err.Error()})
			os.Exit(1)
		}
		if outFile != "" {
			var buf bytes.Buffer
			enc := json.NewEncoder(&buf)
			enc.SetEscapeHTML(false)
			enc.SetIndent("", "  ")
			if err := enc.Encode(fp); err != nil {
				printJSON(map[string]any{"ok": false, "error": "marshal_failed", "message": err.Error()})
				os.Exit(1)
			}
			if wErr := safeWriteFileNoSymlink(outFile, buf.Bytes(), 0o600); wErr != nil {
				printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": wErr.Error()})
				os.Exit(2)
			}
		}
		printJSON(fp)

	default:
		usage()
	}
}

func readAtOrInlineJSON(raw string) ([]byte, error) {
	return readJSONArg(raw)
}

func readBusKeyFile(path string) (pubHex, privHex string, err error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return "", "", err
	}
	raw = bytes.TrimSpace(stripUTF8BOM(raw))
	var obj map[string]any
	if err := json.Unmarshal(raw, &obj); err != nil {
		return "", "", err
	}
	pick := func(keys ...string) string {
		for _, k := range keys {
			if v, ok := obj[k]; ok {
				if s, isStr := v.(string); isStr && strings.TrimSpace(s) != "" {
					return strings.TrimSpace(s)
				}
			}
		}
		return ""
	}
	return pick("pub_hex", "pub_key", "pub_key_hex"), pick("priv_hex", "priv_key", "priv_key_hex"), nil
}

func busFormatJSONBytes(raw []byte) ([]byte, bool) {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 {
		return []byte("{}\n"), false
	}
	var pretty bytes.Buffer
	if err := json.Indent(&pretty, trimmed, "", "  "); err != nil {
		return trimmed, false
	}
	pretty.WriteByte('\n')
	return pretty.Bytes(), true
}

func busDoHTTP(method string, baseURL *url.URL, pathAndQuery string, reqBody any, timeout time.Duration) (int, []byte, error) {
	var bodyReader io.Reader
	if reqBody != nil {
		var buf bytes.Buffer
		enc := json.NewEncoder(&buf)
		enc.SetEscapeHTML(false)
		if err := enc.Encode(reqBody); err != nil {
			return 0, nil, err
		}
		bodyReader = &buf
	}
	fullURL := baseURL.String() + pathAndQuery
	req, err := http.NewRequest(method, fullURL, bodyReader)
	if err != nil {
		return 0, nil, err
	}
	if reqBody != nil {
		req.Header.Set("Content-Type", "application/json")
	}
	req.Header.Set("Accept", "application/json")
	// SURF-5: attach ALANG_DAEMON_TOKEN only to loopback addresses or explicitly trusted same-origin hosts
	if tok := strings.TrimSpace(os.Getenv("ALANG_DAEMON_TOKEN")); tok != "" && alang.ShouldSendDaemonToken(baseURL) {
		req.Header.Set("Authorization", "Bearer "+tok)
	}
	client := &http.Client{
		Timeout: timeout,
		CheckRedirect: func(_ *http.Request, _ []*http.Request) error {
			return http.ErrUseLastResponse
		},
	}
	resp, err := client.Do(req)
	if err != nil {
		return 0, nil, err
	}
	defer resp.Body.Close()
	respBytes, err := io.ReadAll(io.LimitReader(resp.Body, 32*1024*1024))
	if err != nil {
		return resp.StatusCode, nil, err
	}
	return resp.StatusCode, respBytes, nil
}

func runBusCmd(args []string) {
	if len(args) < 1 {
		usage()
	}
	sub := strings.ToLower(strings.TrimSpace(args[0]))
	if wantsHelp(args) {
		if sub == "--help" || sub == "-h" || sub == "help" {
			printHelpAndExit("bus")
		}
		printHelpAndExit("bus " + sub)
	}
	rest := args[1:]

	server := strings.TrimSpace(argVal(rest, "--server"))
	var parsedServer *url.URL
	if server != "" {
		u, err := alang.ValidateBusServerURL(server)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "invalid_server_url", "message": err.Error()})
			os.Exit(2)
		}
		parsedServer = u
		server = u.String()
	}
	storeDir := strings.TrimSpace(argVal(rest, "--store"))
	if server == "" && storeDir == "" {
		storeDir = ".alang-cas"
	}
	isTrustedBus := parsedServer == nil || alang.IsLoopbackHost(parsedServer.Host)
	busDispatch := func(method, pathAndQuery string, reqBody any, waitMs int, timeout time.Duration) (int, []byte, error) {
		if parsedServer != nil {
			return busDoHTTP(method, parsedServer, pathAndQuery, reqBody, timeout)
		}
		return alang.ExecuteLocalBus(storeDir, method, pathAndQuery, reqBody, waitMs)
	}

	switch sub {
	case "open":
		valFlags := map[string]bool{"--server": true, "--store": true, "--file": true, "--protocol": true, "--role-key": true, "--cas-memory": true, "--bind-cas-units": true}
		pos := positionalArgs(rest, valFlags)
		filePath := argVal(rest, "--file")
		if filePath == "" && len(pos) >= 1 {
			filePath = pos[0]
		}
		protoName := strings.TrimSpace(argVal(rest, "--protocol"))
		if filePath == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang bus open [--store <dir> | --server <url>] --file <spec.alang> --protocol <name> [--require-signed] [--bind-cas-memory[=u1,u2]] [--cas-memory <u1,u2>] [--role-key role=hex ...]"})
			os.Exit(2)
		}
		src, isAlbc, err := readSpecSource(filePath)
		if err != nil {
			code, exitCode := "cannot_read_file", 2
			if isAlbc {
				code, exitCode = "albc_decode_failed", 1
			}
			printJSON(map[string]any{"ok": false, "error": code, "file": filePath, "message": err.Error()})
			os.Exit(exitCode)
		}
		absPath, err := filepath.Abs(filePath)
		if err != nil {
			absPath = filePath
		}
		baseDir := filepath.Dir(absPath)
		requireSigned := hasFlag(rest, "--require-signed")
		bindCASMemory := hasFlag(rest, "--bind-cas-memory")
		var bindCASUnits []string
		for _, a := range rest {
			if strings.HasPrefix(a, "--bind-cas-memory=") {
				bindCASMemory = true
				for _, part := range strings.Split(strings.TrimPrefix(a, "--bind-cas-memory="), ",") {
					if u := strings.TrimSpace(part); u != "" {
						bindCASUnits = append(bindCASUnits, u)
					}
				}
			}
		}
		for _, val := range append(argVals(rest, "--cas-memory"), argVals(rest, "--bind-cas-units")...) {
			bindCASMemory = true
			for _, part := range strings.Split(val, ",") {
				if u := strings.TrimSpace(part); u != "" {
					bindCASUnits = append(bindCASUnits, u)
				}
			}
		}

		rolePubKeys := map[string]string{}
		for _, rk := range argVals(rest, "--role-key") {
			for _, part := range strings.Split(rk, ",") {
				part = strings.TrimSpace(part)
				if part == "" {
					continue
				}
				eq := strings.IndexByte(part, '=')
				if eq <= 0 || eq >= len(part)-1 {
					printJSON(map[string]any{"ok": false, "error": "invalid_role_key", "message": "invalid --role-key format, expected role=hex: " + part})
					os.Exit(2)
				}
				rName := strings.TrimSpace(part[:eq])
				kHex := strings.TrimSpace(part[eq+1:])
				rolePubKeys[rName] = kHex
			}
		}

		reqBody := map[string]any{
			"source":              src,
			"protocol_name":       protoName,
			"require_signed_al2a": requireSigned,
		}
		if bindCASMemory {
			reqBody["bind_cas_memory"] = true
			if len(bindCASUnits) > 0 {
				reqBody["bind_cas_units"] = bindCASUnits
			}
		}
		// R2-SURF-8: send base_dir only to local or loopback bus to avoid leaking local absolute paths to remote servers
		if isTrustedBus {
			reqBody["base_dir"] = baseDir
		}
		if len(rolePubKeys) > 0 {
			reqBody["role_pub_keys"] = rolePubKeys
		}

		status, respBytes, err := busDispatch(http.MethodPost, "/v1/a2a/session/open", reqBody, 0, 30*time.Second)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "bus_http_error", "message": err.Error()})
			os.Exit(1)
		}
		pretty, okJSON := busFormatJSONBytes(respBytes)
		if okJSON {
			_, _ = os.Stdout.Write(pretty)
		} else {
			printJSON(map[string]any{"ok": status < 400, "http_status": status, "body": string(respBytes)})
		}
		if status >= 400 {
			os.Exit(1)
		}

	case "join":
		sessionID := strings.TrimSpace(argVal(rest, "--session"))
		role := strings.TrimSpace(argVal(rest, "--role"))
		pubHex := strings.TrimSpace(argVal(rest, "--pub"))
		privHex := strings.TrimSpace(argVal(rest, "--priv"))
		popSigHex := strings.TrimSpace(argVal(rest, "--pop-sig"))
		keyFile := strings.TrimSpace(argVal(rest, "--key-file"))
		if keyFile != "" {
			p, k, err := readBusKeyFile(keyFile)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_key_file", "file": keyFile, "message": err.Error()})
				os.Exit(2)
			}
			if pubHex == "" {
				pubHex = p
			}
			if privHex == "" {
				privHex = k
			}
		}
		if privHex != "" {
			privBytes, err := hex.DecodeString(privHex)
			if err != nil || len(privBytes) != ed25519.PrivateKeySize {
				printJSON(map[string]any{"ok": false, "error": "invalid_priv_key", "message": "priv must be a 128-hex (64-byte) Ed25519 private key"})
				os.Exit(2)
			}
			priv := ed25519.PrivateKey(privBytes)
			derivedPub := hex.EncodeToString(priv.Public().(ed25519.PublicKey))
			if pubHex == "" {
				pubHex = derivedPub
			} else if !strings.EqualFold(pubHex, derivedPub) {
				printJSON(map[string]any{"ok": false, "error": "pub_priv_mismatch", "message": "--pub does not match the public key derived from the private key"})
				os.Exit(2)
			}
			// R11: automatically compute and attach Join Proof-of-Possession signature whenever a private key is available (zero extra flags)
			if popSigHex == "" && sessionID != "" && role != "" {
				popSigHex = alang.SignJoinPoP(sessionID, role, priv)
			}
		}
		if sessionID == "" || role == "" || pubHex == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang bus join [--store <dir> | --server <url>] --session <id> --role <role> (--pub <64-hex> | --priv <128-hex> | --key-file <json>)"})
			os.Exit(2)
		}
		reqBody := map[string]any{
			"session_id":  sessionID,
			"role":        role,
			"pub_key_hex": pubHex,
		}
		if popSigHex != "" {
			reqBody["pop_sig_hex"] = popSigHex
		}
		status, respBytes, err := busDispatch(http.MethodPost, "/v1/a2a/session/join", reqBody, 0, 30*time.Second)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "bus_http_error", "message": err.Error()})
			os.Exit(1)
		}
		pretty, okJSON := busFormatJSONBytes(respBytes)
		if okJSON {
			_, _ = os.Stdout.Write(pretty)
		} else {
			printJSON(map[string]any{"ok": status < 400, "http_status": status, "body": string(respBytes)})
		}
		if status >= 400 {
			os.Exit(1)
		}

	case "send":
		sessionID := strings.TrimSpace(argVal(rest, "--session"))
		role := strings.TrimSpace(argVal(rest, "--role"))
		stepID := strings.TrimSpace(argVal(rest, "--step-id"))
		branch := strings.TrimSpace(argVal(rest, "--branch"))
		performative := strings.TrimSpace(argVal(rest, "--performative"))
		payloadRaw := argVal(rest, "--payload")
		residualRaw := argVal(rest, "--residual")
		farkasRaw := argVal(rest, "--farkas")
		ruleInputsRaw := argVal(rest, "--rule-inputs")
		peerUnit := strings.TrimSpace(argVal(rest, "--peer-unit"))
		peerSource := strings.TrimSpace(argVal(rest, "--peer-source"))
		objectiveRaw := argVal(rest, "--objective")
		privHex := strings.TrimSpace(argVal(rest, "--priv"))
		keyFile := strings.TrimSpace(argVal(rest, "--key-file"))
		fencingRaw := strings.TrimSpace(argVal(rest, "--fencing"))
		turnRaw := strings.TrimSpace(argVal(rest, "--turn"))
		protoHashHex := strings.TrimSpace(argVal(rest, "--proto-hash"))
		kindRaw := strings.TrimSpace(argVal(rest, "--kind"))

		if sessionID == "" || role == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang bus send --server <url> --session <id> --role <role> [--branch <bname>] [--performative <p>] [--payload <json|@file>] [--residual <json|@file>] [--farkas <json|@file>] [--rule-inputs <json|@file>] [--priv <128-hex> | --key-file <json>] [--fencing <uint64>] [--turn <uint16>] [--proto-hash <64-hex>] [--kind <0..3>]"})
			os.Exit(2)
		}

		parseOptAny := func(flagName, raw string) (any, bool) {
			if strings.TrimSpace(raw) == "" {
				return nil, false
			}
			b, err := readAtOrInlineJSON(raw)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_" + flagName, "message": err.Error()})
				os.Exit(2)
			}
			var val any
			if err := decodeNumberJSON(b, &val); err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_" + flagName + "_json", "message": err.Error()})
				os.Exit(2)
			}
			return val, true
		}

		payloadVal, hasPayload := parseOptAny("payload", payloadRaw)
		residualVal, hasResidual := parseOptAny("residual", residualRaw)
		farkasVal, hasFarkas := parseOptAny("farkas", farkasRaw)
		var ruleInputsVal map[string]map[string]any
		hasRuleInputs := false
		if strings.TrimSpace(ruleInputsRaw) != "" {
			b, rErr := readAtOrInlineJSON(ruleInputsRaw)
			if rErr != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_rule_inputs", "message": rErr.Error()})
				os.Exit(2)
			}
			ri, dErr := decodeRuleInputsFriendly(b)
			if dErr != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_rule_inputs_json", "message": dErr.Error()})
				os.Exit(2)
			}
			ruleInputsVal = ri
			hasRuleInputs = len(ri) > 0
		}
		objectiveVal, hasObjective := parseOptAny("objective", objectiveRaw)
		keepKnown := hasFlag(rest, "--keep-known") && !hasFlag(rest, "--redact-known")
		if hasResidual && !keepKnown {
			residualVal = alang.SanitizeResidualKnownAny(residualVal)
		}

		if privHex == "" && keyFile != "" {
			_, k, err := readBusKeyFile(keyFile)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_key_file", "file": keyFile, "message": err.Error()})
				os.Exit(2)
			}
			// R2-SURF-2: missing private key in --key-file must fail closed; never silently downgrade to unsigned plaintext
			if k == "" {
				printJSON(map[string]any{"ok": false, "error": "missing_priv_key_in_key_file", "file": keyFile, "message": "specified --key-file is missing priv_key / priv_hex / priv_key_hex; refusing to silently downgrade to unsigned send"})
				os.Exit(2)
			}
			privHex = k
		}

		reqBody := map[string]any{
			"session_id": sessionID,
			"role":       role,
		}
		if stepID != "" {
			reqBody["step_id"] = stepID
		}
		if branch != "" {
			reqBody["branch"] = branch
		}
		if performative != "" {
			reqBody["performative"] = performative
		}
		if hasPayload {
			reqBody["payload"] = payloadVal
		}
		if hasResidual {
			reqBody["residual"] = residualVal
		}
		if hasFarkas {
			reqBody["farkas_proof"] = farkasVal
		}
		if hasRuleInputs {
			reqBody["rule_inputs"] = ruleInputsVal
		}
		if peerUnit != "" {
			reqBody["peer_unit"] = peerUnit
		}
		if peerSource != "" {
			reqBody["peer_source"] = peerSource
		}
		if hasObjective {
			reqBody["objective"] = objectiveVal
		}

		if privHex != "" {
			privBytes, err := hex.DecodeString(privHex)
			if err != nil || len(privBytes) != ed25519.PrivateKeySize {
				printJSON(map[string]any{"ok": false, "error": "invalid_priv_key", "message": "priv must be a 128-hex (64-byte) Ed25519 private key"})
				os.Exit(2)
			}
			var fencing uint64 = 1
			hasExplicitFencing := fencingRaw != ""
			if hasExplicitFencing {
				v, err := strconv.ParseUint(fencingRaw, 10, 64)
				if err != nil {
					printJSON(map[string]any{"ok": false, "error": "invalid_fencing", "message": err.Error()})
					os.Exit(2)
				}
				fencing = v
			}

			// F21 + R2-SURF-2: query inbox to auto-fill omitted proto_hash, next_fencing, turn_counter, and state_id only on local/trusted loopback buses;
			// on non-loopback remotes without explicit --turn, keep turnCounter 0 (avoiding E_TURN_MISMATCH from turn 2) and never trust remote headers to alter signed content.
			var stateID uint16
			var turnCounter uint16
			hasExplicitTurn := turnRaw != ""
			if hasExplicitTurn {
				tv, err := strconv.ParseUint(turnRaw, 10, 16)
				if err != nil {
					printJSON(map[string]any{"ok": false, "error": "invalid_turn", "message": err.Error()})
					os.Exit(2)
				}
				turnCounter = uint16(tv)
			}
			var deadlineMicros uint32
			usedInboxState := false
			needInboxAutoFill := protoHashHex == "" || !hasExplicitFencing || !hasExplicitTurn
			if isTrustedBus && sessionID != "" && needInboxAutoFill {
				q := "/v1/a2a/session/inbox?session_id=" + url.QueryEscape(sessionID) + "&since_seq=0"
				if stCode, stBytes, stErr := busDispatch(http.MethodGet, q, nil, 0, 10*time.Second); stErr == nil && stCode < 400 {
					var snap struct {
						ProtocolHash      string            `json:"protocol_hash"`
						NextFencingByRole map[string]uint64 `json:"next_fencing_by_role"`
						State             *struct {
							TurnCount         int      `json:"turn_count"`
							DeadlineUnixMicro int64    `json:"deadline_unix_micro"`
							History           []string `json:"history"`
						} `json:"state"`
						Messages []struct {
							FromRole         string `json:"from_role"`
							VerifiedEnvelope *struct {
								FencingToken uint64 `json:"fencing_token"`
								ProtocolHash string `json:"protocol_hash"`
							} `json:"verified_envelope"`
						} `json:"messages"`
					}
					if json.Unmarshal(stBytes, &snap) == nil {
						if protoHashHex == "" {
							if strings.TrimSpace(snap.ProtocolHash) != "" {
								protoHashHex = strings.TrimSpace(snap.ProtocolHash)
							} else {
								for i := len(snap.Messages) - 1; i >= 0; i-- {
									if snap.Messages[i].VerifiedEnvelope != nil && strings.TrimSpace(snap.Messages[i].VerifiedEnvelope.ProtocolHash) != "" {
										protoHashHex = strings.TrimSpace(snap.Messages[i].VerifiedEnvelope.ProtocolHash)
										break
									}
								}
							}
						}
						if !hasExplicitFencing {
							if nf, ok := snap.NextFencingByRole[role]; ok && nf > 0 {
								fencing = nf
							} else {
								var maxRoleFencing uint64
								for _, m := range snap.Messages {
									if m.FromRole == role && m.VerifiedEnvelope != nil && m.VerifiedEnvelope.FencingToken > maxRoleFencing {
										maxRoleFencing = m.VerifiedEnvelope.FencingToken
									}
								}
								if maxRoleFencing > 0 {
									fencing = maxRoleFencing + 1
								}
							}
						}
						if snap.State != nil {
							if len(snap.State.History) >= 0 && len(snap.State.History) <= math.MaxUint16 &&
								snap.State.TurnCount >= 0 && snap.State.TurnCount+1 <= math.MaxUint16 {
								stateID = uint16(len(snap.State.History))
								if !hasExplicitTurn {
									turnCounter = uint16(snap.State.TurnCount + 1)
								}
								usedInboxState = true
							}
							if snap.State.DeadlineUnixMicro > 0 {
								rem := snap.State.DeadlineUnixMicro - time.Now().UnixMicro()
								if rem < 0 {
									rem = 0
								}
								if rem > math.MaxUint32 {
									rem = math.MaxUint32
								}
								deadlineMicros = uint32(rem)
							}
						}
					}
				}
				// On turn 1 with no prior messages or legacy inbox without top-level protocol_hash, fetch protocol_hash from trusted bus transcript
				if protoHashHex == "" {
					tq := "/v1/a2a/session/transcript?session_id=" + url.QueryEscape(sessionID)
					if trCode, trBytes, trErr := busDispatch(http.MethodGet, tq, nil, 0, 10*time.Second); trErr == nil && trCode < 400 {
						var trSnap struct {
							ProtocolHash string `json:"protocol_hash"`
						}
						if json.Unmarshal(trBytes, &trSnap) == nil && strings.TrimSpace(trSnap.ProtocolHash) != "" {
							protoHashHex = strings.TrimSpace(trSnap.ProtocolHash)
						}
					}
				}
			}

			var protoHash [32]byte
			if protoHashHex != "" {
				hb, err := hex.DecodeString(protoHashHex)
				if err != nil || len(hb) != 32 {
					printJSON(map[string]any{"ok": false, "error": "invalid_proto_hash", "message": "--proto-hash must be a 64-hex (32-byte) SHA-256"})
					os.Exit(2)
				}
				copy(protoHash[:], hb)
			}
			kind := uint16(0)
			if hasResidual {
				kind = 1
			}
			if kindRaw != "" {
				kv, err := strconv.ParseUint(kindRaw, 10, 16)
				if err != nil || kv > 3 {
					printJSON(map[string]any{"ok": false, "error": "invalid_kind", "message": "--kind must be an integer in 0..3"})
					os.Exit(2)
				}
				kind = uint16(kv)
			}
			if !usedInboxState {
				stateID = kind
			}

			bundle := map[string]any{
				"_al2a_bundle":         true,
				"session_id":           sessionID,
				"payload_kind":         kind,
				"timestamp_unix_micro": uint64(time.Now().UnixMicro()),
			}
			if hasPayload {
				bundle["payload"] = payloadVal
			}
			if hasResidual {
				bundle["residual"] = residualVal
			}
			if hasFarkas {
				bundle["farkas_proof"] = farkasVal
			}
			if hasRuleInputs {
				bundle["rule_inputs"] = ruleInputsVal
			}
			if performative != "" {
				bundle["performative"] = performative
			}
			if branch != "" {
				bundle["branch"] = branch
			}
			if stepID != "" {
				bundle["step_id"] = stepID
			}
			var bundleBuf bytes.Buffer
			bEnc := json.NewEncoder(&bundleBuf)
			bEnc.SetEscapeHTML(false)
			if err := bEnc.Encode(bundle); err != nil {
				printJSON(map[string]any{"ok": false, "error": "marshal_bundle_failed", "message": err.Error()})
				os.Exit(1)
			}
			env := alang.A2AEnvelope{
				FencingToken:   fencing,
				ProtocolHash:   protoHash,
				StateID:        stateID,
				TurnCounter:    turnCounter,
				DeadlineMicros: deadlineMicros,
				AncestryMask:   alang.ExtractJSONAncestryMask(payloadVal),
				SessionHash:    alang.ComputeSessionHash16(sessionID),
				Payload:        bytes.TrimSpace(bundleBuf.Bytes()),
			}
			wire, err := alang.EncodeA2AEnvelope(env, ed25519.PrivateKey(privBytes))
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "al2a_encode_failed", "message": err.Error()})
				os.Exit(1)
			}
			reqBody["al2a_wire_base64"] = base64.StdEncoding.EncodeToString(wire)
		}

		status, respBytes, err := busDispatch(http.MethodPost, "/v1/a2a/session/step", reqBody, 0, 45*time.Second)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "bus_http_error", "message": err.Error()})
			os.Exit(1)
		}
		pretty, okJSON := busFormatJSONBytes(respBytes)
		if okJSON {
			_, _ = os.Stdout.Write(pretty)
		} else {
			printJSON(map[string]any{"ok": status < 400, "http_status": status, "body": string(respBytes)})
		}
		if status >= 400 {
			os.Exit(1)
		}

	case "inbox":
		sessionID := strings.TrimSpace(argVal(rest, "--session"))
		role := strings.TrimSpace(argVal(rest, "--role"))
		sinceRaw := strings.TrimSpace(argVal(rest, "--since"))
		if sinceRaw == "" {
			sinceRaw = strings.TrimSpace(argVal(rest, "--since-seq"))
		}
		waitMsRaw := strings.TrimSpace(argVal(rest, "--wait-ms"))
		if sessionID == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang bus inbox [--store <dir> | --server <url>] --session <id> [--role <role>] [--since <seq>] [--wait-ms <ms>]"})
			os.Exit(2)
		}
		if parsedServer == nil {
			if _, stErr := os.Stat(storeDir); os.IsNotExist(stErr) {
				printJSON(map[string]any{"ok": false, "error": "session_not_found"})
				os.Exit(1)
			}
		}
		q := url.Values{}
		q.Set("session_id", sessionID)
		if role != "" {
			q.Set("role", role)
		}
		if sinceRaw != "" {
			q.Set("since_seq", sinceRaw)
		}
		waitMsVal := 0
		timeout := 45 * time.Second
		if waitMsRaw != "" {
			if ms, err := strconv.Atoi(waitMsRaw); err == nil && ms > 0 {
				if ms > 30000 {
					ms = 30000
				}
				waitMsVal = ms
				q.Set("wait_ms", strconv.Itoa(ms))
				t := time.Duration(ms)*time.Millisecond + 15*time.Second
				if t > timeout {
					timeout = t
				}
			}
		}
		status, respBytes, err := busDispatch(http.MethodGet, "/v1/a2a/session/inbox?"+q.Encode(), nil, waitMsVal, timeout)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "bus_http_error", "message": err.Error()})
			os.Exit(1)
		}
		pretty, okJSON := busFormatJSONBytes(respBytes)
		if okJSON {
			_, _ = os.Stdout.Write(pretty)
		} else {
			printJSON(map[string]any{"ok": status < 400, "http_status": status, "body": string(respBytes)})
		}
		if status >= 400 {
			os.Exit(1)
		}

	case "transcript":
		sessionID := strings.TrimSpace(argVal(rest, "--session"))
		outFile := strings.TrimSpace(argVal(rest, "--out"))
		if sessionID == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang bus transcript --server <url> --session <id> [--out <file.json>]"})
			os.Exit(2)
		}
		if parsedServer == nil {
			if _, stErr := os.Stat(storeDir); os.IsNotExist(stErr) {
				printJSON(map[string]any{"ok": false, "error": "session_not_found"})
				os.Exit(1)
			}
		}
		q := url.Values{}
		q.Set("session_id", sessionID)
		status, respBytes, err := busDispatch(http.MethodGet, "/v1/a2a/session/transcript?"+q.Encode(), nil, 0, 30*time.Second)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "bus_http_error", "message": err.Error()})
			os.Exit(1)
		}
		pretty, okJSON := busFormatJSONBytes(respBytes)
		if outFile != "" && status < 400 {
			writeBytes := respBytes
			if okJSON {
				writeBytes = pretty
			}
			// R2-SURF-8: write transcript with 0600 permissions and refuse symlink overwrites
			if err := safeWriteFileNoSymlink(outFile, writeBytes, 0o600); err != nil {
				printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": err.Error()})
				os.Exit(2)
			}
		}
		if okJSON {
			_, _ = os.Stdout.Write(pretty)
		} else {
			printJSON(map[string]any{"ok": status < 400, "http_status": status, "body": string(respBytes)})
		}
		if status >= 400 {
			os.Exit(1)
		}

	default:
		usage()
	}
}

func runGrammarCmd(args []string) {
	valFlags := map[string]bool{"--format": true, "--spec": true, "--out": true}
	pos := positionalArgs(args, valFlags)
	format := strings.ToLower(strings.TrimSpace(argVal(args, "--format")))
	if format == "" {
		format = "gbnf"
	}
	specFile := argVal(args, "--spec")
	if specFile == "" && len(pos) >= 1 {
		specFile = pos[0]
	}
	outFile := argVal(args, "--out")

	var astPtr *alang.ProgramAst
	if specFile != "" {
		src, isAlbc, err := readSpecSource(specFile)
		if err != nil {
			code, exitCode := "cannot_read_file", 2
			if isAlbc {
				code, exitCode = "albc_decode_failed", 1
			}
			printJSON(map[string]any{"ok": false, "error": code, "file": specFile, "message": err.Error()})
			os.Exit(exitCode)
		}
		res := alang.Compile(src, alang.CompileOptions{
			Z3:         false,
			Strict:     false,
			SourceName: filepath.Base(specFile),
			BaseDir:    filepath.Dir(specFile),
		})
		if !res.Ok {
			printJSON(singleReport(specFile, res, false, nil))
			os.Exit(1)
		}
		astCopy := res.Ast
		astPtr = &astCopy
	}

	grammar, err := alang.ExportConstrainedGrammar(format, astPtr)
	if err != nil {
		printJSON(map[string]any{"ok": false, "error": "invalid_grammar_format", "format": format, "message": err.Error()})
		os.Exit(2)
	}

	if outFile != "" {
		if err := os.MkdirAll(filepath.Dir(outFile), 0o755); err != nil {
			printJSON(map[string]any{"ok": false, "error": "mkdir_failed", "out": outFile, "message": err.Error()})
			os.Exit(2)
		}
		if err := os.WriteFile(outFile, []byte(grammar), 0o644); err != nil {
			printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": err.Error()})
			os.Exit(2)
		}
		rep := map[string]any{
			"ok":     true,
			"format": format,
			"out":    filepath.ToSlash(outFile),
			"bytes":  len(grammar),
		}
		if specFile != "" {
			rep["spec"] = filepath.ToSlash(specFile)
		}
		printJSON(rep)
		return
	}

	if strings.HasSuffix(grammar, "\n") {
		fmt.Print(grammar)
	} else {
		fmt.Println(grammar)
	}
}

func runCompleteCmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("complete")
	}
	valFlags := map[string]bool{"--prefix": true}
	pos := positionalArgs(args, valFlags)
	prefixArg := argVal(args, "--prefix")
	if prefixArg == "" && len(pos) >= 1 {
		prefixArg = pos[0]
	}
	if prefixArg == "" && !hasFlag(args, "--prefix") {
		usage()
	}

	prefixText := prefixArg
	if prefixArg == "-" {
		raw, err := io.ReadAll(os.Stdin)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "stdin_read_failed", "message": err.Error()})
			os.Exit(2)
		}
		prefixText = string(raw)
	} else if strings.HasPrefix(prefixArg, "@") {
		filePath := prefixArg[1:]
		raw, err := os.ReadFile(filePath)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_prefix_file", "file": filePath, "message": err.Error()})
			os.Exit(2)
		}
		prefixText = string(raw)
	}

	pv := alang.ValidateAndCompleteALIRPrefix(prefixText)
	printJSON(pv)
}

func parseProofCertList(data []byte) ([]alang.ProofCertificate, error) {
	trimmed := bytes.TrimSpace(data)
	if len(trimmed) == 0 {
		return nil, fmt.Errorf("empty certificate payload")
	}
	if trimmed[0] == '[' {
		var list []alang.ProofCertificate
		if err := decodeNumberJSON(trimmed, &list); err != nil {
			return nil, err
		}
		return list, nil
	}
	var wrapper struct {
		Certificates []alang.ProofCertificate `json:"certificates"`
	}
	if err := decodeNumberJSON(trimmed, &wrapper); err == nil && len(wrapper.Certificates) > 0 {
		return wrapper.Certificates, nil
	}
	var single alang.ProofCertificate
	if err := decodeNumberJSON(trimmed, &single); err != nil {
		return nil, err
	}
	if single.Unit == "" && single.ModuleHash == "" {
		return nil, fmt.Errorf("invalid proof certificate JSON")
	}
	return []alang.ProofCertificate{single}, nil
}

func runCertCmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("cert")
	}
	if len(args) < 1 {
		usage()
	}
	sub := strings.ToLower(strings.TrimSpace(args[0]))
	rest := args[1:]

	switch sub {
	case "issue":
		valFlags := map[string]bool{"--out": true, "--priv": true, "--file": true}
		pos := positionalArgs(rest, valFlags)
		specFile := argVal(rest, "--file")
		if specFile == "" && len(pos) >= 1 {
			specFile = pos[0]
		}
		if specFile == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_spec", "message": "usage: alang cert issue <spec_file> [--out <cert.json>] [--priv <hex>] [--allow-warnings]"})
			os.Exit(2)
		}
		outFile := argVal(rest, "--out")
		privHex := argVal(rest, "--priv")
		// R15 / SURF-10: strict mode (Strict=true) is enabled by default; explicit --allow-warnings is required to issue with warnings
		strict := !hasFlag(rest, "--allow-warnings")

		src, isAlbc, err := readSpecSource(specFile)
		if err != nil {
			code, exitCode := "cannot_read_file", 2
			if isAlbc {
				code, exitCode = "albc_decode_failed", 1
			}
			printJSON(map[string]any{"ok": false, "error": code, "file": specFile, "message": err.Error()})
			os.Exit(exitCode)
		}
		res := alang.Compile(src, alang.CompileOptions{
			Z3:         true,
			Strict:     strict,
			SourceName: filepath.Base(specFile),
			BaseDir:    filepath.Dir(specFile),
		})
		if !res.Ok {
			printJSON(singleReport(specFile, res, true, nil))
			os.Exit(1)
		}
		certs, notCertified, err := alang.IssueCheckedProofCertificates(res.Ast, res.Proofs, privHex)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cert_issue_failed", "file": filepath.ToSlash(specFile), "message": err.Error()})
			os.Exit(1)
		}
		rep := map[string]any{
			"ok":           true,
			"file":         filepath.ToSlash(specFile),
			"strict":       strict,
			"count":        len(certs),
			"certificates": certs,
		}
		if len(notCertified) > 0 {
			rep["not_certified"] = notCertified
		}
		if outFile != "" {
			var buf bytes.Buffer
			enc := json.NewEncoder(&buf)
			enc.SetEscapeHTML(false)
			enc.SetIndent("", "  ")
			if err := enc.Encode(certs); err != nil {
				printJSON(map[string]any{"ok": false, "error": "marshal_failed", "message": err.Error()})
				os.Exit(1)
			}
			if err := safeWriteFileNoSymlink(outFile, buf.Bytes(), 0o644); err != nil {
				printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": err.Error()})
				os.Exit(2)
			}
			rep["out"] = filepath.ToSlash(outFile)
		}
		printJSON(rep)

	case "verify":
		valFlags := map[string]bool{"--cert": true, "--file": true, "--trust-pub": true}
		pos := positionalArgs(rest, valFlags)
		specFile := argVal(rest, "--file")
		certRaw := argVal(rest, "--cert")
		if specFile == "" && len(pos) >= 1 {
			specFile = pos[0]
		}
		if certRaw == "" && len(pos) >= 2 {
			certRaw = pos[1]
		}
		if specFile == "" || certRaw == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang cert verify <spec_file> --cert <cert.json> [--require-sig] [--trust-pub <64-hex>] [--strict-complete]"})
			os.Exit(2)
		}
		requireSig := hasFlag(rest, "--require-sig")
		requireComplete := hasFlag(rest, "--strict-complete")
		var trustedPubs []string
		for _, tp := range argVals(rest, "--trust-pub") {
			for _, part := range strings.Split(tp, ",") {
				if p := strings.TrimSpace(part); p != "" {
					trustedPubs = append(trustedPubs, p)
				}
			}
		}
		src, isAlbc, err := readSpecSource(specFile)
		if err != nil {
			code, exitCode := "cannot_read_file", 2
			if isAlbc {
				code, exitCode = "albc_decode_failed", 1
			}
			printJSON(map[string]any{"ok": false, "error": code, "file": specFile, "message": err.Error()})
			os.Exit(exitCode)
		}
		res := alang.Compile(src, alang.CompileOptions{
			Z3:         false,
			Strict:     false,
			SourceName: filepath.Base(specFile),
			BaseDir:    filepath.Dir(specFile),
		})
		if !res.Ok {
			printJSON(singleReport(specFile, res, false, nil))
			os.Exit(1)
		}
		certBytes, err := readJSONOrFile(certRaw)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_cert", "message": err.Error()})
			os.Exit(2)
		}
		certs, err := parseProofCertList(certBytes)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "invalid_cert_json", "message": err.Error()})
			os.Exit(2)
		}
		verifyOpts := alang.ProofCertVerifyOptions{
			RequireSignature:      requireSig,
			TrustedPubKeys:        trustedPubs,
			RequireStrictComplete: requireComplete,
		}
		allOk := len(certs) > 0
		allIntegrityOk := len(certs) > 0
		allSigVerified := len(certs) > 0
		results := make([]map[string]any, 0, len(certs))
		for _, c := range certs {
			integrityOk, sigVerified, vErr := alang.VerifyProofCertificateStatus(c, res.Ast, verifyOpts)
			itemOk := vErr == nil
			if !itemOk {
				allOk = false
			}
			if !integrityOk {
				allIntegrityOk = false
			}
			if !sigVerified {
				allSigVerified = false
			}
			item := map[string]any{
				"unit":               c.Unit,
				"kind":               c.Kind,
				"farkas_proofs":      len(c.FarkasProofs),
				"ok":                 itemOk,
				"integrity_ok":       integrityOk,
				"signature_verified": sigVerified,
			}
			if vErr != nil {
				item["error"] = vErr.Error()
			}
			results = append(results, item)
		}
		printJSON(map[string]any{
			"ok":                 allOk,
			"integrity_ok":       allIntegrityOk,
			"signature_verified": allSigVerified,
			"file":               filepath.ToSlash(specFile),
			"verified":           len(certs),
			"results":            results,
		})
		if !allOk {
			os.Exit(1)
		}

	default:
		usage()
	}
}

func runCASCmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("cas")
	}
	if len(args) < 1 {
		usage()
	}
	sub := strings.ReplaceAll(strings.ToLower(strings.TrimSpace(args[0])), "_", "-")
	rest := args[1:]

	switch sub {
	case "commit":
		valFlags := map[string]bool{"--store": true, "--file": true, "--author": true, "--priv": true, "--cap-token": true}
		pos := positionalArgs(rest, valFlags)
		storeDir := strings.TrimSpace(argVal(rest, "--store"))
		if storeDir == "" {
			storeDir = ".alang-cas"
		}
		filePath := argVal(rest, "--file")
		if filePath == "" && len(pos) >= 1 {
			filePath = pos[0]
		}
		if filePath == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang cas commit [--store <dir>] --file <spec> [--human-authorized] [--cap-token <json|@file>] [--author <name>] [--priv <hex>]"})
			os.Exit(2)
		}
		humanAuth := hasFlag(rest, "--human-authorized")
		author := argVal(rest, "--author")
		privHex := argVal(rest, "--priv")
		capTokenRaw := argVal(rest, "--cap-token")
		var capTok *alang.CapabilityToken
		if strings.TrimSpace(capTokenRaw) != "" {
			tb, tErr := readJSONArg(capTokenRaw)
			if tErr != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_cap_token", "message": tErr.Error()})
				os.Exit(2)
			}
			parsed, pErr := parseAndValidateCapabilityToken(tb)
			if pErr != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_cap_token_json", "message": pErr.Error()})
				os.Exit(2)
			}
			capTok = parsed
		}

		store, err := alang.OpenCASStore(storeDir)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cas_open_failed", "store": storeDir, "message": err.Error()})
			os.Exit(1)
		}
		src, isAlbc, err := readSpecSource(filePath)
		if err != nil {
			code, exitCode := "cannot_read_file", 2
			if isAlbc {
				code, exitCode = "albc_decode_failed", 1
			}
			printJSON(map[string]any{"ok": false, "error": code, "file": filePath, "message": err.Error()})
			os.Exit(exitCode)
		}
		receipt, err := store.CommitModuleWithAuth(src, filepath.Dir(filePath), humanAuth, capTok, author, privHex)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cas_commit_error", "message": err.Error(), "receipt": receipt})
			os.Exit(1)
		}
		printJSON(receipt)
		if !receipt.Ok {
			os.Exit(1)
		}

	case "init-trust":
		storeDir := strings.TrimSpace(argVal(rest, "--store"))
		if storeDir == "" {
			storeDir = ".alang-cas"
		}
		pubHex := strings.TrimSpace(argVal(rest, "--pub"))
		keyFile := strings.TrimSpace(argVal(rest, "--key-file"))
		if pubHex == "" && keyFile != "" {
			p, _, err := readBusKeyFile(keyFile)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_key_file", "file": keyFile, "message": err.Error()})
				os.Exit(2)
			}
			pubHex = p
		}
		if pubHex == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_pub", "message": "usage: alang cas init-trust [--store <dir>] (--pub <64-hex> | --key-file <json>)"})
			os.Exit(2)
		}
		store, err := alang.OpenCASStore(storeDir)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cas_open_failed", "store": storeDir, "message": err.Error()})
			os.Exit(1)
		}
		if err := store.InitHumanTrust(pubHex); err != nil {
			printJSON(map[string]any{"ok": false, "error": "init_trust_failed", "message": err.Error()})
			os.Exit(1)
		}
		printJSON(map[string]any{"ok": true, "store_dir": filepath.ToSlash(storeDir), "pinned_human_pub": strings.ToLower(pubHex)})

	case "rotate-trust":
		storeDir := strings.TrimSpace(argVal(rest, "--store"))
		if storeDir == "" {
			storeDir = ".alang-cas"
		}
		newPubHex := strings.TrimSpace(argVal(rest, "--new-pub"))
		newKeyFile := strings.TrimSpace(argVal(rest, "--new-key-file"))
		if newPubHex == "" && newKeyFile != "" {
			p, _, err := readBusKeyFile(newKeyFile)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_new_key_file", "file": newKeyFile, "message": err.Error()})
				os.Exit(2)
			}
			newPubHex = p
		}
		oldSigHex := strings.TrimSpace(argVal(rest, "--old-sig"))
		if oldSigHex == "" {
			oldSigHex = strings.TrimSpace(argVal(rest, "--sig"))
		}
		oldPrivHex := strings.TrimSpace(argVal(rest, "--old-priv"))
		oldKeyFile := strings.TrimSpace(argVal(rest, "--old-key-file"))
		if oldSigHex == "" && oldPrivHex == "" && oldKeyFile != "" {
			_, k, err := readBusKeyFile(oldKeyFile)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_old_key_file", "file": oldKeyFile, "message": err.Error()})
				os.Exit(2)
			}
			oldPrivHex = k
		}
		if newPubHex == "" || (oldSigHex == "" && oldPrivHex == "") {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang cas rotate-trust [--store <dir>] (--new-pub <64-hex> | --new-key-file <json>) (--old-sig <128-hex> | --old-priv <128-hex> | --old-key-file <json>) [--author <name>]"})
			os.Exit(2)
		}
		if oldSigHex == "" && oldPrivHex != "" {
			privBytes, err := hex.DecodeString(oldPrivHex)
			if err != nil || len(privBytes) != ed25519.PrivateKeySize {
				printJSON(map[string]any{"ok": false, "error": "invalid_old_priv", "message": "--old-priv must be a 128-hex (64-byte) Ed25519 private key"})
				os.Exit(2)
			}
			oldPriv := ed25519.PrivateKey(privBytes)
			oldPubHex := hex.EncodeToString(oldPriv.Public().(ed25519.PublicKey))
			oldSigHex = alang.SignTrustRotation(oldPubHex, newPubHex, oldPriv)
		}
		if _, statErr := os.Stat(storeDir); os.IsNotExist(statErr) {
			printJSON(map[string]any{"ok": false, "error": "rotate_trust_failed", "message": "E_TRUST_NOT_INITIALIZED: trust/human.pub is not initialized"})
			os.Exit(1)
		}
		author := strings.TrimSpace(argVal(rest, "--author"))
		store, err := alang.OpenCASStore(storeDir)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cas_open_failed", "store": storeDir, "message": err.Error()})
			os.Exit(1)
		}
		if err := store.RotateHumanTrust(newPubHex, oldSigHex, author); err != nil {
			printJSON(map[string]any{"ok": false, "error": "rotate_trust_failed", "message": err.Error()})
			os.Exit(1)
		}
		printJSON(map[string]any{
			"ok":               true,
			"store_dir":        filepath.ToSlash(storeDir),
			"pinned_human_pub": strings.ToLower(newPubHex),
			"merkle_root":      store.ComputeMerkleRoot(),
		})

	case "authorize-relax":
		valFlags := map[string]bool{"--file": true, "--spec-hash": true, "--priv": true, "--key-file": true, "--id": true, "--gates": true, "--ttl-sec": true, "--out": true}
		pos := positionalArgs(rest, valFlags)
		filePath := strings.TrimSpace(argVal(rest, "--file"))
		if filePath == "" && len(pos) >= 1 {
			filePath = pos[0]
		}
		specHash := strings.TrimSpace(argVal(rest, "--spec-hash"))
		privHex := strings.TrimSpace(argVal(rest, "--priv"))
		keyFile := strings.TrimSpace(argVal(rest, "--key-file"))
		if privHex == "" && keyFile != "" {
			_, k, kErr := readBusKeyFile(keyFile)
			if kErr != nil {
				printJSON(map[string]any{"ok": false, "error": "cannot_read_key_file", "file": keyFile, "message": kErr.Error()})
				os.Exit(2)
			}
			privHex = k
		}
		if privHex == "" || (filePath == "" && specHash == "") {
			printJSON(map[string]any{"ok": false, "error": "missing_args", "message": "usage: alang cas authorize-relax (--file <spec> | --spec-hash <64-hex>) (--priv <128-hex> | --key-file <json>) [--gates <g1,g2>] [--id <id>] [--ttl-sec <sec>] [--out <token.json>]"})
			os.Exit(2)
		}
		privBytes, err := hex.DecodeString(privHex)
		if err != nil || len(privBytes) != ed25519.PrivateKeySize {
			printJSON(map[string]any{"ok": false, "error": "invalid_priv_key", "message": "priv must be a 128-hex (64-byte) Ed25519 private key"})
			os.Exit(2)
		}
		if filePath != "" {
			src, isAlbc, err := readSpecSource(filePath)
			if err != nil {
				code, exitCode := "cannot_read_file", 2
				if isAlbc {
					code, exitCode = "albc_decode_failed", 1
				}
				printJSON(map[string]any{"ok": false, "error": code, "file": filePath, "message": err.Error()})
				os.Exit(exitCode)
			}
			computedHash, err := alang.ComputeRelaxationSpecHash(src, filepath.Dir(filePath))
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "compute_spec_hash_failed", "file": filePath, "message": err.Error()})
				os.Exit(1)
			}
			if specHash != "" && !strings.EqualFold(specHash, computedHash) {
				printJSON(map[string]any{"ok": false, "error": "spec_hash_mismatch", "expected": computedHash, "got": specHash})
				os.Exit(2)
			}
			specHash = computedHash
		}
		ttlSec := int64(alang.DefaultCapabilityTTLSec)
		if ttlRaw := strings.TrimSpace(argVal(rest, "--ttl-sec")); ttlRaw != "" {
			sec, err := strconv.ParseInt(ttlRaw, 10, 64)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_ttl_sec", "message": err.Error()})
				os.Exit(2)
			}
			if err := alang.ValidateCapabilityTTLSec(sec); err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_ttl_sec", "message": err.Error()})
				os.Exit(2)
			}
			ttlSec = sec
		}
		var gates []string
		for _, g := range strings.Split(argVal(rest, "--gates"), ",") {
			if t := strings.TrimSpace(g); t != "" {
				gates = append(gates, t)
			}
		}
		tokID := strings.TrimSpace(argVal(rest, "--id"))
		signed, err := alang.SignRelaxationCapToken(ed25519.PrivateKey(privBytes), tokID, specHash, gates, ttlSec)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "authorize_relax_failed", "message": err.Error()})
			os.Exit(1)
		}
		outFile := strings.TrimSpace(argVal(rest, "--out"))
		if outFile != "" {
			var buf bytes.Buffer
			enc := json.NewEncoder(&buf)
			enc.SetEscapeHTML(false)
			enc.SetIndent("", "  ")
			if err := enc.Encode(signed); err != nil {
				printJSON(map[string]any{"ok": false, "error": "marshal_failed", "message": err.Error()})
				os.Exit(1)
			}
			if wErr := safeWriteFileNoSymlink(outFile, buf.Bytes(), 0o600); wErr != nil {
				printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": wErr.Error()})
				os.Exit(2)
			}
		}
		printJSON(signed)

	case "history":
		storeDir := strings.TrimSpace(argVal(rest, "--store"))
		if storeDir == "" {
			storeDir = ".alang-cas"
		}
		unitFilter := strings.TrimSpace(argVal(rest, "--unit"))
		compact := hasFlag(rest, "--compact")
		store, err := alang.OpenCASStoreReadOnly(storeDir)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cas_open_failed", "store": storeDir, "message": err.Error()})
			os.Exit(1)
		}
		rep, err := store.HistoryDiff(unitFilter)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cas_history_failed", "message": err.Error()})
			os.Exit(1)
		}
		if compact {
			fmt.Print(alang.FormatHistoryCompact(rep))
			return
		}
		printJSON(rep)

	case "audit":
		valFlags := map[string]bool{"--store": true, "--index": true, "--unit": true}
		_ = positionalArgs(rest, valFlags)
		storeDir := strings.TrimSpace(argVal(rest, "--store"))
		if storeDir == "" {
			storeDir = ".alang-cas"
		}
		store, err := alang.OpenCASStoreReadOnly(storeDir)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cas_open_failed", "store": storeDir, "message": err.Error()})
			os.Exit(1)
		}
		if hasFlag(rest, "--diff") {
			rep, err := store.HistoryDiff(strings.TrimSpace(argVal(rest, "--unit")))
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cas_history_failed", "message": err.Error()})
				os.Exit(1)
			}
			if hasFlag(rest, "--compact") {
				fmt.Print(alang.FormatHistoryCompact(rep))
				return
			}
			printJSON(rep)
			return
		}
		indexRaw := argVal(rest, "--index")
		if indexRaw != "" {
			idx, err := strconv.Atoi(indexRaw)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_index", "message": err.Error()})
				os.Exit(2)
			}
			proof, err := store.GenerateInclusionProof(idx)
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "audit_index_out_of_range", "message": err.Error()})
				os.Exit(1)
			}
			printJSON(map[string]any{
				"ok":              true,
				"merkle_root":     proof.RootHash,
				"tree_size":       proof.TreeSize,
				"inclusion_proof": proof,
			})
			return
		}
		leaves := store.ListAuditLeaves()
		printJSON(map[string]any{
			"ok":          true,
			"merkle_root": store.ComputeMerkleRoot(),
			"tree_size":   len(leaves),
			"leaves":      leaves,
		})

	case "status":
		valFlags := map[string]bool{"--store": true}
		_ = positionalArgs(rest, valFlags)
		storeDir := strings.TrimSpace(argVal(rest, "--store"))
		if storeDir == "" {
			storeDir = ".alang-cas"
		}
		store, err := alang.OpenCASStoreReadOnly(storeDir)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cas_open_failed", "store": storeDir, "message": err.Error()})
			os.Exit(1)
		}
		if hasFlag(rest, "--compact") {
			txt, err := store.CompactStatus()
			if err != nil {
				printJSON(map[string]any{"ok": false, "error": "cas_status_failed", "store": storeDir, "message": err.Error()})
				os.Exit(1)
			}
			fmt.Print(txt)
			return
		}
		st, err := store.Status()
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cas_status_failed", "store": storeDir, "message": err.Error()})
			os.Exit(1)
		}
		printJSON(st)
		if !st.IntegrityOk {
			os.Exit(1)
		}

	case "verify-proof":
		valFlags := map[string]bool{"--store": true, "--proof": true}
		pos := positionalArgs(rest, valFlags)
		proofRaw := argVal(rest, "--proof")
		if proofRaw == "" && len(pos) >= 1 {
			proofRaw = pos[0]
		}
		if proofRaw == "" {
			printJSON(map[string]any{"ok": false, "error": "missing_proof", "message": "usage: alang cas verify-proof --proof <json_or_file>"})
			os.Exit(2)
		}
		proofBytes, err := readJSONOrFile(proofRaw)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_proof", "message": err.Error()})
			os.Exit(2)
		}
		var proof alang.MerkleInclusionProof
		var wrapper struct {
			InclusionProof *alang.MerkleInclusionProof `json:"inclusion_proof"`
		}
		if err := json.Unmarshal(proofBytes, &wrapper); err == nil && wrapper.InclusionProof != nil {
			proof = *wrapper.InclusionProof
		} else if err := json.Unmarshal(proofBytes, &proof); err != nil {
			printJSON(map[string]any{"ok": false, "error": "invalid_proof_json", "message": err.Error()})
			os.Exit(2)
		}
		valid := alang.VerifyMerkleInclusion(proof)
		printJSON(map[string]any{
			"ok":         valid,
			"leaf_index": proof.LeafIndex,
			"tree_size":  proof.TreeSize,
			"root_hash":  proof.RootHash,
		})
		if !valid {
			os.Exit(1)
		}

	default:
		usage()
	}
}

func runLensCmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("lens")
	}
	valFlags := map[string]bool{"--world": true, "--actor": true, "--audit-doc": true, "--evolve-from": true, "--audience": true}
	pos := positionalArgs(args, valFlags)
	if len(pos) < 1 {
		printHelpAndExit("lens")
	}
	filePath := pos[0]
	worldName := strings.TrimSpace(argVal(args, "--world"))
	actor := strings.TrimSpace(argVal(args, "--actor"))
	auditDoc := strings.TrimSpace(argVal(args, "--audit-doc"))
	evolveFrom := strings.TrimSpace(argVal(args, "--evolve-from"))
	audience := strings.ToLower(strings.TrimSpace(argVal(args, "--audience")))
	if audience != "" && audience != "internal" && audience != "external" {
		printJSON(map[string]any{"ok": false, "error": "invalid_audience", "audience": audience, "message": "--audience only supports internal | external"})
		os.Exit(2)
	}
	compact := hasFlag(args, "--compact")
	humanAuth := hasFlag(args, "--human-authorized")

	src, isAlbc, err := readSpecSource(filePath)
	if err != nil {
		code, exitCode := "cannot_read_file", 2
		if isAlbc {
			code, exitCode = "albc_decode_failed", 1
		}
		printJSON(map[string]any{"ok": false, "error": code, "file": filePath, "message": err.Error()})
		os.Exit(exitCode)
	}
	res := alang.Compile(src, alang.CompileOptions{Z3: false, Strict: false, SourceName: filepath.Base(filePath), BaseDir: filepath.Dir(filePath)})
	if !res.Ok {
		printJSON(singleReport(filePath, res, false, nil))
		os.Exit(1)
	}
	if len(res.Ast.Worlds) == 0 {
		printJSON(map[string]any{"ok": false, "error": "no_world_declared", "file": filepath.ToSlash(filePath), "message": "no (world ...) unit declared in file"})
		os.Exit(1)
	}
	targetWorld := res.Ast.Worlds[0]
	if worldName != "" {
		found := false
		for _, w := range res.Ast.Worlds {
			if w.Name == worldName {
				targetWorld = w
				found = true
				break
			}
		}
		if !found {
			printJSON(map[string]any{"ok": false, "error": "world_not_found", "world": worldName})
			os.Exit(1)
		}
	}

	if evolveFrom != "" {
		oldSrc, _, err := readSpecSource(evolveFrom)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_old", "file": evolveFrom, "message": err.Error()})
			os.Exit(2)
		}
		rep, err := alang.EvolveWorld(oldSrc, src, targetWorld.Name, humanAuth)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "world_evolve_failed", "message": err.Error()})
			os.Exit(1)
		}
		printJSON(rep)
		if !rep.Ok {
			os.Exit(1)
		}
		return
	}

	if auditDoc != "" {
		docBytes, err := os.ReadFile(auditDoc)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "cannot_read_doc", "doc": auditDoc, "message": err.Error()})
			os.Exit(2)
		}
		rep := alang.AuditDocAgainstWorldWithOptions(targetWorld, string(docBytes), alang.AuditDocOptions{Audience: audience})
		if audience != "" {
			type cliDocAuditWithAudience struct {
				alang.WorldDocAuditReport
				Audience string `json:"audience"`
			}
			printJSON(cliDocAuditWithAudience{
				WorldDocAuditReport: rep,
				Audience:            audience,
			})
		} else {
			printJSON(rep)
		}
		if !rep.Ok {
			os.Exit(1)
		}
		return
	}

	if compact {
		fmt.Print(alang.FormatWorldLens(targetWorld, actor, true))
		return
	}
	fmt.Print(alang.FormatWorldLens(targetWorld, actor, false))
}

// runDiffCmd compares two specs. Exit code 0 means no relaxation, 1 means a unit was relaxed/removed/undecidable, 2 means comparison failed.
func runDiffCmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("diff")
	}
	asJSON := hasFlag(args, "--json")
	fail := func(report map[string]any) {
		if asJSON {
			report["ok"] = false
			printJSON(report)
		} else {
			fmt.Fprintln(os.Stderr, "alang diff error:", report["message"])
		}
		os.Exit(2)
	}
	files, flagErr := parseStrictArgs("diff", args, nil, map[string]bool{"--json": true})
	if flagErr != nil {
		fail(flagErr)
	}
	if len(files) != 2 {
		fail(map[string]any{"error": "missing_files", "message": "usage: alang diff <old> <new> [--json] (requires exactly two files)"})
	}
	var specs [2]alang.ProgramAst
	for i, file := range files {
		src, isAlbc, err := readSpecSource(file)
		if err != nil {
			code := "cannot_read_file"
			if isAlbc {
				code = "albc_decode_failed"
			}
			fail(map[string]any{"error": code, "file": file, "message": err.Error()})
		}
		res := alang.Compile(src, alang.CompileOptions{SourceName: filepath.Base(file), BaseDir: filepath.Dir(file)})
		if !res.Ok {
			message := file + " failed validation"
			for _, d := range res.Diagnostics {
				if d.Severity == "error" {
					message += fmt.Sprintf("\n  %s %s: %s", d.Code, d.Unit, d.Message)
				}
			}
			fail(map[string]any{"error": "check_failed", "file": file, "message": message, "diagnostics": res.Diagnostics})
		}
		specs[i] = res.Ast
	}
	report, err := alang.DiffSpecs(specs[0], specs[1])
	if err != nil {
		fail(map[string]any{"error": "diff_failed", "message": err.Error()})
	}
	report.Old, report.New = filepath.ToSlash(files[0]), filepath.ToSlash(files[1])
	if asJSON {
		printJSON(report)
	} else {
		fmt.Print(report.Text())
	}
	if !report.Ok {
		os.Exit(1)
	}
}

func runEvalCmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("eval")
	}
	pos, flagErr := parseStrictArgs("eval", args, map[string]bool{"--allow-root": true}, map[string]bool{"--stdio": true})
	if flagErr != nil {
		fmt.Fprintln(os.Stderr, "alang eval error:", flagErr["message"])
		os.Exit(2)
	}
	roots := argVals(args, "--allow-root")
	if len(pos) > 0 || len(roots) != 1 || !hasFlag(args, "--stdio") {
		fmt.Fprintln(os.Stderr, "alang eval error: usage is alang eval --stdio --allow-root <dir> (requires exactly one directory)")
		os.Exit(2)
	}
	if err := alang.ServeEval(os.Stdin, os.Stdout, roots[0]); err != nil {
		fmt.Fprintln(os.Stderr, "alang eval error:", err)
		os.Exit(1)
	}
}

func runServeCmd(args []string) {
	if wantsHelp(args) {
		printHelpAndExit("serve")
	}
	addr := argVal(args, "--addr")
	if addr == "" {
		addr = "127.0.0.1:8080"
	}
	storeDir := argVal(args, "--store")
	if storeDir == "" {
		storeDir = "./.alang-cas"
	}
	authToken := strings.TrimSpace(argVal(args, "--auth-token"))
	if authToken == "" {
		authToken = strings.TrimSpace(os.Getenv("ALANG_DAEMON_TOKEN"))
	}
	allowInsecureNoAuth := hasFlag(args, "--allow-insecure-no-auth")

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()

	boundAddr, err := alang.ServeOmegaDaemonWithOptions(ctx, addr, storeDir, alang.OmegaDaemonServeOptions{
		AuthToken:           authToken,
		AllowInsecureNoAuth: allowInsecureNoAuth,
	})
	if err != nil {
		printJSON(map[string]any{"ok": false, "error": "serve_failed", "addr": addr, "store": storeDir, "message": err.Error()})
		os.Exit(1)
	}
	printJSON(map[string]any{
		"ok":      true,
		"version": version,
		"addr":    boundAddr,
		"store":   filepath.ToSlash(storeDir),
	})
	<-ctx.Done()
}

func main() {
	args := os.Args[1:]
	if len(args) < 1 {
		usage()
	}
	cmd := args[0]
	if cmd == "--help" || cmd == "-h" || cmd == "help" {
		topic := ""
		if len(args) >= 2 {
			topic = args[1]
		}
		printHelpAndExit(topic)
	}
	if cmd == "guide" || cmd == "example" || cmd == "examples" {
		if wantsHelp(args[1:]) {
			printHelpAndExit("guide")
		}
		topic := "all"
		if cmd != "guide" {
			topic = "memory"
		}
		if pos := positionalArgs(args[1:], map[string]bool{"--out": true}); len(pos) >= 1 {
			topic = pos[0]
		}
		text := alang.AlangGuideTopic(topic)
		if out := argVal(args[1:], "--out"); out != "" {
			if strings.HasPrefix(text, "Unknown topic") {
				printJSON(map[string]any{"ok": false, "error": "unknown_topic", "message": text})
				os.Exit(2)
			}
			if err := safeWriteFileNoSymlink(out, []byte(text+"\n"), 0o644); err != nil {
				printJSON(map[string]any{"ok": false, "error": "write_failed", "out": out, "message": err.Error()})
				os.Exit(2)
			}
			printJSON(map[string]any{"ok": true, "out": filepath.ToSlash(out)})
			return
		}
		fmt.Println(text)
		return
	}
	if cmd == "version" || cmd == "--version" || cmd == "-v" {
		fmt.Println("alang " + version)
		return
	}
	if cmd == "mcp" {
		if wantsHelp(args[1:]) {
			printHelpAndExit("mcp")
		}
		mcpPos, flagErr := parseStrictArgs("mcp", args[1:], map[string]bool{
			"--allow-root": true,
			"--keyring":    true,
		}, map[string]bool{
			"--allow-write": true,
		})
		if flagErr != nil {
			fmt.Fprintln(os.Stderr, "alang mcp error:", flagErr["message"])
			os.Exit(2)
		}
		if len(mcpPos) > 0 {
			fmt.Fprintf(os.Stderr, "alang mcp error: unexpected positional arguments: %s\n", strings.Join(mcpPos, " "))
			os.Exit(2)
		}
		allowRoots := argVals(args[1:], "--allow-root")
		keyringFiles := argVals(args[1:], "--keyring")
		allowWrite := hasFlag(args[1:], "--allow-write")
		if !allowWrite {
			envW := strings.ToLower(strings.TrimSpace(os.Getenv("ALANG_MCP_ALLOW_WRITE")))
			allowWrite = envW == "1" || envW == "true"
		}
		if err := alang.ServeMCPWithOptions(os.Stdin, os.Stdout, version, alang.MCPServerOptions{
			AllowedRoots: allowRoots,
			AllowWrite:   &allowWrite,
			KeyringFiles: keyringFiles,
		}); err != nil {
			fmt.Fprintln(os.Stderr, "alang mcp error:", err)
			os.Exit(1)
		}
		return
	}
	if cmd == "lsp" {
		if wantsHelp(args[1:]) {
			printHelpAndExit("lsp")
		}
		if err := alang.ServeLSP(os.Stdin, os.Stdout, version); err != nil {
			fmt.Fprintln(os.Stderr, "alang lsp error:", err)
			os.Exit(1)
		}
		return
	}
	if cmd == "ir" {
		runIRCmd(args[1:])
		return
	}
	if cmd == "run" {
		runVMCmd(args[1:])
		return
	}
	if cmd == "diff" {
		runDiffCmd(args[1:])
		return
	}
	if cmd == "eval" {
		runEvalCmd(args[1:])
		return
	}
	if cmd == "memory" {
		runMemoryCmd(args[1:])
		return
	}
	if cmd == "a2a" {
		runA2ACmd(args[1:])
		return
	}
	if cmd == "bus" {
		runBusCmd(args[1:])
		return
	}
	if cmd == "grammar" {
		if wantsHelp(args[1:]) {
			printHelpAndExit("grammar")
		}
		runGrammarCmd(args[1:])
		return
	}
	if cmd == "complete" {
		runCompleteCmd(args[1:])
		return
	}
	if cmd == "cert" {
		runCertCmd(args[1:])
		return
	}
	if cmd == "cas" {
		runCASCmd(args[1:])
		return
	}
	if cmd == "lens" {
		runLensCmd(args[1:])
		return
	}
	if cmd == "serve" {
		runServeCmd(args[1:])
		return
	}

	if wantsHelp(args[1:]) {
		printHelpAndExit(cmd)
	}
	// SURF-12 + strict flag allowlist: strictly validate flags per command and support leading flags so typos like --go-package never silently fall back to defaults
	var cmdValFlags, cmdBoolFlags map[string]bool
	switch cmd {
	case "check":
		cmdValFlags = map[string]bool{"--root": true}
		cmdBoolFlags = map[string]bool{"--z3": true, "--strict": true}
	case "build":
		cmdValFlags = map[string]bool{
			"--target":             true,
			"--out":                true,
			"--out-dir":            true,
			"--emit-tests":         true,
			"--emit-tests-dir":     true,
			"--emit-http-stub":     true,
			"--emit-http-stub-dir": true,
			"--emit-mcp-stub":      true,
			"--emit-mcp-stub-dir":  true,
			"--go-pkg":             true,
			"--root":               true,
		}
		cmdBoolFlags = map[string]bool{
			"--z3":         true,
			"--strict":     true,
			"--rust-serde": true,
		}
	case "smt", "mermaid":
		cmdValFlags = map[string]bool{"--root": true}
		cmdBoolFlags = map[string]bool{}
	case "inspect":
		cmdValFlags = map[string]bool{"--root": true}
		cmdBoolFlags = map[string]bool{"--json": true}
	case "explain":
		cmdValFlags = map[string]bool{"--out": true, "--root": true}
		cmdBoolFlags = map[string]bool{"--z3": true, "--strict": true}
	default:
		usage()
	}
	subArgs := args[1:]
	topPos, flagErr := parseStrictArgs(cmd, subArgs, cmdValFlags, cmdBoolFlags)
	if flagErr != nil {
		printJSON(flagErr)
		os.Exit(2)
	}
	if len(topPos) < 1 {
		usage()
	}
	if len(topPos) > 1 {
		printJSON(map[string]any{
			"ok":      false,
			"error":   "unexpected_arguments",
			"command": cmd,
			"extra":   topPos[1:],
			"message": fmt.Sprintf("command %s accepts only 1 target path argument, found extra arguments: %s", cmd, strings.Join(topPos[1:], " ")),
		})
		os.Exit(2)
	}
	targetPath := topPos[0]
	projectRoot := strings.TrimSpace(argVal(subArgs, "--root"))
	if projectRoot != "" {
		st, rErr := os.Stat(projectRoot)
		if rErr != nil || !st.IsDir() {
			printJSON(map[string]any{"ok": false, "error": "invalid_project_root", "root": projectRoot, "message": "--root must point to an existing project root directory"})
			os.Exit(2)
		}
	}

	z3 := hasFlag(subArgs, "--z3")
	strict := hasFlag(subArgs, "--strict")
	targetArg := argVal(subArgs, "--target")
	if targetArg == "" {
		targetArg = "ts"
	}
	switch targetArg {
	case "ts", "py", "go", "rust", "wasm", "skill", "alir", "albc":
	default:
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
			src, isAlbc, err := readSpecSource(files[0])
			if err != nil {
				code, exitCode := "cannot_read_file", 2
				if isAlbc {
					code, exitCode = "albc_decode_failed", 1
				}
				printJSON(map[string]any{"ok": false, "error": code, "file": files[0], "message": err.Error()})
				os.Exit(exitCode)
			}
			res := alang.Compile(src, alang.CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(files[0]), BaseDir: filepath.Dir(files[0]), ProjectRoot: projectRoot})
			printJSON(singleReport(files[0], res, z3, nil))
			if !res.Ok {
				os.Exit(1)
			}
			return
		}
		var results []map[string]any
		compileResults := make([]alang.CompileResult, 0, len(files))
		allOk := true
		var totalMs float64
		for _, f := range files {
			src, isAlbc, err := readSpecSource(f)
			if err != nil {
				code, exitCode := "cannot_read_file", 2
				if isAlbc {
					code, exitCode = "albc_decode_failed", 1
				}
				printJSON(map[string]any{"ok": false, "error": code, "file": f, "message": err.Error()})
				os.Exit(exitCode)
			}
			res := alang.Compile(src, alang.CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(f), BaseDir: filepath.Dir(f), ProjectRoot: projectRoot})
			if !res.Ok {
				allOk = false
			}
			totalMs += res.ElapsedMs
			compileResults = append(compileResults, res)
			results = append(results, singleReport(f, res, z3, nil))
		}
		printJSON(map[string]any{
			"ok":               allOk,
			"dir":              filepath.ToSlash(targetPath),
			"strict":           strict,
			"files_checked":    len(results),
			"total_elapsed_ms": math.Round(totalMs*100) / 100,
			"summary":          alang.SummarizeDirCheck(files, compileResults, z3),
			"results":          results,
		})
		if !allOk {
			os.Exit(1)
		}

	case "build":
		outFile := argVal(args, "--out")
		outDir := argVal(args, "--out-dir")
		emitTestsFile := argVal(args, "--emit-tests")
		emitTestsDir := argVal(args, "--emit-tests-dir")
		emitHTTPStubFile := argVal(args, "--emit-http-stub")
		emitHTTPStubDir := argVal(args, "--emit-http-stub-dir")
		emitMCPStubFile := argVal(args, "--emit-mcp-stub")
		emitMCPStubDir := argVal(args, "--emit-mcp-stub-dir")
		goPkg := argVal(args, "--go-pkg")
		rustSerde := hasFlag(args, "--rust-serde")
		if target == alang.TargetGo && strings.TrimSpace(goPkg) != "" {
			if pkgErr := alang.ValidateGoPackageName(goPkg); pkgErr != nil {
				printJSON(map[string]any{"ok": false, "error": "invalid_go_package", "go_pkg": goPkg, "message": pkgErr.Error()})
				os.Exit(2)
			}
		}
		if (emitTestsFile != "" || emitTestsDir != "") && target != alang.TargetTS && target != alang.TargetPy && target != alang.TargetGo && target != alang.TargetRust {
			printJSON(map[string]any{"ok": false, "error": "emit_tests_unsupported_target", "message": "--emit-tests currently supports --target ts|py|go|rust"})
			os.Exit(2)
		}
		defaultTestName := func(relNoExt string) string {
			switch target {
			case alang.TargetPy:
				dir := filepath.Dir(relNoExt)
				base := "test_" + filepath.Base(relNoExt) + ".py"
				if dir == "." || dir == "" {
					return base
				}
				return filepath.Join(dir, base)
			case alang.TargetGo:
				return relNoExt + "_test.go"
			case alang.TargetRust:
				return relNoExt + "_test.rs"
			default:
				return relNoExt + ".test.ts"
			}
		}
		wantStub := emitHTTPStubFile != "" || emitHTTPStubDir != "" || emitMCPStubFile != "" || emitMCPStubDir != ""
		if wantStub && target != alang.TargetTS && target != alang.TargetPy && target != alang.TargetGo {
			printJSON(map[string]any{"ok": false, "error": "emit_stub_unsupported_target", "message": "--emit-http-stub / --emit-mcp-stub currently support --target ts|py|go"})
			os.Exit(2)
		}
		defaultStubName := func(baseNoExt string, kind string) string {
			switch target {
			case alang.TargetPy:
				if kind == "http" {
					return baseNoExt + "_http_stub.py"
				}
				return baseNoExt + "_mcp_stub.py"
			case alang.TargetGo:
				if kind == "http" {
					return baseNoExt + "_http_stub.go"
				}
				return baseNoExt + "_mcp_stub.go"
			default:
				if kind == "http" {
					return baseNoExt + ".http.ts"
				}
				return baseNoExt + ".mcp.ts"
			}
		}
		ext := targetExt(target)

		writeBuildOutput := func(f, dest, destTest, destHTTPStub, destMCPStub string, res alang.CompileResult) (map[string]any, bool) {
			if !res.Ok {
				return singleReport(f, res, z3, map[string]any{"target": target, "out": nil}), false
			}
			switch target {
			case alang.TargetSkill:
				if res.SkillBundle == nil {
					return singleReport(f, res, z3, map[string]any{"target": target, "error": "skill_bundle_missing"}), false
				}
				skillDir, wErr := alang.WriteSkillBundle(*res.SkillBundle, dest)
				if wErr != nil {
					printJSON(map[string]any{"ok": false, "error": "write_skill_failed", "file": f, "message": wErr.Error()})
					os.Exit(2)
				}
				extra := map[string]any{
					"target":     target,
					"skill_dir":  filepath.ToSlash(skillDir),
					"skill_name": res.SkillBundle.SkillName,
					"albc_hash":  res.SkillBundle.AlbcHashHex,
					"files":      []string{"SKILL.md", "memory.alang", "memory.alir", "memory.albc", "scripts/guard.mjs"},
				}
				return singleReport(f, res, z3, extra), true

			case alang.TargetALBC:
				if len(res.AlbcBytes) == 0 {
					return singleReport(f, res, z3, map[string]any{"target": target, "out": nil}), false
				}
				if wErr := safeWriteFileNoSymlink(dest, res.AlbcBytes, 0o644); wErr != nil {
					printJSON(map[string]any{"ok": false, "error": "write_failed", "out": dest, "message": wErr.Error()})
					os.Exit(2)
				}
				extra := map[string]any{
					"target":     target,
					"out":        filepath.ToSlash(dest),
					"albc_hash":  res.AlbcHashHex,
					"albc_bytes": len(res.AlbcBytes),
				}
				return singleReport(f, res, z3, extra), true

			case alang.TargetWasm:
				if len(res.WasmBytes) == 0 {
					return singleReport(f, res, z3, map[string]any{"target": target, "out": nil}), false
				}
				if wErr := safeWriteFileNoSymlink(dest, res.WasmBytes, 0o644); wErr != nil {
					printJSON(map[string]any{"ok": false, "error": "write_failed", "out": dest, "message": wErr.Error()})
					os.Exit(2)
				}
				exports := res.WasmExports
				if exports == nil {
					exports = []string{}
				}
				extra := map[string]any{
					"target":       target,
					"out":          filepath.ToSlash(dest),
					"wasm_bytes":   len(res.WasmBytes),
					"wasm_exports": exports,
				}
				wasmBase := dest
				if strings.EqualFold(filepath.Ext(dest), ".wasm") {
					wasmBase = dest[:len(dest)-len(filepath.Ext(dest))]
				}
				if res.WasmAbiJSON != "" {
					abiDest := wasmBase + ".abi.json"
					if wErr := safeWriteFileNoSymlink(abiDest, []byte(res.WasmAbiJSON), 0o644); wErr != nil {
						printJSON(map[string]any{"ok": false, "error": "write_failed", "out": abiDest, "message": wErr.Error()})
						os.Exit(2)
					}
					extra["out_abi"] = filepath.ToSlash(abiDest)
				}
				if res.WasmDTS != "" {
					dtsDest := wasmBase + ".d.ts"
					if wErr := safeWriteFileNoSymlink(dtsDest, []byte(res.WasmDTS), 0o644); wErr != nil {
						printJSON(map[string]any{"ok": false, "error": "write_failed", "out": dtsDest, "message": wErr.Error()})
						os.Exit(2)
					}
					extra["out_dts"] = filepath.ToSlash(dtsDest)
				}
				if res.WasmMJS != "" {
					mjsDest := wasmBase + ".wasm.mjs"
					if wErr := safeWriteFileNoSymlink(mjsDest, []byte(res.WasmMJS), 0o644); wErr != nil {
						printJSON(map[string]any{"ok": false, "error": "write_failed", "out": mjsDest, "message": wErr.Error()})
						os.Exit(2)
					}
					extra["out_mjs"] = filepath.ToSlash(mjsDest)
				}
				return singleReport(f, res, z3, extra), true

			default:
				if res.Code == "" {
					return singleReport(f, res, z3, map[string]any{"target": target, "out": nil}), false
				}
				if wErr := safeWriteFileNoSymlink(dest, []byte(res.Code), 0o644); wErr != nil {
					printJSON(map[string]any{"ok": false, "error": "write_failed", "out": dest, "message": wErr.Error()})
					os.Exit(2)
				}
				extra := map[string]any{"target": target, "out": filepath.ToSlash(dest)}
				testPayload := res.TestsCode
				if testPayload == "" {
					testPayload = res.TestsTs
				}
				if destTest != "" && testPayload != "" {
					if wErr := safeWriteFileNoSymlink(destTest, []byte(testPayload), 0o644); wErr != nil {
						printJSON(map[string]any{"ok": false, "error": "write_failed", "out": destTest, "message": wErr.Error()})
						os.Exit(2)
					}
					extra["out_tests"] = filepath.ToSlash(destTest)
				}
				if destHTTPStub != "" && res.HTTPStubCode != "" {
					if wErr := safeWriteFileNoSymlink(destHTTPStub, []byte(res.HTTPStubCode), 0o644); wErr != nil {
						printJSON(map[string]any{"ok": false, "error": "write_failed", "out": destHTTPStub, "message": wErr.Error()})
						os.Exit(2)
					}
					extra["out_http_stub"] = filepath.ToSlash(destHTTPStub)
				}
				if destMCPStub != "" && res.MCPStubCode != "" {
					if wErr := safeWriteFileNoSymlink(destMCPStub, []byte(res.MCPStubCode), 0o644); wErr != nil {
						printJSON(map[string]any{"ok": false, "error": "write_failed", "out": destMCPStub, "message": wErr.Error()})
						os.Exit(2)
					}
					extra["out_mcp_stub"] = filepath.ToSlash(destMCPStub)
				}
				return singleReport(f, res, z3, extra), true
			}
		}

		if !isDir {
			if outFile == "" && outDir == "" {
				usage()
			}
			f := files[0]
			dest := outFile
			if target == alang.TargetSkill {
				if outDir != "" {
					dest = outDir
				} else {
					dest = outFile
				}
			} else if dest == "" {
				dest = filepath.Join(outDir, trimSpecExt(filepath.Base(f))+ext)
			}
			destTest := emitTestsFile
			if destTest == "" && emitTestsDir != "" {
				destTest = filepath.Join(emitTestsDir, defaultTestName(trimSpecExt(filepath.Base(f))))
			}
			destHTTPStub := emitHTTPStubFile
			if destHTTPStub == "" && emitHTTPStubDir != "" {
				destHTTPStub = filepath.Join(emitHTTPStubDir, defaultStubName(trimSpecExt(filepath.Base(f)), "http"))
			}
			destMCPStub := emitMCPStubFile
			if destMCPStub == "" && emitMCPStubDir != "" {
				destMCPStub = filepath.Join(emitMCPStubDir, defaultStubName(trimSpecExt(filepath.Base(f)), "mcp"))
			}
			src, isAlbc, err := readSpecSource(f)
			if err != nil {
				code, exitCode := "cannot_read_file", 2
				if isAlbc {
					code, exitCode = "albc_decode_failed", 1
				}
				printJSON(map[string]any{"ok": false, "error": code, "file": f, "message": err.Error()})
				os.Exit(exitCode)
			}
			imp := ""
			if destTest != "" {
				imp = relImport(destTest, dest)
			}
			httpImp := ""
			if destHTTPStub != "" {
				httpImp = relImport(destHTTPStub, dest)
			}
			mcpImp := ""
			if destMCPStub != "" {
				mcpImp = relImport(destMCPStub, dest)
			}
			res := alang.Compile(src, alang.CompileOptions{
				Z3: z3, Strict: strict, Emit: true, Target: target,
				EmitTests: destTest != "", TestImportPath: imp,
				EmitHTTPStub: destHTTPStub != "", HTTPStubImportPath: httpImp,
				EmitMCPStub: destMCPStub != "", MCPStubImportPath: mcpImp,
				SourceName: filepath.Base(f), GoPackage: goPkg, BaseDir: filepath.Dir(f), ProjectRoot: projectRoot,
				RustSerde: rustSerde, WasmFileName: filepath.Base(dest),
			})
			report, ok := writeBuildOutput(f, dest, destTest, destHTTPStub, destMCPStub, res)
			printJSON(report)
			if !ok {
				os.Exit(1)
			}
			return
		}

		if outDir == "" {
			usage()
		}
		if emitHTTPStubFile != "" && emitHTTPStubDir == "" {
			printJSON(map[string]any{"ok": false, "error": "invalid_batch_flag", "message": "use --emit-http-stub-dir <dir> for batch directory builds instead of single-file --emit-http-stub"})
			os.Exit(2)
		}
		if emitMCPStubFile != "" && emitMCPStubDir == "" {
			printJSON(map[string]any{"ok": false, "error": "invalid_batch_flag", "message": "use --emit-mcp-stub-dir <dir> for batch directory builds instead of single-file --emit-mcp-stub"})
			os.Exit(2)
		}
		// R2-SURF-1: batch output collision and traversal check table (case-folded to prevent cross-platform and multi-extension .alang/.alir/.albc silent overwrites)
		seenDests := map[string]string{}
		checkNoCollision := func(kind, srcFile, dst string) {
			if dst == "" {
				return
			}
			if sameFilePath(srcFile, dst) {
				printJSON(map[string]any{"ok": false, "error": "output_overwrites_source", "file": filepath.ToSlash(srcFile), "out": filepath.ToSlash(dst), "message": "output path equals source spec file; refusing to overwrite source"})
				os.Exit(2)
			}
			key := kind + ":" + strings.ToLower(filepath.Clean(dst))
			if prev, exists := seenDests[key]; exists {
				printJSON(map[string]any{
					"ok":      false,
					"error":   "output_path_collision",
					"file":    filepath.ToSlash(srcFile),
					"prev":    filepath.ToSlash(prev),
					"out":     filepath.ToSlash(dst),
					"message": fmt.Sprintf("batch output filename collision: both %s and %s map to %s", filepath.ToSlash(prev), filepath.ToSlash(srcFile), filepath.ToSlash(dst)),
				})
				os.Exit(2)
			}
			seenDests[key] = srcFile
		}

		var results []map[string]any
		allOk := true
		var totalMs float64
		for _, f := range files {
			relPath, relErr := filepath.Rel(targetPath, f)
			if relErr != nil || strings.HasPrefix(relPath, "..") || filepath.IsAbs(relPath) {
				printJSON(map[string]any{"ok": false, "error": "invalid_relative_path", "file": filepath.ToSlash(f), "message": "failed to safely compute output path relative to source directory"})
				os.Exit(2)
			}
			dest := outDir
			if target != alang.TargetSkill {
				dest = filepath.Join(outDir, trimSpecExt(relPath)+ext)
				checkNoCollision("primary", f, dest)
			}
			destTest := ""
			if emitTestsDir != "" {
				destTest = filepath.Join(emitTestsDir, defaultTestName(trimSpecExt(relPath)))
				checkNoCollision("tests", f, destTest)
			}
			httpDir := emitHTTPStubDir
			destHTTPStub := ""
			if httpDir != "" {
				destHTTPStub = filepath.Join(httpDir, defaultStubName(trimSpecExt(relPath), "http"))
				checkNoCollision("http_stub", f, destHTTPStub)
			}
			mcpDir := emitMCPStubDir
			destMCPStub := ""
			if mcpDir != "" {
				destMCPStub = filepath.Join(mcpDir, defaultStubName(trimSpecExt(relPath), "mcp"))
				checkNoCollision("mcp_stub", f, destMCPStub)
			}
			src, isAlbc, err := readSpecSource(f)
			if err != nil {
				code, exitCode := "cannot_read_file", 2
				if isAlbc {
					code, exitCode = "albc_decode_failed", 1
				}
				printJSON(map[string]any{"ok": false, "error": code, "file": f, "message": err.Error()})
				os.Exit(exitCode)
			}
			imp := ""
			if destTest != "" {
				imp = relImport(destTest, dest)
			}
			httpImp := ""
			if destHTTPStub != "" {
				httpImp = relImport(destHTTPStub, dest)
			}
			mcpImp := ""
			if destMCPStub != "" {
				mcpImp = relImport(destMCPStub, dest)
			}
			res := alang.Compile(src, alang.CompileOptions{
				Z3: z3, Strict: strict, Emit: true, Target: target,
				EmitTests: destTest != "", TestImportPath: imp,
				EmitHTTPStub: destHTTPStub != "", HTTPStubImportPath: httpImp,
				EmitMCPStub: destMCPStub != "", MCPStubImportPath: mcpImp,
				SourceName: filepath.Base(f), GoPackage: goPkg, BaseDir: filepath.Dir(f), ProjectRoot: projectRoot,
				RustSerde: rustSerde, WasmFileName: filepath.Base(dest),
			})
			if res.Ok && target == alang.TargetSkill && res.SkillBundle != nil {
				skillDest := filepath.Join(outDir, res.SkillBundle.SkillName)
				checkNoCollision("skill", f, skillDest)
			}
			totalMs += res.ElapsedMs
			report, ok := writeBuildOutput(f, dest, destTest, destHTTPStub, destMCPStub, res)
			if !ok {
				allOk = false
			}
			results = append(results, report)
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
		src, isAlbc, err := readSpecSource(files[0])
		if err != nil {
			code, exitCode := "cannot_read_file", 2
			if isAlbc {
				code, exitCode = "albc_decode_failed", 1
			}
			printJSON(map[string]any{"ok": false, "error": code, "file": files[0], "message": err.Error()})
			os.Exit(exitCode)
		}
		res := alang.Compile(src, alang.CompileOptions{SourceName: filepath.Base(files[0]), BaseDir: filepath.Dir(files[0]), ProjectRoot: projectRoot})
		if !res.Ok {
			printJSON(singleReport(files[0], res, false, nil))
			os.Exit(1)
		}
		for _, r := range res.Ast.Rules {
			fmt.Println(alang.GenerateSmtLib2(r.Name, r.Resolved, r.Requires))
		}
		for _, m := range res.Ast.Memories {
			fmt.Println(alang.GenerateSmtLib2(m.Name, m.Resolved, m.Invariants))
		}
		for _, tr := range res.Ast.Transforms {
			fmt.Println(alang.GenerateSmtLib2(tr.Name, tr.ResolvedInputs, tr.Requires))
		}

	case "mermaid", "inspect":
		if isDir {
			usage()
		}
		src, isAlbc, err := readSpecSource(files[0])
		if err != nil {
			code, exitCode := "cannot_read_file", 2
			if isAlbc {
				code, exitCode = "albc_decode_failed", 1
			}
			printJSON(map[string]any{"ok": false, "error": code, "file": files[0], "message": err.Error()})
			os.Exit(exitCode)
		}
		res := alang.Compile(src, alang.CompileOptions{SourceName: filepath.Base(files[0]), BaseDir: filepath.Dir(files[0]), ProjectRoot: projectRoot})
		if !res.Ok {
			printJSON(singleReport(files[0], res, false, nil))
			os.Exit(1)
		}
		if cmd == "mermaid" {
			fmt.Println(alang.EmitMermaid(res.Ast))
			return
		}
		units, err := alang.InspectUnits(res.Ast)
		if err != nil {
			printJSON(map[string]any{"ok": false, "error": "too_many_fields", "file": files[0], "message": err.Error()})
			os.Exit(1)
		}
		printJSON(map[string]any{"ok": true, "file": filepath.ToSlash(files[0]), "units": units})

	case "explain":
		if isDir {
			usage()
		}
		outFile := argVal(args, "--out")
		src, isAlbc, err := readSpecSource(files[0])
		if err != nil {
			code, exitCode := "cannot_read_file", 2
			if isAlbc {
				code, exitCode = "albc_decode_failed", 1
			}
			printJSON(map[string]any{"ok": false, "error": code, "file": files[0], "message": err.Error()})
			os.Exit(exitCode)
		}
		res := alang.Compile(src, alang.CompileOptions{Z3: z3, Strict: strict, SourceName: filepath.Base(files[0]), BaseDir: filepath.Dir(files[0]), ProjectRoot: projectRoot})
		if !res.Ok {
			printJSON(singleReport(files[0], res, z3, nil))
			os.Exit(1)
		}
		md := alang.EmitExplain(res, filepath.Base(files[0]))
		if outFile != "" {
			if wErr := safeWriteFileNoSymlink(outFile, []byte(md), 0o644); wErr != nil {
				printJSON(map[string]any{"ok": false, "error": "write_failed", "out": outFile, "message": wErr.Error()})
				os.Exit(2)
			}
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
