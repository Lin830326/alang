package alang

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"strings"
)

var errImportPathEscape = fmt.Errorf("import path escapes project root")

func isPathInsideDir(baseCanon, targetCanon string) bool {
	b := baseCanon
	t := targetCanon
	if runtime.GOOS == "windows" {
		b = strings.ToLower(b)
		t = strings.ToLower(t)
	}
	rel, err := filepath.Rel(b, t)
	if err != nil {
		return false
	}
	if rel == "." {
		return true
	}
	if rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
		return false
	}
	return true
}

func sameCanonicalPath(a, b string) bool {
	if runtime.GOOS == "windows" {
		return strings.EqualFold(filepath.Clean(a), filepath.Clean(b))
	}
	return filepath.Clean(a) == filepath.Clean(b)
}

func resolveCanonDir(dir string) (string, error) {
	if strings.TrimSpace(dir) == "" {
		dir = "."
	}
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return "", err
	}
	canon := filepath.Clean(absDir)
	if resolved, rErr := filepath.EvalSymlinks(canon); rErr == nil {
		canon = filepath.Clean(resolved)
	}
	return canon, nil
}

// detectProjectRoot searches upward from baseDir for a project root marker (.git or alang.root),
// falling back to baseDir itself if none is found (preserving least-privilege boundaries for isolated/temp directories).
func detectProjectRoot(baseDir string) string {
	baseCanon, err := resolveCanonDir(baseDir)
	if err != nil {
		if strings.TrimSpace(baseDir) == "" {
			return "."
		}
		return baseDir
	}

	tempCanon, _ := resolveCanonDir(os.TempDir())
	insideTemp := tempCanon != "" && isPathInsideDir(tempCanon, baseCanon) && !sameCanonicalPath(tempCanon, baseCanon)

	cur := baseCanon
	for {
		if insideTemp && sameCanonicalPath(cur, tempCanon) {
			break
		}
		if _, errGit := os.Stat(filepath.Join(cur, ".git")); errGit == nil {
			return cur
		}
		if _, errMarker := os.Stat(filepath.Join(cur, "alang.root")); errMarker == nil {
			return cur
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			break
		}
		cur = parent
	}
	return baseCanon
}

func isForbiddenImportPathSyntax(raw string) bool {
	if strings.TrimSpace(raw) == "" {
		return true
	}
	if strings.ContainsRune(raw, 0) {
		return true
	}
	if filepath.IsAbs(raw) || filepath.VolumeName(raw) != "" {
		return true
	}
	if strings.HasPrefix(raw, "/") || strings.HasPrefix(raw, `\`) {
		return true
	}
	return false
}

func isRootOpenEscapeError(rootCanon, relPath string, openErr error) bool {
	if openErr == nil {
		return false
	}
	lower := strings.ToLower(openErr.Error())
	if strings.Contains(lower, "escape") || strings.Contains(lower, "symlink") || strings.Contains(lower, "reparse") || strings.Contains(lower, "loop") {
		return true
	}
	// Also check intermediate path components for symlinks / Windows NTFS Junctions pointing outside rootCanon
	parts := strings.Split(filepath.ToSlash(relPath), "/")
	cur := rootCanon
	for _, part := range parts {
		if part == "" || part == "." {
			continue
		}
		cur = filepath.Join(cur, part)
		if info, err := os.Lstat(cur); err == nil {
			if info.Mode()&(os.ModeSymlink|os.ModeIrregular) != 0 {
				if resolved, rErr := filepath.EvalSymlinks(cur); rErr != nil || !isPathInsideDir(rootCanon, filepath.Clean(resolved)) {
					return true
				}
			}
		}
	}
	return false
}

// canonicalImportPath normalizes a relative import path to its physical path and deduplication key, enforcing that it cannot escape baseDir via absolute paths, .., or symlinks.
func canonicalImportPath(baseDir, relPath string) (string, string, error) {
	if baseDir == "" {
		baseDir = "."
	}
	if isForbiddenImportPathSyntax(relPath) {
		return "", "", fmt.Errorf("%w: absolute import path %q is forbidden", errImportPathEscape, relPath)
	}
	baseCanon, err := resolveCanonDir(baseDir)
	if err != nil {
		return "", "", err
	}

	joined := filepath.Join(baseCanon, filepath.FromSlash(relPath))
	absPath, err := filepath.Abs(joined)
	if err != nil {
		return "", "", err
	}
	canon := filepath.Clean(absPath)
	if resolved, err := filepath.EvalSymlinks(canon); err == nil {
		canon = filepath.Clean(resolved)
	} else if resolvedParent, pErr := filepath.EvalSymlinks(filepath.Dir(canon)); pErr == nil {
		canon = filepath.Clean(filepath.Join(resolvedParent, filepath.Base(canon)))
	}
	if !isPathInsideDir(baseCanon, canon) {
		return "", "", fmt.Errorf("%w: %q resolves outside base directory", errImportPathEscape, relPath)
	}
	key := canon
	if runtime.GOOS == "windows" {
		key = strings.ToLower(canon)
	}
	return canon, key, nil
}

// ResolveImports recursively resolves .alang / .alir modules in ProgramAst.Imports,
// auto-detecting the project root (.git / alang.root, falling back to baseDir) and delegating to ResolveImportsWithRoot.
func ResolveImports(ast *ProgramAst, baseDir string) []Diagnostic {
	if ast == nil || len(ast.Imports) == 0 {
		return nil
	}
	if strings.TrimSpace(baseDir) == "" {
		baseDir = "."
	}
	return ResolveImportsWithRoot(ast, baseDir, detectProjectRoot(baseDir))
}

// ResolveImportsWithRoot uses Go 1.24+ os.OpenRoot(projectRoot) as an OS kernel-level boundary
// to recursively resolve .alang / .alir modules in ProgramAst.Imports:
// 1. Allows valid relative imports within the monorepo project root (e.g. ../shared/types.alang);
// 2. 100% blocks relative paths escaping projectRoot, absolute paths, symlinks, and Windows NTFS Junctions (mklink /J);
// 3. Performs physical file cycle detection (E_IMPORT_CYCLE) and diamond deduplication via os.SameFile;
// 4. Enforces (sha256 "...") pinned hashes (E_IMPORT_HASH_MISMATCH);
// 5. Forbids cross-file symbol shadowing/conflicts (type / rule / transform / memory / flow / protocol / world -> E_IMPORT_SYMBOL_CONFLICT).
func ResolveImportsWithRoot(ast *ProgramAst, baseDir, projectRoot string) []Diagnostic {
	if ast == nil || len(ast.Imports) == 0 {
		return nil
	}
	if strings.TrimSpace(baseDir) == "" {
		baseDir = "."
	}
	if strings.TrimSpace(projectRoot) == "" {
		projectRoot = detectProjectRoot(baseDir)
	}

	baseCanon, err := resolveCanonDir(baseDir)
	if err != nil {
		return []Diagnostic{makeDiag("E_IMPORT_NOT_FOUND", "import", ast.Imports[0].Span,
			fmt.Sprintf("failed to resolve module base directory %q: %v", baseDir, err),
			"ensure baseDir is a valid path", "error", nil)}
	}
	rootCanon, err := resolveCanonDir(projectRoot)
	if err != nil {
		return []Diagnostic{makeDiag("E_IMPORT_NOT_FOUND", "import", ast.Imports[0].Span,
			fmt.Sprintf("failed to resolve project root directory %q: %v", projectRoot, err),
			"ensure projectRoot is a valid path", "error", nil)}
	}
	if !isPathInsideDir(rootCanon, baseCanon) {
		return []Diagnostic{makeDiag("E_IMPORT_PATH_ESCAPE", "import", ast.Imports[0].Span,
			fmt.Sprintf("module directory %q is outside specified project root %q", baseDir, projectRoot),
			"set --root to a common project root containing the current module", "error", nil)}
	}

	rootFS, err := os.OpenRoot(rootCanon)
	if err != nil {
		return []Diagnostic{makeDiag("E_IMPORT_NOT_FOUND", "import", ast.Imports[0].Span,
			fmt.Sprintf("failed to open project root directory %q: %v", rootCanon, err),
			"ensure the project root directory exists and is readable", "error", nil)}
	}
	defer rootFS.Close()

	initialRelDir, err := filepath.Rel(rootCanon, baseCanon)
	if err != nil || initialRelDir == "." {
		initialRelDir = ""
	}

	displayImportFile := func(relFromRoot, fallback string) string {
		full := filepath.Join(rootCanon, filepath.FromSlash(relFromRoot))
		if rel, rErr := filepath.Rel(baseCanon, full); rErr == nil && rel != "" && rel != "." {
			return filepath.ToSlash(rel)
		}
		if relFromRoot != "" {
			return filepath.ToSlash(relFromRoot)
		}
		return filepath.ToSlash(fallback)
	}

	var diags []Diagnostic

	type activeFile struct {
		info os.FileInfo
		disp string
	}
	type parsedFileEntry struct {
		info      os.FileInfo
		sha256    string
		relFile   string
		subRelDir string
		rawAst    ProgramAst
	}
	var activeStack []activeFile
	var parsedCache []parsedFileEntry

	const rootMainFile = "<main>"

	var resolveModule func(modAst *ProgramAst, curRelDir, curFile string)
	resolveModule = func(modAst *ProgramAst, curRelDir, curFile string) {
		if modAst == nil || len(modAst.Imports) == 0 {
			return
		}
		if modAst.ImportAliases == nil {
			modAst.ImportAliases = map[string]bool{}
		}

		var importedTypes []TypeDecl
		var importedRules []RuleDecl
		var importedTransforms []TransformDecl
		var importedMemories []MemoryDecl
		var importedFlows []FlowDecl
		var importedProtocols []ProtocolDecl
		var importedWorlds []WorldDecl

		type symOrigin struct {
			file string
			kind string
		}
		typeOrigins := map[string]symOrigin{}
		unitOrigins := map[string]symOrigin{}
		flowOrigins := map[string]symOrigin{}
		protoOrigins := map[string]symOrigin{}
		worldOrigins := map[string]symOrigin{}

		// Track aliases declared in this module (forbid reusing the same alias within a module)
		usedAliases := map[string]string{}

		localFileTag := curFile
		if localFileTag == "" {
			localFileTag = rootMainFile
		}

		// Pre-collect declarations from this module (for cross-file conflict checks)
		localTypes := map[string]Span{}
		for _, td := range modAst.Types {
			if _, ok := localTypes[td.Name]; !ok {
				localTypes[td.Name] = td.Span
			}
		}
		localUnits := map[string]struct {
			kind string
			span Span
		}{}
		for _, r := range modAst.Rules {
			if _, ok := localUnits[r.Name]; !ok {
				localUnits[r.Name] = struct {
					kind string
					span Span
				}{"rule", r.Span}
			}
		}
		for _, tr := range modAst.Transforms {
			if _, ok := localUnits[tr.Name]; !ok {
				localUnits[tr.Name] = struct {
					kind string
					span Span
				}{"transform", tr.Span}
			}
		}
		for _, m := range modAst.Memories {
			if _, ok := localUnits[m.Name]; !ok {
				localUnits[m.Name] = struct {
					kind string
					span Span
				}{"memory", m.Span}
			}
		}
		localFlows := map[string]Span{}
		for _, fl := range modAst.Flows {
			if _, ok := localFlows[fl.Name]; !ok {
				localFlows[fl.Name] = fl.Span
			}
		}
		localProtos := map[string]Span{}
		for _, pr := range modAst.Protocols {
			if _, ok := localProtos[pr.Name]; !ok {
				localProtos[pr.Name] = pr.Span
			}
		}
		localWorlds := map[string]Span{}
		for _, w := range modAst.Worlds {
			if _, ok := localWorlds[w.Name]; !ok {
				localWorlds[w.Name] = w.Span
			}
		}

		// Returns (shouldAppend bool): reports error and returns false on cross-file conflict; deduplicates and returns false on diamond same-file duplicate; preserves same-file native duplicates for CheckProgram to report E_DUPLICATE
		mergeSymbol := func(origins map[string]symOrigin, name, kind, srcFile string, span Span, fromSameFileDupAllowed bool) bool {
			if prev, exists := origins[name]; exists {
				if prev.file != srcFile {
					d := makeDiag("E_IMPORT_SYMBOL_CONFLICT", name, span,
						fmt.Sprintf("cross-file symbol conflict: %s %q is already defined in %s and cannot be redefined or shadowed in %s", kind, name, prev.file, srcFile),
						"rename the conflicting symbol or use a namespaced import: (import \"...\" (as alias))", "error",
						map[string]any{"symbol": name, "kind": kind, "first_file": prev.file, "conflict_file": srcFile})
					if srcFile != rootMainFile {
						d.File = srcFile
					}
					diags = append(diags, d)
					return false
				}
				return fromSameFileDupAllowed
			}
			origins[name] = symOrigin{file: srcFile, kind: kind}
			return true
		}

		for _, imp := range modAst.Imports {
			appendImportDiag := func(d Diagnostic) {
				if d.File == "" && curFile != "" {
					d.File = curFile
				}
				diags = append(diags, d)
			}

			if imp.Alias != "" {
				if !isValidImportAlias(imp.Alias) {
					appendImportDiag(makeDiag("E_BAD_IDENTIFIER", "import", imp.Span,
						fmt.Sprintf("invalid namespace alias %q (must be lowercase alphanumeric/underscore and not a reserved keyword)", imp.Alias),
						"use a lowercase alphanumeric/underscore identifier", "error", nil))
					continue
				}
				if prevPath, dup := usedAliases[imp.Alias]; dup {
					appendImportDiag(makeDiag("E_IMPORT_SYMBOL_CONFLICT", imp.Alias, imp.Span,
						fmt.Sprintf("duplicate import namespace alias %q (already bound to %q; cannot rebind to %q)", imp.Alias, prevPath, imp.Path),
						"assign a unique (as <alias>) to each imported module", "error",
						map[string]any{"alias": imp.Alias, "first_path": prevPath, "conflict_path": imp.Path}))
					continue
				}
				usedAliases[imp.Alias] = imp.Path
			}

			// 1. Forbid absolute paths, drive prefixes, UNC paths, and NUL characters
			if isForbiddenImportPathSyntax(imp.Path) {
				appendImportDiag(makeDiag(
					"E_IMPORT_PATH_ESCAPE", "import", imp.Span,
					fmt.Sprintf("absolute or invalid import path %q is forbidden (imports must stay inside the project root)", imp.Path),
					"use a path relative to the current file within the project root", "error", nil,
				))
				continue
			}

			// 2. Compute clean path relative to projectRoot and ensure it does not escape root
			joinedRel := filepath.Clean(filepath.Join(curRelDir, filepath.FromSlash(imp.Path)))
			if joinedRel == "." || joinedRel == ".." ||
				strings.HasPrefix(joinedRel, ".."+string(filepath.Separator)) ||
				filepath.IsAbs(joinedRel) || filepath.VolumeName(joinedRel) != "" {
				appendImportDiag(makeDiag(
					"E_IMPORT_PATH_ESCAPE", "import", imp.Span,
					fmt.Sprintf("import path %q escapes project root %q", imp.Path, rootCanon),
					"import paths must remain within the project root (containing .git / alang.root or specified via --root)", "error", nil,
				))
				continue
			}

			// 3. Strictly open via os.Root.Open (OS-level 100% block on Windows NTFS Junction / mklink /J and external symlinks, zero TOCTOU)
			f, err := rootFS.Open(joinedRel)
			if err != nil {
				code := "E_IMPORT_NOT_FOUND"
				hint := "verify the import path relative to the current module directory"
				if isRootOpenEscapeError(rootCanon, joinedRel, err) {
					code = "E_IMPORT_PATH_ESCAPE"
					hint = "escaping the project root via symlinks or Windows NTFS Junctions (mklink /J) is forbidden"
				} else if !errors.Is(err, os.ErrNotExist) && strings.Contains(strings.ToLower(err.Error()), "invalid") {
					code = "E_IMPORT_PATH_ESCAPE"
					hint = "import path is invalid or attempts to escape the project root"
				}
				appendImportDiag(makeDiag(
					code, "import", imp.Span,
					fmt.Sprintf("failed to open import file %q: %v", imp.Path, err),
					hint, "error", nil,
				))
				continue
			}

			fi, statErr := f.Stat()
			if statErr != nil || fi.IsDir() {
				_ = f.Close()
				appendImportDiag(makeDiag(
					"E_IMPORT_NOT_FOUND", "import", imp.Span,
					fmt.Sprintf("import target %q is not a readable file", imp.Path),
					"ensure the import path points to a valid .alang or .alir file", "error", nil,
				))
				continue
			}

			relFile := displayImportFile(joinedRel, imp.Path)

			// 4. Detect import cycles using physical file identity (os.SameFile)
			cycleHit := false
			for i, af := range activeStack {
				if os.SameFile(fi, af.info) {
					_ = f.Close()
					cycle := make([]string, 0, len(activeStack)-i+1)
					for _, step := range activeStack[i:] {
						cycle = append(cycle, step.disp)
					}
					cycle = append(cycle, relFile)
					appendImportDiag(makeDiag(
						"E_IMPORT_CYCLE", "import", imp.Span,
						fmt.Sprintf("cyclic module import detected: %s (module dependencies must form a DAG)", strings.Join(cycle, " -> ")),
						"extract shared types or rules into a standalone lower-level module to break the cycle", "error",
						map[string]any{"cycle": cycle},
					))
					cycleHit = true
					break
				}
			}
			if cycleHit {
				continue
			}

			// 5. Look up parsed file cache (avoid re-reading while still enforcing sha256 pinning)
			var cached *parsedFileEntry
			for i := range parsedCache {
				if os.SameFile(fi, parsedCache[i].info) {
					cached = &parsedCache[i]
					break
				}
			}

			if cached != nil {
				_ = f.Close()
				if imp.PinSHA256 != "" {
					expected := strings.ToLower(imp.PinSHA256)
					if cached.sha256 != expected {
						appendImportDiag(makeDiag(
							"E_IMPORT_HASH_MISMATCH", "import", imp.Span,
							fmt.Sprintf("SHA-256 hash mismatch for import file %q: expected %s, got %s", imp.Path, expected, cached.sha256),
							"update the (sha256 \"...\") pin or check if the file was tampered with", "error",
							map[string]any{"path": imp.Path, "expected_sha256": expected, "actual_sha256": cached.sha256},
						))
						continue
					}
				}
			} else {
				rawBytes, readErr := io.ReadAll(f)
				_ = f.Close()
				if readErr != nil {
					appendImportDiag(makeDiag(
						"E_IMPORT_NOT_FOUND", "import", imp.Span,
						fmt.Sprintf("failed to read import file %q: %v", imp.Path, readErr),
						"check file read permissions and content integrity", "error", nil,
					))
					continue
				}
				sum := sha256.Sum256(rawBytes)
				actualHex := hex.EncodeToString(sum[:])
				if imp.PinSHA256 != "" {
					expected := strings.ToLower(imp.PinSHA256)
					if actualHex != expected {
						appendImportDiag(makeDiag(
							"E_IMPORT_HASH_MISMATCH", "import", imp.Span,
							fmt.Sprintf("SHA-256 hash mismatch for import file %q: expected %s, got %s", imp.Path, expected, actualHex),
							"update the (sha256 \"...\") pin or verify file integrity", "error",
							map[string]any{"path": imp.Path, "expected_sha256": expected, "actual_sha256": actualHex},
						))
						continue
					}
				}
				clean := strings.TrimPrefix(string(rawBytes), "\uFEFF")
				var rawSub ProgramAst
				var parseDiags []Diagnostic
				if IsALIRSource(clean) {
					rawSub, _, parseDiags = ParseALIR(clean)
				} else {
					rawSub, parseDiags = ParseProgram(clean)
				}
				for i := range parseDiags {
					if parseDiags[i].File == "" {
						parseDiags[i].File = relFile
					}
				}
				diags = append(diags, parseDiags...)
				subRelDir := filepath.Dir(joinedRel)
				if subRelDir == "." {
					subRelDir = ""
				}
				parsedCache = append(parsedCache, parsedFileEntry{
					info:      fi,
					sha256:    actualHex,
					relFile:   relFile,
					subRelDir: subRelDir,
					rawAst:    rawSub,
				})
				cached = &parsedCache[len(parsedCache)-1]
			}

			// 6. Push onto activeStack and recursively expand private imports on an independent deep copy of the submodule
			subAst := cloneProgramAst(cached.rawAst)
			tagSubAstSourceFile(&subAst, cached.relFile)
			activeStack = append(activeStack, activeFile{info: fi, disp: cached.relFile})
			resolveModule(&subAst, cached.subRelDir, cached.relFile)
			activeStack = activeStack[:len(activeStack)-1]

			// 7. If (as alias) is present, qualify all submodule symbols and internal references under alias.* (without leaking bare names or private sub-aliases)
			if imp.Alias != "" {
				qualifyProgramAst(&subAst, imp.Alias)
				modAst.ImportAliases[imp.Alias] = true
			}

			// 8. Merge all 7 symbol kinds (cross-file conflict -> E_IMPORT_SYMBOL_CONFLICT; diamond bare imports of the same physical file deduplicate automatically)
			seenInThisSub := map[string]bool{}
			for _, td := range subAst.Types {
				sameFileDup := seenInThisSub["type:"+td.Name]
				seenInThisSub["type:"+td.Name] = true
				if mergeSymbol(typeOrigins, td.Name, "type", td.SourceFile, td.Span, sameFileDup) {
					importedTypes = append(importedTypes, td)
				}
			}
			for _, r := range subAst.Rules {
				sameFileDup := seenInThisSub["unit:"+r.Name]
				seenInThisSub["unit:"+r.Name] = true
				if mergeSymbol(unitOrigins, r.Name, "rule", r.SourceFile, r.Span, sameFileDup) {
					importedRules = append(importedRules, r)
				}
			}
			for _, tr := range subAst.Transforms {
				sameFileDup := seenInThisSub["unit:"+tr.Name]
				seenInThisSub["unit:"+tr.Name] = true
				if mergeSymbol(unitOrigins, tr.Name, "transform", tr.SourceFile, tr.Span, sameFileDup) {
					importedTransforms = append(importedTransforms, tr)
				}
			}
			for _, m := range subAst.Memories {
				sameFileDup := seenInThisSub["unit:"+m.Name]
				seenInThisSub["unit:"+m.Name] = true
				if mergeSymbol(unitOrigins, m.Name, "memory", m.SourceFile, m.Span, sameFileDup) {
					importedMemories = append(importedMemories, m)
				}
			}
			for _, fl := range subAst.Flows {
				sameFileDup := seenInThisSub["flow:"+fl.Name]
				seenInThisSub["flow:"+fl.Name] = true
				if mergeSymbol(flowOrigins, fl.Name, "flow", fl.SourceFile, fl.Span, sameFileDup) {
					importedFlows = append(importedFlows, fl)
				}
			}
			for _, pr := range subAst.Protocols {
				sameFileDup := seenInThisSub["proto:"+pr.Name]
				seenInThisSub["proto:"+pr.Name] = true
				if mergeSymbol(protoOrigins, pr.Name, "protocol", pr.SourceFile, pr.Span, sameFileDup) {
					importedProtocols = append(importedProtocols, pr)
				}
			}
			for _, w := range subAst.Worlds {
				sameFileDup := seenInThisSub["world:"+w.Name]
				seenInThisSub["world:"+w.Name] = true
				if mergeSymbol(worldOrigins, w.Name, "world", cached.relFile, w.Span, sameFileDup) {
					importedWorlds = append(importedWorlds, w)
				}
			}
		}

		// 9. Check cross-file conflicts between this module's own declarations and imported symbols
		for name, sp := range localTypes {
			mergeSymbol(typeOrigins, name, "type", localFileTag, sp, true)
		}
		for name, info := range localUnits {
			mergeSymbol(unitOrigins, name, info.kind, localFileTag, info.span, true)
		}
		for name, sp := range localFlows {
			mergeSymbol(flowOrigins, name, "flow", localFileTag, sp, true)
		}
		for name, sp := range localProtos {
			mergeSymbol(protoOrigins, name, "protocol", localFileTag, sp, true)
		}
		for name, sp := range localWorlds {
			mergeSymbol(worldOrigins, name, "world", localFileTag, sp, true)
		}

		if len(importedTypes) > 0 {
			modAst.Types = append(importedTypes, modAst.Types...)
		}
		if len(importedRules) > 0 {
			modAst.Rules = append(importedRules, modAst.Rules...)
		}
		if len(importedTransforms) > 0 {
			modAst.Transforms = append(importedTransforms, modAst.Transforms...)
		}
		if len(importedMemories) > 0 {
			modAst.Memories = append(importedMemories, modAst.Memories...)
		}
		if len(importedFlows) > 0 {
			modAst.Flows = append(importedFlows, modAst.Flows...)
		}
		if len(importedProtocols) > 0 {
			modAst.Protocols = append(importedProtocols, modAst.Protocols...)
		}
		if len(importedWorlds) > 0 {
			modAst.Worlds = append(importedWorlds, modAst.Worlds...)
		}
	}

	resolveModule(ast, initialRelDir, "")
	return diags
}

// ---------- AST Deep Copy and Lexical Namespace Qualification (Phase C2) ----------

func tagSubAstSourceFile(ast *ProgramAst, file string) {
	for i := range ast.Types {
		if ast.Types[i].SourceFile == "" {
			ast.Types[i].SourceFile = file
		}
	}
	for i := range ast.Rules {
		if ast.Rules[i].SourceFile == "" {
			ast.Rules[i].SourceFile = file
		}
	}
	for i := range ast.Transforms {
		if ast.Transforms[i].SourceFile == "" {
			ast.Transforms[i].SourceFile = file
		}
	}
	for i := range ast.Memories {
		if ast.Memories[i].SourceFile == "" {
			ast.Memories[i].SourceFile = file
		}
	}
	for i := range ast.Flows {
		if ast.Flows[i].SourceFile == "" {
			ast.Flows[i].SourceFile = file
		}
	}
	for i := range ast.Protocols {
		if ast.Protocols[i].SourceFile == "" {
			ast.Protocols[i].SourceFile = file
		}
	}
}

func cloneTypeRefDeep(ref TypeRef) TypeRef {
	cp := ref
	if !cp.IsNamed {
		if len(cp.Spec.Values) > 0 {
			cp.Spec.Values = append([]string(nil), cp.Spec.Values...)
		}
		if cp.Spec.Elem != nil {
			el := cloneTypeRefDeep(*cp.Spec.Elem)
			cp.Spec.Elem = &el
		}
		if len(cp.Spec.Fields) > 0 {
			cp.Spec.Fields = make([]RecordFieldSpec, len(ref.Spec.Fields))
			for i, f := range ref.Spec.Fields {
				f.Type = cloneTypeRefDeep(f.Type)
				cp.Spec.Fields[i] = f
			}
		}
	}
	return cp
}

func cloneExprDeep(e *Expr) *Expr {
	if e == nil {
		return nil
	}
	cp := *e
	if len(e.Args) > 0 {
		cp.Args = make([]*Expr, len(e.Args))
		for i, a := range e.Args {
			cp.Args[i] = cloneExprDeep(a)
		}
	}
	if len(e.FieldNames) > 0 {
		cp.FieldNames = append([]string(nil), e.FieldNames...)
	}
	if len(e.OpinionSources) > 0 {
		cp.OpinionSources = append([]string(nil), e.OpinionSources...)
	}
	if e.Ty != nil {
		t := cloneRTypeDeep(*e.Ty)
		cp.Ty = &t
	}
	return &cp
}

func cloneInputDecls(in []InputDecl) []InputDecl {
	if len(in) == 0 {
		return nil
	}
	out := make([]InputDecl, len(in))
	for i, d := range in {
		d.Type = cloneTypeRefDeep(d.Type)
		out[i] = d
	}
	return out
}

func cloneRequireClauses(cls []RequireClause) []RequireClause {
	if len(cls) == 0 {
		return nil
	}
	out := make([]RequireClause, len(cls))
	for i, c := range cls {
		c.Expr = cloneExprDeep(c.Expr)
		out[i] = c
	}
	return out
}

func cloneProtoNodes(nodes []ProtoNode) []ProtoNode {
	if len(nodes) == 0 {
		return nil
	}
	out := make([]ProtoNode, len(nodes))
	for i, n := range nodes {
		n.PayloadType = cloneTypeRefDeep(n.PayloadType)
		if len(n.RequiresRules) > 0 {
			n.RequiresRules = append([]string(nil), n.RequiresRules...)
		}
		if len(n.UsesBudgets) > 0 {
			n.UsesBudgets = append([]string(nil), n.UsesBudgets...)
		}
		if len(n.Branches) > 0 {
			n.Branches = make([]ProtoBranch, len(n.Branches))
			for bi, br := range nodes[i].Branches {
				br.Nodes = cloneProtoNodes(br.Nodes)
				n.Branches[bi] = br
			}
		}
		out[i] = n
	}
	return out
}

func cloneProgramAst(src ProgramAst) ProgramAst {
	dst := ProgramAst{
		Module: src.Module,
	}
	if len(src.Imports) > 0 {
		dst.Imports = append([]ImportDecl(nil), src.Imports...)
	}
	if len(src.ImportAliases) > 0 {
		dst.ImportAliases = make(map[string]bool, len(src.ImportAliases))
		for k, v := range src.ImportAliases {
			dst.ImportAliases[k] = v
		}
	}
	if src.Skill != nil {
		sk := *src.Skill
		dst.Skill = &sk
	}
	if len(src.Types) > 0 {
		dst.Types = make([]TypeDecl, len(src.Types))
		for i, td := range src.Types {
			td.Ref = cloneTypeRefDeep(td.Ref)
			dst.Types[i] = td
		}
	}
	if len(src.Rules) > 0 {
		dst.Rules = make([]RuleDecl, len(src.Rules))
		for i, r := range src.Rules {
			r.Inputs = cloneInputDecls(r.Inputs)
			r.Requires = cloneRequireClauses(r.Requires)
			r.Resolved = nil
			dst.Rules[i] = r
		}
	}
	if len(src.Transforms) > 0 {
		dst.Transforms = make([]TransformDecl, len(src.Transforms))
		for i, tr := range src.Transforms {
			tr.Inputs = cloneInputDecls(tr.Inputs)
			tr.Outputs = cloneInputDecls(tr.Outputs)
			tr.Requires = cloneRequireClauses(tr.Requires)
			tr.Ensures = cloneRequireClauses(tr.Ensures)
			if len(tr.Emits) > 0 {
				tr.Emits = make([]EmitClause, len(src.Transforms[i].Emits))
				for ei, em := range src.Transforms[i].Emits {
					em.Expr = cloneExprDeep(em.Expr)
					tr.Emits[ei] = em
				}
			}
			tr.ResolvedInputs = nil
			tr.ResolvedOutputs = nil
			dst.Transforms[i] = tr
		}
	}
	if len(src.Memories) > 0 {
		dst.Memories = make([]MemoryDecl, len(src.Memories))
		for i, m := range src.Memories {
			m.Inputs = cloneInputDecls(m.Inputs)
			m.Invariants = cloneRequireClauses(m.Invariants)
			m.Resolved = nil
			dst.Memories[i] = m
		}
	}
	if len(src.Flows) > 0 {
		dst.Flows = make([]FlowDecl, len(src.Flows))
		for i, fl := range src.Flows {
			fl.States = append([]string(nil), fl.States...)
			fl.Ends = append([]string(nil), fl.Ends...)
			fl.Effects = append([]string(nil), fl.Effects...)
			fl.Gates = append([]string(nil), fl.Gates...)
			fl.Budgets = append([]BudgetDecl(nil), fl.Budgets...)
			fl.RequireGates = append([]RequireGate(nil), fl.RequireGates...)
			fl.RequireRules = append([]RequireRule(nil), fl.RequireRules...)
			if len(fl.GatePrincipals) > 0 {
				gp := make(map[string]string, len(fl.GatePrincipals))
				for k, v := range fl.GatePrincipals {
					gp[k] = v
				}
				fl.GatePrincipals = gp
			}
			if len(fl.StateSpans) > 0 {
				ss := make(map[string]Span, len(fl.StateSpans))
				for k, v := range fl.StateSpans {
					ss[k] = v
				}
				fl.StateSpans = ss
			}
			if len(fl.Edges) > 0 {
				fl.Edges = make([]EdgeDecl, len(fl.Edges))
				for ei, ed := range src.Flows[i].Edges {
					ed.Passes = append([]string(nil), ed.Passes...)
					ed.ClearsGates = append([]string(nil), ed.ClearsGates...)
					ed.ClearsRules = append([]string(nil), ed.ClearsRules...)
					ed.Effects = append([]string(nil), ed.Effects...)
					ed.RequiresRules = append([]string(nil), ed.RequiresRules...)
					ed.UsesBudgets = append([]string(nil), ed.UsesBudgets...)
					fl.Edges[ei] = ed
				}
			}
			dst.Flows[i] = fl
		}
	}
	if len(src.Protocols) > 0 {
		dst.Protocols = make([]ProtocolDecl, len(src.Protocols))
		for i, pr := range src.Protocols {
			pr.Roles = append([]string(nil), pr.Roles...)
			pr.Budgets = append([]BudgetDecl(nil), pr.Budgets...)
			pr.Nodes = cloneProtoNodes(pr.Nodes)
			dst.Protocols[i] = pr
		}
	}
	if len(src.Worlds) > 0 {
		dst.Worlds = append([]WorldDecl(nil), src.Worlds...)
	}
	return dst
}

// qualifyProgramAst scopes all symbol declarations and internal references inside a submodule to the alias.* namespace.
func qualifyProgramAst(ast *ProgramAst, alias string) {
	prefix := alias + "."
	localTypes := make(map[string]bool, len(ast.Types))
	for _, td := range ast.Types {
		localTypes[td.Name] = true
	}
	localUnits := make(map[string]bool, len(ast.Rules)+len(ast.Transforms)+len(ast.Memories))
	for _, r := range ast.Rules {
		localUnits[r.Name] = true
	}
	for _, tr := range ast.Transforms {
		localUnits[tr.Name] = true
	}
	for _, m := range ast.Memories {
		localUnits[m.Name] = true
	}

	var rewriteTypeRef func(ref *TypeRef)
	rewriteTypeRef = func(ref *TypeRef) {
		if ref.IsNamed {
			if localTypes[ref.Name] {
				ref.Name = prefix + ref.Name
			}
			return
		}
		if ref.Spec.Elem != nil {
			rewriteTypeRef(ref.Spec.Elem)
		}
		for i := range ref.Spec.Fields {
			rewriteTypeRef(&ref.Spec.Fields[i].Type)
		}
	}

	var rewriteExpr func(e *Expr)
	rewriteExpr = func(e *Expr) {
		if e == nil {
			return
		}
		if e.Kind == ExprCall && (e.Op == "record_lit" || e.Op == "vec_lit") && localTypes[e.Name] {
			e.Name = prefix + e.Name
		}
		for _, a := range e.Args {
			rewriteExpr(a)
		}
	}

	rewriteInputs := func(inputs []InputDecl) {
		for i := range inputs {
			rewriteTypeRef(&inputs[i].Type)
		}
	}
	rewriteClauses := func(cls []RequireClause) {
		for i := range cls {
			rewriteExpr(cls[i].Expr)
		}
	}

	for i := range ast.Types {
		ast.Types[i].Name = prefix + ast.Types[i].Name
		rewriteTypeRef(&ast.Types[i].Ref)
	}
	for i := range ast.Rules {
		ast.Rules[i].Name = prefix + ast.Rules[i].Name
		rewriteInputs(ast.Rules[i].Inputs)
		rewriteClauses(ast.Rules[i].Requires)
	}
	for i := range ast.Transforms {
		ast.Transforms[i].Name = prefix + ast.Transforms[i].Name
		rewriteInputs(ast.Transforms[i].Inputs)
		rewriteInputs(ast.Transforms[i].Outputs)
		rewriteClauses(ast.Transforms[i].Requires)
		for ei := range ast.Transforms[i].Emits {
			rewriteExpr(ast.Transforms[i].Emits[ei].Expr)
		}
		rewriteClauses(ast.Transforms[i].Ensures)
	}
	for i := range ast.Memories {
		ast.Memories[i].Name = prefix + ast.Memories[i].Name
		rewriteInputs(ast.Memories[i].Inputs)
		rewriteClauses(ast.Memories[i].Invariants)
	}
	for i := range ast.Flows {
		ast.Flows[i].Name = prefix + ast.Flows[i].Name
		for ri := range ast.Flows[i].RequireRules {
			if localUnits[ast.Flows[i].RequireRules[ri].Rule] {
				ast.Flows[i].RequireRules[ri].Rule = prefix + ast.Flows[i].RequireRules[ri].Rule
			}
		}
		for ei := range ast.Flows[i].Edges {
			for ri, rn := range ast.Flows[i].Edges[ei].RequiresRules {
				if localUnits[rn] {
					ast.Flows[i].Edges[ei].RequiresRules[ri] = prefix + rn
				}
			}
			for ri, rn := range ast.Flows[i].Edges[ei].ClearsRules {
				if localUnits[rn] {
					ast.Flows[i].Edges[ei].ClearsRules[ri] = prefix + rn
				}
			}
		}
	}
	var rewriteProtoNodes func(nodes []ProtoNode)
	rewriteProtoNodes = func(nodes []ProtoNode) {
		for i := range nodes {
			rewriteTypeRef(&nodes[i].PayloadType)
			for ri, rn := range nodes[i].RequiresRules {
				if localUnits[rn] {
					nodes[i].RequiresRules[ri] = prefix + rn
				}
			}
			for bi := range nodes[i].Branches {
				rewriteProtoNodes(nodes[i].Branches[bi].Nodes)
			}
		}
	}
	for i := range ast.Protocols {
		ast.Protocols[i].Name = prefix + ast.Protocols[i].Name
		rewriteProtoNodes(ast.Protocols[i].Nodes)
	}
	for i := range ast.Worlds {
		ast.Worlds[i].Name = prefix + ast.Worlds[i].Name
	}
}
