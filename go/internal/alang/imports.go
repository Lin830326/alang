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

// detectProjectRoot 從 baseDir 向上尋找專案根標記（.git 或 alang.root），
// 若皆不存在則退回 baseDir 本身（確保單獨暫存目錄測試與隔離目錄維持最小權限邊界）。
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
	// 額外檢查沿路元件是否存在指向 rootCanon 外部的 symlink / Windows NTFS Junction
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

// canonicalImportPath 將相對匯入路徑正規化為實體路徑與去重鍵值，並強制限制不得透過絕對路徑、.. 或 symlink 逸出 baseDir。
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

// ResolveImports 遞迴解析 ProgramAst.Imports 中的 .alang / .alir 模組，
// 自動向上偵測專案根目錄（.git / alang.root，找不到則退回 baseDir）並委派至 ResolveImportsWithRoot。
func ResolveImports(ast *ProgramAst, baseDir string) []Diagnostic {
	if ast == nil || len(ast.Imports) == 0 {
		return nil
	}
	if strings.TrimSpace(baseDir) == "" {
		baseDir = "."
	}
	return ResolveImportsWithRoot(ast, baseDir, detectProjectRoot(baseDir))
}

// ResolveImportsWithRoot 以 Go 1.24+ os.OpenRoot(projectRoot) 作為作業系統核心級邊界，
// 遞迴解析 ProgramAst.Imports 中的 .alang / .alir 模組：
// 1. 允許 monorepo 專案根內之合法相對匯入（如 ../shared/types.alang）；
// 2. 100% 阻斷跳脫 projectRoot 之相對路徑、絕對路徑、symlink 與 Windows NTFS Junction（mklink /J）；
// 3. 以 os.SameFile 進行實體檔案循環偵測（E_IMPORT_CYCLE）與菱形匯入去重；
// 4. 強制驗證 (sha256 "...") 釘選雜湊（E_IMPORT_HASH_MISMATCH）；
// 5. 禁止跨檔案同名符號覆寫／遮蔽（type / rule / transform / memory / flow / protocol / world -> E_IMPORT_SYMBOL_CONFLICT）。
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
			fmt.Sprintf("無法解析模組基準目錄 %q：%v", baseDir, err),
			"確認 baseDir 路徑有效", "error", nil)}
	}
	rootCanon, err := resolveCanonDir(projectRoot)
	if err != nil {
		return []Diagnostic{makeDiag("E_IMPORT_NOT_FOUND", "import", ast.Imports[0].Span,
			fmt.Sprintf("無法解析專案根目錄 %q：%v", projectRoot, err),
			"確認 projectRoot 路徑有效", "error", nil)}
	}
	if !isPathInsideDir(rootCanon, baseCanon) {
		return []Diagnostic{makeDiag("E_IMPORT_PATH_ESCAPE", "import", ast.Imports[0].Span,
			fmt.Sprintf("模組目錄 %q 不在指定的專案根目錄 %q 之內", baseDir, projectRoot),
			"請將 --root 設定為包含目前模組之共同專案根目錄", "error", nil)}
	}

	rootFS, err := os.OpenRoot(rootCanon)
	if err != nil {
		return []Diagnostic{makeDiag("E_IMPORT_NOT_FOUND", "import", ast.Imports[0].Span,
			fmt.Sprintf("無法開啟專案根目錄 %q：%v", rootCanon, err),
			"確認專案根目錄存在且可讀取", "error", nil)}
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
	type loadedFile struct {
		info   os.FileInfo
		sha256 string
		disp   string
	}
	var activeStack []activeFile
	var loadedFiles []loadedFile

	var importedTypes []TypeDecl
	var importedRules []RuleDecl
	var importedTransforms []TransformDecl
	var importedMemories []MemoryDecl
	var importedFlows []FlowDecl
	var importedProtocols []ProtocolDecl
	var importedWorlds []WorldDecl

	// 追蹤跨檔案符號來源（防止未釘選檔案遮蔽 SHA-256 釘選匯入，或與主檔靜默衝突）
	type symOrigin struct {
		file string
		kind string
	}
	typeOrigins := map[string]symOrigin{}
	unitOrigins := map[string]symOrigin{} // rule / transform / memory 共用可呼叫單元命名空間
	flowOrigins := map[string]symOrigin{}
	protoOrigins := map[string]symOrigin{}
	worldOrigins := map[string]symOrigin{}

	// 預先登記主檔自身的符號來源（主檔內同檔重複交由 CheckProgram 報 E_DUPLICATE；跨檔衝突報 E_IMPORT_SYMBOL_CONFLICT）
	const rootMainFile = "<main>"
	rootTypes := map[string]Span{}
	for _, td := range ast.Types {
		if _, ok := rootTypes[td.Name]; !ok {
			rootTypes[td.Name] = td.Span
		}
	}
	rootUnits := map[string]struct {
		kind string
		span Span
	}{}
	for _, r := range ast.Rules {
		if _, ok := rootUnits[r.Name]; !ok {
			rootUnits[r.Name] = struct {
				kind string
				span Span
			}{"rule", r.Span}
		}
	}
	for _, tr := range ast.Transforms {
		if _, ok := rootUnits[tr.Name]; !ok {
			rootUnits[tr.Name] = struct {
				kind string
				span Span
			}{"transform", tr.Span}
		}
	}
	for _, m := range ast.Memories {
		if _, ok := rootUnits[m.Name]; !ok {
			rootUnits[m.Name] = struct {
				kind string
				span Span
			}{"memory", m.Span}
		}
	}
	rootFlows := map[string]Span{}
	for _, fl := range ast.Flows {
		if _, ok := rootFlows[fl.Name]; !ok {
			rootFlows[fl.Name] = fl.Span
		}
	}
	rootProtos := map[string]Span{}
	for _, pr := range ast.Protocols {
		if _, ok := rootProtos[pr.Name]; !ok {
			rootProtos[pr.Name] = pr.Span
		}
	}
	rootWorlds := map[string]Span{}
	for _, w := range ast.Worlds {
		if _, ok := rootWorlds[w.Name]; !ok {
			rootWorlds[w.Name] = w.Span
		}
	}

	recordCrossFileConflict := func(origins map[string]symOrigin, name, kind, curFile string, span Span) bool {
		if prev, exists := origins[name]; exists {
			if prev.file != curFile {
				d := makeDiag("E_IMPORT_SYMBOL_CONFLICT", name, span,
					fmt.Sprintf("跨檔案符號衝突：%s %q 已於 %s 定義，禁止在 %s 重複定義或遮蔽匯入符號", kind, name, prev.file, curFile),
					"重新命名衝突符號或抽取至共用底層模組（菱形匯入同一實體檔案將自動去重）", "error",
					map[string]any{"symbol": name, "kind": kind, "first_file": prev.file, "conflict_file": curFile})
				if curFile != rootMainFile {
					d.File = curFile
				}
				diags = append(diags, d)
				return true
			}
			// 同檔重複交由 CheckProgram 報 E_DUPLICATE，不在匯入層靜默吃掉
			return false
		}
		origins[name] = symOrigin{file: curFile, kind: kind}
		return false
	}

	var loadImport func(imp ImportDecl, curRelDir, callerFile string)
	loadImport = func(imp ImportDecl, curRelDir, callerFile string) {
		appendImportDiag := func(d Diagnostic) {
			if d.File == "" && callerFile != "" {
				d.File = callerFile
			}
			diags = append(diags, d)
		}

		// 1. 禁止絕對路徑、磁碟機前綴、UNC 與 NUL 字元
		if isForbiddenImportPathSyntax(imp.Path) {
			appendImportDiag(makeDiag(
				"E_IMPORT_PATH_ESCAPE", "import", imp.Span,
				fmt.Sprintf("禁止使用絕對路徑或非法匯入路徑 %q（匯入必須位於專案根目錄內）", imp.Path),
				"改用相對於目前檔案且位於專案根目錄內的路徑", "error", nil,
			))
			return
		}

		// 2. 計算相對於 projectRoot 的乾淨路徑並驗證不跳脫 root
		joinedRel := filepath.Clean(filepath.Join(curRelDir, filepath.FromSlash(imp.Path)))
		if joinedRel == "." || joinedRel == ".." ||
			strings.HasPrefix(joinedRel, ".."+string(filepath.Separator)) ||
			filepath.IsAbs(joinedRel) || filepath.VolumeName(joinedRel) != "" {
			appendImportDiag(makeDiag(
				"E_IMPORT_PATH_ESCAPE", "import", imp.Span,
				fmt.Sprintf("匯入路徑 %q 跳脫專案根目錄 %q", imp.Path, rootCanon),
				"匯入路徑必須位於專案根目錄（含 .git / alang.root 或指定 --root）之內", "error", nil,
			))
			return
		}

		// 3. 嚴格透過 os.Root.Open 開啟（核心層 100% 阻斷 Windows NTFS Junction / mklink /J 與外部 symlink 跳脫，零 TOCTOU）
		f, err := rootFS.Open(joinedRel)
		if err != nil {
			code := "E_IMPORT_NOT_FOUND"
			hint := "確認匯入路徑相對於目前模組目錄是否正確"
			if isRootOpenEscapeError(rootCanon, joinedRel, err) {
				code = "E_IMPORT_PATH_ESCAPE"
				hint = "禁止透過 symlink 或 Windows NTFS Junction (mklink /J) 跳脫專案根目錄"
			} else if !errors.Is(err, os.ErrNotExist) && strings.Contains(strings.ToLower(err.Error()), "invalid") {
				code = "E_IMPORT_PATH_ESCAPE"
				hint = "匯入路徑不合法或試圖跳脫專案根目錄"
			}
			appendImportDiag(makeDiag(
				code, "import", imp.Span,
				fmt.Sprintf("無法開啟匯入檔案 %q：%v", imp.Path, err),
				hint, "error", nil,
			))
			return
		}

		fi, statErr := f.Stat()
		if statErr != nil || fi.IsDir() {
			_ = f.Close()
			appendImportDiag(makeDiag(
				"E_IMPORT_NOT_FOUND", "import", imp.Span,
				fmt.Sprintf("匯入目標 %q 不是可讀取的檔案", imp.Path),
				"確認匯入路徑指向有效的 .alang 或 .alir 檔案", "error", nil,
			))
			return
		}

		relFile := displayImportFile(joinedRel, imp.Path)

		// 4. 以實體檔案身分（os.SameFile）偵測循環匯入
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
					fmt.Sprintf("偵測到循環模組匯入：%s（模組依賴必須為有向無環圖 DAG）", strings.Join(cycle, " -> ")),
					"將共用型別或規則抽離到獨立的底層模組，打破循環依賴", "error",
					map[string]any{"cycle": cycle},
				))
				return
			}
		}

		// 5. 以實體檔案身分（os.SameFile）執行菱形匯入去重（若帶有 sha256 仍須核對雜湊）
		for _, lf := range loadedFiles {
			if os.SameFile(fi, lf.info) {
				_ = f.Close()
				if imp.PinSHA256 != "" {
					expected := strings.ToLower(imp.PinSHA256)
					if lf.sha256 != expected {
						appendImportDiag(makeDiag(
							"E_IMPORT_HASH_MISMATCH", "import", imp.Span,
							fmt.Sprintf("匯入檔案 %q 的 SHA-256 雜湊不符：預期 %s，實際 %s", imp.Path, expected, lf.sha256),
							"更新 (sha256 \"...\") 釘選值或檢查檔案是否遭到篡改", "error",
							map[string]any{"path": imp.Path, "expected_sha256": expected, "actual_sha256": lf.sha256},
						))
					}
				}
				return
			}
		}

		// 6. 直接從已鎖定的 os.Root 檔案控制代碼讀取完整位元組並核對 SHA-256（零 TOCTOU）
		rawBytes, readErr := io.ReadAll(f)
		_ = f.Close()
		if readErr != nil {
			appendImportDiag(makeDiag(
				"E_IMPORT_NOT_FOUND", "import", imp.Span,
				fmt.Sprintf("無法讀取匯入檔案 %q：%v", imp.Path, readErr),
				"確認檔案讀取權限與內容完整", "error", nil,
			))
			return
		}

		sum := sha256.Sum256(rawBytes)
		actualHex := hex.EncodeToString(sum[:])
		if imp.PinSHA256 != "" {
			expected := strings.ToLower(imp.PinSHA256)
			if actualHex != expected {
				appendImportDiag(makeDiag(
					"E_IMPORT_HASH_MISMATCH", "import", imp.Span,
					fmt.Sprintf("匯入檔案 %q 的 SHA-256 雜湊不符：預期 %s，實際 %s", imp.Path, expected, actualHex),
					"更新 (sha256 \"...\") 釘選值或確認檔案內容完整無誤", "error",
					map[string]any{"path": imp.Path, "expected_sha256": expected, "actual_sha256": actualHex},
				))
				return
			}
		}

		// 7. 推入 activeStack，解析 .alang / .alir 並遞迴解析其子匯入
		activeStack = append(activeStack, activeFile{info: fi, disp: relFile})
		defer func() {
			activeStack = activeStack[:len(activeStack)-1]
		}()

		clean := strings.TrimPrefix(string(rawBytes), "\uFEFF")
		var subAst ProgramAst
		var parseDiags []Diagnostic
		if IsALIRSource(clean) {
			subAst, _, parseDiags = ParseALIR(clean)
		} else {
			subAst, parseDiags = ParseProgram(clean)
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
		for _, subImp := range subAst.Imports {
			loadImport(subImp, subRelDir, relFile)
		}

		loadedFiles = append(loadedFiles, loadedFile{info: fi, sha256: actualHex, disp: relFile})

		// 8. 收集所有 7 類符號並嚴格阻斷跨檔案同名遮蔽（E_IMPORT_SYMBOL_CONFLICT）
		for _, td := range subAst.Types {
			if td.SourceFile == "" {
				td.SourceFile = relFile
			}
			if !recordCrossFileConflict(typeOrigins, td.Name, "type", td.SourceFile, td.Span) {
				importedTypes = append(importedTypes, td)
			}
		}
		for _, r := range subAst.Rules {
			if r.SourceFile == "" {
				r.SourceFile = relFile
			}
			if !recordCrossFileConflict(unitOrigins, r.Name, "rule", r.SourceFile, r.Span) {
				importedRules = append(importedRules, r)
			}
		}
		for _, tr := range subAst.Transforms {
			if tr.SourceFile == "" {
				tr.SourceFile = relFile
			}
			if !recordCrossFileConflict(unitOrigins, tr.Name, "transform", tr.SourceFile, tr.Span) {
				importedTransforms = append(importedTransforms, tr)
			}
		}
		for _, m := range subAst.Memories {
			if m.SourceFile == "" {
				m.SourceFile = relFile
			}
			if !recordCrossFileConflict(unitOrigins, m.Name, "memory", m.SourceFile, m.Span) {
				importedMemories = append(importedMemories, m)
			}
		}
		for _, fl := range subAst.Flows {
			if fl.SourceFile == "" {
				fl.SourceFile = relFile
			}
			if !recordCrossFileConflict(flowOrigins, fl.Name, "flow", fl.SourceFile, fl.Span) {
				importedFlows = append(importedFlows, fl)
			}
		}
		for _, pr := range subAst.Protocols {
			if pr.SourceFile == "" {
				pr.SourceFile = relFile
			}
			if !recordCrossFileConflict(protoOrigins, pr.Name, "protocol", pr.SourceFile, pr.Span) {
				importedProtocols = append(importedProtocols, pr)
			}
		}
		for _, w := range subAst.Worlds {
			if !recordCrossFileConflict(worldOrigins, w.Name, "world", relFile, w.Span) {
				importedWorlds = append(importedWorlds, w)
			}
		}
	}

	for _, imp := range ast.Imports {
		loadImport(imp, initialRelDir, "")
	}

	// 9. 檢核主檔自身宣告與已匯入符號之間的跨檔衝突（防止主檔遮蔽已釘選匯入）
	for name, sp := range rootTypes {
		recordCrossFileConflict(typeOrigins, name, "type", rootMainFile, sp)
	}
	for name, info := range rootUnits {
		recordCrossFileConflict(unitOrigins, name, info.kind, rootMainFile, info.span)
	}
	for name, sp := range rootFlows {
		recordCrossFileConflict(flowOrigins, name, "flow", rootMainFile, sp)
	}
	for name, sp := range rootProtos {
		recordCrossFileConflict(protoOrigins, name, "protocol", rootMainFile, sp)
	}
	for name, sp := range rootWorlds {
		recordCrossFileConflict(worldOrigins, name, "world", rootMainFile, sp)
	}

	if len(importedTypes) > 0 {
		ast.Types = append(importedTypes, ast.Types...)
	}
	if len(importedRules) > 0 {
		ast.Rules = append(importedRules, ast.Rules...)
	}
	if len(importedTransforms) > 0 {
		ast.Transforms = append(importedTransforms, ast.Transforms...)
	}
	if len(importedMemories) > 0 {
		ast.Memories = append(importedMemories, ast.Memories...)
	}
	if len(importedFlows) > 0 {
		ast.Flows = append(importedFlows, ast.Flows...)
	}
	if len(importedProtocols) > 0 {
		ast.Protocols = append(importedProtocols, ast.Protocols...)
	}
	if len(importedWorlds) > 0 {
		ast.Worlds = append(importedWorlds, ast.Worlds...)
	}

	return diags
}
