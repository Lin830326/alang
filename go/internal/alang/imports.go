package alang

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
)

var errImportPathEscape = fmt.Errorf("import path escapes base directory")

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

// canonicalImportPath 將相對匯入路徑正規化為實體路徑與去重鍵值，並強制限制不得透過絕對路徑、.. 或 symlink 逸出 baseDir。
func canonicalImportPath(baseDir, relPath string) (string, string, error) {
	if baseDir == "" {
		baseDir = "."
	}
	if filepath.IsAbs(relPath) {
		return "", "", fmt.Errorf("%w: absolute import path %q is forbidden", errImportPathEscape, relPath)
	}
	baseAbs, err := filepath.Abs(baseDir)
	if err != nil {
		return "", "", err
	}
	baseCanon := filepath.Clean(baseAbs)
	if resolvedBase, err := filepath.EvalSymlinks(baseCanon); err == nil {
		baseCanon = filepath.Clean(resolvedBase)
	}

	joined := filepath.Join(baseCanon, relPath)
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
// 執行無環（DAG）檢查、SHA-256 內容雜湊釘選驗證，以及菱形匯入（diamond）去重，
// 並將匯入的 Types、Rules、Transforms、Memories 前置併入 ast（維持各單元嚴格局部隔離）。
func ResolveImports(ast *ProgramAst, baseDir string) []Diagnostic {
	if ast == nil || len(ast.Imports) == 0 {
		return nil
	}
	if baseDir == "" {
		baseDir = "."
	}
	rootBaseCanon := baseDir
	if absBase, err := filepath.Abs(baseDir); err == nil {
		rootBaseCanon = filepath.Clean(absBase)
		if resolved, rErr := filepath.EvalSymlinks(rootBaseCanon); rErr == nil {
			rootBaseCanon = filepath.Clean(resolved)
		}
	}
	displayImportFile := func(canon, fallback string) string {
		if rel, err := filepath.Rel(rootBaseCanon, canon); err == nil && rel != "" && rel != "." && !strings.HasPrefix(rel, ".."+string(filepath.Separator)) && rel != ".." {
			return filepath.ToSlash(rel)
		}
		return filepath.ToSlash(fallback)
	}

	var diags []Diagnostic

	// 追蹤正在載入中的檔案堆疊（偵測循環匯入）與已完成載入的標準路徑（菱形去重）
	activeSet := map[string]bool{}
	var activeStack []string
	loadedSet := map[string]bool{}
	loadedHashes := map[string]string{}

	var importedTypes []TypeDecl
	var importedRules []RuleDecl
	var importedTransforms []TransformDecl
	var importedMemories []MemoryDecl

	seenTypes := map[string]bool{}
	seenRules := map[string]bool{}
	seenTransforms := map[string]bool{}
	seenMemories := map[string]bool{}

	var loadImport func(imp ImportDecl, curDir, callerFile string)
	loadImport = func(imp ImportDecl, curDir, callerFile string) {
		appendImportDiag := func(d Diagnostic) {
			if d.File == "" && callerFile != "" {
				d.File = callerFile
			}
			diags = append(diags, d)
		}
		canon, key, err := canonicalImportPath(curDir, imp.Path)
		if err != nil {
			code := "E_IMPORT_NOT_FOUND"
			hint := "確認匯入路徑格式正確且目標檔案存在"
			if strings.Contains(err.Error(), errImportPathEscape.Error()) {
				code = "E_IMPORT_PATH_ESCAPE"
				hint = "匯入路徑必須位於模組基準目錄內（禁止絕對路徑、.. 跳脫或外部 symlink）"
			}
			appendImportDiag(makeDiag(
				code, "import", imp.Span,
				fmt.Sprintf("無法解析匯入路徑 %q：%v", imp.Path, err),
				hint, "error", nil,
			))
			return
		}

		// 1. 循環匯入偵測（active stack）
		if activeSet[key] {
			cycle := make([]string, 0, len(activeStack)+1)
			startIdx := 0
			for i, p := range activeStack {
				pk := p
				if runtime.GOOS == "windows" {
					pk = strings.ToLower(p)
				}
				if pk == key {
					startIdx = i
					break
				}
			}
			cycle = append(cycle, activeStack[startIdx:]...)
			cycle = append(cycle, canon)
			appendImportDiag(makeDiag(
				"E_IMPORT_CYCLE", "import", imp.Span,
				fmt.Sprintf("偵測到循環模組匯入：%s（模組依賴必須為有向無環圖 DAG）", strings.Join(cycle, " -> ")),
				"將共用型別或規則抽離到獨立的底層模組，打破循環依賴", "error",
				map[string]any{"cycle": cycle},
			))
			return
		}

		// 2. 菱形匯入去重（若已載入仍驗證本次宣告的 SHA-256 釘選值）
		if loadedSet[key] {
			if imp.PinSHA256 != "" {
				expected := strings.ToLower(imp.PinSHA256)
				actual := loadedHashes[key]
				if actual != expected {
					appendImportDiag(makeDiag(
						"E_IMPORT_HASH_MISMATCH", "import", imp.Span,
						fmt.Sprintf("匯入檔案 %q 的 SHA-256 雜湊不符：預期 %s，實際 %s", imp.Path, expected, actual),
						"更新 (sha256 \"...\") 釘選值或檢查檔案是否遭到篡改", "error",
						map[string]any{"path": imp.Path, "expected_sha256": expected, "actual_sha256": actual},
					))
				}
			}
			return
		}

		// 3. 讀取原始位元組並計算 SHA-256
		rawBytes, err := os.ReadFile(canon)
		if err != nil {
			appendImportDiag(makeDiag(
				"E_IMPORT_NOT_FOUND", "import", imp.Span,
				fmt.Sprintf("找不到或無法讀取匯入檔案 %q（%s）：%v", imp.Path, canon, err),
				"確認匯入路徑相對於目前模組目錄是否正確", "error", nil,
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

		// 4. 進入 active stack，解析 .alang / .alir 並遞迴解析其子匯入
		activeSet[key] = true
		activeStack = append(activeStack, canon)
		defer func() {
			delete(activeSet, key)
			activeStack = activeStack[:len(activeStack)-1]
		}()

		relFile := displayImportFile(canon, imp.Path)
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

		subDir := filepath.Dir(canon)
		for _, subImp := range subAst.Imports {
			loadImport(subImp, subDir, relFile)
		}

		loadedSet[key] = true
		loadedHashes[key] = actualHex

		// 5. 收集匯入的 Types / Rules / Transforms / Memories（針對菱形路徑名稱去重並保留來源檔名）
		for _, td := range subAst.Types {
			if !seenTypes[td.Name] {
				seenTypes[td.Name] = true
				if td.SourceFile == "" {
					td.SourceFile = relFile
				}
				importedTypes = append(importedTypes, td)
			}
		}
		for _, r := range subAst.Rules {
			if !seenRules[r.Name] {
				seenRules[r.Name] = true
				if r.SourceFile == "" {
					r.SourceFile = relFile
				}
				importedRules = append(importedRules, r)
			}
		}
		for _, tr := range subAst.Transforms {
			if !seenTransforms[tr.Name] {
				seenTransforms[tr.Name] = true
				if tr.SourceFile == "" {
					tr.SourceFile = relFile
				}
				importedTransforms = append(importedTransforms, tr)
			}
		}
		for _, m := range subAst.Memories {
			if !seenMemories[m.Name] {
				seenMemories[m.Name] = true
				if m.SourceFile == "" {
					m.SourceFile = relFile
				}
				importedMemories = append(importedMemories, m)
			}
		}
	}

	for _, imp := range ast.Imports {
		loadImport(imp, baseDir, "")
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

	return diags
}
