package alang

import (
	"path/filepath"
	"strings"
	"testing"
	"unicode"
)

// The Node compiler (src/*.ts) mirrors this table; this test flags updates when Go upgrades its Unicode version.
func TestCaseTableMatchesTypeScriptCompiler(t *testing.T) {
	src := readParityFile(t, filepath.Join("..", "..", "..", "src", "case_table.ts"))
	for name, want := range map[string]string{
		"WHITE_SPACE_ESC": "String.raw`" + whiteSpaceEsc + "`;",
		"CASE_TABLE_NOTE": "'" + caseTableNote + "';",
		"UPPER_TABLE":     "'" + caseTable(unicode.ToUpper) + "';",
		"LOWER_TABLE":     "'" + caseTable(unicode.ToLower) + "';",
	} {
		_, after, _ := strings.Cut(src, "export const "+name+" =")
		if !strings.HasPrefix(strings.TrimSpace(after), want) {
			t.Errorf("src/case_table.ts: %s should be %s", name, want)
		}
	}
}

func TestTextHelpersAreEmittedOnlyWhenUsed(t *testing.T) {
	emit := map[string]func(ast ProgramAst) string{
		"ts":     func(ast ProgramAst) string { return EmitTypeScript(ast, "t.alang") },
		"python": func(ast ProgramAst) string { return EmitPython(ast, "t.alang") },
		"rust":   func(ast ProgramAst) string { return EmitRust(ast, "t.alang") },
	}
	helpers := map[string]map[string]string{
		"trim":  {"ts": "function alangTrim", "python": "_WHITE_SPACE ="},
		"upper": {"ts": "const _UPPER", "python": "_UPPER =", "rust": "const ALANG_UPPER"},
		"lower": {"ts": "const _LOWER", "python": "_LOWER =", "rust": "const ALANG_LOWER"},
	}
	for _, used := range []string{"trim", "upper", "lower", "len"} {
		src := `(rule r (inputs (s (str 0 9))) (require (!= (` + used + ` s) "a") "E"))`
		if used == "len" {
			src = `(rule r (inputs (s (str 0 9))) (require (> (len s) 1) "E"))`
		}
		res := Compile(src, CompileOptions{SourceName: "t.alang"})
		if !res.Ok {
			t.Fatalf("%s: %+v", used, res.Diagnostics)
		}
		for lang, fn := range emit {
			code := fn(res.Ast)
			for op, byLang := range helpers {
				if h := byLang[lang]; h != "" && strings.Contains(code, h) != (op == used) {
					t.Errorf("%s output for a spec using %s: contains %q = %v", lang, used, h, !(op == used))
				}
			}
		}
	}
}
