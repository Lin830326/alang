package alang

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// 看不懂的 ALIR 一定要拒絕。以前這些寫法會被略過或補預設值，規則悄悄變了，證明卻照樣通過。
func TestParseALIRRejectsWhatItCannotRead(t *testing.T) {
	unit := func(lines ...string) string {
		head := []string{"ALIR 1.0", `MODULE "t"`, "UNIT rule guard", "  IN a int:0:10", "  IN b int:0:10", "  IN blocked bool"}
		return strings.Join(append(append(head, lines...), "ENDUNIT"), "\n") + "\n"
	}
	flow := func(lines ...string) string {
		return strings.Join(append(append([]string{"ALIR 1.0", "FLOW f", "  STATES a b", "  START a", "  ENDS b", "  EFFECTS pay", "  GATES ok:human"}, lines...), "ENDFLOW"), "\n") + "\n"
	}
	cases := []struct {
		name, src string
		line      int
		want      string
	}{
		{"skipped number", unit("  @0 var %blocked", "  @2 not @0", "  @3 var %blocked", `  REQ @2 "E_BLOCKED"`), 8, "節點編號應為 @1，實際 @2"},
		{"repeated number", unit("  @0 var %blocked", "  @0 not @0", `  REQ @0 "E_BLOCKED"`), 8, "節點編號應為 @1，實際 @0"},
		{"forward reference", unit("  @0 not @1", "  @1 var %blocked", `  REQ @0 "E_BLOCKED"`), 7, "只能引用前面已定義的編號"},
		{"missing reference", unit("  @0 var %blocked", "  @1 not @0", `  REQ @7 "E_BLOCKED"`), 9, "不存在的編號 @7"},
		{"misspelled REQ", unit("  @0 var %blocked", "  @1 not @0", `  REQUIRE @1 "E_BLOCKED"`), 9, "無法辨識這一行"},
		{"REQ without code", unit("  @0 var %blocked", "  @1 not @0", "  REQ @1"), 9, "無法辨識這一行"},
		{"unknown REQ option", unit("  @0 var %blocked", "  @1 not @0", `  REQ @1 "E_BLOCKED" NOTES "x"`), 9, "無法辨識這一行"},
		{"three operands", unit("  @0 var %a", "  @1 var %b", "  @2 add @0 @0 @1"), 9, "add 需要 2 個參數，實際 3 個"},
		{"one operand", unit("  @0 var %a", "  @1 le @0"), 8, "le 需要 2 個參數，實際 1 個"},
		{"no operand", unit("  @0 not"), 7, "not 需要 1 個參數，實際 0 個"},
		{"trailing words", unit("  @0 var %blocked", "  @1 not @0 ; comment"), 8, "not 需要 1 個參數"},
		{"bad int", unit("  @0 int 1O"), 7, "必須是整數"},
		{"bad bool", unit("  @0 bool True"), 7, "只能是 true 或 false"},
		{"bad input option", strings.Replace(unit(), "IN a int:0:10", "IN a int:0:10 eq verified", 1), 4, "無法辨識這一行"},
		{"emit in rule", unit("  @0 var %a", "  EMIT x @0"), 8, "EMIT 只能用在 transform"},
		{"missing ENDUNIT", strings.Replace(unit(), "ENDUNIT", "UNIT rule other\nENDUNIT", 1), 7, "缺少 ENDUNIT"},
		{"missing last ENDUNIT", strings.TrimSuffix(unit(), "ENDUNIT\n"), 7, "缺少 ENDUNIT"},
		{"unknown unit kind", "ALIR 1.0\nUNIT rules guard\nENDUNIT\n", 2, "無法辨識這一行"},
		{"unknown top-level line", "ALIR 1.0\nUNITS rule guard\n", 2, "無法辨識這一行"},
		{"misspelled import pin", "ALIR 1.0\nIMPORT \"a.alang\" SHA25 \"00\"\n", 2, "無法辨識這一行"},
		{"split type", "ALIR 1.0\nTYPE Shift rec:start=int:0:23; hours=int:1:12\n", 2, "無法辨識這一行"},
		{"misspelled rounding", unit("  @0 int 5", "  @1 int 2", "  @2 scale_mul @0 @0 @1 round_half_evne"), 9, "未知的捨入方式 round_half_evne"},
		{"misspelled principal", strings.Replace(flow(), "ok:human", "ok:humna", 1), 7, "無法辨識這一行"},
		{"two gates on one line", flow("  REQ_GATE pay ok boss"), 8, "多個閘門請分成多行"},
		{"misspelled flow gate", flow("  REQ_GAT pay ok"), 8, "無法辨識這一行"},
		{"misspelled edge option", flow(`  EDGE a b "go" PAS ok EFF pay`), 8, "無法辨識這一行"},
		{"bad loop limit", flow(`  EDGE a b "go" MAX many`), 8, "必須是整數"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			_, _, diags := ParseALIR(c.src)
			if len(diags) == 0 || diags[0].Code != "E_SYNTAX" || diags[0].Line != c.line || !strings.Contains(diags[0].Message, c.want) {
				t.Fatalf("want E_SYNTAX on line %d containing %q, got %+v", c.line, c.want, diags)
			}
			if res := Compile(c.src, CompileOptions{}); res.Ok {
				t.Fatal("compile accepted a file the parser could not read")
			}
		})
	}

	// 一個跳號只報一次，不要讓後面每一行都跟著報錯。
	_, _, diags := ParseALIR(cases[0].src)
	if len(diags) != 1 {
		t.Fatalf("want one diagnostic for one skipped number, got %+v", diags)
	}
	good := unit("  # 註解", "  @0 var %blocked", "  @1 not @0", `  REQ @1 "E_BLOCKED" NOTE "why" AUTHOR "me"`)
	if _, prog, diags := ParseALIR(good); len(diags) != 0 || len(prog.Units) != 1 {
		t.Fatalf("valid file rejected: %+v", diags)
	}
}

func repoSpecFiles(t *testing.T) []string {
	t.Helper()
	var files []string
	for _, dir := range []string{"../../../specs", "../../../examples", "../../../bench", "../../../docs/benchmarks/specs", "testdata"} {
		err := filepath.WalkDir(dir, func(p string, d os.DirEntry, err error) error {
			if err == nil && !d.IsDir() && strings.HasSuffix(p, ".alang") {
				files = append(files, p)
			}
			return err
		})
		if err != nil {
			t.Fatal(err)
		}
	}
	if len(files) < 10 {
		t.Fatalf("found only %d spec files", len(files))
	}
	return files
}

// 工具自己寫出來的 ALIR 必須全部讀得回來，而且內容不變。
func TestALIRWrittenByTheToolReadsBack(t *testing.T) {
	n := 0
	for _, f := range repoSpecFiles(t) {
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		ast, diags := ParseProgram(string(src))
		if HasError(diags) {
			continue
		}
		prog, err := CompileToALIR(ast)
		if err != nil {
			continue
		}
		n++
		text := FormatALIR(prog)
		_, back, diags := ParseALIR(text)
		if len(diags) != 0 {
			t.Errorf("%s: %+v", f, diags)
		} else if FormatALIR(back) != text {
			t.Errorf("%s: text changed after reading it back", f)
		}
	}
	if n < 10 {
		t.Fatalf("only %d files were checked", n)
	}
}
