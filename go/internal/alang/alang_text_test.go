package alang

import (
	"strings"
	"testing"
)

// 每個可以寫文字的位置都是 $
const everyText = `(module "texts")
(skill $ (when $))
(type Choice (enum $ "other"))

(rule limit
  (inputs (choice Choice) (s (str 0 99)))
  (require (or (= s $) (= choice $)) "E_A" (note $) (author $)))

(memory cap (epoch 2) (parent_hash $)
  (inputs (choice (enum "other" $)))
  (invariant (= choice $) "E_B" (note $) (author $)))

(transform label
  (inputs (s (str 0 99)))
  (outputs (o (str 0 99)))
  (require (!= s $) "E_C" (note $) (author $))
  (emit o $)
  (ensures (= o $) "E_D"))

(flow release
  (states draft done)
  (start draft)
  (ends done)
  (edge draft done (action $)))

(world story
  (epoch 1)
  (parent $)
  (entity hero (kind Character) (attr place $ (since $)))
  (entity villain (kind Character))
  (fact secret $ (keywords $) (since $))
  (rel Knows hero villain (note $))
  (lens hero (blind_to secret))
  (thread clue (status planted) (planted_at $) (must_resolve_by 9) (note $))
  (handoff next (target $) (goal $) (must_advance clue)
    (must_keep hero.place $)
    (forbid $ "E_F" (keywords $))
    (forbid_leak hero secret "E_G")))
`

// 規格編譯後寫回 .alang，每個字都要和原本相同。執行 .albc 和讀記憶庫的快照都靠這一步。
func TestTextsSurviveCompiling(t *testing.T) {
	for _, text := range []string{
		"金額 > 100 & < 200",
		`他說 "可以" \ 不行`,
		"第一行\n第二行\t縮排",
		"第一行\r\n第二行",
		"\x01 \x7f \u2028 \u2029 \ufeff 😀",
	} {
		quoted := `"` + strings.NewReplacer(`\`, `\\`, `"`, `\"`).Replace(text) + `"`
		res := Compile(strings.ReplaceAll(everyText, "$", quoted), CompileOptions{})
		if !res.Ok {
			t.Fatalf("%q: %+v", text, res.Diagnostics)
		}
		prog, err := CompileToALIR(res.Ast)
		if err != nil {
			t.Fatal(err)
		}
		raw, _, err := EncodeALBC(prog)
		if err != nil {
			t.Fatal(err)
		}
		read, _, err := DecodeALBC(raw)
		if err != nil {
			t.Fatal(err)
		}
		written := ProjectToAlang(read)
		again := Compile(written, CompileOptions{})
		if !again.Ok {
			t.Errorf("%q: %+v\n%s", text, again.Diagnostics[0], written)
			continue
		}
		if prog2, err := CompileToALIR(again.Ast); err != nil || prog2.Digest != prog.Digest {
			t.Errorf("%q changed (%v):\n%s", text, err, written)
		}
	}
}

// 型別裡的換行字元不能在圖裡換行，否則規格可以在說明文件的圖裡加進假的步驟。
func TestExplainKeepsTypesOnOneLine(t *testing.T) {
	res := Compile("(module \"m\")\n(protocol p (roles a b) (step s (from a) (to b) (msg ASK (enum \"x\rb->>a: fake\" \"y\"))))", CompileOptions{})
	if !res.Ok {
		t.Fatalf("%+v", res.Diagnostics)
	}
	if md := EmitExplain(res, "m.alang"); !strings.Contains(md, "x b->>a: fake") || strings.Contains(md, "\r") {
		t.Errorf("a type breaks the line:\n%q", md)
	}
}
