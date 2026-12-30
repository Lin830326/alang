package alang

import (
	"strings"
	"testing"
)

func TestWorld_ParseVerifyRoundTripAndAudit(t *testing.T) {
	src := `
(module "chronicles_ch15")
(world chronicles
  (epoch 15)
  (parent "ch14")
  (entity lin_mo (kind Character)
    (attr physical_state "left_arm_fractured" (since "ch03"))
    (attr location "abandoned_kiln"))
  (entity elder_shen (kind Character) (attr role "mentor"))
  (fact guild_ledger_forged "Guild ledger was forged")
  (fact elder_shen_is_villain "Mentor is the mastermind" (keywords "mentor is the mastermind,Elder Shen is the mastermind"))
  (rel MentorOf elder_shen lin_mo)
  (lens lin_mo
    (knows guild_ledger_forged)
    (blind_to elder_shen_is_villain))
  (thread bronze_key_chip
    (status planted)
    (planted_at "ch04")
    (must_resolve_by 18)
    (note "Note chipped bronze key before entering the sewer"))
  (handoff ch16_contract
    (target "chapters/ch16.md")
    (goal "Advance the kiln confrontation")
    (must_advance bronze_key_chip)
    (must_keep lin_mo.physical_state "left_arm_fractured")
    (forbid "Lin Mo cannot draw a bow with his left hand" "E_LEFT_ARM" (keywords "draw a bow with left hand,draws the bow with both hands"))
    (forbid_leak lin_mo elder_shen_is_villain "E_EPISTEMIC_LEAK")))
`
	// 1. Compile & verify
	res := Compile(src, CompileOptions{Z3: false, Strict: true})
	if !res.Ok || res.Summary.Worlds != 1 {
		t.Fatalf("world compile failed: ok=%v worlds=%d diags=%+v", res.Ok, res.Summary.Worlds, res.Diagnostics)
	}

	// 2. 3-state isomorphism: .alang -> .alir -> .albc -> .alang
	alirProg, err := CompileToALIR(res.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR failed: %v", err)
	}
	alirText := FormatALIR(alirProg)
	_, parsedProg, diags := ParseALIR(alirText)
	if HasError(diags) || len(parsedProg.Worlds) != 1 || parsedProg.Worlds[0].Name != "chronicles" {
		t.Fatalf("ParseALIR world failed: diags=%+v worlds=%d", diags, len(parsedProg.Worlds))
	}
	albcBytes, _, err := EncodeALBC(alirProg)
	if err != nil {
		t.Fatalf("EncodeALBC failed: %v", err)
	}
	decProg, _, err := DecodeALBC(albcBytes)
	if err != nil || len(decProg.Worlds) != 1 || len(decProg.Worlds[0].Handoffs) != 1 {
		t.Fatalf("DecodeALBC world failed: err=%v worlds=%+v", err, decProg)
	}
	projected := ProjectToAlang(decProg)
	res2 := Compile(projected, CompileOptions{Z3: false, Strict: true})
	if !res2.Ok {
		t.Fatalf("re-compiling projected world failed: %+v\n%s", res2.Diagnostics, projected)
	}

	// 3. Compact Lens card
	card := FormatWorldLens(res.Ast.Worlds[0], "lin_mo", true)
	if !strings.Contains(card, "BLIND_TO [!DO_NOT_LEAK]: elder_shen_is_villain") || !strings.Contains(card, "bronze_key_chip") {
		t.Fatalf("unexpected compact lens output:\n%s", card)
	}

	// 4. Audit Markdown draft: catches both left-arm continuity break and epistemic leak
	badDraft := "Chapter 16: Enraged, Lin Mo draws the bow with both hands at the shadow and shouts that he always knew Elder Shen is the mastermind!"
	auditBad := AuditDocAgainstWorld(res.Ast.Worlds[0], badDraft)
	if auditBad.Ok || len(auditBad.Violations) != 2 {
		t.Fatalf("expected 2 violations on bad draft, got %+v", auditBad)
	}
	goodDraft := "Chapter 16: Enduring the ache in his left arm, Lin Mo picks up the chipped bronze key with one hand and studies the strange mark in the ash."
	auditGood := AuditDocAgainstWorld(res.Ast.Worlds[0], goodDraft)
	if !auditGood.Ok {
		t.Fatalf("expected good draft to pass audit, got %+v", auditGood)
	}
}

func TestWorld_StaticContradictionsAndEvolutionGuards(t *testing.T) {
	// 1. Epistemic conflict + overdue thread caught statically
	badStatic := `
(module "bad_world")
(world w
  (epoch 20)
  (entity hero (kind Character))
  (fact secret "secret")
  (lens hero (knows secret) (blind_to secret))
  (thread forgotten (status planted) (must_resolve_by 18)))
`
	res := Compile(badStatic, CompileOptions{Z3: false, Strict: true})
	if res.Ok {
		t.Fatalf("expected static errors for epistemic conflict and overdue thread")
	}
	var codes []string
	for _, d := range res.Diagnostics {
		codes = append(codes, d.Code)
	}
	joined := strings.Join(codes, ",")
	if !strings.Contains(joined, "E_WORLD_EPISTEMIC_CONFLICT") || !strings.Contains(joined, "E_WORLD_THREAD_OVERDUE") {
		t.Fatalf("expected E_WORLD_EPISTEMIC_CONFLICT and E_WORLD_THREAD_OVERDUE, got %s", joined)
	}

	// 2. Cross-epoch evolution catches dropped thread, broken must_keep, and epistemic leak
	ch15 := `
(module "s15")
(world saga
  (epoch 15)
  (entity lin_mo (kind Character) (attr arm "fractured"))
  (fact villain "secret")
  (lens lin_mo (blind_to villain))
  (thread key_clue (status planted) (must_resolve_by 18))
  (handoff h15
    (must_keep lin_mo.arm "fractured")
    (forbid_leak lin_mo villain "E_LEAK")))
`
	ch16Bad := `
(module "s16")
(world saga
  (epoch 16)
  (entity lin_mo (kind Character) (attr arm "healed"))
  (fact villain "secret")
  (lens lin_mo (knows villain)))
`
	evoBad, err := EvolveWorld(ch15, ch16Bad, "saga", false)
	if err != nil {
		t.Fatalf("EvolveWorld returned err: %v", err)
	}
	if evoBad.Ok || len(evoBad.Violations) != 3 {
		t.Fatalf("expected 3 evolution violations (thread dropped, continuity broken, epistemic leak), got %+v", evoBad)
	}

	// 3. CASStore rejects bad world evolution and logs to audit/rejected.jsonl
	casDir := t.TempDir()
	st, err := OpenCASStore(casDir)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := st.CommitModule(ch15, false, "writer1", ""); err != nil || !rec.Ok {
		t.Fatalf("ch15 CAS commit failed: %+v %v", rec, err)
	}
	recReject, err := st.CommitModule(ch16Bad, false, "writer2", "")
	if err != nil || recReject.Ok {
		t.Fatalf("expected ch16Bad CAS commit rejected, got %+v %v", recReject, err)
	}
	status, err := st.Status()
	if err != nil || !status.IntegrityOk {
		t.Fatalf("CAS integrity broken after world reject: %+v %v", status, err)
	}
}
