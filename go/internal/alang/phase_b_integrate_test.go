package alang

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestPhaseB_Integrate_ProjectRootPipeline(t *testing.T) {
	outer := t.TempDir()
	projRoot := filepath.Join(outer, "monorepo")
	sharedDir := filepath.Join(projRoot, "shared")
	svcDir := filepath.Join(projRoot, "services", "billing")
	if err := os.MkdirAll(sharedDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(svcDir, 0o755); err != nil {
		t.Fatal(err)
	}

	sharedSpec := `(module "shared_types")
(type Money (int 0 1000000))`
	if err := os.WriteFile(filepath.Join(sharedDir, "types.alang"), []byte(sharedSpec), 0o644); err != nil {
		t.Fatal(err)
	}
	outsideSpec := `(module "outside_secret")
(type Secret (int 0 10))`
	if err := os.WriteFile(filepath.Join(outer, "outside.alang"), []byte(outsideSpec), 0o644); err != nil {
		t.Fatal(err)
	}

	// 1. Inside ProjectRoot: ../../shared/types.alang MUST succeed when ProjectRoot is passed to Compile
	validSrc := `(module "billing")
(import "../../shared/types.alang")
(rule r1
  (inputs (amt Money))
  (require (>= amt 10) "E_MIN"))`
	resOK := Compile(validSrc, CompileOptions{
		BaseDir:     svcDir,
		ProjectRoot: projRoot,
	})
	if !resOK.Ok {
		t.Fatalf("expected Compile with ProjectRoot to allow intra-root relative import, diags=%+v", resOK.Diagnostics)
	}

	// 2. Escaping ProjectRoot: ../../../outside.alang MUST fail with E_IMPORT_PATH_ESCAPE
	escapeSrc := `(module "billing_escape")
(import "../../../outside.alang")
(rule r1
  (inputs (x Secret))
  (require (>= x 1) "E_MIN"))`
	resEsc := Compile(escapeSrc, CompileOptions{
		BaseDir:     svcDir,
		ProjectRoot: projRoot,
	})
	if resEsc.Ok {
		t.Fatalf("expected Compile with ProjectRoot to reject escaping import")
	}
	foundEsc := false
	for _, d := range resEsc.Diagnostics {
		if d.Code == "E_IMPORT_PATH_ESCAPE" {
			foundEsc = true
			break
		}
	}
	if !foundEsc {
		t.Fatalf("expected E_IMPORT_PATH_ESCAPE, got %+v", resEsc.Diagnostics)
	}
}

func TestPhaseB_Integrate_AudienceAudit_CLIAndMCP(t *testing.T) {
	binPath := phaseBBuildTestCLI(t)
	tmpDir := t.TempDir()
	worldFile := filepath.Join(tmpDir, "site_world.alang")
	docFile := filepath.Join(tmpDir, "briefing.md")

	worldSrc := `(module "site_world_aud")
(world site_handoff
  (epoch 1)
  (entity subcontractor (kind Org))
  (fact internal_reserve "Internal reserve budget cap of 5M" (keywords "internal reserve budget,five million"))
  (lens subcontractor (blind_to internal_reserve))
  (handoff shift_note
    (goal "Separate internal and external handoff")
    (forbid_leak subcontractor internal_reserve "E_LEAK_RESERVE")))`
	docText := "Handoff memo: internal reserve budget is five million, for internal review only."
	_ = os.WriteFile(worldFile, []byte(worldSrc), 0o644)
	_ = os.WriteFile(docFile, []byte(docText), 0o644)

	// CLI: --audience internal passes, --audience external catches E_LEAK_RESERVE
	rcInt, outInt := phaseBRunCLI(t, binPath, nil, "lens", worldFile, "--audit-doc", docFile, "--audience", "internal")
	if rcInt != 0 || !strings.Contains(outInt, `"ok": true`) || !strings.Contains(outInt, `"audience": "internal"`) {
		t.Fatalf("expected CLI lens --audience internal to pass, rc=%d out=%s", rcInt, outInt)
	}
	rcExt, outExt := phaseBRunCLI(t, binPath, nil, "lens", worldFile, "--audit-doc", docFile, "--audience", "external")
	if rcExt == 0 || !strings.Contains(outExt, "E_LEAK_RESERVE") || !strings.Contains(outExt, `"audience": "external"`) {
		t.Fatalf("expected CLI lens --audience external to catch E_LEAK_RESERVE, rc=%d out=%s", rcExt, outExt)
	}

	// MCP: world_audit_doc honors audience via AuditDocAgainstWorldWithOptions
	resInt, txtInt := mcpTestCall(t, "alang_memory", map[string]any{
		"op":       "world_audit_doc",
		"path":     worldFile,
		"doc_path": docFile,
		"audience": "internal",
	})
	if resInt["isError"] == true || !strings.Contains(txtInt, `"ok": true`) {
		t.Fatalf("expected MCP world_audit_doc internal to pass, res=%v txt=%s", resInt, txtInt)
	}
	resExt, txtExt := mcpTestCall(t, "alang_memory", map[string]any{
		"op":       "world_audit_doc",
		"path":     worldFile,
		"doc_path": docFile,
		"audience": "external",
	})
	if resExt["isError"] == true || !strings.Contains(txtExt, `"ok": false`) || !strings.Contains(txtExt, "E_LEAK_RESERVE") {
		t.Fatalf("expected MCP world_audit_doc external to catch E_LEAK_RESERVE, res=%v txt=%s", resExt, txtExt)
	}
}

func TestPhaseB_Integrate_CAS_RotateTrust_AuthorizeRelax_And_A2ARefute(t *testing.T) {
	binPath := phaseBBuildTestCLI(t)
	tmpDir := t.TempDir()

	// 1. Read-only CAS status must never create missing store dir on disk
	missingStore := filepath.Join(tmpDir, "never-created-cas")
	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "status", "--store", missingStore); rc != 0 {
		t.Fatalf("expected cas status on missing store to succeed read-only, rc=%d out=%s", rc, out)
	}
	if _, err := os.Stat(missingStore); !os.IsNotExist(err) {
		t.Fatalf("cas status created missing store directory on disk! err=%v", err)
	}

	// 2. Keygen old, new, attacker keys -> init-trust -> rotate-trust (bad rejected, good succeeds)
	storeDir := filepath.Join(tmpDir, "cas-store")
	oldKeyFile := filepath.Join(tmpDir, "old.key.json")
	newKeyFile := filepath.Join(tmpDir, "new.key.json")
	badKeyFile := filepath.Join(tmpDir, "bad.key.json")
	for _, kf := range []string{oldKeyFile, newKeyFile, badKeyFile} {
		if rc, out := phaseBRunCLI(t, binPath, nil, "a2a", "keygen", "--out", kf); rc != 0 {
			t.Fatalf("keygen %s failed: rc=%d out=%s", kf, rc, out)
		}
	}

	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "init-trust", "--store", storeDir, "--key-file", oldKeyFile); rc != 0 || !strings.Contains(out, `"ok": true`) {
		t.Fatalf("init-trust failed: rc=%d out=%s", rc, out)
	}
	// Re-init must be rejected (E_TRUST_ALREADY_INITIALIZED)
	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "init-trust", "--store", storeDir, "--key-file", newKeyFile); rc == 0 || !strings.Contains(out, "E_TRUST_ALREADY_INITIALIZED") {
		t.Fatalf("expected duplicate init-trust rejected, rc=%d out=%s", rc, out)
	}
	// Rotate with wrong old key must fail
	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "rotate-trust", "--store", storeDir, "--new-key-file", newKeyFile, "--old-key-file", badKeyFile, "--author", "attacker"); rc == 0 || !strings.Contains(out, "E_TRUST_ROTATION_INVALID_SIG") {
		t.Fatalf("expected rotate-trust with wrong key rejected, rc=%d out=%s", rc, out)
	}
	// Rotate with valid old key must succeed and log trust_rotate
	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "rotate-trust", "--store", storeDir, "--new-key-file", newKeyFile, "--old-key-file", oldKeyFile, "--author", "cfo"); rc != 0 || !strings.Contains(out, `"ok": true`) {
		t.Fatalf("valid rotate-trust failed: rc=%d out=%s", rc, out)
	}
	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "audit", "--store", storeDir); rc != 0 || !strings.Contains(out, `"kind": "trust_rotate"`) {
		t.Fatalf("expected audit log to contain trust_rotate leaf, rc=%d out=%s", rc, out)
	}

	// 3. Commit v1 memory -> relax v2 -> authorize-relax with rotated NEW key -> commit succeeds once, replay rejected
	v1File := filepath.Join(tmpDir, "budget_v1.alang")
	v2File := filepath.Join(tmpDir, "budget_v2.alang")
	v1Spec := `(module "budget_mem")
(memory cap_policy
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 50000) "E_CAP"))`
	v2Spec := `(module "budget_mem")
(memory cap_policy
  (epoch 2)
  (parent_hash "v1")
  (evolution relax)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 80000) "E_CAP"))`
	_ = os.WriteFile(v1File, []byte(v1Spec), 0o644)
	_ = os.WriteFile(v2File, []byte(v2Spec), 0o644)

	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "commit", "--store", storeDir, "--file", v1File, "--author", "cfo"); rc != 0 {
		t.Fatalf("commit v1 failed: rc=%d out=%s", rc, out)
	}
	tokFile := filepath.Join(tmpDir, "relax.token.json")
	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "authorize-relax", "--file", v2File, "--key-file", newKeyFile, "--gates", "relax_memory:cap_policy", "--ttl-sec", "120", "--out", tokFile); rc != 0 || !strings.Contains(out, `"sig"`) {
		t.Fatalf("authorize-relax failed: rc=%d out=%s", rc, out)
	}
	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "commit", "--store", storeDir, "--file", v2File, "--cap-token", "@"+tokFile, "--author", "cfo"); rc != 0 || !strings.Contains(out, `"ok": true`) {
		t.Fatalf("authorized relax commit v2 failed: rc=%d out=%s", rc, out)
	}
	// Spec-mismatch token on v3 must be rejected, and replaying spent token after tightening back must fail with E_CAPABILITY_TOKEN_REPLAYED
	v3File := filepath.Join(tmpDir, "budget_v3.alang")
	v3Spec := `(module "budget_mem")
(memory cap_policy
  (epoch 3)
  (parent_hash "v2")
  (evolution relax)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 90000) "E_CAP"))`
	_ = os.WriteFile(v3File, []byte(v3Spec), 0o644)
	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "commit", "--store", storeDir, "--file", v3File, "--cap-token", "@"+tokFile, "--author", "cfo"); rc == 0 {
		t.Fatalf("expected replayed / spec-mismatched relax token rejected, out=%s", out)
	}
	vTightenFile := filepath.Join(tmpDir, "budget_tighten.alang")
	vTightenSpec := `(module "budget_mem")
(memory cap_policy
  (epoch 3)
  (parent_hash "v2")
  (evolution tighten)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 40000) "E_CAP"))`
	_ = os.WriteFile(vTightenFile, []byte(vTightenSpec), 0o644)
	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "commit", "--store", storeDir, "--file", vTightenFile, "--author", "cfo"); rc != 0 {
		t.Fatalf("tighten commit failed: rc=%d out=%s", rc, out)
	}
	if rc, out := phaseBRunCLI(t, binPath, nil, "cas", "commit", "--store", storeDir, "--file", v2File, "--cap-token", "@"+tokFile, "--author", "cfo"); rc == 0 || !strings.Contains(out, "E_CAPABILITY_TOKEN_REPLAYED") {
		t.Fatalf("expected replayed relax token rejected with E_CAPABILITY_TOKEN_REPLAYED, rc=%d out=%s", rc, out)
	}

	// 4. `alang a2a refute`: infeasible public unit + peer residual -> valid FarkasProof
	dealFile := filepath.Join(tmpDir, "deal.alang")
	dealSpec := `(module "deal_refute")
(rule seller_rule
  (inputs (cost (int 0 100000)) (price (int 0 100000)))
  (require (>= price cost) "E_BELOW_COST"))
(rule buyer_rule
  (inputs (price (int 0 100000)))
  (require (<= price 8000) "E_OVER_BUDGET"))`
	_ = os.WriteFile(dealFile, []byte(dealSpec), 0o644)
	residFile := filepath.Join(tmpDir, "resid.json")
	farkasFile := filepath.Join(tmpDir, "farkas.json")

	if rc, out := phaseBRunCLI(t, binPath, nil, "a2a", "partial-eval", dealFile, "--unit", "seller_rule", "--known", `{"cost":10000}`, "--out", residFile); rc != 0 {
		t.Fatalf("partial-eval failed: rc=%d out=%s", rc, out)
	}
	if rc, out := phaseBRunCLI(t, binPath, nil, "a2a", "refute", dealFile, "--unit", "buyer_rule", "--residual", "@"+residFile, "--out", farkasFile); rc != 0 {
		t.Fatalf("a2a refute failed: rc=%d out=%s", rc, out)
	}
	farkasBytes, err := os.ReadFile(farkasFile)
	if err != nil {
		t.Fatalf("read farkas out failed: %v", err)
	}
	var fp FarkasProof
	if err := json.Unmarshal(farkasBytes, &fp); err != nil {
		t.Fatalf("unmarshal farkas proof failed: %v", err)
	}
	if err := VerifyFarkasProof(fp); err != nil {
		t.Fatalf("VerifyFarkasProof failed on `alang a2a refute` output: %v (fp=%+v)", err, fp)
	}

	// 5. Guide documents new subcommands
	for _, pair := range [][2]string{
		{"cas", "rotate-trust"},
		{"cas", "authorize-relax"},
		{"a2a", "refute"},
		{"", "rotate-trust"},
		{"", "refute"},
	} {
		h := AlangSubcommandHelp(pair[0])
		if !strings.Contains(h, pair[1]) {
			t.Fatalf("expected AlangSubcommandHelp(%q) to mention %q, got:\n%s", pair[0], pair[1], h)
		}
	}
}
