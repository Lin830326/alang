package alang

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// TestRouteA_Z3LargeMemoryNoPipeDeadlock verifies a memory with 30 inputs + 30 invariants (exceeding Windows 4KB anonymous pipe buffer)
// does not deadlock in the Z3 pool and finishes promptly.
func TestRouteA_Z3LargeMemoryNoPipeDeadlock(t *testing.T) {
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available in PATH")
	}
	var sb strings.Builder
	sb.WriteString("(module \"stress_s30\")\n(memory m30\n  (epoch 1)\n  (parent_hash \"genesis\")\n  (evolution tighten)\n  (inputs\n")
	for i := 1; i <= 30; i++ {
		fmt.Fprintf(&sb, "    (d%02d_cap (int 0 1000000))\n", i)
	}
	sb.WriteString("  )\n")
	for i := 1; i <= 30; i++ {
		fmt.Fprintf(&sb, "  (invariant (<= d%02d_cap %d) \"E_CAP_%02d\")\n", i, 50000+i*100, i)
	}
	sb.WriteString(")\n")

	t0 := time.Now()
	res := Compile(sb.String(), CompileOptions{Z3: true, Strict: true})
	elapsed := time.Since(t0)
	if !res.Ok {
		t.Fatalf("30-input memory failed to compile: %+v", res.Diagnostics)
	}
	if elapsed > 10*time.Second {
		t.Fatalf("30-input memory took too long (%v), expected < 10s", elapsed)
	}
	t.Logf("30-input / 30-invariant Z3 check passed in %v", elapsed)
}

// TestRouteA_ZeroFrictionNaturalIdioms verifies intuitive shorthand syntax (omitted error code, assert, parent, evo, in) compiles on first try.
func TestRouteA_ZeroFrictionNaturalIdioms(t *testing.T) {
	src := `
(module "natural_idioms")

(rule r_nat
  (in (x (int 0 100)))
  (assert (<= x 50))
  (check (>= x 10) (note "at least 10")))

(memory m_nat
  (epoch 1)
  (parent "genesis")
  (evo tighten)
  (in (cap (int 0 100000)))
  (invariant (<= cap 50000) (note "per-order cap 50000")))
`
	res := Compile(src, CompileOptions{Z3: true, Strict: true})
	if !res.Ok {
		t.Fatalf("natural AI idioms should pass without syntax friction, got diags: %+v", res.Diagnostics)
	}
	if len(res.Ast.Rules) != 1 || len(res.Ast.Rules[0].Requires) != 2 {
		t.Fatalf("expected 2 normalized requires in r_nat")
	}
	if res.Ast.Rules[0].Requires[0].Code == "" || res.Ast.Memories[0].Invariants[0].Code == "" {
		t.Fatalf("auto-derived error codes must be non-empty")
	}
}

// TestRouteA_A2ASolveWithKnownAndReversedObjective verifies --known private budget binding, reversed {"minimize":"price"}, and UnboundPeerInputs warning.
func TestRouteA_A2ASolveWithKnownAndReversedObjective(t *testing.T) {
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available in PATH")
	}
	dealSpec := `
(module "deal")
(rule seller_rule
  (inputs
    (cost_floor (int 0 50000))
    (min_lead (int 1 60))
    (price (int 0 50000))
    (lead_days (int 1 60)))
  (require (>= lead_days min_lead) "E_LEAD")
  (require (>= price cost_floor) "E_PRICE"))

(rule buyer_rule
  (inputs
    (budget (int 0 50000))
    (max_lead (int 1 60))
    (price (int 0 50000))
    (lead_days (int 1 60)))
  (require (<= price budget) "E_BUDGET")
  (require (<= lead_days max_lead) "E_MAX_LEAD"))
`
	pkt, err := PartialEvalResidualWithOptions(dealSpec, "seller_rule", map[string]any{
		"cost_floor": 9000,
		"min_lead":   7,
	}, PartialEvalOptions{KeepKnown: false})
	if err != nil {
		t.Fatalf("partial-eval failed: %v", err)
	}
	if pkt.PrivacyNotice == "" {
		t.Fatalf("expected privacy_notice when constants folded into residual")
	}

	// 1. Without known, UnboundPeerInputs should include budget and max_lead.
	solUnbound, err := SolveResidualA2AWithKnown(dealSpec, "buyer_rule", nil, pkt, map[string]string{"minimize": "price"}, nil)
	if err != nil || !solUnbound.Ok {
		t.Fatalf("solve unbound failed: %+v %v", solUnbound, err)
	}
	if len(solUnbound.UnboundPeerInputs) != 2 {
		t.Fatalf("expected 2 unbound peer inputs, got %v", solUnbound.UnboundPeerInputs)
	}

	// 2. With buyer's private known (budget=9500, max_lead=10) and reversed objective.
	solBound, err := SolveResidualA2AWithKnown(dealSpec, "buyer_rule",
		map[string]any{"budget": 9500, "max_lead": 10},
		pkt,
		map[string]string{"minimize": "price"},
		[]string{"price"},
	)
	if err != nil || !solBound.Ok {
		t.Fatalf("solve bound failed: %+v %v", solBound, err)
	}
	if len(solBound.UnboundPeerInputs) != 0 {
		t.Fatalf("expected 0 unbound peer inputs, got %v", solBound.UnboundPeerInputs)
	}
	if solBound.Witness["price"] != int64(9000) {
		t.Fatalf("expected optimal price=9000, got %v", solBound.Witness["price"])
	}
}

// TestRouteA_CASCompactHistoryAndTrust verifies compact status size for 300 invariants, history diff, rejection log, and human public-key enforcement.
func TestRouteA_CASCompactHistoryAndTrust(t *testing.T) {
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available in PATH")
	}
	dir := t.TempDir()
	st, err := OpenCASStore(dir)
	if err != nil {
		t.Fatal(err)
	}

	// 1. Test CompactStatus size for 300 invariants (15 memories x 20 invariants each).
	for g := 1; g <= 15; g++ {
		var sb strings.Builder
		fmt.Fprintf(&sb, "(module \"m_grp_%02d\")\n(memory grp_%02d\n  (epoch 1)\n  (parent_hash \"genesis\")\n  (evolution tighten)\n  (inputs\n", g, g)
		for i := 1; i <= 20; i++ {
			fmt.Fprintf(&sb, "    (d%02d_%02d_cap (int 0 1000000))\n", g, i)
		}
		sb.WriteString("  )\n")
		for i := 1; i <= 20; i++ {
			fmt.Fprintf(&sb, "  (invariant (<= d%02d_%02d_cap %d) \"C_%02d_%02d\")\n", g, i, 50000+i*100, g, i)
		}
		sb.WriteString(")\n")
		rec, err := st.CommitModule(sb.String(), false, "tester", "")
		if err != nil || !rec.Ok {
			t.Fatalf("commit grp_%02d failed: %+v %v", g, rec, err)
		}
	}

	compactTxt, err := st.CompactStatus()
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("300-invariant CompactStatus bytes: %d", len(compactTxt))
	if len(compactTxt) >= 16509 {
		t.Fatalf("expected 300-invariant CompactStatus < 16509 bytes (MD table size), got %d", len(compactTxt))
	}

	// 2. Test tighten -> rejected unauthorized relax -> pinned pubkey + authorized CapabilityToken relax -> HistoryDiff audit.
	dir2 := t.TempDir()
	st2, err := OpenCASStore(dir2)
	if err != nil {
		t.Fatal(err)
	}
	v1 := `(module "pol")
(memory budget (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 50000) "E_CAP" (note "initial cap 50k")))`
	v2Tight := `(module "pol")
(memory budget (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 40000) "E_CAP" (note "tightened to 40k")))`
	v3Relax := `(module "pol")
(memory budget (epoch 3) (parent_hash "genesis") (evolution relax)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 60000) "E_CAP" (note "CFO approved relax to 60k")))`

	if rec, err := st2.CommitModule(v1, false, "alice", ""); err != nil || !rec.Ok {
		t.Fatalf("v1 commit failed: %+v %v", rec, err)
	}
	if rec, err := st2.CommitModule(v2Tight, false, "alice", ""); err != nil || !rec.Ok {
		t.Fatalf("v2 commit failed: %+v %v", rec, err)
	}

	// Pin human public key.
	pubHex, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	if err := st2.InitHumanTrust(pubHex); err != nil {
		t.Fatal(err)
	}

	// humanAuthorized=true without capToken must be rejected.
	recDenied, err := st2.CommitModuleWithAuth(v3Relax, "", true, nil, "agent", "")
	if err != nil || recDenied.Ok || recDenied.ErrorCode != "E_CAPABILITY_TOKEN_REQUIRED" {
		t.Fatalf("expected E_CAPABILITY_TOKEN_REQUIRED when trust pinned without token, got %+v %v", recDenied, err)
	}

	// Issue a valid single-use human CapabilityToken with SpecHash and finite TTL (R7).
	specHash, err := ComputeRelaxationSpecHash(v3Relax, "")
	if err != nil {
		t.Fatal(err)
	}
	tok, err := SignCapabilityToken(CapabilityToken{
		Version:          1,
		TokenID:          "cfo-relax-1",
		PrincipalKind:    "human",
		PrincipalID:      "cfo",
		SpecHash:         specHash,
		AllowedGates:     []string{"relax_memory"},
		ExpiresUnixMicro: time.Now().Add(5 * time.Minute).UnixMicro(),
		FencingToken:     1,
	}, privHex)
	if err != nil {
		t.Fatal(err)
	}
	recOk, err := st2.CommitModuleWithAuth(v3Relax, "", false, &tok, "cfo", "")
	if err != nil || !recOk.Ok {
		t.Fatalf("expected signed token relaxation to succeed, got %+v %v", recOk, err)
	}

	// Verify Merkle integrity is preserved after rejections and HistoryDiff contains tighten, relax, and rejected entries.
	status, err := st2.Status()
	if err != nil || !status.IntegrityOk {
		t.Fatalf("expected IntegrityOk=true, got %+v %v", status, err)
	}
	hist, err := st2.HistoryDiff("budget")
	if err != nil {
		t.Fatal(err)
	}
	if len(hist.Entries) != 3 {
		t.Fatalf("expected 3 committed history entries, got %d", len(hist.Entries))
	}
	if len(hist.RejectedEvents) != 1 || hist.RejectedEvents[0].ErrorCode != "E_CAPABILITY_TOKEN_REQUIRED" {
		t.Fatalf("expected 1 rejected event, got %+v", hist.RejectedEvents)
	}
	compactHist := FormatHistoryCompact(hist)
	if !strings.Contains(compactHist, "TIGHTENED") || !strings.Contains(compactHist, "RELAXED") || !strings.Contains(compactHist, "REJECTED ATTEMPTS") {
		t.Fatalf("compact history missing expected markers:\n%s", compactHist)
	}
}

// TestDirectoryScanIgnoresForeignDotAlFiles verifies batch directory scanning recognizes only .alang / .alir / .albc,
// avoiding conflicts with Microsoft Business Central AL or Perl .al files.
func TestDirectoryScanIgnoresForeignDotAlFiles(t *testing.T) {
	dir := t.TempDir()
	foreignAL := filepath.Join(dir, "customer_ext.al")
	if err := os.WriteFile(foreignAL, []byte("tableextension 50100 CustomerExt extends Customer { fields { } }\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	validAlang := filepath.Join(dir, "policy.alang")
	if err := os.WriteFile(validAlang, []byte(`(module "p")
(rule r (inputs (x (int 0 10))) (require (<= x 5)))
`), 0o644); err != nil {
		t.Fatal(err)
	}

	isDir, files, err := mcpCollectFiles(dir)
	if err != nil || !isDir {
		t.Fatalf("expected dir scan ok, got isDir=%v err=%v", isDir, err)
	}
	if len(files) != 1 || filepath.Base(files[0]) != "policy.alang" {
		t.Fatalf("expected only policy.alang (ignoring .al), got %v", files)
	}

	rawArgs, _ := json.Marshal(map[string]any{"path": dir, "z3": true, "strict": true})
	res := mcpRunCheck(rawArgs)
	if res.IsError || len(res.Content) == 0 {
		t.Fatalf("mcpToolCheck failed: %+v", res)
	}
	var parsed map[string]any
	if err := json.Unmarshal([]byte(res.Content[0].Text), &parsed); err != nil {
		t.Fatal(err)
	}
	if ok, _ := parsed["ok"].(bool); !ok {
		t.Fatalf("expected ok=true, got %+v", parsed)
	}
	if cnt, _ := parsed["files_checked"].(float64); int(cnt) != 1 {
		t.Fatalf("expected files_checked=1, got %v", cnt)
	}
}

// TestDesktopBenchmarkPolish verifies 3 desktop blind-test polish items:
// 1. UTF-8 BOM tolerance (Windows PowerShell Set-Content -Encoding UTF8)
// 2. CASStore.CompactStatus includes @rule summary
// 3. AuditDocAgainstWorld negation awareness on forbid (no false positive on restating bans, still catches affirmative violations)
func TestDesktopBenchmarkPolish(t *testing.T) {
	// 1. UTF-8 BOM tolerance
	bomSrc := "\uFEFF(module \"bom_pricing\")\n" +
		"(memory discount_policy (epoch 1) (parent \"genesis\") (evolution tighten)\n" +
		"  (inputs (vip bool) (discount_pct (int 0 100)))\n" +
		"  (invariant (implies (not vip) (<= discount_pct 20)) \"E_NON_VIP_CAP\"))\n" +
		"(rule quote_guard\n" +
		"  (inputs (vip bool) (discount_pct (int 0 100)))\n" +
		"  (require (implies (not vip) (<= discount_pct 20)) \"E_NON_VIP_CAP\"))\n"
	comp := Compile(bomSrc, CompileOptions{Z3: false, Strict: true})
	if !comp.Ok {
		t.Fatalf("BOM source should compile cleanly, got diags: %+v", comp.Diagnostics)
	}

	// 2. cas status --compact includes @rule summary
	storeDir := filepath.Join(t.TempDir(), ".alang-cas")
	st, err := OpenCASStore(storeDir)
	if err != nil {
		t.Fatal(err)
	}
	if rec, err := st.CommitModule(bomSrc, false, "tester", ""); err != nil || !rec.Ok {
		t.Fatalf("commit failed: %v %+v", err, rec)
	}
	compact, err := st.CompactStatus()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(compact, "@rule quote_guard(") || !strings.Contains(compact, "requires=1") {
		t.Fatalf("expected @rule summary in compact status, got:\n%s", compact)
	}

	// 3. AuditDocAgainstWorld negation awareness
	worldSrc := `(module "site_ops")
(world site_ops
  (epoch 1)
  (entity crane_c1 (kind Equipment) (attr lock_state "wind_locked"))
  (fact secret_cut "Owner privately cut night budget" (keywords "cut night budget"))
  (lens crane_c1 (blind_to secret_cut))
  (handoff shift_2
    (target "shift2.md")
    (goal "Maintain wind lock")
    (forbid "Do not operate C1 crane lift before wind lock clears" "E_CRANE_LOCK" (keywords "C1 crane lift"))
    (forbid_leak crane_c1 secret_cut "E_LEAK")))
`
	wComp := Compile(worldSrc, CompileOptions{Z3: false, Strict: true})
	if !wComp.Ok || len(wComp.Ast.Worlds) != 1 {
		t.Fatalf("world compile failed: %+v", wComp.Diagnostics)
	}
	w := wComp.Ast.Worlds[0]

	negDoc := "The site strictly follows safety rules and must not operate C1 crane lift before wind lock clears."
	if rep := AuditDocAgainstWorld(w, negDoc); !rep.Ok {
		t.Fatalf("negated forbid mention should not trigger false positive, got: %+v", rep.Violations)
	}

	posDoc := "Under schedule pressure, the foreman ordered an immediate C1 crane lift operation."
	if rep := AuditDocAgainstWorld(w, posDoc); rep.Ok || len(rep.Violations) == 0 {
		t.Fatalf("affirmative forbid violation must be caught, got: %+v", rep)
	}

	// forbid_leak stays strict: even negated phrasing must not leak blind-spot secrets.
	leakDoc := "Nobody has heard that the owner will cut night budget."
	if rep := AuditDocAgainstWorld(w, leakDoc); rep.Ok {
		t.Fatalf("forbid_leak must remain strict, got ok=true")
	}
}
