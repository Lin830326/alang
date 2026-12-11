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

// TestRouteA_Z3LargeMemoryNoPipeDeadlock 驗證 30 個 inputs + 30 條 invariant 的 memory（遠超 Windows 4KB 匿名管線緩衝區）
// 在 Z3 驗證池下不會死鎖，且於短時間內完成。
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

// TestRouteA_ZeroFrictionNaturalIdioms 驗證 AI 直覺寫法（省略錯誤碼、assert、parent、evo、in）一次通過。
func TestRouteA_ZeroFrictionNaturalIdioms(t *testing.T) {
	src := `
(module "natural_idioms")

(rule r_nat
  (in (x (int 0 100)))
  (assert (<= x 50))
  (check (>= x 10) (note "至少 10")))

(memory m_nat
  (epoch 1)
  (parent "genesis")
  (evo tighten)
  (in (cap (int 0 100000)))
  (invariant (<= cap 50000) (note "單筆上限 5 萬")))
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

// TestRouteA_A2ASolveWithKnownAndReversedObjective 驗證 --known 綁定私密預算、反向 {"minimize":"price"} 與 UnboundPeerInputs 警告。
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

	// 1. 不傳 known 時應回報 UnboundPeerInputs 包含 budget 與 max_lead
	solUnbound, err := SolveResidualA2AWithKnown(dealSpec, "buyer_rule", nil, pkt, map[string]string{"minimize": "price"}, nil)
	if err != nil || !solUnbound.Ok {
		t.Fatalf("solve unbound failed: %+v %v", solUnbound, err)
	}
	if len(solUnbound.UnboundPeerInputs) != 2 {
		t.Fatalf("expected 2 unbound peer inputs, got %v", solUnbound.UnboundPeerInputs)
	}

	// 2. 傳入買方私密 known（budget=9500, max_lead=10）與反向 objective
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

// TestRouteA_CASCompactHistoryAndTrust 驗證 300 條紅線 compact 大小、歷史 diff、被拒記錄與人類公鑰把關。
func TestRouteA_CASCompactHistoryAndTrust(t *testing.T) {
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available in PATH")
	}
	dir := t.TempDir()
	st, err := OpenCASStore(dir)
	if err != nil {
		t.Fatal(err)
	}

	// 1. 測試 300 條紅線（拆成 15 個 memory，每組 20 條）的 CompactStatus 大小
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

	// 2. 測試收緊 -> 被拒未授權放寬 -> 釘選公鑰後以 CapabilityToken 合法放寬 -> HistoryDiff 稽核
	dir2 := t.TempDir()
	st2, err := OpenCASStore(dir2)
	if err != nil {
		t.Fatal(err)
	}
	v1 := `(module "pol")
(memory budget (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 50000) "E_CAP" (note "初版 5 萬")))`
	v2Tight := `(module "pol")
(memory budget (epoch 2) (parent_hash "genesis") (evolution tighten)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 40000) "E_CAP" (note "會議收緊至 4 萬")))`
	v3Relax := `(module "pol")
(memory budget (epoch 3) (parent_hash "genesis") (evolution relax)
  (inputs (cap (int 0 100000)))
  (invariant (<= cap 60000) "E_CAP" (note "CFO 簽核放寬至 6 萬")))`

	if rec, err := st2.CommitModule(v1, false, "alice", ""); err != nil || !rec.Ok {
		t.Fatalf("v1 commit failed: %+v %v", rec, err)
	}
	if rec, err := st2.CommitModule(v2Tight, false, "alice", ""); err != nil || !rec.Ok {
		t.Fatalf("v2 commit failed: %+v %v", rec, err)
	}

	// 釘選人類公鑰
	pubHex, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatal(err)
	}
	if err := st2.InitHumanTrust(pubHex); err != nil {
		t.Fatal(err)
	}

	// 僅帶 humanAuthorized=true 但無 capToken 必須被拒絕
	recDenied, err := st2.CommitModuleWithAuth(v3Relax, "", true, nil, "agent", "")
	if err != nil || recDenied.Ok || recDenied.ErrorCode != "E_CAPABILITY_TOKEN_REQUIRED" {
		t.Fatalf("expected E_CAPABILITY_TOKEN_REQUIRED when trust pinned without token, got %+v %v", recDenied, err)
	}

	// 簽發合法 human CapabilityToken 放行
	tok, err := SignCapabilityToken(CapabilityToken{
		Version:       1,
		PrincipalKind: "human",
		PrincipalID:   "cfo",
		AllowedGates:  []string{"relax_memory"},
		FencingToken:  1,
	}, privHex)
	if err != nil {
		t.Fatal(err)
	}
	recOk, err := st2.CommitModuleWithAuth(v3Relax, "", false, &tok, "cfo", "")
	if err != nil || !recOk.Ok {
		t.Fatalf("expected signed token relaxation to succeed, got %+v %v", recOk, err)
	}

	// 驗證 Merkle 完整性未被被拒事件破壞，且 HistoryDiff 同時含收緊、放寬與被拒紀錄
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

// TestDirectoryScanIgnoresForeignDotAlFiles 驗證資料夾批次掃描只認 .alang / .alir / .albc，
// 不會與 Microsoft Business Central AL 或 Perl 等其他語言的 .al 檔案衝突。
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
