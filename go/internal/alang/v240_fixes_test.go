package alang

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
)

func countString(xs []string, target string) int {
	n := 0
	for _, x := range xs {
		if x == target {
			n++
		}
	}
	return n
}

func assertNoDuplicateStrings(t *testing.T, label string, xs []string) {
	t.Helper()
	seen := make(map[string]int, len(xs))
	for _, x := range xs {
		seen[x]++
		if seen[x] > 1 {
			t.Fatalf("%s contains duplicate entry %q: %+v", label, x, xs)
		}
	}
}

func TestV240_ProvenProperties_DedupAndBranchCompleteness(t *testing.T) {
	if !ruleZ3Available() {
		t.Skip("z3 not available")
	}

	t.Run("nested_if_emit_deduplicates_output_within_bounds", func(t *testing.T) {
		src := `(module "v240_oob_dedup")
(transform score_health
  (inputs
    (risk (int 0 100))
    (bonus (int 0 10)))
  (outputs
    (health_score (int 0 100)))
  (emit health_score
    (if (>= risk 80)
      20
      (if (>= risk 40)
        (+ 50 bonus)
        (- 100 risk)))))`

		res := Compile(src, CompileOptions{Z3: true, Strict: true})
		if !res.Ok {
			t.Fatalf("expected compile ok, got diags=%+v", res.Diagnostics)
		}
		if len(res.Proofs) != 1 {
			t.Fatalf("expected 1 proof, got %d", len(res.Proofs))
		}
		props := res.Proofs[0].ProvenProperties
		assertNoDuplicateStrings(t, "ProvenProperties", props)
		if got := countString(props, "output_within_bounds:health_score"); got != 1 {
			t.Fatalf("expected output_within_bounds:health_score once, got %d in %+v", got, props)
		}
	})

	t.Run("partial_if_branch_violation_must_not_claim_output_within_bounds", func(t *testing.T) {
		src := `(module "v240_oob_partial_fail")
(transform score_health_bad
  (inputs (risk (int 0 100)))
  (outputs (health_score (int 0 100)))
  (emit health_score (if (< risk 10) 90 (+ risk 50))))`

		res := Compile(src, CompileOptions{Z3: true})
		if res.Ok {
			t.Fatalf("expected compile failure on overflowing else branch")
		}
		hasOobDiag := false
		for _, d := range res.Diagnostics {
			if d.Code == "E_OUTPUT_OUT_OF_RANGE" {
				hasOobDiag = true
			}
		}
		if !hasOobDiag {
			t.Fatalf("expected E_OUTPUT_OUT_OF_RANGE, got %+v", res.Diagnostics)
		}
		if len(res.Proofs) > 0 && slices.Contains(res.Proofs[0].ProvenProperties, "output_within_bounds:health_score") {
			t.Fatalf("must NOT claim output_within_bounds:health_score when a branch violates bounds: %+v", res.Proofs[0].ProvenProperties)
		}
	})

	t.Run("partial_if_branch_runtime_enforced_must_not_claim_output_within_bounds", func(t *testing.T) {
		src := `(module "v240_oob_partial_re")
(transform score_health_re
  (inputs
    (risk (int 0 100))
    (note (str 1 50)))
  (outputs
    (health_score (int 0 100)))
  (emit health_score (if (< risk 10) 90 (len (trim note)))))`

		res := Compile(src, CompileOptions{Z3: true})
		if !res.Ok {
			t.Fatalf("expected compile ok (non-strict), got diags=%+v", res.Diagnostics)
		}
		if len(res.Proofs) != 1 {
			t.Fatalf("expected 1 proof, got %d", len(res.Proofs))
		}
		p := res.Proofs[0]
		if !slices.Contains(p.RuntimeEnforced, "runtime_enforced:emit:health_score") {
			t.Fatalf("expected runtime_enforced:emit:health_score in RuntimeEnforced, got %+v", p.RuntimeEnforced)
		}
		if slices.Contains(p.ProvenProperties, "output_within_bounds:health_score") {
			t.Fatalf("must NOT claim output_within_bounds:health_score when a sibling branch is runtime_enforced: %+v", p.ProvenProperties)
		}
	})

	t.Run("multiple_promote_quorum_dedup_and_partial_failure", func(t *testing.T) {
		srcOk := `(module "v240_prom_dedup")
(transform dual_promote
  (inputs
    (a (int 1 100) (epistemic claim))
    (b (int 1 100) (epistemic claim))
    (op1 opinion)
    (op2 opinion))
  (outputs
    (out_a (int 1 100))
    (out_b (int 1 100)))
  (require (and (>= (belief op1) 800000) (<= (uncertainty op1) 150000)) "E_Q1")
  (require (and (>= (belief op2) 800000) (<= (uncertainty op2) 150000)) "E_Q2")
  (emit out_a (promote_quorum a op1 800000 150000))
  (emit out_b (promote_quorum b op2 800000 150000)))`

		resOk := Compile(srcOk, CompileOptions{Z3: true, Strict: true})
		if !resOk.Ok {
			t.Fatalf("expected dual_promote ok, got diags=%+v", resOk.Diagnostics)
		}
		props := resOk.Proofs[0].ProvenProperties
		assertNoDuplicateStrings(t, "ProvenProperties", props)
		if got := countString(props, "epistemic_promotion_proven:quorum"); got != 1 {
			t.Fatalf("expected epistemic_promotion_proven:quorum once, got %d in %+v", got, props)
		}

		srcPartial := `(module "v240_prom_partial")
(transform partial_promote
  (inputs
    (a (int 1 100) (epistemic claim))
    (b (int 1 100) (epistemic claim))
    (op1 opinion)
    (op2 opinion))
  (outputs
    (out_a (int 1 100))
    (out_b (int 1 100)))
  (require (and (>= (belief op1) 800000) (<= (uncertainty op1) 150000)) "E_Q1")
  (emit out_a (promote_quorum a op1 800000 150000))
  (emit out_b (promote_quorum b op2 800000 150000)))`

		resPartial := Compile(srcPartial, CompileOptions{Z3: true})
		if resPartial.Ok {
			t.Fatalf("expected partial_promote to fail on unguarded op2")
		}
		if len(resPartial.Proofs) > 0 && slices.Contains(resPartial.Proofs[0].ProvenProperties, "epistemic_promotion_proven:quorum") {
			t.Fatalf("must NOT claim epistemic_promotion_proven:quorum when one gate fails: %+v", resPartial.Proofs[0].ProvenProperties)
		}
	})
}

func TestV240_CLI_StrictFlagValidation(t *testing.T) {
	tmpDir := t.TempDir()
	binName := "alang_v240_flag_test"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}
	binPath := filepath.Join(tmpDir, binName)
	buildCmd := exec.Command("go", "build", "-buildvcs=false", "-o", binPath, "../../cmd/alang")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("build CLI failed: %v\n%s", err, string(out))
	}

	runCLI := func(args ...string) (int, string) {
		t.Helper()
		cmd := exec.Command(binPath, args...)
		out, err := cmd.CombinedOutput()
		rc := 0
		if err != nil {
			if ee, ok := err.(*exec.ExitError); ok {
				rc = ee.ExitCode()
			} else {
				rc = -1
			}
		}
		return rc, string(out)
	}

	specFile := filepath.Join(tmpDir, "health.alang")
	specSrc := `(module "v240_cli")
(transform score_health
  (inputs (risk (int 0 100)))
  (outputs (health_score (int 0 100)))
  (emit health_score (if (>= risk 80) 20 (- 100 risk))))`
	if err := os.WriteFile(specFile, []byte(specSrc), 0o644); err != nil {
		t.Fatalf("write spec: %v", err)
	}

	// 1. --go-package (space-separated) must be rejected with hint --go-pkg, never silently writing package alangspec.
	badGoOut := filepath.Join(tmpDir, "should_not_exist.go")
	rc, out := runCLI("build", specFile, "--target", "go", "--out", badGoOut, "--go-package", "healthpkg")
	if rc != 2 {
		t.Fatalf("expected rc=2 for --go-package, got rc=%d out=%s", rc, out)
	}
	var payload map[string]any
	if err := json.Unmarshal([]byte(out), &payload); err != nil {
		t.Fatalf("expected JSON error output, err=%v raw=%s", err, out)
	}
	if payload["ok"] != false || payload["error"] != "unknown_flag" || payload["flag"] != "--go-package" || payload["did_you_mean"] != "--go-pkg" {
		t.Fatalf("unexpected error payload: %+v", payload)
	}
	if _, statErr := os.Stat(badGoOut); !os.IsNotExist(statErr) {
		t.Fatalf("expected build with unknown flag to NOT create output file %s", badGoOut)
	}

	// 2. --go-package=healthpkg (= form) must also be rejected with hint --go-pkg.
	rc, out = runCLI("build", specFile, "--target", "go", "--out", badGoOut, "--go-package=healthpkg")
	if rc != 2 || !strings.Contains(out, `"error": "unknown_flag"`) || !strings.Contains(out, `"did_you_mean": "--go-pkg"`) {
		t.Fatalf("expected rc=2 + did_you_mean --go-pkg for --go-package=, got rc=%d out=%s", rc, out)
	}

	// 3. Valid --go-pkg succeeds and generates package healthpkg.
	goodGoOut := filepath.Join(tmpDir, "health.go")
	rc, out = runCLI("build", specFile, "--target", "go", "--out", goodGoOut, "--go-pkg", "healthpkg")
	if rc != 0 {
		t.Fatalf("expected valid --go-pkg build ok, rc=%d out=%s", rc, out)
	}
	goCode, err := os.ReadFile(goodGoOut)
	if err != nil || !strings.Contains(string(goCode), "package healthpkg") {
		t.Fatalf("expected generated Go file with package healthpkg, err=%v code=%s", err, string(goCode))
	}

	// 4. Value flag missing its value must be rejected.
	rc, out = runCLI("build", specFile, "--target", "go", "--out", badGoOut, "--go-pkg")
	if rc != 2 || !strings.Contains(out, `"error": "missing_flag_value"`) {
		t.Fatalf("expected missing_flag_value for bare --go-pkg, rc=%d out=%s", rc, out)
	}

	// 5. check rejects build-only flags (--go-pkg) and boolean flags given a value (--z3=true).
	rc, out = runCLI("check", specFile, "--go-pkg", "healthpkg")
	if rc != 2 || !strings.Contains(out, `"error": "unknown_flag"`) || !strings.Contains(out, `"command": "check"`) {
		t.Fatalf("expected unknown_flag for check --go-pkg, rc=%d out=%s", rc, out)
	}
	rc, out = runCLI("check", specFile, "--z3=true")
	if rc != 2 || !strings.Contains(out, `"error": "flag_takes_no_value"`) {
		t.Fatalf("expected flag_takes_no_value for check --z3=true, rc=%d out=%s", rc, out)
	}

	// 6. Extra positional arguments must be rejected.
	rc, out = runCLI("build", specFile, "extra_arg.alang", "--out", filepath.Join(tmpDir, "x.ts"))
	if rc != 2 || !strings.Contains(out, `"error": "unexpected_arguments"`) {
		t.Fatalf("expected unexpected_arguments for extra positional arg, rc=%d out=%s", rc, out)
	}

	// 7. Unknown mcp flag must be rejected with hint --allow-root.
	rc, out = runCLI("mcp", "--allow-roots", tmpDir)
	if rc != 2 || !strings.Contains(out, "--allow-roots") || !strings.Contains(out, "--allow-root") {
		t.Fatalf("expected mcp unknown flag error hinting --allow-root, rc=%d out=%s", rc, out)
	}
}
