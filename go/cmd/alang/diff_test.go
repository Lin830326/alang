package main

import (
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"strings"
	"testing"
)

func runDiff(t *testing.T, dir, args string) (string, int) {
	t.Helper()
	out, err := runAlang(t, dir, append([]string{"diff"}, strings.Fields(args)...)...)
	if e := (*exec.ExitError)(nil); errors.As(err, &e) {
		return out, e.ExitCode()
	} else if err != nil {
		t.Fatal(err)
	}
	return out, 0
}

func writeSpecs(t *testing.T, dir string, files map[string]string) {
	t.Helper()
	for name, text := range files {
		path := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
}

// CI checks only the exit code: 0 means no loosening, 1 requires review, 2 means comparison did not run.
func TestDiffExitCodes(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("z3 not available")
	}
	rule := func(limit string) string {
		return "(module \"m\")\n(rule r (inputs (n (int 0 9))) (require (<= n " + limit + ") \"E_A\"))\n"
	}
	uses := "(module \"u\")\n(import \"./limits.alang\" (as lim))\n(rule same (inputs (n (int 0 9))))\n"
	dir := t.TempDir()
	writeSpecs(t, dir, map[string]string{
		"5.alang": rule("5"), "6.alang": rule("6"), "empty.alang": "(module \"m\")\n",
		"broken.alang": rule("x"), "broken.albc": "ALBC",
		"old/limits.alang": rule("5"), "old/uses.alang": uses,
		"new/limits.alang": rule("6"), "new/uses.alang": uses,
	})
	if out, err := runAlang(t, dir, "ir", "5.alang", "--to", "albc", "--out", "5.albc"); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	for _, c := range []struct {
		args string
		exit int
		want string
	}{
		{"5.alang 5.alang", 0, "rule r"},
		{"5.albc 5.alang", 0, "rule r"},
		{"6.alang 5.alang", 0, `{"n":6}`},
		{"empty.alang 5.alang", 0, "rule r"},
		{"5.alang 6.alang", 1, `{"n":6}`},
		{"5.albc 6.alang --json", 1, `"status": "looser"`},
		{"--json 5.alang 6.alang", 1, `"new": "6.alang"`},
		{"5.alang empty.alang", 1, "rule r"},
		{"old/uses.alang new/uses.alang", 1, "rule lim.r"},
		{"5.alang broken.alang", 2, "broken.alang"},
		{"5.alang broken.alang --json", 2, `"check_failed"`},
		{"broken.alang 5.alang --json", 2, `"diagnostics"`},
		{"broken.albc 5.alang --json", 2, `"albc_decode_failed"`},
		{"5.alang none.alang --json", 2, `"cannot_read_file"`},
		{"5.alang none.alang", 2, "none.alang"},
		{"5.alang --json", 2, `"missing_files"`},
		{"5.alang 5.alang 6.alang --json", 2, `"missing_files"`},
		{"5.alang 6.alang --jsn", 2, "--jsn"},
		{"--help", 0, "alang diff <old> <new>"},
	} {
		if out, exit := runDiff(t, dir, c.args); exit != c.exit || !strings.Contains(out, c.want) {
			t.Errorf("alang diff %s: exit %d, want %d and %s\n%.600s", c.args, exit, c.exit, c.want, out)
		}
	}

	t.Setenv("ALANG_Z3_PATH", filepath.Join(dir, "no-z3"))
	if out, exit := runDiff(t, dir, "5.alang 6.alang --json"); exit != 2 || !strings.Contains(out, `"diff_failed"`) {
		t.Errorf("without Z3: exit %d\n%s", exit, out)
	}
}

// Following the guide example produces the documented output (only witness numbers may vary).
func TestDiffGuideWorksAsWritten(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("z3 not available")
	}
	raw, err := os.ReadFile(filepath.Join("..", "..", "..", "docs", "INTEGRATION.md"))
	if err != nil {
		t.Fatal(err)
	}
	part := regexp.MustCompile("(?s)\nalang diff ([^\n]*)\n.*?```text\n(.*?)```.*?```json\n(.*?)```").FindStringSubmatch(strings.ReplaceAll(string(raw), "\r\n", "\n"))
	if part == nil {
		t.Fatal("docs/INTEGRATION.md does not show alang diff and its results")
	}
	dir := t.TempDir()
	policy, err := runAlang(t, dir, "example", "rule")
	if err != nil {
		t.Fatal(err)
	}
	writeSpecs(t, dir, map[string]string{"old/policy.alang": policy, "new/policy.alang": strings.Replace(policy, "discount_pct 25)", "discount_pct 30)", 1)})

	number := regexp.MustCompile(`"discount_pct": ?(2[6-9]|30),`)
	same := func(text string) string { return number.ReplaceAllString(text, `"discount_pct":26,`) }
	out, exit := runDiff(t, filepath.Join(dir, "new"), part[1])
	if exit != 1 || same(out) != part[2] {
		t.Errorf("exit %d, got\n%s\nthe guide says\n%s", exit, out, part[2])
	}
	out, _ = runDiff(t, filepath.Join(dir, "new"), part[1]+" --json")
	var got, want any
	if err := json.Unmarshal([]byte(same(out)), &got); err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal([]byte(part[3]), &want); err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(got, want) {
		t.Errorf("got\n%s\nthe guide says\n%s", out, part[3])
	}
}
