package main

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// runEval writes stdin, closes it, and returns stdout and the exit code.
func runEval(t *testing.T, dir, stdin string, args ...string) (string, int) {
	t.Helper()
	cmd := exec.Command(os.Args[0], args...)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "ALANG_TEST_RUN_MAIN=1")
	cmd.Stdin = strings.NewReader(stdin)
	out, err := cmd.Output()
	var exit *exec.ExitError
	if err != nil && !errors.As(err, &exit) {
		t.Fatal(err)
	}
	return string(out), cmd.ProcessState.ExitCode()
}

func TestEvalRefusesWrongUsage(t *testing.T) {
	dir := t.TempDir()
	for args, want := range map[string]int{
		"":                                      2,
		"--stdio":                               2,
		"--allow-root .":                        2,
		"--stdio --allow-root":                  2,
		"--stdio=1 --allow-root .":              2,
		"--stdio --allow-root . x":              2,
		"--stdio --allow-root . --fast":         2,
		"--stdio --allow-root . --allow-root .": 2,
		"--stdio --allow-root none":             1,
		"--stdio --allow-root=":                 1,
		"--stdio --allow-root .":                0,
		"--help":                                0,
	} {
		out, exit := runEval(t, dir, "", append([]string{"eval"}, strings.Fields(args)...)...)
		if exit != want || (out != "") != (args == "--help") {
			t.Errorf("alang eval %s: exit code %d, want %d, stdout %q", args, exit, want, out)
		}
	}
}

// Commands, dialogue, and Python snippet in the eval --stdio guide section produce the documented results.
func TestEvalGuideWorksAsWritten(t *testing.T) {
	raw, err := os.ReadFile(filepath.Join("..", "..", "..", "docs", "INTEGRATION.md"))
	if err != nil {
		t.Fatal(err)
	}
	_, guide, found := strings.Cut(strings.ReplaceAll(string(raw), "\r\n", "\n"), "alang eval --stdio")
	guide, _, _ = strings.Cut(guide, "\n---\n")
	bash, python := bashBlock.FindStringSubmatch(guide), regexp.MustCompile("(?s)```python\n(.*?)```").FindStringSubmatch(guide)
	if !found || bash == nil || python == nil {
		t.Fatal("the section is gone")
	}
	dir := t.TempDir()
	commands := strings.Split(strings.TrimSpace(bash[1]), "\n")
	start := commands[len(commands)-1]
	for _, line := range commands[:len(commands)-1] {
		if _, err := exec.LookPath("z3"); err != nil {
			line = strings.ReplaceAll(line, " --z3", "")
		}
		if out, err := runAlang(t, dir, strings.Fields(line)[1:]...); err != nil {
			t.Fatalf("%s: %v\n%s", line, err, out)
		}
	}

	var asked, want strings.Builder
	for line := range strings.Lines(guide) {
		if request, ok := strings.CutPrefix(line, "→ "); ok {
			asked.WriteString(request)
		} else if reply, ok := strings.CutPrefix(line, "← "); ok {
			want.WriteString(reply)
		}
	}
	if got, exit := runEval(t, dir, asked.String(), strings.Fields(start)[1:]...); exit != 0 || got == "" || got != want.String() {
		t.Errorf("exit code %d, got\n%s\nwant\n%s", exit, got, want.String())
	}

	const use = `
import sys
rules = Rules("rules", sys.argv[1])
def check(pct, path="policy.albc"):
    return rules.check(path, "discount_limit", {"discount_pct": pct, "vip": False})
assert check(20) == []
assert [issue["code"] for issue in check(30)] == ["E_NON_VIP_CAP"]
assert check("30%") == [{"path": ["discount_pct"], "reason": "not_integer"}]
def refused(*args):
    try:
        check(*args)
    except Exception:
        return True
assert refused(20, "none.albc") and check(20) == []
rules.process.kill()
assert refused(20)
`
	for _, name := range []string{"python3", "python"} {
		if exec.Command(name, "-c", "pass").Run() != nil {
			continue // On Windows, python3 may be an app execution alias that opens the Store.
		}
		cmd := exec.Command(name, "-c", python[1]+use, os.Args[0])
		cmd.Dir = dir
		cmd.Env = append(os.Environ(), "ALANG_TEST_RUN_MAIN=1")
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Errorf("%v\n%s", err, out)
		}
		return
	}
	t.Skip("python not available")
}
