package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"strings"
	"testing"
)

// Callers distinguish outcomes via exit code and the error field.
func TestInspectReportsProblems(t *testing.T) {
	dir := t.TempDir()
	deep := "(module \"deep\")\n(type T0 (record (x bool)))\n"
	for i := range 30 {
		deep += fmt.Sprintf("(type T%d (record (a (vec T%d 0 1000)) (b (vec T%d 0 1000))))\n", i+1, i, i)
	}
	for name, text := range map[string]string{
		"rule.alang":   "(module \"m\")\n(rule r (inputs (a bool)) (require a \"E_A\"))\n",
		"broken.alang": "(module \"m\")\n(rule r (inputs (a bool)) (require b \"E_A\"))\n",
		"broken.albc":  "ALBC",
		"deep.alang":   deep + "(rule r (inputs (v T30)) (require true \"E_A\"))\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	for _, c := range []struct {
		args string
		exit int
		want string
	}{
		{"inspect --json rule.alang", 0, `"name": "r"`},
		{"inspect rule.alang", 0, `"name": "r"`},
		{"inspect --json broken.alang", 1, `"diagnostics"`},
		{"inspect --json broken.albc", 1, `"albc_decode_failed"`},
		{"inspect --json deep.alang", 1, `"too_many_fields"`},
		{"inspect --json none.alang", 2, `"cannot_read_path"`},
		{"inspect --json rule.alang broken.alang", 2, `"unexpected_arguments"`},
		{"inspect --jsn rule.alang", 2, `"unknown_flag"`},
		{"inspect --json", 2, "alang inspect"},
		{"inspect --json .", 2, "alang inspect"},
		{"inspect --help", 0, "alang inspect"},
	} {
		out, err := runAlang(t, dir, strings.Fields(c.args)...)
		exit := 0
		if e := (*exec.ExitError)(nil); errors.As(err, &e) {
			exit = e.ExitCode()
		} else if err != nil {
			t.Fatal(err)
		}
		if exit != c.exit || !strings.Contains(out, c.want) {
			t.Errorf("alang %s: exit %d, want %d and %s\n%.600s", c.args, exit, c.exit, c.want, out)
		}
	}
}

// Commands in the guide work as written and match the documented output.
func TestInspectGuideWorksAsWritten(t *testing.T) {
	raw, err := os.ReadFile(filepath.Join("..", "..", "..", "docs", "INTEGRATION.md"))
	if err != nil {
		t.Fatal(err)
	}
	part := regexp.MustCompile("(?s)```bash\n([^`]*alang inspect [^`]*)```.*?```json\n(.*?)```").FindStringSubmatch(strings.ReplaceAll(string(raw), "\r\n", "\n"))
	if part == nil {
		t.Fatal("docs/INTEGRATION.md does not show alang inspect and its result")
	}
	dir := t.TempDir()
	var out string
	for _, line := range strings.Split(strings.TrimSpace(part[1]), "\n") {
		if out, err = runAlang(t, dir, strings.Fields(line)[1:]...); err != nil {
			t.Fatalf("%s: %v\n%s", line, err, out)
		}
	}
	var got, want any
	if err := json.Unmarshal([]byte(out), &got); err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal([]byte(part[2]), &want); err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(got, want) {
		t.Errorf("got\n%s\nthe guide says\n%s", out, part[2])
	}
}
