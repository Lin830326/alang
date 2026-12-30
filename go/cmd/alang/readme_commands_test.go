package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// Re-exec the test binary as the alang CLI via env var to avoid a separate build.
func TestMain(m *testing.M) {
	if os.Getenv("ALANG_TEST_RUN_MAIN") == "1" {
		main()
		os.Exit(0)
	}
	os.Exit(m.Run())
}

func runAlang(t *testing.T, dir string, args ...string) (string, error) {
	t.Helper()
	cmd := exec.Command(os.Args[0], args...)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "ALANG_TEST_RUN_MAIN=1")
	out, err := cmd.CombinedOutput()
	return string(out), err
}

func TestExamplesCanBeSavedAndChecked(t *testing.T) {
	dir := t.TempDir()
	for _, topic := range []string{"rule", "memory", "transform", "flow", "protocol", "world"} {
		text, err := runAlang(t, dir, "example", topic)
		if err != nil {
			t.Fatalf("example %s: %v", topic, err)
		}
		file := topic + ".alang"
		if out, err := runAlang(t, dir, "example", topic, "--out", file); err != nil {
			t.Fatalf("example %s --out: %v\n%s", topic, err, out)
		}
		saved, err := os.ReadFile(filepath.Join(dir, file))
		if err != nil {
			t.Fatal(err)
		}
		if string(saved) != text {
			t.Errorf("%s: --out writes different text than the terminal shows", topic)
		}
		args := []string{"check", file, "--strict"}
		if _, err := exec.LookPath("z3"); err == nil {
			args = append(args, "--z3")
		}
		if out, err := runAlang(t, dir, args...); err != nil {
			t.Errorf("%s does not pass %v: %v\n%s", topic, args, err, out)
		}
	}
}

func TestUnknownExampleTopicWritesNoFile(t *testing.T) {
	dir := t.TempDir()
	if out, err := runAlang(t, dir, "example", "rules", "--out", "x.alang"); err == nil {
		t.Fatalf("unknown topic was accepted: %s", out)
	}
	if _, err := os.Stat(filepath.Join(dir, "x.alang")); !os.IsNotExist(err) {
		t.Fatalf("a file was written for an unknown topic: %v", err)
	}
}

var (
	bashBlock  = regexp.MustCompile("(?s)```bash\r?\n(.*?)```")
	optionalRe = regexp.MustCompile(`\s\[[^\]]*\]`)
	wordRe     = regexp.MustCompile(`'([^']*)'|(\S+)`)
)

// Every command in the docs referencing examples/ must succeed as written.
func TestDocumentedCommandsRun(t *testing.T) {
	if _, err := exec.LookPath("z3"); err != nil {
		t.Skip("z3 not available")
	}
	root := filepath.Join("..", "..", "..")
	for _, doc := range []string{"README.md", "docs/translations/README.zh-TW.md", "AI_GUIDE.md"} {
		t.Run(filepath.Base(doc), func(t *testing.T) {
			t.Parallel()
			raw, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(doc)))
			if err != nil {
				t.Fatal(err)
			}
			dir := t.TempDir()
			if err := os.CopyFS(filepath.Join(dir, "examples"), os.DirFS(filepath.Join(root, "examples"))); err != nil {
				t.Fatal(err)
			}
			ran := 0
			for _, block := range bashBlock.FindAllStringSubmatch(string(raw), -1) {
				for _, line := range strings.Split(block[1], "\n") {
					line, _, _ = strings.Cut(strings.TrimSpace(line), " #")
					// bus requires peer keys and an active session and cannot run standalone.
					if !strings.HasPrefix(line, "alang ") || !strings.Contains(line, "examples/") || strings.HasPrefix(line, "alang bus") {
						continue
					}
					var args []string
					for _, w := range wordRe.FindAllStringSubmatch(optionalRe.ReplaceAllString(line, ""), -1)[1:] {
						args = append(args, w[1]+w[2])
					}
					if out, err := runAlang(t, dir, args...); err != nil {
						t.Errorf("%s\n%v\n%.600s", line, err, out)
					}
					ran++
				}
			}
			if ran < 10 {
				t.Fatalf("only %d commands found in %s", ran, doc)
			}
		})
	}
}
