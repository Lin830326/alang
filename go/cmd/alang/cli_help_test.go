package main

import (
	"strings"
	"testing"
)

func TestCLIVersion(t *testing.T) {
	out, err := runAlang(t, t.TempDir(), "version")
	if err != nil {
		t.Fatalf("alang version: %v\n%s", err, out)
	}
	if got, want := strings.TrimSpace(out), "alang "+version; got != want {
		t.Errorf("alang version = %q, want %q", got, want)
	}
}

func TestCLIHelp(t *testing.T) {
	dir := t.TempDir()
	help, err := runAlang(t, dir, "--help")
	if err != nil || !strings.Contains(help, "alang check") {
		t.Fatalf("alang --help: %v\n%s", err, help)
	}

	for _, cmd := range []string{
		"check", "build", "run", "eval", "inspect", "diff", "lens", "guide", "example", "cas", "memory",
		"a2a", "bus", "grammar", "complete", "cert", "ir", "explain", "mcp", "serve",
		"lsp", "mermaid", "smt",
	} {
		t.Run(cmd, func(t *testing.T) {
			out, err := runAlang(t, dir, cmd, "--help")
			if err != nil {
				t.Fatalf("alang %s --help: %v\n%s", cmd, err, out)
			}
			// These commands currently use the general help page.
			if out == help && (cmd == "lsp" || cmd == "mermaid" || cmd == "smt") {
				return
			}
			if out == help || !strings.Contains(out, "alang "+cmd) {
				t.Errorf("expected help for alang %s, got:\n%s", cmd, out)
			}
		})
	}
}
