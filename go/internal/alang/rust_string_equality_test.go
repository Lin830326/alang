package alang

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

// TestEmitRustStringEquality compiles and runs string, enum, and date equality checks with rustc and compares them against the VM.
// These types use the borrowed fast path in the Rust emitter, where "=" was previously emitted verbatim as assignment.
func TestEmitRustStringEquality(t *testing.T) {
	spec := `
(module "rust_string_equality")
(type Who (record (role (enum "agent" "human")) (name (str 0 20))))
(rule gate
  (inputs
    (kind (enum "agent" "human"))
    (name (str 0 20))
    (day date)
    (who Who)
    (tags (vec (str 0 20) 0 4))
    (approved bool))
  (require (implies (= kind "agent") approved) "E_ENUM_EQ")
  (require (= name "amy") "E_STR_EQ")
  (require (!= name (get who name)) "E_STR_NE")
  (require (= day (date "2026-01-02")) "E_DATE_EQ")
  (require (= (get who role) kind) "E_FIELD_EQ")
  (require (forall_vec t tags (= t "ok")) "E_VEC_EQ")
  (require (= (if approved "a" (get who name)) "a") "E_IF_EQ"))
`
	res := Compile(spec, CompileOptions{Z3: true, Strict: true, Emit: true, Target: TargetRust, SourceName: "rust_string_equality.alang"})
	if !res.Ok {
		t.Fatalf("compile: %+v", res.Diagnostics)
	}
	rustcPath, err := exec.LookPath("rustc")
	if err != nil {
		t.Skip("rustc not installed in environment")
	}

	driver := res.Code + `
fn input() -> GateInput {
    GateInput {
        kind: "human".into(), name: "amy".into(), day: "2026-01-02".into(),
        who: Who { role: "human".into(), name: "bob".into() }, tags: vec!["ok".into()], approved: true,
    }
}
fn expect(input: GateInput, want: &[&str]) {
    assert_eq!(check_gate(&input).errors, want, "{:?}", input);
}
fn main() {
    expect(input(), &[]);
    expect(GateInput { kind: "agent".into(), who: Who { role: "agent".into(), name: "bob".into() }, ..input() }, &[]);
    expect(GateInput { kind: "agent".into(), who: Who { role: "agent".into(), name: "bob".into() }, approved: false, ..input() }, &["E_ENUM_EQ", "E_IF_EQ"]);
    expect(GateInput { name: "bob".into(), ..input() }, &["E_STR_EQ", "E_STR_NE"]);
    expect(GateInput { day: "2026-01-03".into(), ..input() }, &["E_DATE_EQ"]);
    expect(GateInput { kind: "agent".into(), ..input() }, &["E_FIELD_EQ"]);
    expect(GateInput { tags: vec!["ok".into(), "no".into()], ..input() }, &["E_VEC_EQ"]);
}
`
	dir := t.TempDir()
	src, bin := filepath.Join(dir, "main.rs"), filepath.Join(dir, "driver.exe")
	if err := os.WriteFile(src, []byte(driver), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(rustcPath, "--edition=2021", "-D", "warnings", src, "-o", bin).CombinedOutput(); err != nil {
		t.Fatalf("rustc: %v\n%s", err, out)
	}
	if out, err := exec.Command(bin).CombinedOutput(); err != nil {
		t.Fatalf("run: %v\n%s", err, out)
	}
}
