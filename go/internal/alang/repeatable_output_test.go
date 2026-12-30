package alang

import (
	"reflect"
	"strings"
	"testing"
)

// Generated files for the same spec must be byte-identical across runs to avoid noisy rebuild diffs.
func TestGeneratedFilesAreTheSameEveryTime(t *testing.T) {
	src := `(module "shop")
(rule paid (inputs (ok bool)) (require ok "E_PAID"))
(rule packed (inputs (ok bool)) (require ok "E_PACKED"))
(flow order
  (states draft ready done)
  (start draft)
  (ends done)
  (gates (manager human) (auditor human) (robot verifier))
  (effects ship charge refund notify archive)
  (require_gate ship manager)
  (require_gate charge manager)
  (require_gate charge auditor)
  (require_gate refund auditor)
  (require_gate archive robot)
  (require_rule ship packed)
  (require_rule charge paid)
  (require_rule refund paid)
  (require_rule notify paid)
  (edge draft ready (action "prepare") (requires_rule paid packed) (passes manager auditor robot))
  (edge ready done (action "finish") (effects ship charge refund notify archive)))`
	for _, target := range []TargetLang{TargetTS, TargetPy, TargetGo, TargetRust, TargetWasm, TargetSkill, TargetALIR, TargetALBC} {
		var first []any
		for i := range 20 {
			r := Compile(src, CompileOptions{Emit: true, Target: target, EmitTests: true, EmitHTTPStub: true, EmitMCPStub: true})
			if !r.Ok {
				t.Fatalf("%s: %+v", target, r.Diagnostics)
			}
			files := []any{r.Code, r.TestsCode, r.HTTPStubCode, r.MCPStubCode, r.SkillBundle, r.AlbcBytes, r.WasmBytes, r.WasmAbiJSON, r.WasmDTS, r.WasmMJS}
			if i == 0 {
				first = files
			} else if !reflect.DeepEqual(files, first) {
				t.Errorf("%s: build %d differs from the first", target, i+1)
				break
			}
		}
	}

	// Sort by name, matching the other backends.
	code := Compile(src, CompileOptions{Emit: true, Target: TargetGo}).Code
	for _, want := range []string{
		`EffectGates = map[string][]string{"archive": []string{"robot"}, "charge": []string{"manager", "auditor"}, "refund": []string{"auditor"}, "ship": []string{"manager"}}`,
		`EffectRules = map[string][]string{"charge": []string{"paid"}, "notify": []string{"paid"}, "refund": []string{"paid"}, "ship": []string{"packed"}}`,
	} {
		if !strings.Contains(code, want) {
			t.Errorf("Go code does not contain %s", want)
		}
	}
}
