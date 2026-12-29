package alang

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/big"
	"strings"
	"testing"
)

const inspectKinds = `(module "kinds")

(type Money (decimal -5.00 99999999.99 2))
(type Line (record (sku (str 1 8)) (price Money)))

(rule everything
  (inputs
    (n (int -3 0))
    (total Money)
    (name (str 0 4))
    (ok bool)
    (day date)
    (role (enum "human" "agent"))
    (line Line)
    (lines (vec Line 0 3))
    (scores (vec (int 0 9) 1 1024))
    (belief opinion))
  (require (<= n 0) "E_N" (note "不可以\n\"大於\" 0 <b>"))
  (require (<= (len lines) 2) "E_LINES"))

(rule nothing (inputs))

(memory cap (epoch 3)
  (inputs (x (int 0 9)))
  (invariant (<= x 5) "E_X" (note "最多 5")))

(transform add_one
  (inputs (a (int 0 8)))
  (outputs (b (int 0 9)))
  (require (<= a 7) "E_A" (note "最多 7"))
  (emit b (+ a 1))
  (ensures (>= b 1) "E_B"))
`

const inspectKindsWant = `[
  {"kind":"rule","name":"everything","inputs":[
    {"name":"n","kind":"int","min":-3,"max":0},
    {"name":"total","kind":"decimal","min":-5,"max":99999999.99,"scale":2},
    {"name":"name","kind":"str","min":0,"max":4},
    {"name":"ok","kind":"bool"},
    {"name":"day","kind":"date"},
    {"name":"role","kind":"enum","values":["human","agent"]},
    {"name":"line","kind":"record","fields":[
      {"name":"sku","kind":"str","min":1,"max":8},
      {"name":"price","kind":"decimal","min":-5,"max":99999999.99,"scale":2}]},
    {"name":"lines","kind":"vec","min":0,"max":3,"items":{"kind":"record","fields":[
      {"name":"sku","kind":"str","min":1,"max":8},
      {"name":"price","kind":"decimal","min":-5,"max":99999999.99,"scale":2}]}},
    {"name":"scores","kind":"vec","min":1,"max":1024,"items":{"kind":"int","min":0,"max":9}},
    {"name":"belief","kind":"opinion"}],
   "conditions":[{"code":"E_N","note":"不可以\n\"大於\" 0 <b>"},{"code":"E_LINES"}]},
  {"kind":"rule","name":"nothing","inputs":[],"conditions":[]},
  {"kind":"memory","name":"cap","inputs":[{"name":"x","kind":"int","min":0,"max":9}],
   "conditions":[{"code":"E_X","note":"最多 5"}]},
  {"kind":"transform","name":"add_one","inputs":[{"name":"a","kind":"int","min":0,"max":8}],
   "outputs":[{"name":"b","kind":"int","min":0,"max":9}],
   "conditions":[{"code":"E_A","note":"最多 7"}]}]`

func inspectJSON(t *testing.T, ast ProgramAst) string {
	t.Helper()
	units, err := InspectUnits(ast)
	if err != nil {
		t.Fatal(err)
	}
	var b bytes.Buffer
	enc := json.NewEncoder(&b)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(units); err != nil {
		t.Fatal(err)
	}
	return strings.TrimSpace(b.String())
}

func inspectCompile(t *testing.T, src string) ProgramAst {
	t.Helper()
	res := Compile(src, CompileOptions{})
	if !res.Ok {
		t.Fatalf("%+v", res.Diagnostics)
	}
	return res.Ast
}

func TestInspectListsEveryKind(t *testing.T) {
	var want bytes.Buffer
	if err := json.Compact(&want, []byte(inspectKindsWant)); err != nil {
		t.Fatal(err)
	}
	if got := inspectJSON(t, inspectCompile(t, inspectKinds)); got != want.String() {
		t.Errorf("got  %s\nwant %s", got, want.String())
	}
	// 沒有輸入欄位的單元也要列出來，才不會以為檔案裡沒有
	for topic, name := range map[string]string{"flow": "release", "protocol": "procurement", "world": "chronicles"} {
		want := fmt.Sprintf(`{"kind":%q,"name":%q}`, topic, name)
		if got := inspectJSON(t, inspectCompile(t, AlangGuideTopic(topic))); !strings.Contains(got, want) {
			t.Errorf("%s: no %s in %s", topic, want, got)
		}
	}
	if got := inspectJSON(t, inspectCompile(t, `(module "empty")`)); got != "[]" {
		t.Errorf("a file without units gives %s", got)
	}
}

// 編譯好的檔案列出來的內容，要和原本的規格相同。
func TestInspectReadsCompiledFiles(t *testing.T) {
	specs := loadParitySpecs(t)
	specs = append(specs, paritySpec{path: "kinds", res: Compile(inspectKinds, CompileOptions{})})
	for _, s := range specs {
		raw, _, err := EncodeALBC(roundTripALIR(t, s))
		if err != nil {
			t.Fatalf("%s: %v", s.path, err)
		}
		prog, _, err := DecodeALBC(raw)
		if err != nil {
			t.Fatalf("%s: %v", s.path, err)
		}
		if got, want := inspectJSON(t, inspectCompile(t, ProjectToAlang(prog))), inspectJSON(t, s.res.Ast); got != want {
			t.Errorf("%s\ncompiled %s\nsource   %s", s.path, got, want)
		}
	}
}

// inspectedField 是其他程式從 JSON 讀到的欄位。
type inspectedField struct {
	Name   string           `json:"name"`
	Kind   string           `json:"kind"`
	Min    json.Number      `json:"min"`
	Max    json.Number      `json:"max"`
	Scale  int              `json:"scale"`
	Values []string         `json:"values"`
	Items  *inspectedField  `json:"items"`
	Fields []inspectedField `json:"fields"`
}

// fill 填出符合描述的值，high 決定用上限還是下限。
func (f inspectedField) fill(high bool) any {
	bound := f.Min
	if high {
		bound = f.Max
	}
	size, _ := bound.Int64()
	switch f.Kind {
	case "int", "decimal":
		return bound
	case "str":
		return strings.Repeat("字", int(size))
	case "bool":
		return high
	case "date":
		return "2026-01-31"
	case "enum":
		if high {
			return f.Values[len(f.Values)-1]
		}
		return f.Values[0]
	case "vec":
		list := make([]any, size)
		for i := range list {
			list[i] = f.Items.fill(high)
		}
		return list
	case "record":
		m := map[string]any{}
		for _, sub := range f.Fields {
			m[sub.Name] = sub.fill(high)
		}
		return m
	case "opinion":
		return map[string]any{"b": json.Number("1000000"), "d": json.Number("0"), "u": json.Number("0"), "a": json.Number("0")}
	}
	return "unknown kind " + f.Kind
}

// spoil 列出差一點就符合描述的值。
func (f inspectedField) spoil() []any {
	bad := []any{nil} // 每個欄位都要填
	size := func(n json.Number) int { v, _ := n.Int64(); return int(v) }
	switch f.Kind {
	case "int", "decimal":
		step := func(n json.Number, parts int64, scale int) json.Number {
			v, _ := new(big.Rat).SetString(n.String())
			unit := new(big.Rat).SetFrac(big.NewInt(parts), new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(scale)), nil))
			return json.Number(v.Add(v, unit).FloatString(scale))
		}
		bad = append(bad, "x", step(f.Min, -1, f.Scale), step(f.Max, 1, f.Scale), step(f.Min, 1, f.Scale+1))
	case "str":
		bad = append(bad, json.Number("1"), strings.Repeat("字", size(f.Max)+1))
		if n := size(f.Min); n > 0 {
			bad = append(bad, strings.Repeat("字", n-1))
		}
	case "bool":
		bad = append(bad, "true")
	case "date":
		bad = append(bad, "2026-02-30")
	case "enum":
		bad = append(bad, strings.Join(f.Values, "")+"x")
	case "vec":
		list := func(n int) []any {
			l := make([]any, n)
			for i := range l {
				l[i] = f.Items.fill(false)
			}
			return l
		}
		bad = append(bad, list(size(f.Max)+1))
		if n := size(f.Min); n > 0 {
			bad = append(bad, list(n-1))
		}
		if size(f.Max) > 0 {
			for _, item := range f.Items.spoil() {
				l := list(max(size(f.Min), 1))
				l[0] = item
				bad = append(bad, l)
			}
		}
	case "record":
		for _, sub := range f.Fields {
			for _, v := range sub.spoil() {
				m := f.fill(false).(map[string]any)
				m[sub.Name] = v
				bad = append(bad, m)
			}
		}
	case "opinion":
		m := f.fill(false).(map[string]any)
		m["d"] = json.Number("1")
		bad = append(bad, m)
	}
	return bad
}

// 照列出的範圍填的資料，直譯器都要收；差一點的都要拒絕。
func TestInspectedFieldsMatchTheInterpreter(t *testing.T) {
	asts := []ProgramAst{inspectCompile(t, inspectKinds)}
	for _, s := range loadParitySpecs(t) {
		asts = append(asts, s.res.Ast)
	}
	kinds := map[string]int{}
	for _, ast := range asts {
		resolved := map[string][]ResolvedField{}
		for _, r := range ast.Rules {
			resolved["rule "+r.Name] = r.Resolved
		}
		for _, m := range ast.Memories {
			resolved["memory "+m.Name] = m.Resolved
		}
		for _, tr := range ast.Transforms {
			resolved["transform "+tr.Name] = tr.ResolvedInputs
		}
		var units []struct {
			Kind   string           `json:"kind"`
			Name   string           `json:"name"`
			Inputs []inspectedField `json:"inputs"`
		}
		if err := json.Unmarshal([]byte(inspectJSON(t, ast)), &units); err != nil {
			t.Fatal(err)
		}
		for _, u := range units {
			fields := resolved[u.Kind+" "+u.Name]
			if len(fields) != len(u.Inputs) {
				t.Fatalf("%s %s lists %d fields, it has %d", u.Kind, u.Name, len(u.Inputs), len(fields))
			}
			for i, f := range u.Inputs {
				kinds[f.Kind]++
				check := func(v any) []string {
					_, errs := validateInputsVM(fields[i:i+1], map[string]any{f.Name: v})
					return errs
				}
				for _, high := range []bool{false, true} {
					if errs := check(f.fill(high)); len(errs) > 0 {
						t.Errorf("%s.%s: %.200v is refused: %v", u.Name, f.Name, f.fill(high), errs)
					}
				}
				for _, v := range f.spoil() {
					if len(check(v)) == 0 {
						t.Errorf("%s.%s: %.200v is accepted", u.Name, f.Name, v)
					}
				}
			}
		}
	}
	for _, k := range []string{"int", "decimal", "str", "bool", "date", "enum", "vec", "record", "opinion"} {
		if kinds[k] == 0 {
			t.Errorf("no field of kind %s was checked", k)
		}
	}
}

// 每一層用到上一層兩次，三十幾行就能展開成幾十億個欄位。
func TestInspectRefusesEndlessTypes(t *testing.T) {
	src := "(module \"deep\")\n(type T0 (record (x bool)))\n"
	for i := 1; i <= 30; i++ {
		src += fmt.Sprintf("(type T%d (record (a (vec T%d 0 1000)) (b (vec T%d 0 1000))))\n", i, i-1, i-1)
	}
	units, err := InspectUnits(inspectCompile(t, src+"(rule r (inputs (v T30)) (require true \"E_NO\"))"))
	if err == nil || units != nil {
		t.Fatalf("%d units, error %v", len(units), err)
	}
}
