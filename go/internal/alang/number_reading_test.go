package alang

import (
	"encoding/json"
	"strings"
	"testing"
)

// Numbers parsed from JSON must be evaluated as written without converting to float first:
// otherwise 0.99999999999999999999 rounds to 1 and 9007199254740993.0 becomes 9007199254740992.
func TestJSONNumbersAreReadAsWritten(t *testing.T) {
	res := Compile(`(module "numbers")
(rule whole (inputs (n (int -9223372036854775808 9223372036854775807))) (require (!= n 9007199254740993) "E_IS_IT"))
(rule money (inputs (m (decimal -99999999.99 99999999.99 2))) (require (!= m 12.50) "E_IS_IT"))
(rule fused (inputs (o opinion)) (require (>= (belief o) 0) "E_NEVER"))`, CompileOptions{})
	if !res.Ok {
		t.Fatalf("%+v", res.Diagnostics)
	}
	prog, err := CompileToALIR(res.Ast)
	if err != nil {
		t.Fatal(err)
	}
	const pass, isIt = "", "E_IS_IT"
	opinion := func(ancestry string) string { return `{"b":1000000,"d":0,"u":0,"a":0,"ancestry":` + ancestry + `}` }
	for _, c := range []struct{ unit, number, want string }{
		{"whole", "5", pass},
		{"whole", "5.0", pass},
		{"whole", "-0", pass},
		{"whole", "0e999999999999", pass},
		{"whole", "1e2", pass},
		{"whole", "1.5E+3", pass},
		{"whole", "1200e-2", pass},
		{"whole", "9223372036854775807", pass},
		{"whole", "-9223372036854775808.0", pass},
		{"whole", "9007199254740993", isIt},
		{"whole", "9007199254740993.0", isIt},
		{"whole", "9007199254740993e0", isIt},
		{"whole", "900719925474099.3e1", isIt},
		{"whole", "0." + strings.Repeat("0", 99) + "9007199254740993e115", isIt},
		{"whole", "0.99999999999999999999", "n:not_integer"},
		{"whole", "1.00000000000000000001", "n:not_integer"},
		{"whole", "1e-1", "n:not_integer"},
		{"whole", "1e-999999999999", "n:not_integer"},
		{"whole", "9223372036854775808", "n:not_integer"},
		{"whole", "-9223372036854775809", "n:not_integer"},
		{"whole", "1e999999999999", "n:not_integer"},
		{"money", "12.5", isIt},
		{"money", "12.500", isIt},
		{"money", "1.25e1", isIt},
		{"money", "1250E-2", isIt},
		{"money", "12.505", "m:bad_precision"},
		{"money", "1.2505e1", "m:bad_precision"},
		{"money", "99999999.99005", "m:bad_precision"},
		{"money", "99999999.99005e0", "m:bad_precision"},
		{"money", "1e-999999999999", "m:bad_precision"},
		{"money", "1e8", "m:out_of_range"},
		{"money", "1e999999999999", "m:out_of_range"},
		{"fused", opinion("18446744073709551615"), pass},
		{"fused", opinion("1.0"), pass},
		{"fused", opinion("0.99999999999999999999"), "o:bad_opinion"},
		{"fused", opinion("18446744073709551616"), "o:bad_opinion"},
	} {
		field := map[string]string{"whole": "n", "money": "m", "fused": "o"}[c.unit]
		var input map[string]any
		if err := mcpDecodeNumberJSON([]byte(`{"`+field+`":`+c.number+`}`), &input); err != nil {
			t.Fatalf("%s: %v", c.number, err)
		}
		if got := strings.Join(EvalRuleVM(res.Ast, c.unit, input).Errors, " "); got != c.want {
			t.Errorf("%s %s: got %q, want %q", c.unit, c.number, got, c.want)
		}
		code, err := CompileBytecodeFromALIR(prog, res.Ast, c.unit)
		if err != nil {
			t.Fatal(err)
		}
		if got := strings.Join(ExecBytecodeRule(code, input).Errors, " "); got != c.want {
			t.Errorf("bytecode %s %s: got %q, want %q", c.unit, c.number, got, c.want)
		}
	}
}

// Non-JSON numeric text is still rejected; very long numbers must finish quickly.
func TestOddNumberTextIsRefused(t *testing.T) {
	for _, text := range []string{"", "-", "e5", "1e", "1e+", "1e5.5", "abc", "0x10", "1_000", "Infinity", "NaN", " 1"} {
		if n, ok := toInt64Strict(json.Number(text)); ok {
			t.Errorf("%q was read as the integer %d", text, n)
		}
		if n, reason := toDecimalVM(json.Number(text), 2); reason != "not_number" {
			t.Errorf("%q was read as %d (%s)", text, n, reason)
		}
	}
	long := "1" + strings.Repeat("0", 1<<20)
	if _, ok := toInt64Strict(json.Number(long)); ok {
		t.Error("a number with a million digits was read as an int64")
	}
	if n, ok := toInt64Strict(json.Number(long + "e-1048576")); !ok || n != 1 {
		t.Errorf("a long way to write 1 was read as %d, %v", n, ok)
	}
}
