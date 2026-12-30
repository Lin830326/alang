package alang

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"math/rand"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// diffAbsent represents an omitted field.
var diffAbsent = &struct{}{}

// diffProbes enumerates probe values across old/new types: all values when small, plus just-out-of-range boundaries.
func diffProbes(rng *rand.Rand, types []RType) []any {
	var out []any
	seen := map[string]bool{}
	add := func(values ...any) {
		for _, v := range values {
			if raw, _ := json.Marshal(v); !seen[string(raw)] {
				seen[string(raw)] = true
				out = append(out, v)
			}
		}
	}
	for _, ty := range types {
		switch ty.Kind {
		case TyInt, TyDecimal:
			for n := ty.Min - 1; n <= ty.Max+1; n++ {
				if n > ty.Min+20 && n < ty.Max-1 {
					n = ty.Max - 1
				}
				add(json.Number(ratText(n, meTypeScale(ty))))
			}
			add(json.Number(ratText(ty.Min*10+5, meTypeScale(ty)+1)))
		case TyStr:
			for _, n := range []int64{ty.Min - 1, ty.Min, ty.Max, ty.Max + 1} {
				if n >= 0 {
					add(strings.Repeat("a", int(n)), strings.Repeat("€", int(n)))
				}
			}
			add("b", "ab", "A", " a", "a ", " ")
		case TyEnum:
			for _, v := range ty.Values {
				add(v)
			}
			add("?")
		case TyBool:
			add(true, false)
		case TyDate:
			add("1999-12-31", "2000-01-01", "2024-02-29", "2024-02-30")
		case TyOpinion:
			for _, b := range []int64{0, 400_000, 1_000_000, 1_000_001} {
				add(map[string]any{"b": b, "d": int64(0), "u": max(0, OpinionScale-b), "a": int64(500_000)})
			}
		case TyRecord:
			for _, m := range diffRecords(rng, types, 400) {
				add(m)
			}
		case TyVec:
			var elems []RType
			for _, other := range types {
				if other.Kind == TyVec {
					elems = append(elems, *other.Elem)
				}
			}
			items := diffProbes(rng, elems)
			add([]any{})
			for _, a := range items {
				add([]any{a})
				for _, n := range []int64{ty.Min - 1, ty.Min, ty.Max, ty.Max + 1} {
					if n > 1 {
						add(slices.Repeat([]any{a}, int(n)))
					}
				}
			}
			for range 200 {
				list := make([]any, rng.Intn(4))
				for i := range list {
					list[i] = items[rng.Intn(len(items))]
				}
				add(list)
			}
		}
	}
	return out
}

func ratText(n int64, scale int) string { return string(diffNumber(big.NewInt(n), scale)) }

// diffRecords enumerates field combinations (including omitted fields), randomly sampling up to limit if large.
func diffRecords(rng *rand.Rand, types []RType, limit int) []map[string]any {
	var names []string
	places := map[string][]RType{}
	for _, ty := range types {
		if ty.Kind == TyRecord {
			for _, f := range ty.Fields {
				if places[f.Name] == nil {
					names = append(names, f.Name)
				}
				places[f.Name] = append(places[f.Name], f.Ty)
			}
		}
	}
	values, total := make([][]any, len(names)), 1
	for i, name := range names {
		values[i] = append(diffProbes(rng, places[name]), diffAbsent)
		total = min(total*len(values[i]), limit+1)
	}
	var out []map[string]any
	for n := range min(total, limit) {
		m := map[string]any{}
		for i, name := range names {
			pick := n % len(values[i])
			n /= len(values[i])
			if total > limit {
				pick = rng.Intn(len(values[i]))
			}
			if v := values[i][pick]; v != diffAbsent {
				m[name] = v
			}
		}
		out = append(out, m)
	}
	return out
}

func diffCompile(t *testing.T, src string) ProgramAst {
	t.Helper()
	res := Compile(src, CompileOptions{})
	if !res.Ok {
		t.Fatalf("%+v\n%s", res.Diagnostics, src)
	}
	return res.Ast
}

// diffTry evaluates a rule in the interpreter and returns rejection reasons (invalid field paths or failed conditions).
func diffTry(u meUnitSpec, input map[string]any) (fields, codes []string) {
	env, errs := validateInputsVM(u.resolved, input)
	for _, text := range errs {
		where, _, _ := strings.Cut(text, ":")
		fields = append(fields, reDiffIndex.ReplaceAllString(where, "[]"))
	}
	if len(errs) == 0 {
		for _, f := range failedClausesVM(u.clauses, env) {
			codes = append(codes, f.Code)
		}
	}
	return fields, codes
}

// checkDiff compares rule r across two specs and cross-checks every probe against the interpreter.
func checkDiff(t *testing.T, oldSrc, newSrc string) UnitDiff {
	t.Helper()
	oldAst, newAst := diffCompile(t, oldSrc), diffCompile(t, newSrc)
	report, err := DiffSpecs(oldAst, newAst)
	if err != nil || len(report.Units) != 1 {
		t.Fatalf("%+v, %v", report, err)
	}
	d := report.Units[0]
	old, _ := meFindUnit(oldAst, "r")
	new, _ := meFindUnit(newAst, "r")
	inputs := diffRecords(rand.New(rand.NewSource(1)), []RType{{Kind: TyRecord, Fields: old.resolved}, {Kind: TyRecord, Fields: new.resolved}}, 20_000)
	for _, side := range []struct {
		name           string
		accept, refuse meUnitSpec
		items          []DiffItem
	}{{"looser", new, old, d.Looser}, {"tighter", old, new, d.Tighter}} {
		listed := func(field, code string) bool {
			for _, item := range slices.Concat(side.items, d.Unknown) {
				if item.Field == "" && item.Code == "" { // Type changed; remaining checks skipped.
					return true
				}
				inside, found := strings.CutPrefix(field, item.Field)
				if code != "" && item.Code == code || item.Field != "" && found && (inside == "" || item.Reason == "missing" && strings.ContainsAny(inside[:1], ".[")) {
					return true
				}
			}
			return false
		}
		for _, input := range inputs {
			if fields, codes := diffTry(side.accept, input); len(fields)+len(codes) > 0 {
				continue
			}
			fields, codes := diffTry(side.refuse, input)
			for _, field := range fields {
				if !listed(field, "") {
					t.Fatalf("%s: field %s is not listed for %v\n%+v\n%s\n%s", side.name, field, input, d, oldSrc, newSrc)
				}
			}
			for _, code := range codes {
				if !listed("", code) {
					t.Fatalf("%s: condition %s is not listed for %v\n%+v\n%s\n%s", side.name, code, input, d, oldSrc, newSrc)
				}
			}
		}
		for _, item := range side.items {
			raw, _ := json.Marshal(item.Example)
			var input map[string]any
			if err := mcpDecodeNumberJSON(raw, &input); err != nil {
				t.Fatal(err)
			}
			acceptFields, acceptCodes := diffTry(side.accept, input)
			fields, codes := diffTry(side.refuse, input)
			if len(acceptFields)+len(acceptCodes) > 0 || !slices.Contains(fields, item.Field) && !slices.Contains(codes, item.Code) {
				t.Fatalf("%s: wrong example %s for %+v\n%s\n%s", side.name, raw, item, oldSrc, newSrc)
			}
		}
	}
	return d
}

// diffSummary formats a one-line summary, e.g. "looser +n:out_of_range -E_A ?+E_B" (+ looser, - tighter, ?+/?- unknown direction).
func diffSummary(d UnitDiff) string {
	out := []string{string(d.Status)}
	for _, side := range []struct {
		mark  string
		items []DiffItem
	}{{"+", d.Looser}, {"-", d.Tighter}, {"?", d.Unknown}} {
		for _, item := range side.items {
			text := side.mark
			for direction, prefix := range map[string]string{"+": "could not determine whether it became looser", "-": "could not determine whether it became tighter"} {
				if strings.HasPrefix(item.Message, prefix) {
					text += direction
				}
			}
			text += item.Field + item.Code
			if item.Reason != "" {
				text += ":" + item.Reason
			}
			out = append(out, text)
		}
	}
	return strings.Join(out, " ")
}

func TestDiffFindsEveryLooserPlace(t *testing.T) {
	requireZ3ForTest(t)
	const small = `(inputs (n (int 0 9)))`
	for _, c := range []struct {
		name     string
		old, new string // body of rule r
		want     string // see diffSummary
	}{
		{"nothing changed", small + ` (require (<= n 5) "E_A")`, small + ` (require (<= n 5) "E_A")`, "same"},
		{"higher limit", small + ` (require (<= n 5) "E_A")`, small + ` (require (<= n 6) "E_A")`, "looser +E_A"},
		{"lower limit", small + ` (require (<= n 5) "E_A")`, small + ` (require (<= n 4) "E_A")`, "tighter -E_A"},
		{"limit itself is allowed", small + ` (require (< n 5) "E_A")`, small + ` (require (<= n 5) "E_A")`, "looser +E_A"},
		{"other way round", `(inputs (vip bool)) (require (= vip true) "E_A")`, `(inputs (vip bool)) (require (= vip false) "E_A")`, "looser +E_A -E_A"},
		{"other rounding", small + ` (require (<= (scale_mul n 1 2 round_ceil) 2) "E_A")`, small + ` (require (<= (scale_mul n 1 2 round_floor) 2) "E_A")`, "looser +E_A"},
		{"one looser and one tighter", small + ` (require (<= n 5) "E_A") (require (>= n 2) "E_B")`, small + ` (require (<= n 6) "E_A") (require (>= n 3) "E_B")`, "looser +E_A -E_B"},
		{"same limit in other words", small + ` (require (<= n 5) "E_A")`, small + ` (require (< n 6) "E_B" (note "new note"))`, "same"},
		{"condition that never decided anything", small + ` (require (<= n 5) "E_A") (require (<= n 7) "E_B")`, small + ` (require (<= n 5) "E_A")`, "same"},
		{"condition removed", small + ` (require (<= n 5) "E_A") (require (!= n 3) "E_B")`, small + ` (require (<= n 5) "E_A")`, "looser +E_B"},
		{"condition moved into the field", small + ` (require (<= n 5) "E_A")`, `(inputs (n (int 0 5)))`, "same"},
		{"calculation that fails", `(inputs (n (int 0 3)) (xs (vec (int 0 9) 0 2))) (require (>= (at xs n) 0) "E_A")`, `(inputs (n (int 0 3)) (xs (vec (int 0 9) 0 2)))`, "looser +E_A"},

		{"wider range", `(inputs (n (int 0 5)))`, `(inputs (n (int -1 5)))`, "looser +n:out_of_range"},
		{"one more decimal", `(inputs (n (decimal 0.0 0.5 1)))`, `(inputs (n (decimal 0.00 0.50 2)))`, "looser +n:bad_precision"},
		{"decimals allowed", `(inputs (n (int 0 2)))`, `(inputs (n (decimal 0.0 2.0 1)))`, "looser +n:not_integer"},
		{"rounding with more decimals", `(inputs (n (decimal 0.0 1.0 1))) (require (<= (scale_mul n 1 3 round_floor) 0.1) "E_A")`, `(inputs (n (decimal 0.00 1.00 2))) (require (<= (scale_mul n 1 3 round_floor) 0.10) "E_A")`, "looser +n:bad_precision -E_A"},
		{"only the rounding of the field changes", `(inputs (n (decimal 0.0 1.0 1))) (require (!= (scale_mul n 1 3 round_floor) (scale_mul n 1 2 round_floor)) "E_A")`, `(inputs (n (decimal 0.00 1.00 2))) (require (!= (scale_mul n 1 3 round_floor) (scale_mul n 1 2 round_floor)) "E_A")`, "looser +n:bad_precision +E_A"},
		{"wider range and a removed condition", `(inputs (n (int 0 5))) (require (<= n 3) "E_A")`, `(inputs (n (int 0 9)))`, "looser +n:out_of_range +E_A"},
		{"wider range and a removed condition that never decided anything", `(inputs (n (int 0 5))) (require (<= n 5) "E_A")`, `(inputs (n (int 0 9)))`, "looser +n:out_of_range"},
		{"longer text", `(inputs (s (str 1 2)))`, `(inputs (s (str 0 1)))`, "looser +s:bad_length -s:bad_length"},
		{"one more option", `(inputs (s (enum "a" "ok")))`, `(inputs (s (enum "ok" "no")))`, "looser +s:not_in_enum -s:not_in_enum"},
		{"any text instead of options", `(inputs (s (enum "a" "b")))`, `(inputs (s (str 1 1)))`, "looser +s:not_in_enum"},
		{"options that are all short", `(inputs (s (str 0 3)))`, `(inputs (s (enum "a" "ok")))`, "tighter -s:not_in_enum"},
		{"option that is too long", `(inputs (s (str 0 1)))`, `(inputs (s (enum "a" "ok")))`, "looser +s:bad_length -s:not_in_enum"},
		{"field removed", `(inputs (n (int 0 1)) (vip bool)) (require (or vip (= n 0)) "E_A")`, `(inputs (n (int 0 1)))`, "looser +vip:missing +E_A"},
		{"field added", `(inputs (n (int 0 1)))`, `(inputs (n (int 0 1)) (on date))`, "tighter -on:missing"},
		{"field renamed", `(inputs (n (int 0 1)))`, `(inputs (m (int 0 1)))`, "looser +n:missing -m:missing"},
		{"another kind of value", `(inputs (n (int 0 1)) (k (int 0 5))) (require (<= k 1) "E_A")`, `(inputs (n (str 0 1)) (k (int 0 9)))`, "looser +n:not_integer -n:not_string ?+"},
		{"another kind of value beside a list", `(inputs (r (record (a (int 0 1)) (xs (vec (int 0 5) 0 3)))))`, `(inputs (r (record (a (str 0 1)) (xs (vec (int 0 5) 0 40)))))`, "looser +r.a:not_integer -r.a:not_string ?+"},
		{"fields in another order", `(inputs (n (int 0 1)) (vip bool)) (require vip "E_A")`, `(inputs (vip bool) (n (int 0 1))) (require vip "E_A")`, "same"},

		{"longer list", `(inputs (xs (vec (int 0 9) 1 2)))`, `(inputs (xs (vec (int 0 9) 0 3)))`, "looser +xs:bad_length"},
		{"shorter list allowed", `(inputs (xs (vec (int 0 9) 1 3)))`, `(inputs (xs (vec (int 0 9) 0 3)))`, "looser +xs:bad_length"},
		{"same list with another declared size", `(inputs (xs (vec (int 0 9) 0 2))) (require (forall_vec x xs (<= x 5)) "E_A")`, `(inputs (xs (vec (int 0 9) 0 40))) (require (<= (len xs) 2) "E_LEN") (require (forall_vec x xs (< x 6)) "E_A")`, "same"},
		{"list past the unrolled size", `(inputs (xs (vec (int 0 9) 0 2))) (require (<= (vec_sum xs) 9) "E_A")`, `(inputs (xs (vec (int 0 9) 0 40))) (require (forall_vec x xs (<= x 8)) "E_A")`, "looser +xs:bad_length +E_A -E_A"},
		{"long list and longer list", `(inputs (xs (vec (int 0 9) 0 40)))`, `(inputs (xs (vec (int 0 8) 0 50)))`, "looser +xs:bad_length -xs[]:out_of_range"},
		{"not the first item", `(inputs (xs (vec (int 0 5) 0 3))) (require (= (at xs 0) 0) "E_A")`, `(inputs (xs (vec (int 0 6) 0 3))) (require (= (at xs 0) 0) "E_A")`, "looser +xs[]:out_of_range"},
		{"not the first item of a long list", `(inputs (xs (vec (int 0 5) 0 40))) (require (= (at xs 0) 0) "E_A")`, `(inputs (xs (vec (int 0 6) 0 40))) (require (= (at xs 0) 0) "E_A")`, "looser +xs[]:out_of_range"},
		{"parts of list items", `(inputs (xs (vec (record (n (int 0 5)) (gift bool)) 0 3)))`, `(inputs (xs (vec (record (n (int 0 6)) (note (str 0 1))) 0 3)))`, "looser +xs[].n:out_of_range +xs[].gift:missing -xs[].note:missing"},
		{"parts of items in a long list", `(inputs (xs (vec (record (n (int 0 5)) (gift bool)) 0 40)))`, `(inputs (xs (vec (record (n (int 0 6)) (note (str 0 1))) 0 40)))`, "looser +xs[].n:out_of_range +xs[].gift:missing -xs[].note:missing"},
		{"only the lists inside a long list", `(inputs (xs (vec (vec (int 0 5) 0 2) 0 40)) (n (int 0 9))) (require (<= n 5) "E_A")`, `(inputs (xs (vec (vec (int 7 9) 0 2) 0 40)) (n (int 0 9)))`, "looser +xs[][]:out_of_range +E_A -xs[][]:out_of_range"},
		{"long lists inside a long list", `(inputs (xs (vec (vec (int 0 5) 0 40) 0 40)))`, `(inputs (xs (vec (vec (int 0 6) 0 40) 0 40)))`, "looser +xs[][]:out_of_range"},
		{"longer lists inside a long list", `(inputs (xs (vec (vec (int 0 5) 0 40) 0 40)))`, `(inputs (xs (vec (vec (int 0 5) 0 50) 0 40)))`, "looser +xs[]:bad_length"},
		{"longer list of long lists", `(inputs (xs (vec (vec (int 0 5) 0 40) 2 40)))`, `(inputs (xs (vec (vec (int 0 5) 0 40) 2 50)))`, "looser +xs:bad_length"},
		{"list that must stay empty", `(inputs (xs (vec (int 0 5) 0 2)))`, `(inputs (xs (vec (int 0 9) 0 2))) (require (= (len xs) 0) "E_A")`, "tighter -E_A"},

		{"unsupported condition stays", `(inputs (s (str 0 2)) (n (int 0 5))) (require (!= (trim s) "a") "E_A")`, `(inputs (s (str 0 2)) (n (int 0 6))) (require (!= (trim s) "a") "E_A")`, "looser +n:out_of_range"},
		{"unsupported condition changes", `(inputs (s (str 0 2))) (require (!= (trim s) "a") "E_A")`, `(inputs (s (str 0 2))) (require (!= (trim s) "b") "E_A")`, "looser +E_A -E_A"},
		{"unsupported condition added", `(inputs (s (str 0 2)))`, `(inputs (s (str 0 2))) (require (!= (trim s) "b") "E_A")`, "tighter -E_A"},
		{"unsupported condition elsewhere", `(inputs (s (str 0 2)) (n (int 0 5))) (require (!= (trim s) "") "E_A")`, `(inputs (s (str 0 2)) (n (int 0 6))) (require (!= (trim s) "") "E_A") (require (!= (upper s) "A") "E_B")`, "looser +n:out_of_range -E_B"},
		{"unsupported condition in other words", `(inputs (s (str 0 2))) (require (!= (trim s) "") "E_A")`, `(inputs (s (str 0 2))) (require (> (len (trim s)) 0) "E_A")`, "unknown ?+E_A"},
		{"unsupported condition that cannot get stricter", `(inputs (s (str 0 1)))`, `(inputs (s (str 0 1))) (require (= (trim (trim s)) (trim s)) "E_A")`, "not_looser ?-E_A"},
		{"unsupported condition that never decided anything", `(inputs (s (str 0 2))) (require (!= (upper s) "a") "E_A") (require (!= s "a") "E_B")`, `(inputs (s (str 0 2)))`, "looser +E_B ?+E_A"},
		{"sum of a long list", `(inputs (xs (vec (int 0 9) 0 40))) (require (<= (vec_sum xs) 9) "E_A")`, `(inputs (xs (vec (int 0 9) 0 40))) (require (<= (vec_sum xs) 12) "E_A")`, "looser +E_A ?-E_A"},
		{"no example that both can check", `(inputs (s (str 0 1)) (n (int 0 5)))`, `(inputs (s (str 0 1)) (n (int 0 6))) (require (!= (trim s) (trim s)) "E_A")`, "unknown -E_A ?+n"},
		{"sources of opinions", `(inputs (a opinion) (b opinion)) (require (>= (belief (consensus a b)) 1) "E_A")`, `(inputs (n (int 0 1)) (a opinion) (b opinion)) (require (>= (belief (consensus a b)) 1) "E_A")`, "unknown -n:missing ?+E_A"},
		{"field added beside an unsupported condition", `(inputs (s (str 1 1))) (require (and (= s "a") (= (upper s) "A")) "E_A")`, `(inputs (s (str 1 1)) (xs (vec (int 0 1) 0 2))) (require (and (= s "a") (= (upper s) "A")) "E_A")`, "not_looser ?-xs:missing"},
		{"character Z3 does not have", `(inputs (s (enum "𰀀")) (n (int 0 1)))`, `(inputs (s (enum "𰀀")) (n (int 0 1)))`, "same"},
		{"character Z3 does not have, changed", `(inputs (s (enum "𰀀")) (n (int 0 1)))`, `(inputs (s (enum "𰀀")) (n (int 0 2)))`, "unknown ?+"},
	} {
		t.Run(c.name, func(t *testing.T) {
			if got := diffSummary(checkDiff(t, "(rule r "+c.old+")", "(rule r "+c.new+")")); got != c.want {
				t.Errorf("got  %s\nwant %s", got, c.want)
			}
		})
	}
}

// Examples should be readable: differ only in the illustrated item, keep lists short, and preserve original number formatting.
func TestDiffExamplesAreEasyToRead(t *testing.T) {
	requireZ3ForTest(t)
	const oldSrc = `(rule r (inputs (n (int -9 9)) (d (decimal -5.00 5.00 2)) (day date) (xs (vec (int 0 9) 1 20)))
(require (exists_vec x xs (> x 5)) "E_XS") (require (>= n -5) "E_N") (require (>= d -1.49) "E_D") (require (>= day (date "2026-01-31")) "E_DAY"))`
	const newSrc = `(rule r (inputs (n (int -9 9)) (d (decimal -5.00 5.00 2)) (day date) (xs (vec (int 0 9) 1 20)))
(require (exists_vec x xs (> x 5)) "E_XS") (require (>= n -6) "E_N") (require (>= d -1.50) "E_D") (require (>= day (date "2026-01-30")) "E_DAY"))`
	report, err := DiffSpecs(diffCompile(t, oldSrc), diffCompile(t, newSrc))
	if err != nil || len(report.Units[0].Looser) != 3 {
		t.Fatalf("%+v, %v", report, err)
	}
	only := map[string]string{"E_N": `"n":-6`, "E_D": `"d":-1.5,`, "E_DAY": `"day":"2026-01-30"`}
	for _, item := range report.Units[0].Looser {
		raw, err := json.Marshal(item.Example)
		if err != nil {
			t.Fatal(err)
		}
		for code, value := range only {
			if strings.Contains(string(raw), value) != (code == item.Code) {
				t.Errorf("%s: %s", item.Code, raw)
			}
		}
		if len(item.Example["xs"].([]any)) != 1 {
			t.Errorf("%s: long list in %s", item.Code, raw)
		}
	}
}

// List every unit: new spec order first, followed by removed units.
func TestDiffListsEveryUnit(t *testing.T) {
	requireZ3ForTest(t)
	const oldSrc = `(module "m")
(type Qty (int 0 9))
(rule gone (inputs (n Qty)) (require (<= n 5) "E_A" (note "limit")) (require (!= n 3) "E_B") (require (<= n 9) "E_ALWAYS"))
(rule gone_empty (inputs (n Qty)))
(rule kept (inputs (n Qty)) (require (<= n 5) "E_A" (note "old note")))
(rule looser (inputs (n Qty)) (require (<= n 5) "E_A"))
(rule becomes_memory (inputs (n Qty)) (require (<= n 5) "E_A"))
(memory next_epoch (epoch 1) (parent_hash "genesis") (evolution tighten) (inputs (n Qty)) (invariant (<= n 5) "E_A"))
(transform used_to_be_transform (inputs (n Qty)) (outputs (y Qty)) (emit y n))`
	const newSrc = `(module "m2")
(type Quantity (int 0 9))
(memory next_epoch (epoch 2) (parent_hash "genesis") (evolution relax) (inputs (n Quantity)) (invariant (<= n 5) "E_A"))
(memory becomes_memory (epoch 1) (parent_hash "genesis") (evolution tighten) (inputs (n Quantity)) (invariant (<= n 4) "E_A"))
(rule added (inputs (n Quantity)) (require (<= n 5) "E_A"))
(rule kept (inputs (n Quantity)) (require (<= n 5) "E_A" (note "new note")))
(rule looser (inputs (n Quantity)) (require (<= n 6) "E_A"))
(rule used_to_be_transform (inputs (n Quantity)))`
	report, err := DiffSpecs(diffCompile(t, oldSrc), diffCompile(t, newSrc))
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, u := range report.Units {
		got = append(got, u.Kind+" "+u.Name+" "+diffSummary(u))
	}
	want := []string{
		"rule added added",
		"rule kept same",
		"rule looser looser +E_A",
		"rule used_to_be_transform added",
		"memory next_epoch same",
		"memory becomes_memory tighter -E_A",
		"rule gone removed +E_A +E_B",
		"rule gone_empty removed",
		"transform used_to_be_transform removed",
	}
	if !slices.Equal(got, want) || report.Ok {
		t.Errorf("ok %v, got\n%s\nwant\n%s", report.Ok, strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
	if item := report.Units[6].Looser[0]; item.Note != "limit" || len(item.Example) != 1 {
		t.Errorf("removed condition: %+v", item)
	}
}

// Only rule and memory are compared clause-by-clause; changes to other kinds report unknown.
func TestDiffFlagsOtherChangedUnits(t *testing.T) {
	for kind, edits := range map[string]struct{ harmless, real [2]string }{
		"transform": {[2]string{`"E_NET_LE_GROSS"`, `"E_NET_LE_GROSS" (note "x")`}, [2]string{"gross 90 100", "gross 80 100"}},
		"flow":      {[2]string{`(module "`, `(module "x`}, [2]string{"(require_gate prod_deploy human_approve)", ""}},
		"protocol":  {[2]string{"Offer", "Deal"}, [2]string{"(price (int 100 10000))", "(price (int 100 20000))"}},
		"world":     {[2]string{`(module "`, `(module "x`}, [2]string{"(must_keep lin_mo.physical_state \"left_arm_fractured\")", ""}},
	} {
		src := AlangGuideTopic(kind)
		for _, edit := range [][2]string{edits.harmless, edits.real} {
			changed := strings.ReplaceAll(src, edit[0], edit[1]) + "\n(rule moves_the_others (inputs))"
			want := DiffSame
			if edit == edits.real {
				want = DiffUnknown
			}
			for _, pair := range [][2]string{{src, changed}, {changed, src}} {
				report, err := DiffSpecs(diffCompile(t, pair[0]), diffCompile(t, pair[1]))
				if err != nil || pair[0] == pair[1] {
					t.Fatal(kind, err, pair[0])
				}
				for _, u := range report.Units {
					if u.Kind == kind && u.Status != want {
						t.Errorf("%s: %+v after %q", kind, u, edit)
					}
				}
			}
		}
	}
}

// Comparing compiled bytecode against its source spec reports every unit as identical.
func TestDiffReadsCompiledFiles(t *testing.T) {
	requireZ3ForTest(t)
	for _, s := range loadParitySpecs(t) {
		compiled := diffCompile(t, ProjectToAlang(roundTripALIR(t, s)))
		for _, pair := range [][2]ProgramAst{{s.res.Ast, compiled}, {compiled, s.res.Ast}} {
			report, err := DiffSpecs(pair[0], pair[1])
			if err != nil {
				t.Fatalf("%s: %v", s.path, err)
			}
			for _, u := range report.Units {
				if u.Status != DiffSame {
					t.Errorf("%s: %s %s %s", s.path, u.Kind, u.Name, diffSummary(u))
				}
			}
		}
	}
}

// Without Z3, modified rules must not be treated as unchanged; unmodified rules do not need Z3.
func TestDiffWithoutZ3(t *testing.T) {
	orig := ruleZ3Available
	t.Cleanup(func() { ruleZ3Available = orig })
	ruleZ3Available = func() bool { return false }
	src := `(rule r (inputs (n (int 0 9))) (require (<= n 5) "E_A"))`
	old := diffCompile(t, src)
	if report, err := DiffSpecs(old, diffCompile(t, src)); err != nil || !report.Ok {
		t.Errorf("unchanged: %+v, %v", report, err)
	}
	for _, changed := range []string{strings.Replace(src, "5", "6", 1), strings.Replace(src, "r ", "q ", 1)} {
		if report, err := DiffSpecs(old, diffCompile(t, changed)); !errors.Is(err, ErrZ3Unavailable) {
			t.Errorf("%s: %+v, %v", changed, report, err)
		}
	}
}

// When Z3 returns unknown or an invalid witness, the rule must not be treated as unchanged.
func TestDiffWithoutAnswers(t *testing.T) {
	requireZ3ForTest(t)
	orig := ruleZ3Query
	t.Cleanup(func() { ruleZ3Query = orig })
	old := diffCompile(t, `(rule r (inputs (a (int 0 5)) (b (int 0 5)) (n (int 0 9))) (require (<= n 5) "E_A"))`)
	new := diffCompile(t, `(rule r (inputs (a (int 0 6)) (b (int 0 6)) (n (int 0 9))) (require (<= n 6) "E_A"))`)
	firstTwo := regexp.MustCompile(`\((\S+) (\d+)\)(\s+)\((\S+) (\d+)\)`)
	for name, query := range map[string]func(string) (string, bool, error){
		"timeout": func(string) (string, bool, error) { return "", false, errZ3Timeout },
		"unknown": func(q string) (string, bool, error) {
			out, cached, err := orig(q)
			return strings.NewReplacer("unsat", "unknown", "sat", "unknown").Replace(out), cached, err
		},
		"error": func(q string) (string, bool, error) {
			out, cached, err := orig(q)
			return "(error \"line 1\")\n" + out, cached, err
		},
		"wrong example": func(q string) (string, bool, error) {
			out, cached, err := orig(q)
			return strings.ReplaceAll(out, " 6)", " 3)"), cached, err
		},
		"example of another field": func(q string) (string, bool, error) {
			out, cached, err := orig(q)
			return firstTwo.ReplaceAllString(out, "($1 $5)$3($4 $2)"), cached, err
		},
	} {
		want := "unknown ?+a ?+b ?+E_A"
		if name == "example of another field" {
			want = "looser +E_A ?+a ?+b"
		}
		ruleZ3Query = query
		report, err := DiffSpecs(old, new)
		if err != nil || report.Ok || diffSummary(report.Units[0]) != want {
			t.Errorf("%s: %+v, %v", name, report, err)
		}
	}
}

// Oversized rules must still report the uncompared remainder.
func TestDiffLimits(t *testing.T) {
	requireZ3ForTest(t)
	fields := func(kind string) string {
		var sb strings.Builder
		for i := range diffMaxGaps + 3 {
			fmt.Fprintf(&sb, " (f%d %s)", i, kind)
		}
		return "(rule r (inputs" + sb.String() + "))"
	}
	report, err := DiffSpecs(diffCompile(t, fields("(int 0 5)")), diffCompile(t, fields("(int 0 6)")))
	if err != nil {
		t.Fatal(err)
	}
	if d := report.Units[0]; d.Status != DiffLooser || len(d.Looser) != diffMaxGaps || len(d.Unknown) != 1 || !strings.Contains(d.Unknown[0].Message, "3") {
		t.Errorf("many fields: %s, %d looser, %+v", d.Status, len(d.Looser), d.Unknown)
	}

	wide := func(rows, limit int) ProgramAst {
		return diffCompile(t, fmt.Sprintf("(rule r (inputs (rows (vec (vec bool 1000 1000) %d 100)) (n (int 0 %d))))", rows, limit))
	}
	for rows, want := range map[int]DiffStatus{1: DiffLooser, diffMaxValues / 1000: DiffUnknown} {
		report, err := DiffSpecs(wide(rows, 5), wide(rows, 6))
		if err != nil || report.Units[0].Status != want {
			t.Errorf("%d rows: %+v, %v", rows, report.Units[0].Unknown, err)
		}
	}
}

func TestDiffText(t *testing.T) {
	long := map[string]any{"s": strings.Repeat("€", diffTextWidth)}
	report := DiffReport{Units: []UnitDiff{
		{Kind: "rule", Name: "a", Status: DiffSame},
		{Kind: "memory", Name: "b", Status: DiffSame},
		{Kind: "rule", Name: "wider", Status: DiffLooser,
			Looser:  []DiffItem{{Code: "E_A", Note: "cap\n25%", Example: map[string]any{"n": json.Number("26"), "s": "<a&b>"}}, {Field: "xs[].n", Reason: "out_of_range", Example: long}, {Field: "on", Reason: "bad_date", Example: map[string]any{"on": "x"}}},
			Tighter: []DiffItem{{Code: "E_B", Example: map[string]any{}}},
			Unknown: []DiffItem{{Code: "E_C", Message: "no answer"}}},
		{Kind: "flow", Name: "f", Status: DiffUnknown, Unknown: []DiffItem{{Message: "content changed"}}},
		{Kind: "rule", Name: "gone", Status: DiffRemoved, Looser: []DiffItem{{Code: "E_D", Example: map[string]any{"n": json.Number("1")}}}},
	}}
	want := `looser rule wider
  E_A (cap 25%)
    accepted by new, rejected by old: {"n":26,"s":"<a&b>"}
  field xs[].n (out of range)
    accepted by new, rejected by old: {"s":"` + strings.Repeat("€", diffTextWidth-6) + `... (use --json for the full example)
  field on (type mismatch)
    accepted by new, rejected by old: {"on":"x"}
  E_B
    accepted by old, rejected by new: {}
  E_C: no answer
removed rule gone
  E_D
    rejected by old: {"n":1}
unknown flow f
  content changed
same rule a, memory b

Total 5 units: looser 1, removed 1, unknown 1, same 2
`
	if got := report.Text(); got != want {
		t.Errorf("got\n%s\nwant\n%s", got, want)
	}
	if got := (DiffReport{}).Text(); got != "Neither spec contains any units.\n" {
		t.Errorf("no units: %s", got)
	}
}
