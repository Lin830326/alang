package alang

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// When comparing rule versions and generating proofs, conditions sent to Z3 must match interpreter semantics.
// Relaxations must always be detected; unmodelable conditions must report an error rather than claiming equivalence or proof.

func comparisonMemory(inputs, invariant string) string {
	return `(module "cmp")
(type Line (record (qty (int 0 100)) (items (vec (int 0 9) 0 4)) (ev opinion)))
(type Price (record (p (decimal 1.00 10.00 2))))
(type small (int 0 9))
(memory cap
  (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs ` + inputs + `)
  (invariant ` + invariant + ` "E_CAP"))`
}

func comparisonLine(qty int64, items ...any) map[string]any {
	return map[string]any{"qty": qty, "items": append([]any{}, items...), "ev": map[string]any{"b": int64(0), "d": int64(0), "u": int64(OpinionScale), "a": int64(500000)}}
}

func comparisonAccepts(t *testing.T, src string, input map[string]any) bool {
	t.Helper()
	ast, err := meParseAndCheck(src)
	if err != nil {
		t.Fatalf("spec does not compile: %v\n%s", err, src)
	}
	return EvalMemoryVM(ast, "cap", input).Ok
}

// expectEachDirection changes cap 5 to 3, 5, 7 and expects tighten, same, and relax respectively.
func expectEachDirection(t *testing.T, spec func(limit string) string) {
	t.Helper()
	for limit, want := range map[string]MemoryEvolutionStatus{"3": MemEvoTighten, "5": MemEvoNoop, "7": MemEvoRelax} {
		if rep, err := EvolveMemory(spec("5"), spec(limit), "cap", false); err != nil || rep.Status != want {
			t.Errorf("limit 5 changed to %s: want %s, got %+v, %v\n%s", limit, want, rep, err, spec(limit))
		}
	}
}

// nestedPlus wraps an integer expression in `levels` layers without changing its value.
func nestedPlus(expr string, levels int) string {
	return strings.Repeat("(+ 0 ", levels) + expr + strings.Repeat(")", levels)
}

func TestRuleComparisonSeesEveryLoosening(t *testing.T) {
	requireZ3ForTest(t)
	const (
		payee = "(payee (str 1 6))"
		lines = "(a Line) (b Line)"
		dates = "(due date)"

		longAndShort = "(long (vec (int 0 9) 0 40)) (short (vec (int 0 9) 0 3))"
	)
	ints := func(values ...int64) []any {
		out := make([]any, len(values))
		for i, v := range values {
			out[i] = v
		}
		return out
	}
	believed := comparisonLine(0)
	believed["ev"] = map[string]any{"b": int64(300000), "d": int64(0), "u": int64(700000), "a": int64(500000)}

	cases := []struct {
		name         string
		inputs       string
		newInputs    string // empty means same as inputs
		tight, loose string
		probe        map[string]any // input rejected by tight and accepted by loose
	}{
		{"control_date_after_2000", dates, "", `(<= due (date "2010-01-01"))`, `(<= due (date "2020-01-01"))`, map[string]any{"due": "2015-06-01"}},
		{"date_before_2000", dates, "", `(>= due (date "1990-01-01"))`, `(>= due (date "1950-01-01"))`, map[string]any{"due": "1970-01-01"}},
		{"date_at_2000", dates, "", `(>= due (date "2000-01-01"))`, `(>= due (date "0001-01-01"))`, map[string]any{"due": "1999-12-31"}},
		{"date_after_2099", dates, "", `(<= due (date "2100-12-31"))`, `(<= due (date "2150-01-01"))`, map[string]any{"due": "2120-01-01"}},
		{"date_span", "(from date) (due date)", "", `(<= (date_diff due from) 36524)`, `(<= (date_diff due from) 40000)`, map[string]any{"from": "2000-01-01", "due": "2100-01-01"}},

		{"control_ascii_text", payee, "", `(!= payee "BADGUY")`, `(>= (len payee) 1)`, map[string]any{"payee": "BADGUY"}},
		{"non_ascii_text", payee, "", `(!= payee "★☆♠♣♥♦")`, `(>= (len payee) 1)`, map[string]any{"payee": "★☆♠♣♥♦"}},
		{"non_ascii_text_length", payee, "", `(!= (len payee) (len "★☆"))`, `(>= (len payee) 1)`, map[string]any{"payee": "ab"}},
		{"emoji_text", payee, "", `(!= payee "ok😀")`, `(>= (len payee) 1)`, map[string]any{"payee": "ok😀"}},
		{"text_that_looks_like_an_escape", payee, "", `(!= payee "a")`, `(!= payee "\\u{61}")`, map[string]any{"payee": "a"}},

		{"control_nested_three_deep", "(n (int 0 100))", "", "(<= " + nestedPlus("n", 3) + " 10)", "(<= " + nestedPlus("n", 3) + " 50)", map[string]any{"n": int64(30)}},

		{"let_with_a_new_name", lines, "", `(let z b (<= (len (get z items)) 2))`, `(<= (len (get a items)) 2)`, map[string]any{"a": comparisonLine(0), "b": comparisonLine(0, int64(1), int64(1), int64(1))}},
		{"let_reuses_an_input_name", lines, "", `(let a b (<= (len (get a items)) 2))`, `(<= (len (get a items)) 2)`, map[string]any{"a": comparisonLine(0), "b": comparisonLine(0, int64(1), int64(1), int64(1))}},
		{"let_reuses_an_input_name_sum", lines, "", `(let a b (<= (vec_sum (get a items)) 2))`, `(<= (vec_sum (get a items)) 2)`, map[string]any{"a": comparisonLine(0), "b": comparisonLine(0, int64(9))}},
		{"field_of_a_let", lines, "", `(<= (get (let z a z) qty) 10)`, `(<= (get a qty) 50)`, map[string]any{"a": comparisonLine(30), "b": comparisonLine(0)}},
		{"opinion_from_a_let", "(a Line)", "", `(>= (belief (let z (get a ev) z)) 500000)`, `(>= (belief (get a ev)) 200000)`, map[string]any{"a": believed}},

		{"control_same_decimals", "(price (decimal 0.00 100.00 2))", "", `(> (scale_mul price 1 3 round_floor) 0.33)`, `(> (scale_mul price 1 3 round_floor) 0.32)`, map[string]any{"price": 1.0}},
		{"rounding_with_more_decimals", "(price (decimal 0.00 100.00 2))", "(price (decimal 0.000 100.000 3))", `(> (scale_mul price 1 3 round_floor) 0.33)`, `(> (scale_mul price 1 3 round_floor) 0.330)`, map[string]any{"price": 1.01}},
		{"rounding_next_to_a_decimal", "(n (int -9 9)) (rate (decimal 0.00 1.00 2))", "", `(< 3 (- (scale_mul 2 -1 3 round_half_even) (if (> rate 0.50) n n)))`, `(< 2 (- (scale_mul 2 -1 3 round_half_even) (if (> rate 0.50) n n)))`, map[string]any{"n": int64(-4), "rate": 0.25}},

		{"control_quantifiers_with_two_names", longAndShort, "", `(forall_vec x long (forall_vec y short (< y 5)))`, `(forall_vec x long (< x 5))`, map[string]any{"long": ints(0), "short": ints(9)}},
		{"quantifier_reuses_a_name", longAndShort, "", `(forall_vec x long (forall_vec x short (< x 5)))`, `(forall_vec x long (forall_vec y short (< x 5)))`, map[string]any{"long": ints(0), "short": ints(9)}},
		{"quantifier_over_a_literal_reuses_a_name", longAndShort, "", `(forall_vec x long (exists_vec x (vec_lit small (len short)) (< x 1)))`, `(forall_vec x long (< x 1))`, map[string]any{"long": ints(0), "short": ints(9)}},
		{"let_inside_a_quantifier_reuses_a_name", longAndShort, "", `(forall_vec x long (let x (len short) (< x 1)))`, `(forall_vec x long (< x 1))`, map[string]any{"long": ints(0), "short": ints(9)}},

		{"sum_of_a_list_in_the_rule", "(a Price)", "", `(<= (vec_map_sum (vec_lit Price a) p) 5.00)`, `(<= (vec_map_sum (vec_lit Price a) p) 7.00)`, map[string]any{"a": map[string]any{"p": 6.0}}},

		// Removing a clause that fails mid-evaluation in the interpreter is also a relaxation.
		{"index_out_of_range", "(n (int 0 9)) (xs (vec (int 0 9) 0 4))", "", `(and (<= n 8) (>= (at xs n) 0))`, `(<= n 8)`, map[string]any{"n": int64(3), "xs": ints(1)}},
		{"sum_outside_int64", "(a (int 0 9000000000000000000)) (b (int 0 9))", "", `(let twice (+ a a) (<= b 5))`, `(<= b 5)`, map[string]any{"a": int64(9000000000000000000), "b": int64(1)}},
		{"vec_sum_outside_int64", "(xs (vec (int 0 9000000000000000000) 0 3))", "", `(>= (vec_sum xs) 0)`, `(<= (len xs) 3)`, map[string]any{"xs": ints(9000000000000000000, 9000000000000000000)}},
		{"opinion_that_does_not_add_up", "(n (int 0 2000000)) (k (int 0 9))", "", `(and (>= (belief (opinion n 0 (- 1000000 n) 500000)) 0) (<= k 5))`, `(<= k 5)`, map[string]any{"n": int64(1500000), "k": int64(1)}},
		{"gate_on_a_quantifier_variable", "(n (int 0 5)) (v (vec (int 0 100) 0 3))", "", `(forall_vec n v (and (!= n 99) (>= (promote_verified n (<= n 10)) 0)))`, `(forall_vec n v (!= n 99))`, map[string]any{"n": int64(0), "v": ints(50)}},
		{"later_elements_after_an_error", "(limits (vec (int 0 9) 0 3)) (xs (vec (int 0 9) 0 40))", "", `(exists_vec i xs (>= (at limits i) 5))`, `(exists_vec i xs (or (>= i (len limits)) (>= (at limits i) 5)))`, map[string]any{"limits": ints(1), "xs": ints(3)}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			newInputs := tc.newInputs
			if newInputs == "" {
				newInputs = tc.inputs
			}
			tight, loose := comparisonMemory(tc.inputs, tc.tight), comparisonMemory(newInputs, tc.loose)
			if comparisonAccepts(t, tight, tc.probe) || !comparisonAccepts(t, loose, tc.probe) {
				t.Fatalf("probe must be refused by the old rule and accepted by the new one: %v", tc.probe)
			}

			rep, err := EvolveMemory(tight, loose, "cap", false)
			if err != nil {
				t.Fatal(err)
			}
			if rep.Status != MemEvoRelax || rep.Ok || rep.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
				t.Fatalf("loosening not reported: %+v", rep)
			}
			if !strings.Contains(tc.inputs, " 0 40)") { // Long lists report length only, not elements.
				if !comparisonAccepts(t, loose, rep.RelaxationWitness) {
					t.Fatalf("the new rule refuses the reported witness %v", rep.RelaxationWitness)
				}
				if tc.newInputs == "" && comparisonAccepts(t, tight, rep.RelaxationWitness) {
					t.Fatalf("the old rule accepts the reported witness %v", rep.RelaxationWitness)
				}
			}

			// Control: unchanged rules must stay unchanged and not be spuriously blocked.
			for _, src := range []string{tight, loose} {
				same, err := EvolveMemory(src, src, "cap", false)
				if err != nil || same.Status != MemEvoNoop || !same.Ok {
					t.Fatalf("an unchanged rule must be a no-op: %+v, %v", same, err)
				}
			}
		})
	}
}

func TestRuleComparisonAllowsTightening(t *testing.T) {
	requireZ3ForTest(t)
	cases := []struct{ name, inputs, loose, tight string }{
		{"date_before_2000", "(due date)", `(>= due (date "1950-01-01"))`, `(>= due (date "1990-01-01"))`},
		{"non_ascii_text", "(payee (str 1 6))", `(>= (len payee) 1)`, `(!= payee "★☆♠♣♥♦")`},
		{"let_reuses_an_input_name", "(a Line) (b Line)", `(let a b (<= (len (get a items)) 3))`, `(let a b (<= (len (get a items)) 2))`},
		{"rounding", "(price (decimal 0.00 100.00 2))", `(> (scale_mul price 1 3 round_floor) 0.32)`, `(> (scale_mul price 1 3 round_floor) 0.33)`},
		{"quantifier_reuses_a_name", "(long (vec (int 0 9) 0 40)) (short (vec (int 0 9) 0 3))", `(forall_vec x long (forall_vec y short (< x 5)))`, `(forall_vec x long (forall_vec y short (and (< x 5) (< y 5))))`},
		{"index_checked_first", "(n (int 0 9)) (xs (vec (int 0 9) 0 4))", `(<= n 8)`, `(and (< n (len xs)) (>= (at xs n) 0))`},
		{"sums_that_always_fit", "(a (int 0 4000000000000000000)) (b (int 0 9))", `(let twice (+ a a) (<= b 6))`, `(let twice (+ a a) (<= b 5))`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			rep, err := EvolveMemory(comparisonMemory(tc.inputs, tc.loose), comparisonMemory(tc.inputs, tc.tight), "cap", false)
			if err != nil || rep.Status != MemEvoTighten || !rep.Ok {
				t.Fatalf("tightening must be accepted: %+v, %v", rep, err)
			}
		})
	}
}

// Nested lists must be compared element-by-element regardless of static vs dynamic indices or list lengths.
const twoRowLengths = "(a (vec (vec (int 0 9) 0 3) 1 3)) (b (vec (vec (int 0 9) 0 7) 1 3)) (urgent bool)" // Different inner max lengths

func TestRuleComparisonReadsListsInsideLists(t *testing.T) {
	requireZ3ForTest(t)
	const (
		grid   = "(m (vec (vec (int 0 9) 3 3) 3 3)) (i (int 0 2)) (j (int 0 2))"
		rows   = "(m (vec (vec (int 0 9) 0 3) 1 3)) (row (vec (int 0 9) 0 3)) (n (int 0 9))"
		many   = "(m (vec (vec (int 0 9) 1 3) 1 40))"
		wide   = "(m (vec (vec (int 0 9) 0 40) 1 2)) (row (vec (int 0 9) 0 3)) (n (int 0 9))"
		orders = "(o (vec Line 1 3)) (a Line) (b Line) (urgent bool)"
		more   = "(o (vec Line 1 40)) (i (int 0 39)) (a Line) (n (int 0 9))"
	)
	for _, tc := range []struct{ name, inputs, rule string }{ // K is the cap
		{"constant_index", grid, "(<= (at (at m 1) 2) K)"},
		{"index_from_the_input", grid, "(<= (at (at m i) j) K)"},
		{"sum_of_a_row", grid, "(<= (vec_sum (at m i)) K)"},
		{"every_row", rows, "(forall_vec r m (forall_vec x r (<= x K)))"},
		{"one_row", rows, "(not (exists_vec x (at m 0) (> x K)))"},
		{"whole_row", rows, "(or (= (at m 0) row) (<= n K))"},
		{"many_rows", many, "(<= (at (at m 0) 0) K)"},
		{"every_one_of_many_rows", many, "(forall_vec r m (forall_vec x r (<= x K)))"},
		{"wide_row", wide, "(forall_vec x (at m 0) (<= x K))"},
		{"rows_with_another_length_limit", wide, "(or (= (vec_lit (vec (int 0 9) 0 3) row) m) (<= n K))"},
		{"list_in_a_listed_record", orders, "(forall_vec x (get (at o 0) items) (<= x K))"},
		{"list_in_a_chosen_record", orders, "(forall_vec x (get (if urgent a b) items) (<= x K))"},
		{"list_in_one_of_many_records", more, "(and (< i (len o)) (forall_vec x (get (at o i) items) (<= x K)))"},
		{"one_of_many_whole_records", more, "(and (< i (len o)) (or (= (at o i) a) (<= n K)))"},
		{"list_in_a_record_from_a_written_list", orders, "(forall_vec x (get (at (if urgent o (vec_lit Line a b)) 0) items) (<= x K))"},
		{"row_of_either_list", twoRowLengths, "(forall_vec x (at (if urgent a b) 0) (<= x K))"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			spec := func(limit string) string {
				return comparisonMemory(tc.inputs, strings.ReplaceAll(tc.rule, "K", limit))
			}
			expectEachDirection(t, spec)
			// Conditions accepted by check must remain evolvable later.
			if res := Compile(spec("5"), CompileOptions{Z3: true, Strict: true}); !res.Ok {
				t.Errorf("check refuses a rule that can be compared: %+v", res.Diagnostics)
			}
		})
	}
}

// When decimal scale increases, values from all sources must be aligned to the same scale before comparison.
func TestRuleComparisonWithMoreDecimalsEverywhere(t *testing.T) {
	requireZ3ForTest(t)
	inputs := func(price string) string {
		item := "(record (price " + price + "))"
		return "(one " + item + ") (few (vec " + item + " 1 4)) (many (vec " + item + " 1 40)) (urgent bool)"
	}
	for _, amount := range []string{
		"(get one price)",
		"(get (at few 0) price)",
		"(get (at many 0) price)",
		"(get (if urgent one (at few 0)) price)",
		"(let it (at few 0) (get it price))",
		"(vec_map_sum few price)",
	} {
		old := comparisonMemory(inputs("(decimal 0.00 100.00 2)"), "(<= "+amount+" 10.00)")
		for limit, want := range map[string]MemoryEvolutionStatus{"9.995": MemEvoTighten, "10.000": MemEvoNoop, "10.005": MemEvoRelax} {
			rep, err := EvolveMemory(old, comparisonMemory(inputs("(decimal 0.000 100.000 3)"), "(<= "+amount+" "+limit+")"), "cap", false)
			if err != nil || rep.Status != want {
				t.Errorf("%s: limit 10.00 changed to %s: want %s, got %+v, %v", amount, limit, want, rep, err)
			}
		}
	}
}

func TestRuleComparisonOfRowsWithDifferentLengths(t *testing.T) {
	requireZ3ForTest(t)
	for _, rule := range []string{
		"(forall_vec r (if urgent a b) (forall_vec x r (<= x K)))",
		"(let rows (if urgent a b) (forall_vec r rows (<= (vec_sum r) K)))",
	} {
		expectEachDirection(t, func(limit string) string {
			return comparisonMemory(twoRowLengths, strings.ReplaceAll(rule, "K", limit))
		})
	}
}

// For nested long lists, only the first element's type is inspected; if its decimal scale shrinks, align scales before comparison.
func TestRuleComparisonWithLongListsInsideLongLists(t *testing.T) {
	requireZ3ForTest(t)
	memory := func(price string, most int, rule string) string {
		return comparisonMemory(fmt.Sprintf("(items (vec (record (price %s) (notes (vec (int 0 9) 0 40))) 0 %d))", price, most), rule)
	}
	const anyPrice, oneCheapItem = "(<= (len items) 40)", "(forall_vec it items (<= (get it price) 5.000))"
	for _, tc := range []struct {
		old, new string
		want     MemoryEvolutionStatus
	}{
		{memory("(decimal 0.000 5.000 3)", 40, anyPrice), memory("(decimal 0.00 4.00 2)", 40, anyPrice), MemEvoTighten},
		{memory("(decimal 0.000 5.000 3)", 40, anyPrice), memory("(decimal 0.000 5.000 3)", 40, anyPrice), MemEvoNoop},
		{memory("(decimal 0.000 5.000 3)", 40, anyPrice), memory("(decimal 0.00 10.00 2)", 40, anyPrice), MemEvoRelax},
		{memory("(decimal 0.000 5.000 3)", 40, anyPrice), memory("(int 0 10)", 40, anyPrice), MemEvoRelax},
		{memory("(decimal 0.000 10.000 3)", 1, oneCheapItem), memory("(decimal 0.00 10.00 2)", 40, "(<= (len items) 1)"), MemEvoRelax},
	} {
		if rep, err := EvolveMemory(tc.old, tc.new, "cap", false); err != nil || rep.Status != tc.want {
			t.Errorf("want %s, got %+v, %v\n%s\n%s", tc.want, rep, err, tc.old, tc.new)
		}
	}
	priceOf7 := map[string]any{"items": []any{map[string]any{"price": 7.0, "notes": []any{}}}}
	if comparisonAccepts(t, memory("(decimal 0.000 5.000 3)", 40, anyPrice), priceOf7) || !comparisonAccepts(t, memory("(decimal 0.00 10.00 2)", 40, anyPrice), priceOf7) {
		t.Error("the third pair must be a real loosening")
	}
}

// When new spec has higher decimal scale, old-unparseable inputs evaluate at new scale: adding precision alone is unchanged, raising the cap is relaxation.
func TestRuleComparisonOfAmountsTheOldVersionCannotRead(t *testing.T) {
	requireZ3ForTest(t)
	for _, tc := range []struct {
		name, oldInputs, newInputs, oldRule, newRule string
		want                                         MemoryEvolutionStatus
	}{
		{"same_limit", "(p (decimal 0.00 100.00 2))", "(p (decimal 0.0000 100.0000 4))",
			"(<= (scale_mul p 10 1 round_floor) 500.00)", "(<= (scale_mul p 10 1 round_floor) 500.0000)", MemEvoNoop},
		{"higher_limit", "(p (decimal 0.00 100.00 2))", "(p (decimal 0.000 100.000 3))",
			"(<= (scale_mul p 1 1 round_floor) 50.00)", "(<= (scale_mul p 1 1 round_floor) 50.009)", MemEvoRelax},
		{"higher_limit_in_a_list", "(p (vec (decimal 0.00 100.00 2) 0 3))", "(p (vec (decimal 0.000 100.000 3) 0 3))",
			"(forall_vec x p (<= (scale_mul x 1 1 round_floor) 50.00))", "(forall_vec x p (<= (scale_mul x 1 1 round_floor) 50.009))", MemEvoRelax},
		{"lower_limit", "(p (decimal 0.00 100.00 2))", "(p (decimal 0.000 100.000 3))",
			"(<= (scale_mul p 1 1 round_floor) 50.00)", "(<= (scale_mul p 1 1 round_floor) 49.999)", MemEvoTighten},
		{"more_decimals_in_the_condition_only", "(p (decimal 0.00 100.00 2)) (rate (decimal 0.00 1.00 2))", "(p (decimal 0.00 100.00 2)) (rate (decimal 0.0000 1.0000 4))",
			"(<= (scale_mul (if (> rate 0.50) p p) 1 3 round_floor) 3.33)", "(<= (scale_mul (if (> rate 0.5000) p p) 1 3 round_floor) 3.33)", MemEvoNoop},
		{"amount_written_in_the_rule", "(p (decimal 0.0 3.0 1))", "(p (decimal 0.00 3.00 2))",
			"(<= (+ p (scale_mul (at (vec_lit (decimal 0.0 3.0 1) 1.0) 0) 1 3 round_floor)) 1.5)", "(<= p 1.20)", MemEvoRelax},
		{"same_amount_written_in_the_rule", "(p (decimal 0.0 3.0 1))", "(p (decimal 0.00 3.00 2))",
			"(<= (+ p (scale_mul (at (vec_lit (decimal 0.0 3.0 1) 1.0) 0) 1 3 round_ceil)) 1.5)",
			"(<= (+ p (scale_mul (at (vec_lit (decimal 0.00 3.00 2) 1.00) 0) 1 3 round_ceil)) 1.50)", MemEvoNoop},
		{"whole_number_becomes_a_decimal", "(n (int 0 9))", "(n (decimal 0.00 9.00 2))",
			"(<= (mul_bounded n 10) 50)", "(<= (mul_bounded n 10) 50.00)", MemEvoNoop},
		{"higher_limit_on_a_new_decimal", "(n (int 0 9))", "(n (decimal 0.00 9.00 2))",
			"(<= (mul_bounded n 10) 50)", "(<= (mul_bounded n 10) 50.10)", MemEvoRelax},
	} {
		t.Run(tc.name, func(t *testing.T) {
			rep, err := EvolveMemory(comparisonMemory(tc.oldInputs, tc.oldRule), comparisonMemory(tc.newInputs, tc.newRule), "cap", false)
			if err != nil || rep.Status != tc.want {
				t.Errorf("want %s, got %+v, %v", tc.want, rep, err)
			}
		})
	}
}

// Direct comparison after rounding rewrites away division; adding 0 skips the rewrite, and both must agree on every input.
func TestRoundedComparisonEqualsRoundingFirst(t *testing.T) {
	requireZ3ForTest(t)
	var same []string
	for _, mode := range []string{"round_floor", "round_ceil", "round_half_even"} {
		for _, op := range []string{"=", "!=", "<", "<=", ">", ">="} {
			for _, limit := range []string{"-2", "-1", "0", "1", "n"} {
				rounded := "(scale_mul n 3 4 " + mode + ")"
				same = append(same,
					fmt.Sprintf("(= (%s %s %s) (%s (+ 0 %s) %s))", op, rounded, limit, op, rounded, limit),
					fmt.Sprintf("(= (%s %s %s) (%s %s (+ 0 %s)))", op, limit, rounded, op, limit, rounded))
			}
		}
	}
	const inputs = "(n (int -9 9))"
	rep, err := EvolveMemory(comparisonMemory(inputs, "(<= n 9)"), comparisonMemory(inputs, "(and "+strings.Join(same, " ")+")"), "cap", false)
	if err != nil || rep.Status != MemEvoNoop {
		t.Fatalf("the two forms must agree for every input: %+v, %v", rep, err)
	}
}

// Large expressions or wide decimal scale gaps must still complete without exhausting Z3 steps.
func TestRuleComparisonFinishesForLargeTables(t *testing.T) {
	requireZ3ForTest(t)
	const (
		amounts2 = "(a (decimal 0.00 100.00 2)) (b (decimal 0.00 100.00 2))"
		amounts4 = "(a (decimal 0.0000 100.0000 4)) (b (decimal 0.0000 100.0000 4))"
		table2   = "(rows (vec (vec (decimal 0.00 100.00 2) 0 8) 0 12))"
		table3   = "(rows (vec (vec (decimal 0.000 100.000 3) 0 8) 0 12))"
		orders2  = "(lines (vec (vec (decimal 0.00 100.00 2) 2 2) 0 10))"
		orders3  = "(lines (vec (vec (decimal 0.000 100.000 3) 2 2) 0 10))"

		rate  = "(<= (scale_mul (+ a b) 3217 1000 round_floor) 90.00)"
		cells = "(forall_vec row rows (forall_vec v row (<= (scale_mul v 1 3 round_half_even) %s)))"
		sums  = "(forall_vec row rows (<= (vec_sum row) 60.00))"
		order = "(forall_vec l lines (and (<= (scale_mul (at l 0) 85 100 round_half_even) (at l 1)) (<= (at l 1) %s)))"
	)
	for _, tc := range []struct {
		name, oldInputs, newInputs, oldRule, newRule string
		want                                         MemoryEvolutionStatus
	}{
		{"exchange_rate", amounts2, amounts4, rate, rate, MemEvoNoop},
		{"rounded_cells", table2, table3, fmt.Sprintf(cells, "20.00"), fmt.Sprintf(cells, "19.00"), MemEvoTighten},
		{"row_sums", table3, table2, sums, sums, MemEvoTighten},
		{"order_lines", orders2, orders3, fmt.Sprintf(order, "20.00"), fmt.Sprintf(order, "19.00"), MemEvoTighten},
	} {
		t.Run(tc.name, func(t *testing.T) {
			rep, err := EvolveMemory(comparisonMemory(tc.oldInputs, tc.oldRule), comparisonMemory(tc.newInputs, tc.newRule), "cap", false)
			if err != nil || rep.Status != tc.want {
				t.Errorf("want %s, got %+v, %v", tc.want, rep, err)
			}
		})
	}
}

// When an earlier require already rejects erroring inputs, an uncomputable later clause has no effect and must not register as relaxation or tightening.
func TestRuleComparisonFollowsShortCircuits(t *testing.T) {
	requireZ3ForTest(t)
	const inputs = "(n (int 0 9)) (xs (vec (int 0 9) 0 4)) (long (vec (int 0 9) 0 40)) (a (int 0 9000000000000000000))"
	cases := []struct{ name, one, other string }{
		{"and", `(and (< n (len xs)) (>= (at xs n) 0))`, `(< n (len xs))`},
		{"or", `(or (>= n (len xs)) (>= (at xs n) 0))`, `(<= n 9)`},
		{"implies", `(implies (< n (len xs)) (>= (at xs n) 0))`, `(<= n 9)`},
		{"if", `(if (< n (len xs)) (>= (at xs n) 0) true)`, `(<= n 9)`},
		{"in", `(in n n (at xs n))`, `(<= n 9)`},
		{"forall_vec", `(forall_vec i long (and (< i (len xs)) (>= (at xs i) 0)))`, `(forall_vec i long (< i (len xs)))`},
		{"exists_vec", `(exists_vec i (vec_lit small 0 n) (or (= i 0) (>= (at xs i) 0)))`, `(<= n 9)`},
		{"sum", `(and (<= a 4000000000000000000) (>= (+ a a) 0))`, `(<= a 4000000000000000000)`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, pair := range [][2]string{{tc.one, tc.other}, {tc.other, tc.one}} {
				rep, err := EvolveMemory(comparisonMemory(inputs, pair[0]), comparisonMemory(inputs, pair[1]), "cap", false)
				if err != nil || rep.Status != MemEvoNoop || !rep.Ok {
					t.Fatalf("%s -> %s must be a no-op: %+v, %v", pair[0], pair[1], rep, err)
				}
			}
		})
	}
}

func TestRuleComparisonStopsWhenNestedTooDeep(t *testing.T) {
	requireZ3ForTest(t)
	const inputs = "(n (int 0 100))"
	limit := func(levels int, max string) string {
		return comparisonMemory(inputs, "(<= "+nestedPlus("n", levels)+" "+max+")")
	}
	old, loose := limit(maxSmtDepth+4, "10"), limit(maxSmtDepth+4, "50")
	probe := map[string]any{"n": int64(30)}
	if comparisonAccepts(t, old, probe) || !comparisonAccepts(t, loose, probe) {
		t.Fatal("probe must be refused by the old rule and accepted by the new one")
	}

	for name, pair := range map[string][2]string{
		"both": {old, loose},
		"old":  {old, limit(0, "50")},
		"new":  {limit(0, "10"), loose},
	} {
		rep, err := EvolveMemory(pair[0], pair[1], "cap", false)
		if err == nil || !strings.Contains(err.Error(), "E_MEMORY_SMT_UNSUPPORTED") || !strings.Contains(err.Error(), "nested deeper") {
			t.Fatalf("%s: a rule that cannot be compared must be an error, got %+v, %v", name, rep, err)
		}
		if _, err := EvolveMemory(pair[0], pair[1], "cap", true); err == nil {
			t.Fatalf("%s: human authorization must not turn an unfinished comparison into a result", name)
		}
	}
	if rep, err := MergeMemoriesSemilattice(old, loose, "cap"); err == nil || !strings.Contains(err.Error(), "E_MEMORY_SMT_UNSUPPORTED") {
		t.Fatalf("merge must stop as well, got %+v, %v", rep, err)
	}

	// Control: nesting within the limit compares normally.
	rep, err := EvolveMemory(limit(200, "10"), limit(200, "50"), "cap", false)
	if err != nil || rep.Status != MemEvoRelax {
		t.Fatalf("200 levels must still be compared: %+v, %v", rep, err)
	}
}

func TestProofDoesNotClaimWhatIsNestedTooDeep(t *testing.T) {
	requireZ3ForTest(t)
	spec := func(levels int, limit string) string {
		return `(module "deep")
(transform t (inputs (n (int 0 100))) (outputs (out (int 0 100)))
  (emit out n)
  (ensures (<= ` + nestedPlus("out", levels) + ` ` + limit + `) "E_LIMIT"))`
	}
	proof := func(src string) (CompileResult, RuleProof) {
		res := Compile(src, CompileOptions{Z3: true})
		if len(res.Proofs) == 0 {
			t.Fatalf("no proof: %+v", res.Diagnostics)
		}
		return res, res.Proofs[0]
	}

	res, p := proof(spec(maxSmtDepth+4, "10"))
	if r := EvalTransformVM(res.Ast, "t", map[string]any{"n": int64(30)}); r.Ok {
		t.Fatal("30 must break the postcondition")
	}
	if slices.Contains(p.ProvenProperties, "postcondition_proven:E_LIMIT") || !slices.Contains(p.RuntimeEnforced, "runtime_enforced:ensures:E_LIMIT") {
		t.Fatalf("an unproven postcondition must be left to the runtime check: %+v", p)
	}
	if strict := Compile(spec(maxSmtDepth+4, "10"), CompileOptions{Z3: true, Strict: true}); strict.Ok {
		t.Fatal("strict mode must refuse an obligation that Z3 did not check")
	}

	// Control: within the limit, valid specs prove and invalid specs fail.
	if res, p := proof(spec(3, "100")); !res.Ok || !slices.Contains(p.ProvenProperties, "postcondition_proven:E_LIMIT") {
		t.Fatalf("a shallow postcondition must be proven: %+v %+v", res.Diagnostics, p)
	}
	if res := Compile(spec(3, "10"), CompileOptions{Z3: true}); res.Ok {
		t.Fatal("a shallow broken postcondition must be an error")
	}
}

// Quantifier loop variables may shadow outer or input names; proofs must not read outer values.
func TestProofKeepsReusedNamesApart(t *testing.T) {
	requireZ3ForTest(t)
	const inputs = "(n (int 0 9)) (k (int 0 9)) (o bool) (long (vec (int 0 9) 1 40)) (short (vec (int 0 9) 1 3)) (xs (vec (int 0 9) 2 4))"
	compile := func(body string) CompileResult {
		return Compile(`(module "m") (transform t (inputs `+inputs+`) (outputs (o bool)) `+body+`)`, CompileOptions{Z3: true, Strict: true})
	}
	cases := []struct {
		name, code  string
		wrong, okay string
		input       map[string]any // input on which wrong fails at runtime
	}{
		{
			name:  "outer_element",
			code:  "E_POSTCONDITION_VIOLATED",
			wrong: `(require (forall_vec y long (< y 5)) "E_LONG") (emit o (forall_vec x long (forall_vec x short (< x 5)))) (ensures (= o true) "E_ENS")`,
			okay:  `(require (forall_vec y long (< y 5)) "E_LONG") (emit o (forall_vec x long (forall_vec z short (< x 5)))) (ensures (= o true) "E_ENS")`,
			input: map[string]any{"long": []any{int64(0)}, "short": []any{int64(9)}},
		},
		{
			name:  "index_named_like_an_input",
			code:  "W_SMT_UNSUPPORTED_OBLIGATION",
			wrong: `(require (< n 2) "E_N") (emit o (forall_vec n short (>= (at xs n) 0)))`,
			okay:  `(require (< n 2) "E_N") (emit o (forall_vec i short (>= (at xs n) 0)))`,
			input: map[string]any{"n": int64(0), "short": []any{int64(9)}},
		},
		{
			name:  "index_named_like_a_let",
			code:  "W_SMT_UNSUPPORTED_OBLIGATION",
			wrong: `(emit o (let i 0 (forall_vec i short (>= (at xs i) 0))))`,
			okay:  `(emit o (let i 0 (forall_vec j short (>= (at xs i) 0))))`,
			input: map[string]any{"short": []any{int64(9)}},
		},
		{
			name:  "guard_named_like_an_input",
			code:  "E_INDEX_OUT_OF_BOUNDS",
			wrong: `(require (<= k n) "E_K") (emit o (forall_vec n short (or (> n 1) (>= (at xs k) 0))))`,
			okay:  `(require (<= k n) "E_K") (emit o (forall_vec j short (or (> n 1) (>= (at xs k) 0))))`,
			input: map[string]any{"n": int64(9), "k": int64(9), "short": []any{int64(0)}},
		},
		{
			name:  "gate_named_like_an_input",
			code:  "E_UNPROVEN_PROMOTION_GATE",
			wrong: `(require (<= n 5) "E_N") (emit o (forall_vec n short (>= (promote_verified n (<= n 5)) 0)))`,
			okay:  `(require (<= n 5) "E_N") (emit o (forall_vec i short (>= (promote_verified n (<= n 5)) 0)))`,
			input: map[string]any{"n": int64(0), "short": []any{int64(9)}},
		},
		{
			name:  "gate_on_an_output_named_like_an_input",
			code:  "E_UNPROVEN_PROMOTION_GATE",
			wrong: `(require o "E_O") (emit o (< n 5)) (ensures (promote_verified true o) "E_ENS")`,
			okay:  `(require (< n 5) "E_N") (emit o (< n 5)) (ensures (promote_verified true o) "E_ENS")`,
			input: map[string]any{"n": int64(9)},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			reported := func(res CompileResult) bool {
				return slices.ContainsFunc(res.Diagnostics, func(d Diagnostic) bool { return d.Code == tc.code })
			}
			res := compile(tc.wrong)
			input := map[string]any{"n": int64(0), "k": int64(0), "o": true, "long": []any{int64(0)}, "short": []any{int64(0)}, "xs": []any{int64(1), int64(1)}}
			for name, v := range tc.input {
				input[name] = v
			}
			if r := EvalTransformVM(res.Ast, "t", input); r.Ok {
				t.Fatalf("%v must fail at run time", input)
			}
			if res.Ok || !reported(res) {
				t.Fatalf("expected %s, got ok=%v %+v", tc.code, res.Ok, res.Diagnostics)
			}
			if res := compile(tc.okay); HasError(res.Diagnostics) || reported(res) {
				t.Fatalf("the same rule without the reused name must pass: %+v", res.Diagnostics)
			}
		})
	}
}

// consensus is an uninterpreted function in Z3 sharing one symbol for identical arguments; distinct let/loop contents must not share it.
func TestProofKeepsConsensusResultsApart(t *testing.T) {
	requireZ3ForTest(t)
	compile := func(body string) CompileResult {
		return Compile(`(module "m") (transform t
  (inputs (a (int 0 1000000)) (b (int 0 1000000)) (w opinion) (v opinion) (long (vec (int 0 1000000) 1 40)))
  (outputs (y (int 0 1000000)) (z (int 0 1000000))) `+body+`)`, CompileOptions{Z3: true})
	}
	fused := func(value, rate string) string {
		return "(let k " + value + " (belief (consensus (opinion k (- 1000000 k) 0 " + rate + ") w)))"
	}
	both := func(y, z string) string {
		return "(emit y " + y + ") (emit z " + z + `) (ensures (= y z) "E_SAME")`
	}
	unsure := map[string]any{"b": int64(0), "d": int64(0), "u": int64(1000000), "a": int64(500000)}

	res := compile(both(fused("a", "500000"), fused("b", "500000")))
	input := map[string]any{"a": int64(1000000), "b": int64(0), "w": unsure, "v": unsure, "long": []any{int64(0)}}
	if r := EvalTransformVM(res.Ast, "t", input); r.Ok || !slices.Contains(r.Errors, "E_SAME") {
		t.Fatalf("the two results must differ at run time: %+v", r)
	}
	if res.Ok || !slices.ContainsFunc(res.Diagnostics, func(d Diagnostic) bool { return d.Code == "E_POSTCONDITION_VIOLATED" }) {
		t.Fatalf("two different results must not be proven equal: %+v", res.Diagnostics)
	}

	// Control: identical arguments map to the same result whether or not inside let.
	plain := "(belief (consensus w v))"
	for _, body := range []string{
		both(fused("a", "500000"), fused("a", "500000")),
		both(fused("a", "k"), fused("a", "k")),
		both(plain, "(let k a (belief (consensus w v)))"),
	} {
		if res := compile(body); !res.Ok || !slices.Contains(res.Proofs[0].ProvenProperties, "postcondition_proven:E_SAME") {
			t.Fatalf("%s must be proven: %+v", body, res.Diagnostics)
		}
	}

	high := "(> (belief (consensus (opinion x (- 1000000 x) 0 500000) w)) 400000)"
	res = compile(`(require (exists_vec x long ` + high + `) "E_SOME") (require (forall_vec x long ` + high + `) "E_ALL") (emit y a) (emit z b)`)
	if !res.Ok || slices.ContainsFunc(res.Diagnostics, func(d Diagnostic) bool { return d.Code == "W_DEAD_REQUIRE" }) {
		t.Fatalf("one high element does not make every element high: %+v", res.Diagnostics)
	}
	if want := []string{"runtime_enforced:require:E_SOME", "runtime_enforced:require:E_ALL"}; !slices.Equal(res.Proofs[0].RuntimeEnforced, want) {
		t.Fatalf("got %v, want %v", res.Proofs[0].RuntimeEnforced, want)
	}
}

// When a condition or branch is deferred to runtime, unchecked parts must not be listed as proven.
func TestProofDoesNotClaimWhatItSkipped(t *testing.T) {
	requireZ3ForTest(t)
	const claims = "all_requires_satisfiable no_dead_requires output_within_bounds:w[0] output_within_bounds:o.a"
	for _, tc := range []struct{ name, unit, want string }{
		{"branch_of_a_list", `(outputs (w (vec (int 0 100) 1 3)))
  (emit w (if b (vec_lit (int 0 200) 1) (if (= (upper s) "A") (vec_lit (int 0 200) 150) (vec_lit (int 0 200) 1))))`, "all_requires_satisfiable"},
		{"branch_of_a_record", `(outputs (o R))
  (emit o (if b (record_lit R (a 1)) (if (= (upper s) "A") (record_lit R (a 150)) (record_lit R (a 1)))))`, "all_requires_satisfiable"},
		{"every_branch_checked", `(outputs (w (vec (int 0 100) 1 3)) (o R))
  (emit w (if b (vec_lit (int 0 200) 1) (vec_lit (int 0 200) 2))) (emit o (if b (record_lit R (a 1)) (record_lit R (a 2))))
  (require (!= s "q") "E_Q")`, claims},
		{"require_not_checked", `(outputs (n (int 0 1))) (emit n 0)
  (require (= (upper s) "ABC") "E_ABC") (require (= (upper s) "XYZ") "E_XYZ") (require (!= s "q") "E_Q")`, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			res := Compile(`(module "m") (type R (record (a (int 0 100)))) (transform t (inputs (b bool) (s (str 1 3))) `+tc.unit+`)`, CompileOptions{Z3: true})
			if len(res.Proofs) != 1 {
				t.Fatalf("no proof: %+v", res.Diagnostics)
			}
			var got []string
			for _, p := range res.Proofs[0].ProvenProperties {
				if strings.Contains(claims, p) {
					got = append(got, p)
				}
			}
			if strings.Join(got, " ") != tc.want {
				t.Fatalf("claimed %v, want %q (%v)", got, tc.want, res.Proofs[0].RuntimeEnforced)
			}
		})
	}
}

func TestProofDoesNotGuessABaseRate(t *testing.T) {
	requireZ3ForTest(t)
	spec := func(rate string) string {
		return `(module "m") (transform t (inputs (rate (int 0 1000000))) (outputs (o (int 0 10)))
  (emit o (let p (expected_prob ` + rate + `) p)))`
	}
	for _, rate := range []string{
		"(opinion 0 0 1000000 rate)",
		"(let w (opinion 0 0 1000000 900000) w)",
	} {
		res := Compile(spec(rate), CompileOptions{Z3: true})
		if r := EvalTransformVM(res.Ast, "t", map[string]any{"rate": int64(900000)}); r.Ok {
			t.Fatalf("%s: 900000 does not fit in the output", rate)
		}
		if len(res.Proofs) == 0 || slices.Contains(res.Proofs[0].ProvenProperties, "output_within_bounds:o") || !slices.Contains(res.Proofs[0].RuntimeEnforced, "runtime_enforced:emit:o") {
			t.Fatalf("%s: the output range must be left to the runtime check: %+v", rate, res.Proofs)
		}
	}
	// Control: constant base rate can be proven.
	if res := Compile(spec("(opinion 0 0 1000000 9)"), CompileOptions{Z3: true}); !res.Ok || !slices.Contains(res.Proofs[0].ProvenProperties, "output_within_bounds:o") {
		t.Fatalf("a constant base rate must be proven: %+v", res.Diagnostics)
	}
}

func TestDatesAreCheckedOverTheWholeCalendar(t *testing.T) {
	requireZ3ForTest(t)
	rule := func(cond string) CompileResult {
		return Compile(`(module "d") (rule r (inputs (d date)) (require `+cond+` "E_D"))`, CompileOptions{Z3: true, Strict: true})
	}
	// Looking only at 2000..2099 would falsely mark the first as tautology and the second as contradictory.
	for _, cond := range []string{
		`(>= d (date "1950-01-01"))`,
		`(< d (date "2000-01-01"))`,
		`(> d (date "2150-01-01"))`,
		`(>= d (date "2010-01-01"))`,
	} {
		if res := rule(cond); !res.Ok {
			t.Fatalf("%s: %+v", cond, res.Diagnostics)
		}
	}
	// Control: genuinely tautological or contradictory conditions must still be rejected.
	for _, cond := range []string{
		`(>= d (date "0001-01-01"))`,
		`(and (< d (date "2010-01-01")) (> d (date "2020-01-01")))`,
	} {
		if res := rule(cond); res.Ok {
			t.Fatalf("%s must be refused", cond)
		}
	}

	span := func(require string) CompileResult {
		return Compile(`(module "d")
(transform t (inputs (a date) (b date)) (outputs (days (int -36524 36524))) `+require+` (emit days (date_diff a b)))`, CompileOptions{Z3: true, Strict: true})
	}
	open := span("")
	if r := EvalTransformVM(open.Ast, "t", map[string]any{"a": "2120-01-01", "b": "2000-01-01"}); r.Ok {
		t.Fatal("120 years do not fit in the output")
	}
	if open.Ok {
		t.Fatal("the output range must not be reported as proven for every pair of dates")
	}
	if res := span(`(require (and (>= a (date "2000-01-01")) (<= a (date "2099-12-31")) (>= b (date "2000-01-01")) (<= b (date "2099-12-31"))) "E_RANGE")`); !res.Ok {
		t.Fatalf("dates limited to one century fit: %+v", res.Diagnostics)
	}
}

func TestDateLimitDoesNotLookLikeACollapse(t *testing.T) {
	requireZ3ForTest(t)
	rep, err := EvolveMemory(
		comparisonMemory("(due date)", `(<= due (date "2050-01-01"))`),
		comparisonMemory("(due date)", `(<= due (date "2040-01-01"))`), "cap", false)
	if err != nil || rep.Status != MemEvoTighten {
		t.Fatalf("%+v, %v", rep, err)
	}
	if rep.DomainSurvivalRatio < 0.5 || rep.DomainSurvivalRatio > 0.95 {
		t.Fatalf("40 of 50 years are left, got ratio %v", rep.DomainSurvivalRatio)
	}

	// Deadline before 2000 or after 2099, tightened by only one day.
	for _, days := range [][2]string{
		{`(<= due (date "1999-12-31"))`, `(<= due (date "1999-12-30"))`},
		{`(>= due (date "2100-01-01"))`, `(>= due (date "2100-01-02"))`},
	} {
		rep, err := EvolveMemory(comparisonMemory("(due date)", days[0]), comparisonMemory("(due date)", days[1]), "cap", false)
		if err != nil || rep.Status != MemEvoTighten || rep.DomainSurvivalRatio < 0.99 || len(rep.Warnings) > 0 {
			t.Fatalf("%s: one day less is not a collapse: %+v, %v", days[1], rep, err)
		}
	}

	// Control: leaving only the final calendar day is over-tightening, not unconstrained.
	rep, err = EvolveMemory(
		comparisonMemory("(due date)", `(>= due (date "2100-01-01"))`),
		comparisonMemory("(due date)", `(>= due (date "9999-12-31"))`), "cap", false)
	if err != nil || rep.Status != MemEvoTighten || rep.DomainSurvivalRatio > 0.05 || !slices.Contains(rep.Warnings, "W_OVERCONSTRAINED_COLLAPSE") {
		t.Fatalf("one day is left: %+v, %v", rep, err)
	}
}

// Z3 unknown does not imply unsatisfiable. For x > 50 solving a^2 = 61b^2 + 1 has a 10-digit minimal solution beyond the step limit.
func TestNoAnswerDoesNotLookLikeALimit(t *testing.T) {
	requireZ3ForTest(t)
	lines := []string{
		"(set-logic ALL)", "(declare-const x Int)", "(declare-const a Int)", "(declare-const b Int)", "(assert (and (>= x 0) (<= x 100)))",
		"(assert (=> (> x 50) (and (> a 1) (> b 1) (= (* a a) (+ 1 (* 61 b b))))))",
	}
	if most, ok := meZ3OptimizeLeaf(lines, "x", 0, 100, true); ok && most != 100 {
		t.Errorf("100 is allowed, but the largest value is reported as %d", most)
	}
	if least, ok := meZ3OptimizeLeaf(lines, "x", 0, 100, false); !ok || least != 0 {
		t.Errorf("0 is easy to find, got %d, %v", least, ok)
	}
	if n, ok := meCountFeasible(lines, []string{"(= x 1)", "(= x 100)"}); ok && n != 2 {
		t.Errorf("both values are allowed, but only %d is counted", n)
	}
	if n, ok := meCountFeasible(lines, []string{"(= x 1)", "(= x 101)"}); !ok || n != 1 {
		t.Errorf("one of the two values is allowed, got %d, %v", n, ok)
	}
}

// Estimating survival rate queries Z3 per cell; large tables must not query every cell exhaustively or produce wrong answers.
func TestSurvivalRatioOfLargeTables(t *testing.T) {
	requireZ3ForTest(t)
	unit := func(rows, columns int, column string, rules ...string) meUnitSpec {
		src := `(module "cmp") (type Row (record (c0 ` + column + `) (kind (enum "x" "y" "z"))`
		for i := 1; i < columns; i++ {
			src += fmt.Sprintf(" (c%d %s)", i, column)
		}
		src += fmt.Sprintf(`)) (memory cap (epoch 1) (parent_hash "genesis") (evolution tighten) (inputs (rows (vec Row 1 %d)))`, rows)
		for i, rule := range rules {
			src += fmt.Sprintf(` (invariant %s "E%d")`, rule, i)
		}
		ast, err := meParseAndCheckWithBaseDir(src+")", "")
		if err != nil {
			t.Fatal(err)
		}
		u, _ := meFindUnit(ast, "cap")
		return u
	}
	// Each discounted column cannot exceed the next, wrapping back to the first; full table exceeds step limit.
	chain := func(lastPercent int, more ...string) meUnitSpec {
		rules := more
		for i := range 8 {
			percent := 85
			if i == 7 {
				percent = lastPercent
			}
			rules = append(rules, fmt.Sprintf("(forall_vec r rows (<= (scale_mul (get r c%d) %d 100 round_half_even) (get r c%d)))", i, percent, (i+1)%8))
		}
		return unit(32, 8, "(decimal 0.00 1000.00 2)", rules...)
	}
	options := func(allowed string) meUnitSpec {
		return unit(32, 8, `(enum "a" "b" "c")`, "(forall_vec r rows (in (get r c0) "+allowed+"))")
	}
	for _, tc := range []struct {
		name          string
		before, after meUnitSpec
		least, most   float64
	}{
		{"one percent more", chain(85), chain(86), 0.99, 1},
		{"one percent of the range left", chain(85), chain(85, "(forall_vec r rows (<= (get r c0) 10.00))"), 0, 0.01},
		{"three rows needed", chain(85), chain(86, "(>= (len rows) 3)"), 0.8, 1},
		{"one option less", options(`"a" "b" "c"`), options(`"a" "b"`), 0.66, 0.67},
	} {
		t.Run(tc.name, func(t *testing.T) {
			defaultZ3Pool.ResetCache()
			ratio := meEstimateDomainSurvivalRatio(tc.before, tc.after)
			if ratio < tc.least || ratio > tc.most {
				t.Errorf("want a ratio from %v to %v, got %v", tc.least, tc.most, ratio)
			}
			if asked := len(defaultZ3Pool.cacheMap); asked > 300 {
				t.Errorf("%d questions are too many for one estimate", asked)
			}
		})
	}
}

// Stop after a bounded number of queries when every cell returns unknown.
func TestSurvivalRatioStopsWithoutAnswers(t *testing.T) {
	requireZ3ForTest(t)
	inputs := "(a (int 2 3000000000)) (b (int 2 300000000))"
	for i := range 40 {
		inputs += fmt.Sprintf(" (n%d (int 0 9))", i)
	}
	ast, err := meParseAndCheckWithBaseDir(comparisonMemory(inputs, "(= (mul_bounded a a) (+ 1 (mul_bounded 61 (mul_bounded b b))))"), "")
	if err != nil {
		t.Fatal(err)
	}
	u, _ := meFindUnit(ast, "cap")
	defaultZ3Pool.ResetCache()
	ratio := meEstimateDomainSurvivalRatio(u, u)
	if asked := len(defaultZ3Pool.cacheMap); ratio != 1 || asked > 10 {
		t.Errorf("ratio %v after %d questions", ratio, asked)
	}
}

func TestVeryWideRangesCanBeCompared(t *testing.T) {
	requireZ3ForTest(t)
	const inputs = "(n (int -9000000000000000000 9000000000000000000))"
	for _, tc := range []struct {
		inputs, before, after string
		atLeast, atMost       float64
	}{
		{inputs, "(>= n -9000000000000000000)", "(>= n 0)", 0.49, 0.51},
		{inputs, "(>= n -9000000000000000000)", "(<= n 0)", 0.49, 0.51},
		{inputs, "(<= n 9000000000000000000)", "(= n 7)", 0, 0.01},
		{inputs + " (m (int 0 9))", "(>= n -9000000000000000000)", "(>= n 0)", 0.4, 0.6},
	} {
		rep, err := EvolveMemory(comparisonMemory(tc.inputs, tc.before), comparisonMemory(tc.inputs, tc.after), "cap", false)
		if err != nil || rep.Status != MemEvoTighten || rep.DomainSurvivalRatio < tc.atLeast || rep.DomainSurvivalRatio > tc.atMost {
			t.Errorf("%s: %+v, %v", tc.after, rep, err)
		}
	}
}

func TestSmtStringHoldsTheSameText(t *testing.T) {
	for text, want := range map[string]string{
		"":                 `""`,
		"BADGUY ~":         `"BADGUY ~"`,
		`say "hi"`:         `"say ""hi"""`,
		"\u6838\u51c6":     `"\u{6838}\u{51c6}"`,
		"é😀":               `"\u{e9}\u{1f600}"`,
		`\u{61}`:           `"\u{5c}u{61}"`,
		"a\tb\n\x00":       `"a\u{9}b\u{a}\u{0}"`,
		"\u007f\U0002ffff": `"\u{7f}\u{2ffff}"`,
	} {
		if got := smtStr(text); got != want {
			t.Errorf("smtStr(%q) = %s, want %s", text, got, want)
		}
	}
	// Z3 lacks these characters; must not substitute them with other characters.
	for _, text := range []string{"\U00030000", "\U0010ffff", "bad\xff"} {
		if got, err := tryEncodeSmt(func() string { return smtStr(text) }); err == nil {
			t.Errorf("smtStr(%q) must stop, got %s", text, got)
		}
	}
}

func TestA2ASolveKeepsReusedNamesApart(t *testing.T) {
	requireZ3ForTest(t)
	spec := func(unit, cond string) string {
		return `(module "deal")
(type R (record (xs (vec (int 0 9) 1 3))))
(rule ` + unit + ` (inputs (a R) (b R)) (require ` + cond + ` "E_` + strings.ToUpper(unit) + `"))`
	}
	solve := func(buyer string) ResidualSolveResult {
		residual, err := PartialEvalResidual(spec("seller", "(>= (at (get b xs) 0) 7)"), "seller", nil)
		if err != nil {
			t.Fatal(err)
		}
		res, err := SolveResidualA2A(spec("buyer", buyer), "buyer", residual, nil)
		if err != nil {
			t.Fatal(err)
		}
		return res
	}
	// a aliases b: b's first element cannot simultaneously be <= 2 and >= 7.
	if res := solve("(let a b (<= (at (get a xs) 0) 2))"); res.Ok || res.Status != "unsat" {
		t.Fatalf("no deal can satisfy both sides: %+v", res)
	}
	if res := solve("(<= (at (get a xs) 0) 2)"); !res.Ok {
		t.Fatalf("control: different inputs do not conflict: %+v", res)
	}
}

func TestWasmWrapperUsesTheSameDates(t *testing.T) {
	node, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node not available")
	}
	res := Compile(`(module "d")
(rule since (inputs (d date)) (require (>= d (date "1999-06-01")) "E_D"))
(transform same (inputs (d date)) (outputs (out date)) (emit out d))`, CompileOptions{Emit: true, Target: TargetWasm, SourceName: "d.alang", WasmFileName: "d.wasm"})
	if !res.Ok {
		t.Fatalf("%+v", res.Diagnostics)
	}
	dir := t.TempDir()
	for name, data := range map[string][]byte{
		"d.wasm":     res.WasmBytes,
		"d.wasm.mjs": []byte(res.WasmMJS),
		"run.mjs": []byte(`import assert from 'node:assert/strict';
import { loadWasm } from './d.wasm.mjs';
const w = await loadWasm();
for (const [d, ok] of [['1999-05-31', false], ['1999-06-01', true], ['0050-06-01', false], ['2150-01-01', true]]) {
  assert.equal(w.check_since({ d }), ok, d);
}
for (const d of ['0001-01-01', '0050-06-01', '1969-12-31', '2000-01-01', '2024-02-29', '9999-12-31']) {
  assert.deepEqual(w.transform_same({ d }), { ok: true, value: { out: d } });
}
assert.throws(() => w.check_since({ d: '0000-01-01' }));
assert.throws(() => w.check_since({ d: '2023-02-29' }));
console.log('DATES_OK');
`),
	} {
		if err := os.WriteFile(filepath.Join(dir, name), data, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.Command(node, "run.mjs")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil || !strings.Contains(string(out), "DATES_OK") {
		t.Fatalf("%v\n%s", err, out)
	}
}
