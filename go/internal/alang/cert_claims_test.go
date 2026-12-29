package alang

import (
	"math"
	"math/rand"
	"slices"
	"strings"
	"testing"
)

// signClaims 跳過 Z3，直接做出一份宣稱 claims 的憑證。
func signClaims(t *testing.T, res CompileResult, unit, kind string, witness map[string]any, counterexamples map[string]map[string]any, claims ...string) ProofCertificate {
	t.Helper()
	certs, err := IssueProofCertificates(res.Ast, []RuleProof{{
		Unit: unit, Kind: kind, Witness: witness, RequireCounterexamples: counterexamples, ProvenProperties: claims,
	}}, "")
	if err != nil {
		t.Fatal(err)
	}
	return certs[0]
}

var strictComplete = ProofCertVerifyOptions{RequireStrictComplete: true}

// 每一份規格都有一項不成立的性質。宣稱它成立的憑證必須驗不過；
// 沒有宣稱的憑證可以驗過，但 --strict-complete 必須拒絕，因為義務沒有全部證明。
func TestFalseClaimsAreRejected(t *testing.T) {
	const post = "postcondition_proven:E"
	in := func(kv ...any) map[string]any {
		m := map[string]any{}
		for i := 0; i < len(kv); i += 2 {
			m[kv[i].(string)] = kv[i+1]
		}
		return m
	}
	unsure := in("b", 0, "d", 0, "u", OpinionScale, "a", 500000)
	cases := []struct {
		name, claim, src string
		witness, breaks  map[string]any
		counterexamples  map[string]map[string]any // 每條 require 一筆違反它的輸入
	}{
		{"同名輸出用 if 計算", post, `(transform t (inputs (y (int 0 9)) (f bool)) (outputs (y (int 0 100)))
			(emit y (if f 50 y)) (ensures (<= y 9) "E"))`,
			in("y", 1, "f", false), in("y", 1, "f", true), nil},
		{"同名輸出的文字長度", post, `(transform t (inputs (y (str 2 5))) (outputs (y (str 0 5)))
			(emit y (trim y)) (ensures (>= (len y) 2) "E"))`,
			in("y", "abc"), in("y", "a  "), nil},
		{"同名輸出的 record 欄位", post, `(type R (record (v (int 0 9)))) (type Q (record (v (int 0 100))))
			(transform t (inputs (y R)) (outputs (y Q))
			(emit y (record_lit Q (v (+ (get y v) 50)))) (ensures (<= (get y v) 58) "E"))`,
			in("y", in("v", 1)), in("y", in("v", 9)), nil},
		{"同名輸出的向量長度", post, `(transform t (inputs (y (vec (int 0 9) 3 3)) (f bool)) (outputs (y (vec (int 0 9) 1 3)))
			(emit y (if f (vec_lit (int 0 9) 7) y)) (ensures (>= (len y) 3) "E"))`,
			in("y", []any{1, 2, 3}, "f", false), in("y", []any{1, 2, 3}, "f", true), nil},
		{"同名輸出的意見欄位", post, `(type R (record (o opinion))) (transform t (inputs (y R) (z opinion)) (outputs (y R))
			(require (>= (belief (get y o)) 500000) "Q")
			(emit y (record_lit R (o z))) (ensures (>= (belief (get y o)) 500000) "E"))`,
			in("y", in("o", opinionInput(600000)), "z", opinionInput(700000)), in("y", in("o", opinionInput(600000)), "z", opinionInput(100000)),
			map[string]map[string]any{"Q": in("y", in("o", opinionInput(100000)), "z", opinionInput(700000))}},
		{"不同名的輸出用 if 計算", post, `(transform t (inputs (x (int 0 9)) (f bool)) (outputs (y (int 0 100)))
			(emit y (if f 50 x)) (ensures (<= y 9) "E"))`,
			in("x", 1, "f", false), in("x", 1, "f", true), nil},
		{"後置條件比較 enum", post, `(transform t (inputs (f bool)) (outputs (s (enum "A" "B")))
			(emit s (if f "A" "B")) (ensures (= s "A") "E"))`,
			in("f", true), in("f", false), nil},
		{"後置條件是 bool 輸出", post, `(transform t (inputs (f bool)) (outputs (s bool))
			(emit s f) (ensures s "E"))`,
			in("f", true), in("f", false), nil},
		{"後置條件裡有 if", post, `(transform t (inputs (x (int 0 9)) (f bool)) (outputs (y (int 0 9)))
			(emit y x) (ensures (<= y (if f 9 3)) "E"))`,
			in("x", 1, "f", false), in("x", 9, "f", false), nil},
		{"後置條件裡有 let", post, `(transform t (inputs (x (int 0 9))) (outputs (y (int 0 9)))
			(emit y x) (ensures (let ((k 3)) (<= y k)) "E"))`,
			in("x", 1), in("x", 9), nil},
		{"後置條件檢查向量每一項", post, `(transform t (inputs (v (vec (int 0 9) 1 3))) (outputs (w (vec (int 0 9) 1 3)))
			(emit w v) (ensures (forall_vec x w (<= x 5)) "E"))`,
			in("v", []any{1}), in("v", []any{9}), nil},
		{"if 其中一邊超出範圍", "output_within_bounds:y", `(transform t (inputs (x (int 0 9)) (f bool)) (outputs (y (int 0 40)))
			(emit y (if f 50 x)))`,
			in("x", 1, "f", false), in("x", 1, "f", true), nil},
		{"if 的條件不足以限制範圍", "output_within_bounds:y", `(transform t (inputs (x (int 0 9))) (outputs (y (int 0 5)))
			(emit y (if (<= x 6) x 0)))`,
			in("x", 1), in("x", 6), nil},
		{"else 那一邊超出範圍", "output_within_bounds:y", `(transform t (inputs (x (int 0 9))) (outputs (y (int 0 5)))
			(emit y (if (<= x 5) 0 x)))`,
			in("x", 1), in("x", 6), nil},
		{"let 的加總超過型別推導的範圍", "output_within_bounds:y", `(transform t (inputs (x (decimal 0.00 90000000.00 2))) (outputs (y (decimal -100000000.00 100000000.00 2)))
			(emit y (let ((k (vec_sum (vec_lit (decimal 0.00 90000000.00 2) x x)))) k)))`,
			in("x", 1), in("x", 90000000), nil},
		{"let 的 record 欄位超過型別推導的範圍", "output_within_bounds:y", `(type Q (record (n (decimal -100000000.00 100000000.00 2))))
			(transform t (inputs (x (decimal 0.00 90000000.00 2))) (outputs (y (decimal -100000000.00 100000000.00 2)))
			(emit y (let ((q (record_lit Q (n (vec_sum (vec_lit (decimal 0.00 90000000.00 2) x x)))))) (get q n))))`,
			in("x", 1), in("x", 90000000), nil},
		{"let 的向量元素超出宣告的範圍", "output_within_bounds:y", `(transform t (inputs (x (int 0 30))) (outputs (y (int 0 9)))
			(emit y (let ((w (vec_lit (int 0 9) x))) (vec_sum w))))`,
			in("x", 1), in("x", 30), nil},
		{"文字輸出太短", "output_within_bounds:y", `(transform t (inputs (x (str 2 9)) (f bool)) (outputs (y (str 2 9)))
			(emit y (if f "a" x)))`,
			in("x", "abc", "f", false), in("x", "abc", "f", true), nil},
		{"record 輸出的欄位超出範圍", "output_within_bounds:y.v", `(type Q (record (v (int 0 40)))) (transform t (inputs (x (int 0 9)) (f bool)) (outputs (y Q))
			(emit y (record_lit Q (v (if f 50 x)))))`,
			in("x", 1, "f", false), in("x", 1, "f", true), nil},
		{"向量輸出的元素超出範圍", "output_within_bounds:y[0]", `(transform t (inputs (x (int 0 9)) (f bool)) (outputs (y (vec (int 0 40) 1 1)))
			(emit y (vec_lit (int 0 40) (if f 50 x))))`,
			in("x", 1, "f", false), in("x", 1, "f", true), nil},
		{"索引可能超出長度", "index_in_bounds", `(transform t (inputs (v (vec (int 0 9) 1 3)) (i (int 0 2))) (outputs (y (int 0 9)))
			(emit y (at v i)))`,
			in("v", []any{1}, "i", 0), in("v", []any{1}, "i", 1), nil},
		{"索引多算一格", "index_in_bounds", `(transform t (inputs (v (vec (int 0 9) 1 3)) (i (int 0 3))) (outputs (y (int 0 9)))
			(require (<= i (len v)) "Q") (emit y (at v i)))`,
			in("v", []any{1}, "i", 0), in("v", []any{1}, "i", 1),
			map[string]map[string]any{"Q": in("v", []any{1}, "i", 3)}},
		{"索引可能是負數", "index_in_bounds", `(transform t (inputs (v (vec (int 0 9) 1 3)) (i (int -1 0))) (outputs (y (int 0 9)))
			(emit y (at v i)))`,
			in("v", []any{1}, "i", 0), in("v", []any{1}, "i", -1), nil},
		{"索引檢查寫在後面", "index_in_bounds", `(rule t (inputs (v (vec (int 0 9) 1 3)) (i (int 0 2)))
			(require (>= (at v i) 1) "Q") (require (< i (len v)) "P"))`,
			in("v", []any{1}, "i", 0), in("v", []any{1}, "i", 1),
			map[string]map[string]any{"Q": in("v", []any{0}, "i", 0), "P": in("v", []any{1}, "i", 1)}},
		{"索引的守衛方向相反", "index_in_bounds", `(transform t (inputs (v (vec (int 0 9) 1 3)) (i (int 0 2))) (outputs (y (int 0 9)))
			(emit y (if (< i (len v)) 0 (at v i))))`,
			in("v", []any{1}, "i", 0), in("v", []any{1}, "i", 1), nil},
		{"同名輸出的向量比較短", "index_in_bounds", `(transform t (inputs (v (vec (int 0 9) 3 3)) (f bool)) (outputs (v (vec (int 0 9) 1 3)))
			(emit v (if f (vec_lit (int 0 9) 7) v)) (ensures (>= (at v 2) 0) "E"))`,
			in("v", []any{1, 2, 3}, "f", false), in("v", []any{1, 2, 3}, "f", true), nil},
		{"迴圈變數和輸入同名", "index_in_bounds", `(rule t (inputs (v (vec (int 0 9) 3 3)) (i (int 0 2)))
			(require (forall_vec i v (<= (at v i) 5)) "Q"))`,
			in("v", []any{1, 2, 0}, "i", 0), in("v", []any{1, 2, 9}, "i", 0),
			map[string]map[string]any{"Q": in("v", []any{1, 9, 0}, "i", 0)}},
		{"內外兩層迴圈變數同名", "index_in_bounds", `(rule t (inputs (v (vec (int 0 9) 1 3)) (w (vec (int 0 9) 1 3)))
			(require (forall_vec k v (let ((j k)) (forall_vec k w (>= (at v (- j k)) 2)))) "Q"))`,
			in("v", []any{5}, "w", []any{5}), in("v", []any{5}, "w", []any{1}),
			map[string]map[string]any{"Q": in("v", []any{1}, "w", []any{1})}},
		{"守衛裡內外兩層迴圈變數同名", "index_in_bounds", `(rule t (inputs (v (vec (int 0 9) 1 3)) (w (vec (int 0 9) 1 3)) (i (int 0 2)))
			(require (forall_vec k v (implies (>= k 5) (forall_vec k w (implies (<= k 4) (>= (at v i) 6))))) "Q"))`,
			in("v", []any{0}, "w", []any{0}, "i", 1), in("v", []any{5}, "w", []any{4}, "i", 1),
			map[string]map[string]any{"Q": in("v", []any{5}, "w", []any{4}, "i", 0)}},
		{"晉升條件沒有任何保證", "epistemic_promotion_proven:verified", `(transform t (inputs (x (int 0 9) (epistemic claim)) (ok bool)) (outputs (y (int 0 9) (epistemic verified)))
			(emit y (promote_verified x ok)))`,
			in("x", 1, "ok", true), in("x", 1, "ok", false), nil},
		{"晉升條件只有一半寫在 require", "epistemic_promotion_proven:verified", `(transform t (inputs (x (int 0 9) (epistemic claim)) (ok bool) (ok2 bool)) (outputs (y (int 0 9) (epistemic verified)))
			(require (or ok ok2) "Q") (emit y (promote_verified x ok)))`,
			in("x", 1, "ok", true, "ok2", false), in("x", 1, "ok", false, "ok2", true),
			map[string]map[string]any{"Q": in("x", 1, "ok", false, "ok2", false)}},
		{"晉升條件少了一項", "epistemic_promotion_proven:verified", `(transform t (inputs (x (int 0 9) (epistemic claim)) (ok bool) (ok2 bool)) (outputs (y (int 0 9) (epistemic verified)))
			(require ok "Q") (emit y (promote_verified x (and ok ok2))))`,
			in("x", 1, "ok", true, "ok2", true), in("x", 1, "ok", true, "ok2", false),
			map[string]map[string]any{"Q": in("x", 1, "ok", false, "ok2", true)}},
		{"後置條件裡的信任度讀到同名輸入", "epistemic_promotion_proven:quorum", `(transform t (inputs (o opinion) (p opinion)) (outputs (o opinion))
			(require (>= (belief o) 700000) "Q") (emit o p) (ensures (>= (promote_quorum 1 o 700000 1000000) 0) "E"))`,
			in("o", opinionInput(800000), "p", opinionInput(800000)), in("o", opinionInput(800000), "p", opinionInput(100000)),
			map[string]map[string]any{"Q": in("o", opinionInput(100000), "p", opinionInput(800000))}},
		{"後置條件裡的不確定度讀到同名輸入", "epistemic_promotion_proven:quorum", `(transform t (inputs (o opinion) (p opinion)) (outputs (o opinion))
			(require (<= (uncertainty o) 100000) "Q") (emit o p) (ensures (>= (promote_quorum 1 o 0 100000) 0) "E"))`,
			in("o", opinionInput(800000), "p", opinionInput(800000)), in("o", opinionInput(800000), "p", unsure),
			map[string]map[string]any{"Q": in("o", unsure, "p", opinionInput(800000))}},
		{"後置條件裡的晉升讀到同名輸入", "epistemic_promotion_proven:verified", `(transform t (inputs (x (int 0 9)) (ok bool)) (outputs (x (int 0 9)) (ok bool))
			(require ok "Q") (emit x x) (emit ok (> x 5)) (ensures (>= (promote_verified x ok) 0) "E"))`,
			in("x", 6, "ok", true), in("x", 1, "ok", true),
			map[string]map[string]any{"Q": in("x", 6, "ok", false)}},
		{"後置條件裡的晉升比較同名輸入", "epistemic_promotion_proven:verified", `(transform t (inputs (k (int 5 9)) (f bool)) (outputs (k (int 0 9)))
			(emit k (if f 0 k)) (ensures (>= (promote_verified 1 (>= k 5)) 0) "E"))`,
			in("k", 6, "f", false), in("k", 6, "f", true), nil},
		{"乘出來的數字超過 int64", "no_int64_overflow", `(transform t (inputs (x (int 0 9000000000000000000))) (outputs (y (int 0 5)))
			(emit y (min (scale_mul x 3 2 round_floor) 5)))`,
			in("x", 1), in("x", int64(9000000000000000000)), nil},
		{"後置條件裡同名輸出乘出來超過 int64", "no_int64_overflow", `(transform t (inputs (x (int 0 9)) (z (int 0 9000000000000000000))) (outputs (x (int 0 9000000000000000000)))
			(emit x z) (ensures (>= (scale_mul x 3 2 round_floor) 0) "E"))`,
			in("x", 1, "z", 1), in("x", 1, "z", int64(9000000000000000000)), nil},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			res := compileForCert(t, `(module "m") `+c.src, "", false)
			kind := "transform"
			run := func(input map[string]any) (bool, []string) {
				r := EvalTransformVM(res.Ast, "t", input)
				return r.Ok, r.Errors
			}
			if len(res.Ast.Rules) > 0 {
				kind = "rule"
				run = func(input map[string]any) (bool, []string) {
					r := EvalRuleVM(res.Ast, "t", input)
					return r.Ok, r.Errors
				}
			}
			if ok, errs := run(c.witness); !ok {
				t.Fatalf("the witness must pass: %v", errs)
			}
			if ok, _ := run(c.breaks); ok {
				t.Fatal("the claim holds for the input that should break it")
			}
			honest := signClaims(t, res, "t", kind, c.witness, c.counterexamples)
			if err := VerifyProofCertificate(honest, res.Ast); err != nil {
				t.Fatalf("the same certificate without the claim: %v", err)
			}
			if err := VerifyProofCertificate(signClaims(t, res, "t", kind, c.witness, c.counterexamples, c.claim), res.Ast); err == nil || !strings.Contains(err.Error(), c.claim) {
				t.Errorf("a certificate with the false claim %q: %v", c.claim, err)
			}
			if err := VerifyProofCertificateWithOptions(honest, res.Ast, strictComplete); err == nil || !strings.Contains(err.Error(), c.claim) {
				t.Errorf("--strict-complete on a unit where %q does not hold: %v", c.claim, err)
			}
		})
	}
}

func opinionInput(belief int64) map[string]any {
	return map[string]any{"b": belief, "d": OpinionScale - belief, "u": int64(0), "a": int64(500000)}
}

func TestClaimsThatNameNothingAreRejected(t *testing.T) {
	res := compileForCert(t, `(module "m")
(transform t (inputs (x (int 0 9))) (outputs (y (int 0 9))) (emit y x) (ensures (<= y 9) "E"))
(protocol p (roles a b) (step s (from a) (to b) (msg PING (int 0 9))))
(world w (epoch 1))`, "", false)
	witness := map[string]any{"x": int64(1)}
	good := signClaims(t, res, "t", "transform", witness, nil, "all_requires_satisfiable", "output_within_bounds:y", "postcondition_proven:E")
	if err := VerifyProofCertificateWithOptions(good, res.Ast, strictComplete); err != nil {
		t.Fatalf("honest certificate: %v", err)
	}
	for _, claim := range []string{
		"everything_is_fine", "", "postcondition_proven:", "postcondition_proven:E_NOT_THERE", "postcondition_proven:E:branch_0", "output_within_bounds:x",
		"output_within_bounds:y:lower", "index_in_bounds", "no_dead_requires", "epistemic_promotion_proven:quorum", "epistemic_promotion_proven:",
	} {
		if err := VerifyProofCertificate(signClaims(t, res, "t", "transform", witness, nil, claim), res.Ast); err == nil {
			t.Errorf("claim %q was accepted", claim)
		}
	}

	certs, err := IssueAllProofCertificates(res.Ast, nil, "")
	if err != nil {
		t.Fatal(err)
	}
	if len(certs) != 2 {
		t.Fatalf("got %d certificates, want one protocol and one world", len(certs))
	}
	for _, c := range certs {
		if err := VerifyProofCertificate(c, res.Ast); err != nil {
			t.Errorf("honest %s certificate: %v", c.Kind, err)
		}
		extra := c
		extra.ProvenProperties = append(slices.Clone(c.ProvenProperties), "deadlock_free")
		extra.Digest, _ = computeProofCertDigest(extra)
		if err := VerifyProofCertificate(extra, res.Ast); err == nil {
			t.Errorf("%s certificate with an extra claim was accepted", c.Kind)
		}
		wrong := c
		wrong.ProvenProperties = slices.Clone(c.ProvenProperties)
		wrong.ProvenProperties[0] += "9"
		wrong.Digest, _ = computeProofCertDigest(wrong)
		if err := VerifyProofCertificate(wrong, res.Ast); err == nil {
			t.Errorf("%s certificate with the wrong value %q was accepted", c.Kind, wrong.ProvenProperties[0])
		}
		borrowed := c
		borrowed.FarkasProofs = good.FarkasProofs
		borrowed.Digest, _ = computeProofCertDigest(borrowed)
		if err := VerifyProofCertificate(borrowed, res.Ast); err == nil {
			t.Errorf("%s certificate with proofs of another unit was accepted", c.Kind)
		}
	}
}

// Z3 看不懂的部分留到執行期才檢查。憑證不可以宣稱已經證明；沒有宣稱時，--strict-complete 和 check --strict 一樣放行。
func TestChecksLeftToRuntimeCannotBeClaimed(t *testing.T) {
	for claim, src := range map[string]string{
		"output_within_bounds:y": `(transform t (inputs (x (str 0 9))) (outputs (y (str 1 9))) (emit y (trim x)))`,
		"no_dead_requires":       `(transform t (inputs (x (str 0 9))) (outputs (y (str 0 9))) (require (= (trim x) "a") "Q") (emit y x))`,
	} {
		res := compileForCert(t, `(module "m") `+src, "", false)
		witness := map[string]any{"x": "a"}
		cex := map[string]map[string]any{}
		if claim == "no_dead_requires" {
			cex["Q"] = map[string]any{"x": "b"}
		}
		if err := VerifyProofCertificate(signClaims(t, res, "t", "transform", witness, cex, claim), res.Ast); err == nil || !strings.Contains(err.Error(), claim) {
			t.Errorf("claim %q: %v", claim, err)
		}
		if err := VerifyProofCertificateWithOptions(signClaims(t, res, "t", "transform", witness, cex), res.Ast, strictComplete); err != nil {
			t.Errorf("--strict-complete without the claim %q: %v", claim, err)
		}
	}
}

// D 已經包含在別的 require 裡，不可能單獨擋下任何輸入。
func TestDeadRequireCannotBeHidden(t *testing.T) {
	for name, c := range map[string]struct {
		src     string
		witness map[string]any
		cex     map[string]map[string]any
	}{
		"反例同時違反兩條": {`(rule t (inputs (x (int 0 100))) (require (<= x 10) "E") (require (<= x 50) "D"))`,
			map[string]any{"x": 1}, map[string]map[string]any{"E": {"x": 20}, "D": {"x": 80}}},
		"另一條的索引超出範圍": {`(rule t (inputs (x (int 0 100)) (v (vec (int 0 9) 1 3)) (i (int 0 2)))
			(require (and (>= (at v i) 0) (<= x 10)) "E") (require (<= x 50) "D"))`,
			map[string]any{"x": 1, "v": []any{1}, "i": 0},
			map[string]map[string]any{"E": {"x": 20, "v": []any{1}, "i": 0}, "D": {"x": 80, "v": []any{1}, "i": 2}}},
		"另一條的晉升條件不成立": {`(rule t (inputs (x (int 0 100)) (y (int 0 9) (epistemic claim)) (ok bool) (v (vec (int 0 9) 1 3)))
			(require (and (>= (promote_verified y ok) 0) ok (<= x 10)) "E") (require (and (<= x 50) (>= (at v 0) 0)) "D"))`,
			map[string]any{"x": 1, "y": 1, "ok": true, "v": []any{1}},
			map[string]map[string]any{"E": {"x": 20, "y": 1, "ok": true, "v": []any{1}}, "D": {"x": 80, "y": 1, "ok": false, "v": []any{1}}}},
	} {
		t.Run(name, func(t *testing.T) {
			res := compileForCert(t, `(module "m") `+c.src, "", false)
			err := VerifyProofCertificate(signClaims(t, res, "t", "rule", c.witness, c.cex, "all_requires_satisfiable", "no_dead_requires"), res.Ast)
			if err == nil || !strings.Contains(err.Error(), "no_dead_requires") {
				t.Errorf("a rule with a dead require was certified without dead requires: %v", err)
			}
			unclaimed := signClaims(t, res, "t", "rule", c.witness, c.cex, "all_requires_satisfiable")
			if err := VerifyProofCertificate(unclaimed, res.Ast); err != nil {
				t.Errorf("the same certificate without the claim: %v", err)
			}
			if err := VerifyProofCertificateWithOptions(unclaimed, res.Ast, strictComplete); err == nil || !strings.Contains(err.Error(), "no_dead_requires") {
				t.Errorf("--strict-complete on a rule with a dead require: %v", err)
			}
		})
	}
}

// 修正不可以讓正確的規格少拿到證明：以下每一項 Z3 證明的性質都要能寫進憑證，並通過 --strict-complete。
func TestProvableClaimsAreCertified(t *testing.T) {
	if !defaultZ3Pool.Available() {
		t.Skip("z3 not available")
	}
	for name, src := range map[string]string{
		"索引由 require 保證": `(rule t (inputs (v (vec (int 0 9) 1 3)) (i (int 0 2)))
			(require (< i (len v)) "P") (require (>= (at v i) 2) "Q"))`,
		"索引由同一條 require 的前半保證": `(rule t (inputs (v (vec (int 0 9) 1 3)) (i (int -5 5)))
			(require (and (>= i 0) (< i (len v)) (>= (at v i) 2)) "P"))`,
		"索引由 if 保證": `(transform t (inputs (v (vec (int 0 9) 1 3)) (i (int 0 5))) (outputs (y (int 0 9)))
			(emit y (if (>= i (len v)) 0 (at v i))))`,
		"常數索引": `(transform t (inputs (v (vec (int 0 9) 2 3))) (outputs (y (int 0 9)))
			(emit y (at v 1)))`,
		"晉升條件就是 require": `(transform t (inputs (x (int 0 9) (epistemic claim)) (ok bool)) (outputs (y (int 0 9) (epistemic verified)))
			(require ok "Q") (emit y (promote_verified x ok)))`,
		"晉升條件是 require 的一部分": `(transform t (inputs (x (int 0 9) (epistemic claim)) (ok bool) (s (enum "A" "B"))) (outputs (y (int 0 9) (epistemic verified)))
			(require (and ok (= s "A")) "Q") (emit y (promote_verified x (= s "A"))))`,
		"錯誤碼和直譯器的錯誤同名": `(rule t (inputs (v (vec (int 0 9) 1 3)) (i (int 0 2)))
			(require (< i (len v)) "E_INDEX_OUT_OF_BOUNDS: i") (require (>= (at v i) 2) "Q"))`,
		"乘法靠 require 才不會超過 int64": `(transform t (inputs (x (int 0 9000000000000000000))) (outputs (y (int 0 1500000)))
			(require (<= x 1000000) "Q") (emit y (scale_mul x 3 2 round_floor)))`,
		"用 if 計算的輸出範圍": `(transform t (inputs (x (int 0 9)) (f bool)) (outputs (y (int 5 50)))
			(emit y (if f 50 (if (<= x 5) (+ x 5) x))))`,
		"從輸入範圍就看得出來的輸出範圍": `(transform t
			(inputs (hourly (decimal 183.00 2000.00 2)) (hours (int 0 80)) (amount (decimal 0.01 100000.00 2)))
			(outputs (base (decimal 0.00 80000.00 2)) (extra (decimal 0.00 120000.00 2)) (fee (decimal 10.00 500.00 2)))
			(emit base (mul_bounded hourly (min hours 40)))
			(emit extra (let ((over (max (- hours 40) 0))) (scale_mul (mul_bounded hourly over) 3 2 round_half_even)))
			(emit fee (max 10.00 (min 500.00 (scale_mul amount 35 1000 round_half_even)))))`,
		"原樣輸出同名欄位": `(type R (record (v (int 0 9)) (w (int 0 20))))
			(transform t (inputs (r R) (s (str 0 9)) (o opinion) (x (int 0 9))) (outputs (r R) (s (str 0 9)) (o opinion) (x (int 0 9)))
			(require (<= (get r v) (get r w)) "A") (require (>= (len s) 3) "B") (require (>= (belief o) 600000) "C") (require (<= x 5) "D")
			(emit r r) (emit s s) (emit o o) (emit x x)
			(ensures (<= (get r v) (get r w)) "E1") (ensures (>= (len s) 3) "E2") (ensures (>= (belief o) 600000) "E3") (ensures (<= x 5) "E4"))`,
	} {
		t.Run(name, func(t *testing.T) {
			res := compileForCert(t, `(module "m") `+src, "", true)
			certs, notCertified, err := IssueCheckedProofCertificates(res.Ast, res.Proofs, "")
			if err != nil {
				t.Fatal(err)
			}
			if len(notCertified) > 0 {
				t.Errorf("not certified: %+v", notCertified)
			}
			for _, c := range certs {
				if err := VerifyProofCertificateWithOptions(c, res.Ast, strictComplete); err != nil {
					t.Errorf("--strict-complete: %v", err)
				}
			}
		})
	}
}

// 檢查程式算出的上下限，要和直譯器實際算出的最小值、最大值完全相同。
func TestOutputRangesMatchTheInterpreter(t *testing.T) {
	r := rand.New(rand.NewSource(20261229))
	var sample func(ty RType) any // 數字多半落在型別的上下限，才容易碰到算式的最小與最大值
	sample = func(ty RType) any {
		number := func(lo, hi int64) int64 {
			return []int64{lo, lo, hi, hi, lo + r.Int63n(hi-lo+1)}[r.Intn(5)]
		}
		switch ty.Kind {
		case TyInt:
			return number(ty.Min, ty.Max)
		case TyDecimal:
			return float64(number(ty.Min, ty.Max)) / math.Pow10(ty.Scale)
		case TyBool:
			return r.Intn(2) == 0
		case TyDate:
			return []string{"0001-01-01", "9999-12-31"}[r.Intn(2)]
		case TyOpinion:
			o := map[string]any{"b": int64(0), "d": int64(0), "u": int64(0), "a": number(0, OpinionScale)}
			o[[]string{"b", "d", "u"}[r.Intn(3)]] = OpinionScale
			return o
		case TyVec:
			vec := make([]any, number(ty.Min, ty.Max))
			for i := range vec {
				vec[i] = sample(*ty.Elem)
			}
			return vec
		}
		rec := map[string]any{}
		for _, f := range ty.Fields {
			rec[f.Name] = sample(f.Ty)
		}
		return rec
	}
	for _, emit := range []string{
		"a", "(+ a b 1)", "(- a b)", "(min a 5)", "(max a 5)", "(min a b)", "(max a b)",
		"(abs a)", "(abs (- a 5))", "(abs (- b 25))", "(abs (+ b 2))",
		"(mul_bounded a b)", "(mul_bounded (- a 10) (- b 30))", "(mul_bounded (- a 10) b)",
		"(scale_mul (min a 7) 3 2 round_floor)", "(scale_mul (min a 7) 3 2 round_ceil)", "(scale_mul (min a 7) 3 2 round_half_even)", "(scale_mul a -1 2 round_floor)",
		"(if f (min a 5) (max b 3))", "(let ((k (if f a 12))) (+ k 1))", "(let ((a (+ b 1))) (max a 3))", "(let ((k (max a 2))) (let ((a (min b 4))) (+ k a)))", "(let ((k (min b 4))) (+ (let ((k (+ b 10))) k) k))",
		"(vec_sum v)", "(vec_sum u)", "(len u)", "(at u 1)", "(vec_map_sum w x)", "(vec_map_sum w y)", "(get p y)", "(promote_verified (min a 5) f)",
		"(belief o)", "(disbelief o)", "(uncertainty o)", "(expected_prob o)", "(date_diff d d2)",
		"(+ m 0.25)", "(if f (min m 0.50) 1.25)", "(scale_mul m 5 100 round_half_even)", "(mul_bounded m b)",
	} {
		ty, src := "(int -4000000 4000000)", "(max -4000000 (min 4000000 "+emit+"))" // 包一層後線性證明用不上，一定要算上下限
		if strings.Contains(emit, " m ") {
			ty, src = "(decimal -40000.00 40000.00 2)", "(max -40000.00 (min 40000.00 "+emit+"))"
		}
		res := compileForCert(t, `(module "m") (type P (record (x (int 0 9)) (y (int -9 9))))
			(transform t (inputs (a (int -3 9)) (b (int 0 20)) (f bool) (v (vec (int -3 6) 0 3)) (u (vec (int 2 5) 2 3)) (w (vec P 0 2)) (p P) (o opinion) (d date) (d2 date) (m (decimal -1.50 9.75 2)))
			(outputs (y `+ty+`)) (emit y `+src+`))`, "", false)
		tr := &res.Ast.Transforms[0]
		lo, hi := int64(math.MaxInt64), int64(math.MinInt64)
		for range 2000 {
			env, errs := validateInputsVM(tr.ResolvedInputs, sample(RType{Kind: TyRecord, Fields: tr.ResolvedInputs}).(map[string]any))
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			if val, err := evalExprVM(tr.Emits[0].Expr, env); err == nil { // 晉升條件不成立時沒有值
				lo, hi = min(lo, val.(int64)), max(hi, val.(int64))
			}
		}
		proven := func(lo, hi int64) bool {
			tr.ResolvedOutputs[0].Ty.Min, tr.ResolvedOutputs[0].Ty.Max = lo, hi
			return reproveUnit(res.Ast, "t").proven["output_within_bounds:y"]
		}
		if !proven(lo, hi) {
			t.Errorf("%s is always within %d..%d, but that is not proven", emit, lo, hi)
		}
		if proven(lo+1, hi) || proven(lo, hi-1) {
			t.Errorf("%s reaches both %d and %d, but a smaller range is proven", emit, lo, hi)
		}
	}
}

// 前置條件自相矛盾時沒有任何合法輸入，其他性質都不必再證明；檢查程式必須說出原因。
func TestContradictoryRequiresAreNotSatisfiable(t *testing.T) {
	res := compileForCert(t, `(module "m") (rule t (inputs (x (int 0 9)) (y (int 0 9))) (require (>= (+ x y) 12) "E") (require (<= (+ x y) 8) "F"))`, "", false)
	claims := reproveUnit(res.Ast, "t")
	if got := claims.unproven(); !slices.Equal(got, []string{"all_requires_satisfiable"}) {
		t.Errorf("unproven = %v, want only all_requires_satisfiable", got)
	}
}
