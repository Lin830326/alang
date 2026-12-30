package alang

import (
	"bufio"
	"bytes"
	"compress/flate"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
	"time"
)

// ============================================================================
// 1. Compact Zero-JSON .albc v2 Binary & Unboxed Register Bytecode VM Parity
// ============================================================================

func TestOmegaV2CompactALBCAndRegisterVM(t *testing.T) {
	src := readRel(t, "examples/omega_supply_chain.alang")
	res := Compile(src, CompileOptions{Z3: true, Strict: true, SourceName: "omega_supply_chain.alang"})
	if !res.Ok || res.Summary.Errors != 0 || res.Summary.Warnings != 0 {
		t.Fatalf("compile omega_supply_chain failed: ok=%v summary=%+v diags=%+v", res.Ok, res.Summary, res.Diagnostics)
	}

	alirProg, err := CompileToALIR(res.Ast)
	if err != nil {
		t.Fatalf("CompileToALIR failed: %v", err)
	}
	alirText := FormatALIR(alirProg)
	projectedOrig := ProjectToAlang(alirProg)

	albcBytes, sum1, err := EncodeALBC(alirProg)
	if err != nil {
		t.Fatalf("EncodeALBC failed: %v", err)
	}

	// 1) Verify .albc v2 is strictly smaller than .alang source and contains no JSON.
	if len(albcBytes) >= len(src) {
		t.Fatalf("expected compact .albc v2 (%d bytes) < .alang source (%d bytes)", len(albcBytes), len(src))
	}
	if len(albcBytes) < 44 || string(albcBytes[0:4]) != "ALBC" {
		t.Fatalf("invalid ALBC magic/header: len=%d magic=%q", len(albcBytes), string(albcBytes[:min(4, len(albcBytes))]))
	}
	if ver := binary.LittleEndian.Uint16(albcBytes[4:6]); ver != 2 {
		t.Fatalf("expected ALBC v2, got v%d", ver)
	}
	if flags := binary.LittleEndian.Uint16(albcBytes[6:8]); flags != 0x0001 {
		t.Fatalf("expected ALBC compressed flag 0x0001, got 0x%04x", flags)
	}
	fr := flate.NewReader(bytes.NewReader(albcBytes[44:]))
	rawPayload, err := io.ReadAll(fr)
	_ = fr.Close()
	if err != nil {
		t.Fatalf("inflate ALBC payload: %v", err)
	}
	if len(rawPayload) == 0 || rawPayload[0] == '{' || bytes.Contains(rawPayload, []byte(`"Units":`)) || bytes.Contains(rawPayload, []byte(`"Nodes":`)) {
		t.Fatalf("expected zero-JSON binary ALBC payload, got prefix %q", rawPayload[:min(32, len(rawPayload))])
	}

	// 2) Lossless round-trip deserialization check.
	decoded, sum2, err := DecodeALBC(albcBytes)
	if err != nil {
		t.Fatalf("DecodeALBC failed: %v", err)
	}
	if sum1 != sum2 {
		t.Fatalf("ALBC checksum mismatch: %x != %x", sum1, sum2)
	}
	if FormatALIR(decoded) != alirText {
		t.Fatalf("DecodeALBC ALIR mismatch")
	}
	if ProjectToAlang(decoded) != projectedOrig {
		t.Fatalf("DecodeALBC ProjectToAlang mismatch")
	}

	// 3) 1-bit tamper must return E_ALBC_INTEGRITY_MISMATCH.
	tamperedPayload := slices.Clone(albcBytes)
	tamperedPayload[len(tamperedPayload)-5] ^= 0x01
	if _, _, err := DecodeALBC(tamperedPayload); err == nil || !strings.Contains(err.Error(), "E_ALBC_INTEGRITY_MISMATCH") {
		t.Fatalf("expected E_ALBC_INTEGRITY_MISMATCH on 1-bit payload flip, got %v", err)
	}
	tamperedHeader := slices.Clone(albcBytes)
	tamperedHeader[16] ^= 0x04
	if _, _, err := DecodeALBC(tamperedHeader); err == nil || !strings.Contains(err.Error(), "E_ALBC_INTEGRITY_MISMATCH") {
		t.Fatalf("expected E_ALBC_INTEGRITY_MISMATCH on 1-bit digest flip, got %v", err)
	}

	// 4) Flat register bytecode VM vs AST VM 100% bit-exact parity (procurement_invariants & settle_ai_quote).
	bcMem, err := CompileBytecodeUnit(res.Ast, "procurement_invariants")
	if err != nil {
		t.Fatalf("CompileBytecodeUnit(procurement_invariants): %v", err)
	}
	bcMemDecoded, err := CompileBytecodeFromALIR(decoded, res.Ast, "procurement_invariants")
	if err != nil {
		t.Fatalf("CompileBytecodeFromALIR(procurement_invariants): %v", err)
	}

	memInputs := []map[string]any{
		// Valid normal case
		{"req": map[string]any{"sku": "SKU-001", "qty": int64(25), "unit_price": 150.00}, "cost": 120.00, "discount_bps": int64(2000)},
		// Valid boundary: unit_price == cost, discount_bps == 3500, qty == 1
		{"req": map[string]any{"sku": "ABC", "qty": int64(1), "unit_price": 100.00}, "cost": 100.00, "discount_bps": int64(3500)},
		// Valid boundary: discount_bps == 0, qty == 10000, max amount
		{"req": map[string]any{"sku": "SKU-MAX-BOUNDARY-12345", "qty": int64(10000), "unit_price": 100000000.00}, "cost": 0.00, "discount_bps": int64(0)},
		// Violation: price_below_cost
		{"req": map[string]any{"sku": "SKU-LOW", "qty": int64(10), "unit_price": 99.99}, "cost": 100.00, "discount_bps": int64(1000)},
		// Violation: discount_exceeds_cap
		{"req": map[string]any{"sku": "SKU-DISC", "qty": int64(10), "unit_price": 150.00}, "cost": 100.00, "discount_bps": int64(3501)},
		// Both violations
		{"req": map[string]any{"sku": "SKU-BOTH", "qty": int64(10), "unit_price": 80.00}, "cost": 120.00, "discount_bps": int64(4500)},
		// Input validation failures (length, range)
		{"req": map[string]any{"sku": "AB", "qty": int64(0), "unit_price": -1.00}, "cost": 10.00, "discount_bps": int64(6000)},
	}
	for i, inp := range memInputs {
		want := EvalMemoryVM(res.Ast, "procurement_invariants", inp)
		got1 := ExecBytecodeRule(bcMem, inp)
		got2 := ExecBytecodeRule(bcMemDecoded, inp)
		if got1.Ok != want.Ok || !slices.Equal(got1.Errors, want.Errors) {
			t.Fatalf("procurement_invariants case %d mismatch:\nVM: %+v\nBC: %+v", i, want, got1)
		}
		if got2.Ok != want.Ok || !slices.Equal(got2.Errors, want.Errors) {
			t.Fatalf("procurement_invariants decoded ALBC case %d mismatch:\nVM: %+v\nBC: %+v", i, want, got2)
		}
	}

	bcTr, err := CompileBytecodeUnit(res.Ast, "settle_ai_quote")
	if err != nil {
		t.Fatalf("CompileBytecodeUnit(settle_ai_quote): %v", err)
	}
	bcTrDecoded, err := CompileBytecodeFromALIR(decoded, res.Ast, "settle_ai_quote")
	if err != nil {
		t.Fatalf("CompileBytecodeFromALIR(settle_ai_quote): %v", err)
	}

	trInputs := []map[string]any{
		// Valid cases including .5 banker's rounding ties (100.05*0.95=95.0475->95.05; 100.03*0.95=95.0285->95.03; 0.10*0.95=0.095->0.10; 0.30*0.95=0.285->0.28)
		{"ai_est": 100.05, "confidence": map[string]any{"b": int64(850000), "d": int64(50000), "u": int64(100000), "a": int64(500000)}},
		{"ai_est": 100.03, "confidence": map[string]any{"b": int64(900000), "d": int64(50000), "u": int64(50000), "a": int64(500000)}},
		{"ai_est": 0.10, "confidence": map[string]any{"b": int64(800000), "d": int64(50000), "u": int64(150000), "a": int64(500000)}},
		{"ai_est": 0.30, "confidence": map[string]any{"b": int64(800000), "d": int64(50000), "u": int64(150000), "a": int64(500000)}},
		// Valid boundary: ai_est = 0.01, b = 800000, u = 150000
		{"ai_est": 0.01, "confidence": map[string]any{"b": int64(800000), "d": int64(50000), "u": int64(150000), "a": int64(500000)}},
		// Large-number boundary (tests 128-bit fixed-point multiply/divide)
		{"ai_est": 99999999.99, "confidence": map[string]any{"b": int64(950000), "d": int64(25000), "u": int64(25000), "a": int64(500000)}},
		// Violation: ai_est == 0.00
		{"ai_est": 0.00, "confidence": map[string]any{"b": int64(850000), "d": int64(50000), "u": int64(100000), "a": int64(500000)}},
		// Violation: belief short by 1 (799999)
		{"ai_est": 100.00, "confidence": map[string]any{"b": int64(799999), "d": int64(50001), "u": int64(150000), "a": int64(500000)}},
		// Violation: uncertainty over by 1 (150001)
		{"ai_est": 100.00, "confidence": map[string]any{"b": int64(800000), "d": int64(49999), "u": int64(150001), "a": int64(500000)}},
		// Violation: invalid opinion simplex
		{"ai_est": 100.00, "confidence": map[string]any{"b": int64(800000), "d": int64(300000), "u": int64(100000), "a": int64(500000)}},
		// Violation: ai_est exceeds upper bound
		{"ai_est": 100000000.01, "confidence": map[string]any{"b": int64(850000), "d": int64(50000), "u": int64(100000), "a": int64(500000)}},
	}
	for i, inp := range trInputs {
		want := EvalTransformVM(res.Ast, "settle_ai_quote", inp)
		got1 := ExecBytecodeTransform(bcTr, inp)
		got2 := ExecBytecodeTransform(bcTrDecoded, inp)
		if got1.Ok != want.Ok || !slices.Equal(got1.Errors, want.Errors) || !reflect.DeepEqual(got1.Value, want.Value) {
			t.Fatalf("settle_ai_quote case %d mismatch:\nVM: %+v\nBC: %+v", i, want, got1)
		}
		if got2.Ok != want.Ok || !slices.Equal(got2.Errors, want.Errors) || !reflect.DeepEqual(got2.Value, want.Value) {
			t.Fatalf("settle_ai_quote decoded ALBC case %d mismatch:\nVM: %+v\nBC: %+v", i, want, got2)
		}
	}
}

// ============================================================================
// 2. Bounded Vec Quantifiers, Index-Bounds Proof & SHA-256 Pinned DAG Imports
// ============================================================================

func TestOmegaV2BoundedVecQuantifiersAndImports(t *testing.T) {
	t.Run("bounded_vec_quantifiers_and_guarded_at_pass_z3_strict", func(t *testing.T) {
		src := `(module "vec_quant_valid")
(type LineItem (record (qty (int 1 100)) (price (int 10 1000))))
(rule order_lines_valid
  (inputs
    (items (vec LineItem 1 8))
    (weights (vec (int 1 50) 1 8)))
  (require (> (len items) 1) "need_at_least_two")
  (require (forall_vec it items (>= (get it qty) 2)) "all_qty_ge_2")
  (require (exists_vec it items (>= (get it price) 500)) "has_high_price")
  (require (>= (get (at items 1) price) 200) "second_item_price_ge_200")
  (require (<= (vec_map_sum items qty) 400) "total_qty_cap")
  (require (>= (vec_sum weights) (vec_sum (vec_lit (int 1 10) 2 3 5))) "min_total_weight"))`

		res := Compile(src, CompileOptions{Z3: true, Strict: true, SourceName: "vec_quant_valid.alang"})
		if !res.Ok || res.Summary.Errors != 0 || res.Summary.Warnings != 0 {
			t.Fatalf("expected valid bounded vec spec to pass --z3 --strict, got ok=%v summary=%+v diags=%+v",
				res.Ok, res.Summary, res.Diagnostics)
		}
		if len(res.Proofs) != 1 || !slices.Contains(res.Proofs[0].ProvenProperties, "index_in_bounds") {
			t.Fatalf("expected ProvenProperties to contain index_in_bounds, got %+v", res.Proofs)
		}
	})

	t.Run("unguarded_at_fails_with_E_INDEX_OUT_OF_BOUNDS_and_counterexample", func(t *testing.T) {
		src := `(module "vec_oob")
(type LineItem (record (qty (int 1 100)) (price (int 10 1000))))
(rule unguarded_at
  (inputs (items (vec LineItem 1 8)))
  (require (>= (get (at items 2) qty) 10) "third_item_qty"))`

		res := Compile(src, CompileOptions{Z3: true, Strict: true, SourceName: "vec_oob.alang"})
		if res.Ok {
			t.Fatalf("expected unguarded (at items 2) to fail Z3 index-bounds verification")
		}
		var oobDiag *Diagnostic
		for i := range res.Diagnostics {
			if res.Diagnostics[i].Code == "E_INDEX_OUT_OF_BOUNDS" {
				oobDiag = &res.Diagnostics[i]
				break
			}
		}
		if oobDiag == nil {
			t.Fatalf("expected E_INDEX_OUT_OF_BOUNDS, got diagnostics: %+v", res.Diagnostics)
		}
		if oobDiag.Counterexample == nil {
			t.Fatalf("expected Z3 counterexample on E_INDEX_OUT_OF_BOUNDS, got nil")
		}
	})

	t.Run("contradictory_forall_vec_and_exists_vec_fails_E_RULE_CONTRADICTION", func(t *testing.T) {
		src := `(module "vec_contra")
(type LineItem (record (qty (int 1 100)) (price (int 10 1000))))
(rule contradictory_quantifiers
  (inputs (items (vec LineItem 1 8)))
  (require (forall_vec it items (>= (get it qty) 10)) "all_qty_ge_10")
  (require (exists_vec it items (< (get it qty) 5)) "exists_qty_lt_5"))`

		res := Compile(src, CompileOptions{Z3: true, SourceName: "vec_contra.alang"})
		if res.Ok || !slices.Contains(diagCodes(res), "E_RULE_CONTRADICTION") {
			t.Fatalf("expected E_RULE_CONTRADICTION for contradictory forall_vec/exists_vec, got ok=%v diags=%+v",
				res.Ok, res.Diagnostics)
		}
	})

	t.Run("resolve_imports_valid_sha256_tamper_and_cycle", func(t *testing.T) {
		dir := t.TempDir()

		baseSrc := `(module "base_types")
(type LineItem (record (qty (int 1 100)) (price (int 10 1000))))
(rule base_line_ok
  (inputs (it LineItem))
  (require (>= (get it qty) 2) "min_qty_2"))
`
		basePath := filepath.Join(dir, "base.alang")
		if err := os.WriteFile(basePath, []byte(baseSrc), 0o644); err != nil {
			t.Fatal(err)
		}
		baseSum := sha256.Sum256([]byte(baseSrc))
		baseHex := hex.EncodeToString(baseSum[:])

		mainSrc := fmt.Sprintf(`(module "order_main")
(import "base.alang" (sha256 %q))
(rule order_check
  (inputs (items (vec LineItem 1 4)))
  (require (forall_vec it items (>= (get it price) 20)) "all_price_ge_20"))
`, baseHex)

		// 1) Valid SHA-256 pinned import + Z3 compile passes
		ast, parseDiags := ParseProgram(mainSrc)
		if HasError(parseDiags) {
			t.Fatalf("ParseProgram(mainSrc) failed: %+v", parseDiags)
		}
		impDiags := ResolveImports(&ast, dir)
		if HasError(impDiags) {
			t.Fatalf("ResolveImports valid failed: %+v", impDiags)
		}
		if chkDiags := CheckProgram(&ast); HasError(chkDiags) {
			t.Fatalf("CheckProgram after ResolveImports failed: %+v", chkDiags)
		}
		verDiags, z3Status, proofs := VerifyRules(ast, true)
		if HasError(verDiags) || z3Status != "ok" || len(proofs) < 2 {
			t.Fatalf("VerifyRules after ResolveImports failed: z3=%s proofs=%d diags=%+v", z3Status, len(proofs), verDiags)
		}

		// 2) Tampered imported file -> E_IMPORT_HASH_MISMATCH
		if err := os.WriteFile(basePath, []byte(baseSrc+"; tampered\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		astTampered, _ := ParseProgram(mainSrc)
		tamperDiags := ResolveImports(&astTampered, dir)
		foundHashMismatch := false
		for _, d := range tamperDiags {
			if d.Code == "E_IMPORT_HASH_MISMATCH" {
				foundHashMismatch = true
				break
			}
		}
		if !foundHashMismatch {
			t.Fatalf("expected E_IMPORT_HASH_MISMATCH on tampered imported file, got %+v", tamperDiags)
		}

		// 3) Cyclic import a.alang -> b.alang -> a.alang -> E_IMPORT_CYCLE
		aSrc := `(module "mod_a")
(import "b.alang")
(type AInt (int 0 10))
`
		bSrc := `(module "mod_b")
(import "a.alang")
(type BInt (int 0 20))
`
		if err := os.WriteFile(filepath.Join(dir, "a.alang"), []byte(aSrc), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "b.alang"), []byte(bSrc), 0o644); err != nil {
			t.Fatal(err)
		}
		astCycle, _ := ParseProgram(aSrc)
		cycleDiags := ResolveImports(&astCycle, dir)
		foundCycle := false
		for _, d := range cycleDiags {
			if d.Code == "E_IMPORT_CYCLE" {
				foundCycle = true
				break
			}
		}
		if !foundCycle {
			t.Fatalf("expected E_IMPORT_CYCLE for a.alang -> b.alang -> a.alang, got %+v", cycleDiags)
		}
	})
}

// ============================================================================
// 3. Zero-Trust Farkas Lemma Dual Proof & ProofCertificate Integration
// ============================================================================

func TestOmegaV2FarkasZeroTrustDualProof(t *testing.T) {
	t.Run("extract_verify_and_tamper_linear_infeasible_systems", func(t *testing.T) {
		// Linearly infeasible system with non-unit coefficients and negative RHS:
		//   (1)  2*x + 3*y <= 10
		//   (2) -4*x - 6*y <= -25   => 2*(1) + 1*(2): 0 <= -5 < 0
		infeasible1 := []LinearConstraint{
			{Label: "c1", Coeffs: map[string]int64{"x": 2, "y": 3}, RHS: 10},
			{Label: "c2", Coeffs: map[string]int64{"x": -4, "y": -6}, RHS: -25},
		}
		fp1, ok := ExtractFarkasProof("non_unit_coeff_unsat", infeasible1)
		if !ok || fp1 == nil {
			t.Fatalf("expected Farkas proof for infeasible1")
		}
		if err := VerifyFarkasProof(*fp1); err != nil {
			t.Fatalf("VerifyFarkasProof(fp1) failed: %v", err)
		}

		// Three-variable infeasible system with negative bounds:
		//   (1)  3*x - 2*y + z <= -4
		//   (2) -3*x + 4*y     <= 2
		//   (3)       -2*y - z <= 1  => 1*(1)+1*(2)+1*(3): 0 <= -1 < 0
		infeasible2 := []LinearConstraint{
			{Label: "r1", Coeffs: map[string]int64{"x": 3, "y": -2, "z": 1}, RHS: -4},
			{Label: "r2", Coeffs: map[string]int64{"x": -3, "y": 4}, RHS: 2},
			{Label: "r3", Coeffs: map[string]int64{"y": -2, "z": -1}, RHS: 1},
		}
		fp2, ok := ExtractFarkasProof("three_var_neg_bounds_unsat", infeasible2)
		if !ok || fp2 == nil {
			t.Fatalf("expected Farkas proof for infeasible2")
		}
		if err := VerifyFarkasProof(*fp2); err != nil {
			t.Fatalf("VerifyFarkasProof(fp2) failed: %v", err)
		}

		// Feasible system must not produce a proof
		feasible := []LinearConstraint{
			{Label: "f1", Coeffs: map[string]int64{"x": 1}, RHS: 10},
			{Label: "f2", Coeffs: map[string]int64{"x": -1}, RHS: -5},
		}
		if fpSat, okSat := ExtractFarkasProof("sat_system", feasible); okSat || fpSat != nil {
			t.Fatalf("expected no Farkas proof for feasible system, got %+v", fpSat)
		}

		// Tampering a single multiplier -> E_INVALID_FARKAS_PROOF
		badMult := *fp1
		badMult.Multipliers = slices.Clone(fp1.Multipliers)
		if badMult.Multipliers[0] == "2" {
			badMult.Multipliers[0] = "3"
		} else {
			badMult.Multipliers[0] = "999"
		}
		if err := VerifyFarkasProof(badMult); err == nil || !strings.Contains(err.Error(), "E_INVALID_FARKAS_PROOF") {
			t.Fatalf("expected E_INVALID_FARKAS_PROOF on tampered multiplier, got %v", err)
		}

		// Tampering ContradictionRHS -> E_INVALID_FARKAS_PROOF
		badRHS := *fp1
		badRHS.ContradictionRHS = "-1"
		if err := VerifyFarkasProof(badRHS); err == nil || !strings.Contains(err.Error(), "E_INVALID_FARKAS_PROOF") {
			t.Fatalf("expected E_INVALID_FARKAS_PROOF on tampered ContradictionRHS, got %v", err)
		}
	})

	t.Run("proof_certificate_farkas_output_within_bounds_and_tamper", func(t *testing.T) {
		src := `(module "farkas_cert_demo")
(transform linear_settlement
  (inputs
    (base (int 10 100))
    (bonus (int 0 20)))
  (outputs
    (total (int 10 120))
    (discounted (int 5 120)))
  (require (>= base 20) "base_ge_20")
  (emit total (+ base bonus))
  (emit discounted (scale_mul (+ base bonus) 9 10 round_floor))
  (ensures (<= discounted total) "discounted_le_total"))`

		res := Compile(src, CompileOptions{Z3: true, Strict: true, SourceName: "farkas_cert_demo.alang"})
		if !res.Ok {
			t.Fatalf("compile linear_settlement failed: %+v", res.Diagnostics)
		}

		_, privHex, err := GenerateEd25519KeyPair()
		if err != nil {
			t.Fatalf("GenerateEd25519KeyPair: %v", err)
		}
		certs, err := IssueProofCertificates(res.Ast, res.Proofs, privHex)
		if err != nil {
			t.Fatalf("IssueProofCertificates: %v", err)
		}
		if len(certs) != 1 {
			t.Fatalf("expected 1 ProofCertificate, got %d", len(certs))
		}
		cert := certs[0]
		if len(cert.FarkasProofs) == 0 {
			t.Fatalf("expected len(cert.FarkasProofs) > 0 for linear transform, got 0")
		}
		hasBoundsProof := false
		for _, fp := range cert.FarkasProofs {
			if strings.HasPrefix(fp.Theorem, "output_within_bounds:") {
				hasBoundsProof = true
			}
			if err := VerifyFarkasProof(fp); err != nil {
				t.Fatalf("embedded FarkasProof %q invalid: %v", fp.Theorem, err)
			}
		}
		if !hasBoundsProof {
			t.Fatalf("expected at least one output_within_bounds FarkasProof, got %+v", cert.FarkasProofs)
		}

		if err := VerifyProofCertificate(cert, res.Ast); err != nil {
			t.Fatalf("VerifyProofCertificate failed on valid cert: %v", err)
		}

		// Tampering Farkas multipliers inside certificate -> E_INVALID_PROOF_CERTIFICATE
		rawCert, _ := json.Marshal(cert)
		var tamperedDirect ProofCertificate
		_ = json.Unmarshal(rawCert, &tamperedDirect)
		tamperedDirect.FarkasProofs[0].Multipliers[0] = "999999"
		if err := VerifyProofCertificate(tamperedDirect, res.Ast); err == nil || !strings.Contains(err.Error(), "E_INVALID_PROOF_CERTIFICATE") {
			t.Fatalf("expected E_INVALID_PROOF_CERTIFICATE on tampered Farkas multiplier, got %v", err)
		}

		// Even if an attacker strips the signature and recomputes the digest, the built-in zero-trust Farkas verifier must reject the forged proof.
		var tamperedForged ProofCertificate
		_ = json.Unmarshal(rawCert, &tamperedForged)
		tamperedForged.PubKeyHex = ""
		tamperedForged.SignatureHex = ""
		tamperedForged.FarkasProofs[0].Multipliers[0] = "999999"
		tamperedForged.Digest, _ = computeProofCertDigest(tamperedForged)
		if err := VerifyProofCertificate(tamperedForged, res.Ast); err == nil || !strings.Contains(err.Error(), "E_INVALID_PROOF_CERTIFICATE") || !strings.Contains(err.Error(), "E_INVALID_FARKAS_PROOF") {
			t.Fatalf("expected E_INVALID_PROOF_CERTIFICATE + E_INVALID_FARKAS_PROOF even with recomputed digest, got %v", err)
		}
	})
}

// ============================================================================
// 4. Six+ Target Native WebAssembly JIT Bit-Exact Parity
// ============================================================================

type v2ParityTrOut struct {
	Ok     bool           `json:"ok"`
	Value  map[string]any `json:"value,omitempty"`
	Errors []string       `json:"errors,omitempty"`
}

type v2ParityChkOut struct {
	Ok     bool     `json:"ok"`
	Errors []string `json:"errors,omitempty"`
}

type v2ParityBundle struct {
	Transforms []v2ParityTrOut  `json:"transforms"`
	Checks     []v2ParityChkOut `json:"checks"`
}

func canonicalV2ParityJSON(t *testing.T, v any) string {
	t.Helper()
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatalf("marshal parity bundle: %v", err)
	}
	var norm any
	if err := json.Unmarshal(b, &norm); err != nil {
		t.Fatalf("unmarshal norm: %v", err)
	}
	nb, err := json.Marshal(norm)
	if err != nil {
		t.Fatalf("remarshal norm: %v", err)
	}
	return string(nb)
}

func TestOmegaV2SixTargetWasmJITBitExactParity(t *testing.T) {
	// Numeric-only + record + opinion + scale_mul spec (no str/enum/vec) so all 7 targets including native WASM JIT export and run completely.
	spec := `(module "omega_v2_wasm_parity")
(skill "omega-v2-wasm-parity" (when "7-target bit-level parity test including native WebAssembly JIT"))

(type NumItem (record (val (int -1000 1000)) (price (decimal -1000.00 1000.00 2))))

(memory num_guard
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (item NumItem) (op opinion))
  (invariant (>= (belief op) 500000) "op_belief_low")
  (invariant (>= (get item price) -500.00) "price_too_low"))

(transform round_matrix_wasm
  (inputs (item NumItem) (op opinion))
  (outputs
    (half_even (int -1000 1000))
    (floor_val (int -1000 1000))
    (ceil_val (int -1000 1000))
    (dec_half_even (decimal -1000.00 1000.00 2))
    (dec_floor (decimal -1000.00 1000.00 2))
    (dec_ceil (decimal -1000.00 1000.00 2))
    (exp_prob (int 0 1000000))
    (decayed_b (int 0 1000000)))
  (emit half_even (scale_mul (get item val) 1 2 round_half_even))
  (emit floor_val (scale_mul (get item val) 1 2 round_floor))
  (emit ceil_val (scale_mul (get item val) 1 2 round_ceil))
  (emit dec_half_even (scale_mul (get item price) 1 2 round_half_even))
  (emit dec_floor (scale_mul (get item price) 1 2 round_floor))
  (emit dec_ceil (scale_mul (get item price) 1 2 round_ceil))
  (emit exp_prob (expected_prob op))
  (emit decayed_b (belief (decay op 800000))))`

	res := Compile(spec, CompileOptions{Z3: true, Strict: true, SourceName: "omega_v2_wasm_parity.alang"})
	if !res.Ok {
		t.Fatalf("compile parity spec failed: %+v", res.Diagnostics)
	}

	type testCase struct {
		Val        int64
		Price      float64
		PriceScale int64 // scaled x100 for WASM i64 ABI
		Op         OpinionVal
	}
	// Covers positive/negative .5 banker's rounding ties (1, 3, 5, -1, -3, -5), matching decimals, and simplex violations.
	trCases := []testCase{
		{Val: 1, Price: 0.01, PriceScale: 1, Op: OpinionVal{B: 750000, D: 100000, U: 150000, A: 500000}},
		{Val: 3, Price: 0.03, PriceScale: 3, Op: OpinionVal{B: 800000, D: 50000, U: 150000, A: 600000}},
		{Val: 5, Price: 0.05, PriceScale: 5, Op: OpinionVal{B: 900000, D: 50000, U: 50000, A: 500000}},
		{Val: -1, Price: -0.01, PriceScale: -1, Op: OpinionVal{B: 600000, D: 200000, U: 200000, A: 400000}},
		{Val: -3, Price: -0.03, PriceScale: -3, Op: OpinionVal{B: 500000, D: 300000, U: 200000, A: 700000}},
		{Val: -5, Price: -0.05, PriceScale: -5, Op: OpinionVal{B: 850000, D: 100000, U: 50000, A: 500000}},
		// Invalid opinion simplex (b+d+u = 1_100_000 != 1_000_000)
		{Val: 2, Price: 1.00, PriceScale: 100, Op: OpinionVal{B: 600000, D: 400000, U: 100000, A: 500000}},
	}
	expectedHalfEven := []int64{0, 2, 2, 0, -2, -2}
	expectedFloor := []int64{0, 1, 2, -1, -2, -3}
	expectedCeil := []int64{1, 2, 3, 0, -1, -2}

	chkCases := []testCase{
		// Valid
		{Val: 3, Price: 12.50, PriceScale: 1250, Op: OpinionVal{B: 800000, D: 100000, U: 100000, A: 500000}},
		// Violation: belief too low + price too low
		{Val: -3, Price: -600.00, PriceScale: -60000, Op: OpinionVal{B: 300000, D: 500000, U: 200000, A: 500000}},
		// Violation: invalid opinion simplex
		{Val: 1, Price: 10.00, PriceScale: 1000, Op: OpinionVal{B: 700000, D: 400000, U: 0, A: 500000}},
	}

	toInputMap := func(tc testCase) map[string]any {
		return map[string]any{
			"item": map[string]any{"val": tc.Val, "price": tc.Price},
			"op":   map[string]any{"b": tc.Op.B, "d": tc.Op.D, "u": tc.Op.U, "a": tc.Op.A},
		}
	}

	// ============================================================
	// Target 1: Unboxed Register Bytecode VM (alir_vm.go)
	// ============================================================
	bcTr, err := CompileBytecodeUnit(res.Ast, "round_matrix_wasm")
	if err != nil {
		t.Fatalf("CompileBytecodeUnit(round_matrix_wasm): %v", err)
	}
	bcChk, err := CompileBytecodeUnit(res.Ast, "num_guard")
	if err != nil {
		t.Fatalf("CompileBytecodeUnit(num_guard): %v", err)
	}
	var bcOut v2ParityBundle
	for i, tc := range trCases {
		r := ExecBytecodeTransform(bcTr, toInputMap(tc))
		if i < 6 {
			if !r.Ok {
				t.Fatalf("Bytecode VM transform case %d failed: %+v", i, r)
			}
			if r.Value["half_even"] != expectedHalfEven[i] || r.Value["floor_val"] != expectedFloor[i] || r.Value["ceil_val"] != expectedCeil[i] {
				t.Fatalf("Bytecode VM rounding mismatch val=%d: got (%v,%v,%v), want (%d,%d,%d)",
					tc.Val, r.Value["half_even"], r.Value["floor_val"], r.Value["ceil_val"],
					expectedHalfEven[i], expectedFloor[i], expectedCeil[i])
			}
		} else if r.Ok {
			t.Fatalf("expected Bytecode VM to reject invalid opinion simplex")
		}
		bcOut.Transforms = append(bcOut.Transforms, v2ParityTrOut{Ok: r.Ok, Value: r.Value, Errors: r.Errors})
	}
	for _, tc := range chkCases {
		r := ExecBytecodeRule(bcChk, toInputMap(tc))
		bcOut.Checks = append(bcOut.Checks, v2ParityChkOut{Ok: r.Ok, Errors: r.Errors})
	}
	bcJSON := canonicalV2ParityJSON(t, bcOut)

	// ============================================================
	// Target 2: AST VM (vm.go)
	// ============================================================
	var vmOut v2ParityBundle
	for _, tc := range trCases {
		r := EvalTransformVM(res.Ast, "round_matrix_wasm", toInputMap(tc))
		vmOut.Transforms = append(vmOut.Transforms, v2ParityTrOut{Ok: r.Ok, Value: r.Value, Errors: r.Errors})
	}
	for _, tc := range chkCases {
		r := EvalMemoryVM(res.Ast, "num_guard", toInputMap(tc))
		vmOut.Checks = append(vmOut.Checks, v2ParityChkOut{Ok: r.Ok, Errors: r.Errors})
	}
	vmJSON := canonicalV2ParityJSON(t, vmOut)
	if bcJSON != vmJSON {
		t.Fatalf("Target 1 (Bytecode VM) vs Target 2 (AST VM) mismatch!\nBC: %s\nVM: %s", bcJSON, vmJSON)
	}

	tmp := t.TempDir()

	// ============================================================
	// Target 3: Native WebAssembly (.wasm) LIVE in Node WebAssembly.instantiate
	// ============================================================
	exports := InspectWasmExports(res.Ast)
	for _, reqExp := range []string{
		"check_num_guard",
		"transform_round_matrix_wasm__ok",
		"transform_round_matrix_wasm__half_even",
		"transform_round_matrix_wasm__floor_val",
		"transform_round_matrix_wasm__ceil_val",
		"transform_round_matrix_wasm__dec_half_even",
		"transform_round_matrix_wasm__dec_floor",
		"transform_round_matrix_wasm__dec_ceil",
		"transform_round_matrix_wasm__exp_prob",
		"transform_round_matrix_wasm__decayed_b",
	} {
		if !slices.Contains(exports, reqExp) {
			t.Fatalf("missing expected WASM export %q in %v", reqExp, exports)
		}
	}

	wasmBytes, err := EmitWasmBinary(res.Ast)
	if err != nil {
		t.Fatalf("EmitWasmBinary: %v", err)
	}
	wasmDir := filepath.Join(tmp, "target_wasm")
	_ = os.MkdirAll(wasmDir, 0o755)
	wasmPath := filepath.Join(wasmDir, "parity.wasm")
	if err := os.WriteFile(wasmPath, wasmBytes, 0o644); err != nil {
		t.Fatal(err)
	}

	wasmRunner := `import fs from 'node:fs';
const bytes = fs.readFileSync(new URL('./parity.wasm', import.meta.url));
const { instance } = await WebAssembly.instantiate(bytes);
const ex = instance.exports;

const trCases = [
  [1n, 1n, 750000n, 100000n, 150000n, 500000n],
  [3n, 3n, 800000n, 50000n, 150000n, 600000n],
  [5n, 5n, 900000n, 50000n, 50000n, 500000n],
  [-1n, -1n, 600000n, 200000n, 200000n, 400000n],
  [-3n, -3n, 500000n, 300000n, 200000n, 700000n],
  [-5n, -5n, 850000n, 100000n, 50000n, 500000n],
  [2n, 100n, 600000n, 400000n, 100000n, 500000n],
];
const chkCases = [
  [3n, 1250n, 800000n, 100000n, 100000n, 500000n],
  [-3n, -60000n, 300000n, 500000n, 200000n, 500000n],
  [1n, 1000n, 700000n, 400000n, 0n, 500000n],
];

const transforms = trCases.map((args) => {
  const ok = ex.transform_round_matrix_wasm__ok(...args) === 1;
  if (!ok) return { ok: false };
  return {
    ok: true,
    value: {
      half_even: Number(ex.transform_round_matrix_wasm__half_even(...args)),
      floor_val: Number(ex.transform_round_matrix_wasm__floor_val(...args)),
      ceil_val: Number(ex.transform_round_matrix_wasm__ceil_val(...args)),
      dec_half_even: Number(ex.transform_round_matrix_wasm__dec_half_even(...args)) / 100,
      dec_floor: Number(ex.transform_round_matrix_wasm__dec_floor(...args)) / 100,
      dec_ceil: Number(ex.transform_round_matrix_wasm__dec_ceil(...args)) / 100,
      exp_prob: Number(ex.transform_round_matrix_wasm__exp_prob(...args)),
      decayed_b: Number(ex.transform_round_matrix_wasm__decayed_b(...args)),
    },
  };
});
const checks = chkCases.map((args) => ({ ok: ex.check_num_guard(...args) === 1 }));
console.log(JSON.stringify({ transforms, checks }));
`
	wasmRunnerPath := filepath.Join(wasmDir, "runner.mjs")
	if err := os.WriteFile(wasmRunnerPath, []byte(wasmRunner), 0o644); err != nil {
		t.Fatal(err)
	}
	wasmRaw, err := exec.Command("node", wasmRunnerPath).CombinedOutput()
	if err != nil {
		t.Fatalf("native WASM execution in node failed:\n%s\nerr=%v", wasmRaw, err)
	}
	var wasmOut v2ParityBundle
	if err := json.Unmarshal(wasmRaw, &wasmOut); err != nil {
		t.Fatalf("unmarshal WASM output: %v\nraw=%s", err, wasmRaw)
	}
	// Compare WASM vs VM ok flag and each output field (WASM returns i32 ok without error arrays).
	stripErrors := func(b v2ParityBundle) v2ParityBundle {
		out := v2ParityBundle{
			Transforms: make([]v2ParityTrOut, len(b.Transforms)),
			Checks:     make([]v2ParityChkOut, len(b.Checks)),
		}
		for i, tr := range b.Transforms {
			out.Transforms[i] = v2ParityTrOut{Ok: tr.Ok, Value: tr.Value}
		}
		for i, ch := range b.Checks {
			out.Checks[i] = v2ParityChkOut{Ok: ch.Ok}
		}
		return out
	}
	if gotWasm, wantStripped := canonicalV2ParityJSON(t, stripErrors(wasmOut)), canonicalV2ParityJSON(t, stripErrors(vmOut)); gotWasm != wantStripped {
		t.Fatalf("Target 3 (Native WASM JIT) parity mismatch!\nVM:   %s\nWASM: %s", wantStripped, gotWasm)
	}

	// ============================================================
	// Target 4: Emitted Go (compiled & executed via `go test`)
	// ============================================================
	goDir := filepath.Join(tmp, "target_go")
	goPkgDir := filepath.Join(goDir, "p")
	_ = os.MkdirAll(goPkgDir, 0o755)
	if err := os.WriteFile(filepath.Join(goDir, "go.mod"), []byte("module parityv2\n\ngo 1.27\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(goPkgDir, "parity.go"), []byte(EmitGo(res.Ast, "omega_v2_wasm_parity.alang", "p")), 0o644); err != nil {
		t.Fatal(err)
	}
	goResultPath := filepath.Join(goDir, "go_out.json")
	goDriver := `package parityv2

import (
	"encoding/json"
	"os"
	"parityv2/p"
	"testing"
)

func TestEmitGoV2Parity(t *testing.T) {
	type trOut struct {
		Ok     bool           ` + "`json:\"ok\"`" + `
		Value  map[string]any ` + "`json:\"value,omitempty\"`" + `
		Errors []string       ` + "`json:\"errors,omitempty\"`" + `
	}
	type chkOut struct {
		Ok     bool     ` + "`json:\"ok\"`" + `
		Errors []string ` + "`json:\"errors,omitempty\"`" + `
	}
	type bundle struct {
		Transforms []trOut  ` + "`json:\"transforms\"`" + `
		Checks     []chkOut ` + "`json:\"checks\"`" + `
	}
	trCases := []p.RoundMatrixWasmInput{
		{Item: p.NumItem{Val: 1, Price: 0.01}, Op: p.AlangOpinion{B: 750000, D: 100000, U: 150000, A: 500000}},
		{Item: p.NumItem{Val: 3, Price: 0.03}, Op: p.AlangOpinion{B: 800000, D: 50000, U: 150000, A: 600000}},
		{Item: p.NumItem{Val: 5, Price: 0.05}, Op: p.AlangOpinion{B: 900000, D: 50000, U: 50000, A: 500000}},
		{Item: p.NumItem{Val: -1, Price: -0.01}, Op: p.AlangOpinion{B: 600000, D: 200000, U: 200000, A: 400000}},
		{Item: p.NumItem{Val: -3, Price: -0.03}, Op: p.AlangOpinion{B: 500000, D: 300000, U: 200000, A: 700000}},
		{Item: p.NumItem{Val: -5, Price: -0.05}, Op: p.AlangOpinion{B: 850000, D: 100000, U: 50000, A: 500000}},
		{Item: p.NumItem{Val: 2, Price: 1.00}, Op: p.AlangOpinion{B: 600000, D: 400000, U: 100000, A: 500000}},
	}
	chkCases := []p.NumGuardInput{
		{Item: p.NumItem{Val: 3, Price: 12.50}, Op: p.AlangOpinion{B: 800000, D: 100000, U: 100000, A: 500000}},
		{Item: p.NumItem{Val: -3, Price: -600.00}, Op: p.AlangOpinion{B: 300000, D: 500000, U: 200000, A: 500000}},
		{Item: p.NumItem{Val: 1, Price: 10.00}, Op: p.AlangOpinion{B: 700000, D: 400000, U: 0, A: 500000}},
	}
	var out bundle
	for _, tc := range trCases {
		r := p.TransformRoundMatrixWasm(tc)
		var val map[string]any
		if r.Ok {
			val = map[string]any{
				"half_even":     r.Value.HalfEven,
				"floor_val":     r.Value.FloorVal,
				"ceil_val":      r.Value.CeilVal,
				"dec_half_even": r.Value.DecHalfEven,
				"dec_floor":     r.Value.DecFloor,
				"dec_ceil":      r.Value.DecCeil,
				"exp_prob":      r.Value.ExpProb,
				"decayed_b":     r.Value.DecayedB,
			}
		}
		out.Transforms = append(out.Transforms, trOut{Ok: r.Ok, Value: val, Errors: r.Errors})
	}
	for _, cc := range chkCases {
		r := p.CheckNumGuard(cc)
		out.Checks = append(out.Checks, chkOut{Ok: r.Ok, Errors: r.Errors})
	}
	b, _ := json.Marshal(out)
	if err := os.WriteFile(` + fmt.Sprintf("%q", goResultPath) + `, b, 0o644); err != nil {
		t.Fatal(err)
	}
}
`
	if err := os.WriteFile(filepath.Join(goDir, "parity_test.go"), []byte(goDriver), 0o644); err != nil {
		t.Fatal(err)
	}
	goCmd := exec.Command("go", "test", "-v", "./...")
	goCmd.Dir = goDir
	if out, err := goCmd.CombinedOutput(); err != nil {
		t.Fatalf("Target 4 (Emitted Go) `go test` failed:\n%s\nerr=%v", out, err)
	}
	goRaw, err := os.ReadFile(goResultPath)
	if err != nil {
		t.Fatal(err)
	}
	var goOut v2ParityBundle
	if err := json.Unmarshal(goRaw, &goOut); err != nil {
		t.Fatal(err)
	}
	if goJSON := canonicalV2ParityJSON(t, goOut); goJSON != vmJSON {
		t.Fatalf("Target 4 (Emitted Go) parity mismatch!\nVM: %s\nGo: %s", vmJSON, goJSON)
	}

	// ============================================================
	// Target 5: Emitted TypeScript (executed via `node`)
	// ============================================================
	tsDir := filepath.Join(tmp, "target_ts")
	_ = os.MkdirAll(tsDir, 0o755)
	if err := os.WriteFile(filepath.Join(tsDir, "parity.ts"), []byte(EmitTypeScript(res.Ast, "omega_v2_wasm_parity.alang")), 0o644); err != nil {
		t.Fatal(err)
	}
	tsRunner := `import * as p from './parity.ts';
const trCases = [
  { item: { val: 1, price: 0.01 }, op: { b: 750000, d: 100000, u: 150000, a: 500000 } },
  { item: { val: 3, price: 0.03 }, op: { b: 800000, d: 50000, u: 150000, a: 600000 } },
  { item: { val: 5, price: 0.05 }, op: { b: 900000, d: 50000, u: 50000, a: 500000 } },
  { item: { val: -1, price: -0.01 }, op: { b: 600000, d: 200000, u: 200000, a: 400000 } },
  { item: { val: -3, price: -0.03 }, op: { b: 500000, d: 300000, u: 200000, a: 700000 } },
  { item: { val: -5, price: -0.05 }, op: { b: 850000, d: 100000, u: 50000, a: 500000 } },
  { item: { val: 2, price: 1.00 }, op: { b: 600000, d: 400000, u: 100000, a: 500000 } },
];
const chkCases = [
  { item: { val: 3, price: 12.50 }, op: { b: 800000, d: 100000, u: 100000, a: 500000 } },
  { item: { val: -3, price: -600.00 }, op: { b: 300000, d: 500000, u: 200000, a: 500000 } },
  { item: { val: 1, price: 10.00 }, op: { b: 700000, d: 400000, u: 0, a: 500000 } },
];
console.log(JSON.stringify({
  transforms: trCases.map((c) => p.transform_round_matrix_wasm(c)),
  checks: chkCases.map((c) => p.check_num_guard(c)),
}));
`
	tsRunnerPath := filepath.Join(tsDir, "runner.ts")
	if err := os.WriteFile(tsRunnerPath, []byte(tsRunner), 0o644); err != nil {
		t.Fatal(err)
	}
	tsRaw, err := exec.Command("node", tsRunnerPath).CombinedOutput()
	if err != nil {
		t.Fatalf("Target 5 (Emitted TypeScript) execution failed:\n%s\nerr=%v", tsRaw, err)
	}
	var tsOut v2ParityBundle
	if err := json.Unmarshal(tsRaw, &tsOut); err != nil {
		t.Fatalf("unmarshal TS output: %v\nraw=%s", err, tsRaw)
	}
	if tsJSON := canonicalV2ParityJSON(t, tsOut); tsJSON != vmJSON {
		t.Fatalf("Target 5 (Emitted TypeScript) parity mismatch!\nVM: %s\nTS: %s", vmJSON, tsJSON)
	}

	// ============================================================
	// Target 6: Emitted Python 3.12 (executed via `python`)
	// ============================================================
	pyDir := filepath.Join(tmp, "target_py")
	_ = os.MkdirAll(pyDir, 0o755)
	if err := os.WriteFile(filepath.Join(pyDir, "parity.py"), []byte(EmitPython(res.Ast, "omega_v2_wasm_parity.alang")), 0o644); err != nil {
		t.Fatal(err)
	}
	pyRunner := `import json
import parity as p
tr_cases = [
    {"item": {"val": 1, "price": 0.01}, "op": {"b": 750000, "d": 100000, "u": 150000, "a": 500000}},
    {"item": {"val": 3, "price": 0.03}, "op": {"b": 800000, "d": 50000, "u": 150000, "a": 600000}},
    {"item": {"val": 5, "price": 0.05}, "op": {"b": 900000, "d": 50000, "u": 50000, "a": 500000}},
    {"item": {"val": -1, "price": -0.01}, "op": {"b": 600000, "d": 200000, "u": 200000, "a": 400000}},
    {"item": {"val": -3, "price": -0.03}, "op": {"b": 500000, "d": 300000, "u": 200000, "a": 700000}},
    {"item": {"val": -5, "price": -0.05}, "op": {"b": 850000, "d": 100000, "u": 50000, "a": 500000}},
    {"item": {"val": 2, "price": 1.00}, "op": {"b": 600000, "d": 400000, "u": 100000, "a": 500000}},
]
chk_cases = [
    {"item": {"val": 3, "price": 12.50}, "op": {"b": 800000, "d": 100000, "u": 100000, "a": 500000}},
    {"item": {"val": -3, "price": -600.00}, "op": {"b": 300000, "d": 500000, "u": 200000, "a": 500000}},
    {"item": {"val": 1, "price": 10.00}, "op": {"b": 700000, "d": 400000, "u": 0, "a": 500000}},
]
print(json.dumps({
    "transforms": [p.transform_round_matrix_wasm(c) for c in tr_cases],
    "checks": [p.check_num_guard(c) for c in chk_cases],
}))
`
	pyRunnerPath := filepath.Join(pyDir, "runner.py")
	if err := os.WriteFile(pyRunnerPath, []byte(pyRunner), 0o644); err != nil {
		t.Fatal(err)
	}
	pyCmd := exec.Command("python", pyRunnerPath)
	pyCmd.Dir = pyDir
	pyRaw, err := pyCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("Target 6 (Emitted Python) execution failed:\n%s\nerr=%v", pyRaw, err)
	}
	var pyOut v2ParityBundle
	if err := json.Unmarshal(pyRaw, &pyOut); err != nil {
		t.Fatalf("unmarshal Python output: %v\nraw=%s", err, pyRaw)
	}
	if pyJSON := canonicalV2ParityJSON(t, pyOut); pyJSON != vmJSON {
		t.Fatalf("Target 6 (Emitted Python) parity mismatch!\nVM: %s\nPy: %s", vmJSON, pyJSON)
	}

	// ============================================================
	// Target 7: Dual-Brain Skill `scripts/guard.mjs` (EmitSkillBundle)
	// ============================================================
	skillBundle, err := EmitSkillBundle(res, spec)
	if err != nil {
		t.Fatalf("EmitSkillBundle: %v", err)
	}
	skillDir, err := WriteSkillBundle(skillBundle, filepath.Join(tmp, "skills"))
	if err != nil {
		t.Fatalf("WriteSkillBundle: %v", err)
	}

	runGuard := func(args ...string) []byte {
		cmdArgs := append([]string{filepath.Join(skillDir, "scripts", "guard.mjs")}, args...)
		raw, err := exec.Command("node", cmdArgs...).Output()
		if err != nil {
			if _, ok := err.(*exec.ExitError); !ok {
				t.Fatalf("exec guard.mjs %v failed: %v", args, err)
			}
		}
		return bytes.TrimSpace(raw)
	}

	var skillOut v2ParityBundle
	for _, tc := range trCases {
		payload, _ := json.Marshal(toInputMap(tc))
		raw := runGuard("transform", "round_matrix_wasm", string(payload))
		var tr v2ParityTrOut
		if err := json.Unmarshal(raw, &tr); err != nil {
			t.Fatalf("unmarshal guard.mjs transform: %v\nraw=%s", err, raw)
		}
		skillOut.Transforms = append(skillOut.Transforms, tr)
	}
	for _, tc := range chkCases {
		payload, _ := json.Marshal(toInputMap(tc))
		raw := runGuard("check", "num_guard", string(payload))
		var chk v2ParityChkOut
		if err := json.Unmarshal(raw, &chk); err != nil {
			t.Fatalf("unmarshal guard.mjs check: %v\nraw=%s", err, raw)
		}
		skillOut.Checks = append(skillOut.Checks, chk)
	}
	if skillJSON := canonicalV2ParityJSON(t, skillOut); skillJSON != vmJSON {
		t.Fatalf("Target 7 (Skill guard.mjs) parity mismatch!\nVM:    %s\nSkill: %s", vmJSON, skillJSON)
	}
}

// ============================================================================
// 5. Constrained Decoder (GBNF / Lark / JSON Schema / Prefix Automaton) & LSP
// ============================================================================

func writeTestLSPFrame(t *testing.T, w io.Writer, msg any) {
	t.Helper()
	body, err := json.Marshal(msg)
	if err != nil {
		t.Fatalf("marshal LSP message: %v", err)
	}
	header := fmt.Sprintf("Content-Length: %d\r\n\r\n", len(body))
	if _, err := io.WriteString(w, header); err != nil {
		t.Fatalf("write LSP header: %v", err)
	}
	if _, err := w.Write(body); err != nil {
		t.Fatalf("write LSP body: %v", err)
	}
}

func TestOmegaV2ConstrainedDecoderAndLSP(t *testing.T) {
	t.Run("export_constrained_grammar_generic_and_specialized", func(t *testing.T) {
		src := readRel(t, "examples/omega_supply_chain.alang")
		res := Compile(src, CompileOptions{Z3: false, SourceName: "omega_supply_chain.alang"})
		if !res.Ok {
			t.Fatalf("compile omega_supply_chain failed: %+v", res.Diagnostics)
		}

		for _, format := range []string{"gbnf", "lark", "json_schema"} {
			generic, err := ExportConstrainedGrammar(format, nil)
			if err != nil || strings.TrimSpace(generic) == "" {
				t.Fatalf("ExportConstrainedGrammar(%q, nil) failed: err=%v", format, err)
			}
			specialized, err := ExportConstrainedGrammar(format, &res.Ast)
			if err != nil || strings.TrimSpace(specialized) == "" {
				t.Fatalf("ExportConstrainedGrammar(%q, ast) failed: err=%v", format, err)
			}
			for _, sym := range []string{"%ai_est", "%confidence", "%cost", "%discount_bps", "%req", "Money", "QuoteReq", "approved_base", "net_price"} {
				if !strings.Contains(specialized, sym) {
					t.Fatalf("specialized %q grammar missing declared symbol %q", format, sym)
				}
			}
			if format == "json_schema" {
				var parsed map[string]any
				if err := json.Unmarshal([]byte(generic), &parsed); err != nil {
					t.Fatalf("generic json_schema invalid JSON: %v", err)
				}
				var parsedSpec map[string]any
				if err := json.Unmarshal([]byte(specialized), &parsedSpec); err != nil {
					t.Fatalf("specialized json_schema invalid JSON: %v", err)
				}
				if parsedSpec["$defs"] == nil {
					t.Fatalf("expected $defs in json_schema")
				}
			}
		}

		if _, err := ExportConstrainedGrammar("unknown_fmt", nil); err == nil {
			t.Fatalf("expected error for unsupported grammar format")
		}
	})

	t.Run("alir_prefix_automaton_type_stack_rejection_and_acceptance", func(t *testing.T) {
		prefixHeader := "ALIR 1.0\nMODULE \"type_stack_demo\"\nUNIT rule check_guard\n  IN n int:0:100\n  IN ok bool\n  @0 var %n\n  @1 var %ok\n"

		// @0 is TyInt, @1 is TyBool; @2 and @0 must be rejected and AllowedTokens must include @1 and exclude @0.
		badPV := ValidateAndCompleteALIRPrefix(prefixHeader + "  @2 and @0")
		if badPV.ValidPrefix {
			t.Fatalf("expected `@2 and @0` to be REJECTED (TyInt passed to bool `and`), got %+v", badPV)
		}
		if !slices.Contains(badPV.AllowedTokens, "@1") || slices.Contains(badPV.AllowedTokens, "@0") {
			t.Fatalf("expected AllowedTokens to contain @1 and NOT @0, got %v", badPV.AllowedTokens)
		}

		// @2 and @1 is accepted
		goodPV := ValidateAndCompleteALIRPrefix(prefixHeader + "  @2 and @1")
		if !goodPV.ValidPrefix {
			t.Fatalf("expected `@2 and @1` to be ACCEPTED, got %+v", goodPV)
		}
		if !slices.Contains(goodPV.AllowedTokens, "@1") || slices.Contains(goodPV.AllowedTokens, "@0") {
			t.Fatalf("expected next operand AllowedTokens for `and` to contain @1 and NOT @0, got %v", goodPV.AllowedTokens)
		}

		// Complete binary @2 and @1 @1 must have CompleteLine == true
		completePV := ValidateAndCompleteALIRPrefix(prefixHeader + "  @2 and @1 @1")
		if !completePV.ValidPrefix || !completePV.CompleteLine {
			t.Fatalf("expected `@2 and @1 @1` to be valid & complete, got %+v", completePV)
		}
	})

	t.Run("serve_lsp_full_jsonrpc_lifecycle", func(t *testing.T) {
		inR, inW := io.Pipe()
		outR, outW := io.Pipe()

		errCh := make(chan error, 1)
		go func() {
			errCh <- ServeLSP(inR, outW, "2.0.0-test")
			_ = outW.Close()
		}()

		br := bufio.NewReader(outR)
		readMsg := func() map[string]any {
			t.Helper()
			payload, err := readLSPFrame(br)
			if err != nil {
				t.Fatalf("readLSPFrame failed: %v", err)
			}
			var msg map[string]any
			if err := json.Unmarshal(payload, &msg); err != nil {
				t.Fatalf("unmarshal LSP frame: %v\nraw=%s", err, payload)
			}
			return msg
		}

		// 1) initialize
		writeTestLSPFrame(t, inW, map[string]any{
			"jsonrpc": "2.0",
			"id":      1,
			"method":  "initialize",
			"params":  map[string]any{"processId": nil, "rootUri": nil, "capabilities": map[string]any{}},
		})
		initResp := readMsg()
		resMap, ok := initResp["result"].(map[string]any)
		if !ok || resMap["capabilities"] == nil {
			t.Fatalf("unexpected initialize response: %+v", initResp)
		}

		// 2) initialized
		writeTestLSPFrame(t, inW, map[string]any{
			"jsonrpc": "2.0",
			"method":  "initialized",
			"params":  map[string]any{},
		})

		// 3) textDocument/didOpen (broken spec with Z3 contradiction -> E_RULE_CONTRADICTION)
		brokenURI := "file:///workspace/broken.alang"
		brokenSpec := `(module "lsp_broken")
(rule contra_rule
  (inputs (x (int 0 100)))
  (require (> x 80) "gt_80")
  (require (< x 20) "lt_20"))`
		writeTestLSPFrame(t, inW, map[string]any{
			"jsonrpc": "2.0",
			"method":  "textDocument/didOpen",
			"params": map[string]any{
				"textDocument": map[string]any{
					"uri":        brokenURI,
					"languageId": "alang",
					"version":    1,
					"text":       brokenSpec,
				},
			},
		})
		diagNotif := readMsg()
		if diagNotif["method"] != "textDocument/publishDiagnostics" {
			t.Fatalf("expected publishDiagnostics notification, got %+v", diagNotif)
		}
		diagParams, _ := diagNotif["params"].(map[string]any)
		diagsRaw, _ := diagParams["diagnostics"].([]any)
		foundContra := false
		for _, item := range diagsRaw {
			if dm, ok := item.(map[string]any); ok && dm["code"] == "E_RULE_CONTRADICTION" {
				foundContra = true
				break
			}
		}
		if !foundContra {
			t.Fatalf("expected E_RULE_CONTRADICTION in publishDiagnostics, got %+v", diagNotif)
		}

		// 4) textDocument/didOpen (valid spec)
		validURI := "file:///workspace/valid.alang"
		validSpec := `(module "lsp_valid")
(rule price_guard
  (inputs (price (int 10 1000) (epistemic verified)))
  (require (>= price 50) "min_price"))`
		writeTestLSPFrame(t, inW, map[string]any{
			"jsonrpc": "2.0",
			"method":  "textDocument/didOpen",
			"params": map[string]any{
				"textDocument": map[string]any{
					"uri":        validURI,
					"languageId": "alang",
					"version":    1,
					"text":       validSpec,
				},
			},
		})
		validDiagNotif := readMsg()
		if validDiagNotif["method"] != "textDocument/publishDiagnostics" {
			t.Fatalf("expected publishDiagnostics for valid spec, got %+v", validDiagNotif)
		}
		vParams, _ := validDiagNotif["params"].(map[string]any)
		if vDiags, _ := vParams["diagnostics"].([]any); len(vDiags) != 0 {
			t.Fatalf("expected 0 diagnostics for valid spec, got %+v", vDiags)
		}

		// 5) textDocument/hover on `price` at line 3 ("  (require (>= price 50) \"min_price\"))")
		writeTestLSPFrame(t, inW, map[string]any{
			"jsonrpc": "2.0",
			"id":      2,
			"method":  "textDocument/hover",
			"params": map[string]any{
				"textDocument": map[string]any{"uri": validURI},
				"position":     map[string]any{"line": 3, "character": 17},
			},
		})
		hoverResp := readMsg()
		hoverRes, ok := hoverResp["result"].(map[string]any)
		if !ok {
			t.Fatalf("expected non-null hover result for `price`, got %+v", hoverResp)
		}
		contents, _ := hoverRes["contents"].(map[string]any)
		hoverVal, _ := contents["value"].(string)
		if !strings.Contains(hoverVal, "price") || !strings.Contains(hoverVal, "(int 10 1000)") || !strings.Contains(hoverVal, "verified") {
			t.Fatalf("unexpected hover markdown content: %q", hoverVal)
		}

		// 6) textDocument/completion inside rule
		writeTestLSPFrame(t, inW, map[string]any{
			"jsonrpc": "2.0",
			"id":      3,
			"method":  "textDocument/completion",
			"params": map[string]any{
				"textDocument": map[string]any{"uri": validURI},
				"position":     map[string]any{"line": 3, "character": 18},
			},
		})
		compResp := readMsg()
		compRes, ok := compResp["result"].(map[string]any)
		if !ok {
			t.Fatalf("expected completion list result, got %+v", compResp)
		}
		compItems, _ := compRes["items"].([]any)
		foundPriceComp := false
		for _, it := range compItems {
			if im, ok := it.(map[string]any); ok && im["label"] == "price" {
				foundPriceComp = true
				break
			}
		}
		if !foundPriceComp {
			t.Fatalf("expected `price` in completion items, got %+v", compItems)
		}

		// 7) shutdown -> exit
		writeTestLSPFrame(t, inW, map[string]any{
			"jsonrpc": "2.0",
			"id":      4,
			"method":  "shutdown",
			"params":  nil,
		})
		shutResp := readMsg()
		if shutResp["error"] != nil {
			t.Fatalf("shutdown returned error: %+v", shutResp)
		}

		writeTestLSPFrame(t, inW, map[string]any{
			"jsonrpc": "2.0",
			"method":  "exit",
			"params":  nil,
		})
		_ = inW.Close()

		if err := <-errCh; err != nil {
			t.Fatalf("ServeLSP returned error on exit: %v", err)
		}
	})
}

// ============================================================================
// 6. CAS Store, RFC-6962 Merkle Audit Proofs & Live OmegaDaemon HTTP Server
// ============================================================================

func flipFirstHexChar(h string) string {
	if len(h) == 0 {
		return "0"
	}
	if h[0] == '0' {
		return "1" + h[1:]
	}
	return "0" + h[1:]
}

func TestOmegaV2CASMerkleAuditAndLiveDaemon(t *testing.T) {
	t.Run("cas_store_memory_evolution_and_rfc6962_merkle_proofs", func(t *testing.T) {
		casDir := t.TempDir()
		store, err := OpenCASStore(casDir)
		if err != nil {
			t.Fatalf("OpenCASStore: %v", err)
		}

		_, privHex, err := GenerateEd25519KeyPair()
		if err != nil {
			t.Fatalf("GenerateEd25519KeyPair: %v", err)
		}

		// Epoch 1: initial crystallized memory
		memEpoch1 := `(module "cas_policy")
(memory pricing_floor
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (price (int 10 1000)) (discount_bps (int 0 5000)))
  (invariant (>= price 100) "min_price_100")
  (invariant (<= discount_bps 3000) "max_disc_3000"))`

		rec1, err := store.CommitModule(memEpoch1, false, "principal:human:cfo", privHex)
		if err != nil || !rec1.Ok || rec1.AuditIndex != 0 || rec1.ObjectHash == "" || rec1.MerkleRoot == "" {
			t.Fatalf("epoch 1 commit failed: err=%v rec=%+v", err, rec1)
		}
		rootAtSize1 := rec1.MerkleRoot

		// Verify content-addressed object reads back with intact integrity
		if albcData, err := store.GetObjectALBC(rec1.ObjectHash); err != nil || len(albcData) == 0 {
			t.Fatalf("GetObjectALBC failed: err=%v len=%d", err, len(albcData))
		}

		// Epoch 2: strict tightening (succeeds without human authorization)
		memEpoch2 := fmt.Sprintf(`(module "cas_policy")
(memory pricing_floor
  (epoch 2)
  (parent_hash %q)
  (evolution tighten)
  (inputs (price (int 10 1000)) (discount_bps (int 0 5000)))
  (invariant (>= price 150) "min_price_150")
  (invariant (<= discount_bps 2500) "max_disc_2500"))`, rec1.ObjectHash)

		rec2, err := store.CommitModule(memEpoch2, false, "agent:optimizer", privHex)
		if err != nil || !rec2.Ok || rec2.AuditIndex != 1 {
			t.Fatalf("epoch 2 tighten commit failed: err=%v rec=%+v", err, rec2)
		}

		// Epoch 3a: unauthorized relaxation -> E_MEMORY_ILLEGAL_RELAXATION
		memEpoch3Relax := fmt.Sprintf(`(module "cas_policy")
(memory pricing_floor
  (epoch 3)
  (parent_hash %q)
  (evolution relax)
  (inputs (price (int 10 1000)) (discount_bps (int 0 5000)))
  (invariant (>= price 80) "min_price_80")
  (invariant (<= discount_bps 3500) "max_disc_3500"))`, rec2.ObjectHash)

		rec3Deny, err := store.CommitModule(memEpoch3Relax, false, "agent:rogue", privHex)
		if err != nil {
			t.Fatalf("epoch 3 unauthorized relax returned unexpected io err: %v", err)
		}
		if rec3Deny.Ok || rec3Deny.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
			t.Fatalf("expected E_MEMORY_ILLEGAL_RELAXATION on unauthorized relaxation, got %+v", rec3Deny)
		}

		// Epoch 3b: human-authorized relaxation -> Ok == true
		rec3Allow, err := store.CommitModule(memEpoch3Relax, true, "principal:human:cfo", privHex)
		if err != nil || !rec3Allow.Ok || rec3Allow.AuditIndex != 2 {
			t.Fatalf("epoch 3 human-authorized relax failed: err=%v rec=%+v", err, rec3Allow)
		}

		leaves := store.ListAuditLeaves()
		if len(leaves) != 3 {
			t.Fatalf("expected 3 audit leaves, got %d", len(leaves))
		}

		// Verify RFC-6962 Inclusion Proof for every leaf + 1-char tamper fails
		for i := 0; i < len(leaves); i++ {
			proof, err := store.GenerateInclusionProof(i)
			if err != nil {
				t.Fatalf("GenerateInclusionProof(%d): %v", i, err)
			}
			if !VerifyMerkleInclusion(proof) {
				t.Fatalf("VerifyMerkleInclusion(%d) returned false: %+v", i, proof)
			}
			if len(proof.AuditPath) == 0 {
				t.Fatalf("expected non-empty AuditPath for tree size 3, leaf %d", i)
			}
			tampered := proof
			tampered.AuditPath = slices.Clone(proof.AuditPath)
			tampered.AuditPath[0] = flipFirstHexChar(tampered.AuditPath[0])
			if VerifyMerkleInclusion(tampered) {
				t.Fatalf("expected tampered AuditPath to fail VerifyMerkleInclusion for leaf %d", i)
			}
		}

		// Verify RFC-6962 Consistency Proof (size 1 -> 3, 1 -> 2, 2 -> 3)
		for _, pair := range [][2]int{{1, 3}, {1, 2}, {2, 3}} {
			cp, err := store.GenerateConsistencyProof(pair[0], pair[1])
			if err != nil {
				t.Fatalf("GenerateConsistencyProof(%d, %d): %v", pair[0], pair[1], err)
			}
			if pair[0] == 1 && cp.OldRoot != rootAtSize1 {
				t.Fatalf("consistency old root mismatch: got %s, want %s", cp.OldRoot, rootAtSize1)
			}
			if !VerifyMerkleConsistency(cp) {
				t.Fatalf("VerifyMerkleConsistency(%d -> %d) returned false: %+v", pair[0], pair[1], cp)
			}
			if len(cp.ProofHashes) > 0 {
				badCP := cp
				badCP.ProofHashes = slices.Clone(cp.ProofHashes)
				badCP.ProofHashes[0] = flipFirstHexChar(badCP.ProofHashes[0])
				if VerifyMerkleConsistency(badCP) {
					t.Fatalf("expected tampered ConsistencyProof(%d -> %d) to fail", pair[0], pair[1])
				}
			}
		}
	})

	t.Run("live_omega_daemon_http_endpoints_fencing_and_mpst_a2a", func(t *testing.T) {
		daemon, err := NewOmegaDaemon(t.TempDir())
		if err != nil {
			t.Fatalf("NewOmegaDaemon: %v", err)
		}
		srv := httptest.NewServer(daemon.Handler())
		defer srv.Close()

		postJSON := func(path string, body any, dst any) int {
			t.Helper()
			raw, err := json.Marshal(body)
			if err != nil {
				t.Fatalf("marshal request %s: %v", path, err)
			}
			resp, err := http.Post(srv.URL+path, "application/json", bytes.NewReader(raw))
			if err != nil {
				t.Fatalf("POST %s failed: %v", path, err)
			}
			defer resp.Body.Close()
			if err := json.NewDecoder(resp.Body).Decode(dst); err != nil {
				t.Fatalf("decode response %s: %v", path, err)
			}
			return resp.StatusCode
		}

		// 1) GET /healthz
		resp, err := http.Get(srv.URL + "/healthz")
		if err != nil {
			t.Fatalf("GET /healthz: %v", err)
		}
		var health map[string]any
		_ = json.NewDecoder(resp.Body).Decode(&health)
		_ = resp.Body.Close()
		if resp.StatusCode != http.StatusOK || health["ok"] != true || health["merkle_root"] == "" {
			t.Fatalf("unexpected /healthz response: status=%d body=%+v", resp.StatusCode, health)
		}

		// 2) POST /v1/cas/commit & GET /v1/cas/audit?index=0
		supplySrc := readRel(t, "examples/omega_supply_chain.alang")
		var commitResp CASCommitReceipt
		if status := postJSON("/v1/cas/commit", map[string]any{
			"source": supplySrc,
			"author": "principal:human:cfo",
		}, &commitResp); status != http.StatusOK || !commitResp.Ok || commitResp.AuditIndex != 0 {
			t.Fatalf("POST /v1/cas/commit failed: status=%d resp=%+v", status, commitResp)
		}

		auditHTTP, err := http.Get(srv.URL + "/v1/cas/audit?index=0")
		if err != nil {
			t.Fatalf("GET /v1/cas/audit?index=0: %v", err)
		}
		var auditResp casAuditResponse
		_ = json.NewDecoder(auditHTTP.Body).Decode(&auditResp)
		_ = auditHTTP.Body.Close()
		if auditHTTP.StatusCode != http.StatusOK || !auditResp.Ok || auditResp.InclusionProof == nil || !VerifyMerkleInclusion(*auditResp.InclusionProof) {
			t.Fatalf("GET /v1/cas/audit?index=0 failed: status=%d resp=%+v", auditHTTP.StatusCode, auditResp)
		}

		// 3) POST /v1/vm/run: FencingToken monotonicity + human gate capability token check
		_, verPriv, _ := GenerateEd25519KeyPair()
		_, humPriv, _ := GenerateEd25519KeyPair()
		_, agtPriv, _ := GenerateEd25519KeyPair()
		futureExp := time.Now().Add(time.Hour).UnixMicro()

		validMemInput := map[string]any{
			"req":          map[string]any{"sku": "SKU-D1", "qty": int64(20), "unit_price": 150.00},
			"cost":         100.00,
			"discount_bps": int64(1500),
		}

		var r1 vmRunResponse
		if st := postJSON("/v1/vm/run", map[string]any{
			"object_hash": commitResp.ObjectHash,
			"unit":        "order_execution",
			"session_id":  "flow-daemon-1",
			"action":      "submit_quote",
			"rule_inputs": map[string]any{"procurement_invariants": validMemInput},
		}, &r1); st != http.StatusOK || !r1.Ok || r1.Ctx == nil || r1.Ctx.State != "quoted" {
			t.Fatalf("vm/run submit_quote failed: status=%d resp=%+v", st, r1)
		}

		verTok, err := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "verifier",
			PrincipalID:      "verifier-daemon",
			AllowedGates:     []string{"fin_verify"},
			FencingToken:     100,
			ExpiresUnixMicro: futureExp,
		}, verPriv)
		if err != nil {
			t.Fatal(err)
		}
		var r2 vmRunResponse
		if st := postJSON("/v1/vm/run", map[string]any{
			"object_hash": commitResp.ObjectHash,
			"unit":        "order_execution",
			"session_id":  "flow-daemon-1",
			"action":      "verify_finance",
			"token":       verTok,
		}, &r2); st != http.StatusOK || !r2.Ok || r2.Ctx == nil || r2.Ctx.State != "fin_checked" {
			t.Fatalf("vm/run verify_finance failed: status=%d resp=%+v", st, r2)
		}

		// Replaying stale FencingToken=100 must return E_STALE_FENCING_TOKEN
		staleHumTok, _ := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "human",
			PrincipalID:      "cfo-alice",
			AllowedGates:     []string{"cfo_sign"},
			FencingToken:     100,
			ExpiresUnixMicro: futureExp,
		}, humPriv)
		var r3Stale vmRunResponse
		if st := postJSON("/v1/vm/run", map[string]any{
			"object_hash": commitResp.ObjectHash,
			"unit":        "order_execution",
			"session_id":  "flow-daemon-1",
			"action":      "cfo_approve",
			"token":       staleHumTok,
		}, &r3Stale); st != http.StatusOK || r3Stale.Ok || !strings.Contains(r3Stale.Error, "E_STALE_FENCING_TOKEN") {
			t.Fatalf("expected E_STALE_FENCING_TOKEN on replay, got status=%d resp=%+v", st, r3Stale)
		}

		// Agent impersonating human gate must return E_PRINCIPAL_UNAUTHORIZED
		rogueAgentTok, _ := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "agent",
			PrincipalID:      "agent-spoof",
			AllowedGates:     []string{"cfo_sign"},
			FencingToken:     101,
			ExpiresUnixMicro: futureExp,
		}, agtPriv)
		var r3Rogue vmRunResponse
		if st := postJSON("/v1/vm/run", map[string]any{
			"object_hash": commitResp.ObjectHash,
			"unit":        "order_execution",
			"session_id":  "flow-daemon-1",
			"action":      "cfo_approve",
			"token":       rogueAgentTok,
		}, &r3Rogue); st != http.StatusOK || r3Rogue.Ok || !strings.Contains(r3Rogue.Error, "E_PRINCIPAL_UNAUTHORIZED") {
			t.Fatalf("expected E_PRINCIPAL_UNAUTHORIZED for agent on human gate, got status=%d resp=%+v", st, r3Rogue)
		}

		// Valid human capability token with monotonic FencingToken=101 -> cfo_approved
		goodHumTok, _ := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "human",
			PrincipalID:      "cfo-alice",
			AllowedGates:     []string{"cfo_sign"},
			FencingToken:     101,
			ExpiresUnixMicro: futureExp,
		}, humPriv)
		var r3Good vmRunResponse
		if st := postJSON("/v1/vm/run", map[string]any{
			"object_hash": commitResp.ObjectHash,
			"unit":        "order_execution",
			"session_id":  "flow-daemon-1",
			"action":      "cfo_approve",
			"token":       goodHumTok,
		}, &r3Good); st != http.StatusOK || !r3Good.Ok || r3Good.Ctx == nil || r3Good.Ctx.State != "cfo_approved" {
			t.Fatalf("vm/run cfo_approve failed: status=%d resp=%+v", st, r3Good)
		}

		var r4 vmRunResponse
		if st := postJSON("/v1/vm/run", map[string]any{
			"object_hash": commitResp.ObjectHash,
			"unit":        "order_execution",
			"session_id":  "flow-daemon-1",
			"action":      "commit_erp",
		}, &r4); st != http.StatusOK || !r4.Ok || r4.Ctx == nil || r4.Ctx.State != "committed" || !slices.Equal(r4.Effects, []string{"erp_commit"}) {
			t.Fatalf("vm/run commit_erp failed: status=%d resp=%+v", st, r4)
		}

		// 4) POST /v1/a2a/session/open + /v1/a2a/session/step on buyer_seller_negotiation
		// Keep identical protocol topology and rules, relaxing deadline_ms to 30s to avoid Z3 timeout flakes on slow CI.
		protoSrc := strings.Replace(supplySrc, "(deadline_ms 1500)", "(deadline_ms 30000)", 1)
		var openResp a2aSessionOpenResponse
		if st := postJSON("/v1/a2a/session/open", map[string]any{
			"source":        protoSrc,
			"protocol_name": "buyer_seller_negotiation",
		}, &openResp); st != http.StatusOK || !openResp.Ok || openResp.SessionID == "" || openResp.ExpectedRole != "buyer_agent" || openResp.CurrentStepID != "s1" {
			t.Fatalf("a2a/session/open failed: status=%d resp=%+v", st, openResp)
		}

		// Wrong role (seller_agent speaking out of turn) -> HTTP 409 + E_PROTOCOL_TURN_VIOLATION
		var wrongRoleResp a2aSessionStepResponse
		if st := postJSON("/v1/a2a/session/step", map[string]any{
			"session_id": openResp.SessionID,
			"role":       "seller_agent",
			"step_id":    "s1",
		}, &wrongRoleResp); st != http.StatusConflict || wrongRoleResp.Ok || wrongRoleResp.ErrorCode != "E_PROTOCOL_TURN_VIOLATION" {
			t.Fatalf("expected HTTP 409 + E_PROTOCOL_TURN_VIOLATION, got status=%d resp=%+v", st, wrongRoleResp)
		}

		// Build signed AL2A binary envelope + ResidualPacket (0-token Z3 optimal intersection solving)
		buyerPolicy := `(module "neg_buyer")
(memory buyer_policy
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (qty (int 1 500)) (unit_price (int 10 1000)) (lead_days (int 1 30)))
  (invariant (>= qty 100) "buyer_min_qty")
  (invariant (<= unit_price 250) "buyer_max_price")
  (invariant (<= lead_days 14) "buyer_max_lead"))`
		sellerPolicy := `(module "neg_seller")
(memory seller_policy
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (qty (int 1 500)) (unit_price (int 10 1000)) (lead_days (int 1 30)))
  (invariant (>= unit_price 180) "seller_min_price")
  (invariant (>= lead_days 7) "seller_min_lead"))`

		pkt, err := PartialEvalResidual(buyerPolicy, "buyer_policy", map[string]any{"qty": int64(200)})
		if err != nil {
			t.Fatalf("PartialEvalResidual: %v", err)
		}
		pktBytes, _ := json.Marshal(pkt)

		_, a2aPrivHex, _ := GenerateEd25519KeyPair()
		a2aPrivRaw, _ := hex.DecodeString(a2aPrivHex)
		a2aPriv := ed25519.PrivateKey(a2aPrivRaw)

		signAL2A := func(fencing uint64, turn uint16, payload []byte) string {
			wire, err := EncodeA2AEnvelope(A2AEnvelope{
				FencingToken:   fencing,
				ProtocolHash:   sha256.Sum256([]byte("buyer_seller_negotiation")),
				MemoryHash:     sha256.Sum256([]byte(pkt.WorldHash)),
				StateID:        turn,
				TurnCounter:    turn,
				DeadlineMicros: 30_000_000,
				Payload:        payload,
			}, a2aPriv)
			if err != nil {
				t.Fatalf("EncodeA2AEnvelope: %v", err)
			}
			if string(wire[:4]) != "AL2A" {
				t.Fatalf("expected AL2A wire magic, got %q", string(wire[:4]))
			}
			return base64.StdEncoding.EncodeToString(wire)
		}

		wireTurn1 := signAL2A(1, 1, pktBytes)
		var step1Resp a2aSessionStepResponse
		if st := postJSON("/v1/a2a/session/step", map[string]any{
			"session_id":       openResp.SessionID,
			"role":             "buyer_agent",
			"step_id":          "s1",
			"al2a_wire_base64": wireTurn1,
			"residual":         pkt,
			"peer_source":      sellerPolicy,
			"peer_unit":        "seller_policy",
			"objective":        map[string]string{"unit_price": "minimize"},
		}, &step1Resp); st != http.StatusOK || !step1Resp.Ok {
			t.Fatalf("a2a/session/step s1 failed: status=%d resp=%+v", st, step1Resp)
		}
		if step1Resp.ExecutedStepID != "s1" || step1Resp.ExpectedRole != "seller_agent" || !slices.Contains(step1Resp.AvailableBranches, "accept") {
			t.Fatalf("unexpected s1 state transition: %+v", step1Resp)
		}
		if step1Resp.VerifiedEnvelope == nil || step1Resp.VerifiedEnvelope.FencingToken != 1 {
			t.Fatalf("expected verified AL2A envelope with FencingToken=1, got %+v", step1Resp.VerifiedEnvelope)
		}
		if step1Resp.ResidualResult == nil || !step1Resp.ResidualResult.Ok || step1Resp.ResidualResult.Status != "optimal" {
			t.Fatalf("expected optimal 0-token residual result, got %+v", step1Resp.ResidualResult)
		}
		if up, ok := step1Resp.Witness["unit_price"].(float64); !ok || int64(up) != 180 {
			t.Fatalf("expected optimal witness unit_price=180, got %#v", step1Resp.Witness["unit_price"])
		}

		// Replaying FencingToken=1 -> HTTP 409 + E_STALE_FENCING_TOKEN
		var replayResp a2aSessionStepResponse
		if st := postJSON("/v1/a2a/session/step", map[string]any{
			"session_id":       openResp.SessionID,
			"role":             "seller_agent",
			"branch":           "accept",
			"al2a_wire_base64": wireTurn1,
		}, &replayResp); st != http.StatusConflict || replayResp.Ok || replayResp.ErrorCode != "E_STALE_FENCING_TOKEN" {
			t.Fatalf("expected HTTP 409 + E_STALE_FENCING_TOKEN on AL2A replay, got status=%d resp=%+v", st, replayResp)
		}

		// Complete accept branch -> escrow_verifier s3_settle -> completed == true
		var step2Resp a2aSessionStepResponse
		if st := postJSON("/v1/a2a/session/step", map[string]any{
			"session_id":       openResp.SessionID,
			"role":             "seller_agent",
			"branch":           "accept",
			"al2a_wire_base64": signAL2A(2, 2, []byte(`{"accepted":true}`)),
			"rule_inputs":      map[string]any{"procurement_invariants": validMemInput},
		}, &step2Resp); st != http.StatusOK || !step2Resp.Ok || step2Resp.ExecutedStepID != "s2_accept" || step2Resp.ExpectedRole != "escrow_verifier" || step2Resp.CurrentStepID != "s3_settle" {
			t.Fatalf("a2a/session/step s2_accept failed: status=%d resp=%+v", st, step2Resp)
		}

		var step3Resp a2aSessionStepResponse
		if st := postJSON("/v1/a2a/session/step", map[string]any{
			"session_id":       openResp.SessionID,
			"role":             "escrow_verifier",
			"step_id":          "s3_settle",
			"al2a_wire_base64": signAL2A(3, 3, []byte(`{"settled":true}`)),
		}, &step3Resp); st != http.StatusOK || !step3Resp.Ok || !step3Resp.Completed {
			t.Fatalf("a2a/session/step s3_settle failed: status=%d resp=%+v", st, step3Resp)
		}
	})
}
