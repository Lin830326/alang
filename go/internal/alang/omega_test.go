package alang

import (
	"bytes"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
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
// 1. Tri-Modal Isomorphism, AC-Canonicalization, Token Efficiency & ALBC Tamper
// ============================================================================

func TestOmegaTriModalAndACCanonicalization(t *testing.T) {
	t.Run("AC_canonicalization_identical_ALIR_and_ALBC_hash", func(t *testing.T) {
		srcA := `(module "ac_demo")
(rule ac_rule
  (inputs (a (int 0 1000)) (b (int 0 1000)) (c (int 0 1000)))
  (require (> (+ a b) 10) "sum_gt_10")
  (require (= a b) "eq_ab")
  (require (>= (min a c) 5) "min_ge_5"))`

		srcB := `(module "ac_demo")
(rule ac_rule
  (inputs (a (int 0 1000)) (b (int 0 1000)) (c (int 0 1000)))
  (require (> (+ b a) 10) "sum_gt_10")
  (require (= b a) "eq_ab")
  (require (>= (min c a) 5) "min_ge_5"))`

		resA := Compile(srcA, CompileOptions{Z3: true})
		if !resA.Ok {
			t.Fatalf("compile srcA failed: %+v", resA.Diagnostics)
		}
		resB := Compile(srcB, CompileOptions{Z3: true})
		if !resB.Ok {
			t.Fatalf("compile srcB failed: %+v", resB.Diagnostics)
		}

		alirA, err := CompileToALIR(resA.Ast)
		if err != nil {
			t.Fatalf("CompileToALIR(A): %v", err)
		}
		alirB, err := CompileToALIR(resB.Ast)
		if err != nil {
			t.Fatalf("CompileToALIR(B): %v", err)
		}

		textA := FormatALIR(alirA)
		textB := FormatALIR(alirB)
		if textA != textB {
			t.Fatalf("AC-canonical ALIR mismatch:\n--- A ---\n%s\n--- B ---\n%s", textA, textB)
		}
		if alirA.Digest != alirB.Digest {
			t.Fatalf("AC-canonical ALIR digest mismatch: %x != %x", alirA.Digest, alirB.Digest)
		}

		albcA, hashA, err := EncodeALBC(alirA)
		if err != nil {
			t.Fatalf("EncodeALBC(A): %v", err)
		}
		albcB, hashB, err := EncodeALBC(alirB)
		if err != nil {
			t.Fatalf("EncodeALBC(B): %v", err)
		}
		if hashA != hashB {
			t.Fatalf("AC-canonical ALBC SHA-256 mismatch: %x != %x", hashA, hashB)
		}
		if !bytes.Equal(albcA, albcB) {
			t.Fatalf("AC-canonical ALBC byte payloads differ")
		}

		// R21: and / or must preserve left-to-right short-circuit order and must not be reordered as commutative.
		scA := Compile(`(module "sc")(rule r (inputs (a (int 0 10)) (b (int 0 10))) (require (and (= a 1) (= b 2)) "c"))`, CompileOptions{})
		scB := Compile(`(module "sc")(rule r (inputs (a (int 0 10)) (b (int 0 10))) (require (and (= b 2) (= a 1)) "c"))`, CompileOptions{})
		alScA, _ := CompileToALIR(scA.Ast)
		alScB, _ := CompileToALIR(scB.Ast)
		if FormatALIR(alScA) == FormatALIR(alScB) {
			t.Fatalf("expected non-commutative short-circuit order preservation for OpAnd")
		}
	})

	t.Run("lossless_roundtrip_and_token_efficiency_on_omega_supply_chain", func(t *testing.T) {
		src := readRel(t, "examples/omega_supply_chain.alang")
		res := Compile(src, CompileOptions{Z3: true, Strict: true, SourceName: "omega_supply_chain.alang"})
		if !res.Ok || res.Summary.Errors != 0 || res.Summary.Warnings != 0 {
			t.Fatalf("omega_supply_chain compile failed: ok=%v summary=%+v diags=%+v", res.Ok, res.Summary, res.Diagnostics)
		}

		// .alang -> .alir
		alir1, err := CompileToALIR(res.Ast)
		if err != nil {
			t.Fatalf("CompileToALIR: %v", err)
		}
		alirText1 := FormatALIR(alir1)

		// .alir -> ParseALIR -> ProjectToAlang
		parsedAst, _, diags := ParseALIR(alirText1)
		if HasError(diags) {
			t.Fatalf("ParseALIR failed: %+v\nALIR:\n%s", diags, alirText1)
		}
		checkDiags := CheckProgram(&parsedAst)
		if HasError(checkDiags) {
			t.Fatalf("CheckProgram on parsed ALIR failed: %+v", checkDiags)
		}
		alirFromParsed, err := CompileToALIR(parsedAst)
		if err != nil {
			t.Fatalf("CompileToALIR(parsed): %v", err)
		}
		projected := ProjectToAlang(alirFromParsed)

		resProj := Compile(projected, CompileOptions{Z3: true, Strict: true, SourceName: "projected.alang"})
		if !resProj.Ok {
			t.Fatalf("re-compiling projected .alang failed: %+v\nprojected:\n%s", resProj.Diagnostics, projected)
		}
		alir2, err := CompileToALIR(resProj.Ast)
		if err != nil {
			t.Fatalf("CompileToALIR(projected): %v", err)
		}
		if FormatALIR(alir2) != alirText1 {
			t.Fatalf("roundtrip ALIR drift:\n--- orig ---\n%s\n--- after roundtrip ---\n%s", alirText1, FormatALIR(alir2))
		}
		if alir2.Digest != alir1.Digest {
			t.Fatalf("roundtrip ALIR digest drift: %x != %x", alir2.Digest, alir1.Digest)
		}

		// EncodeALBC -> DecodeALBC lossless roundtrip
		albcBytes, sum1, err := EncodeALBC(alir1)
		if err != nil {
			t.Fatalf("EncodeALBC: %v", err)
		}
		decodedAlir, sum2, err := DecodeALBC(albcBytes)
		if err != nil {
			t.Fatalf("DecodeALBC: %v", err)
		}
		if sum1 != sum2 {
			t.Fatalf("ALBC checksum mismatch: %x != %x", sum1, sum2)
		}
		if FormatALIR(decodedAlir) != alirText1 {
			t.Fatalf("DecodeALBC ALIR mismatch")
		}
		if ProjectToAlang(decodedAlir) != ProjectToAlang(alir1) {
			t.Fatalf("DecodeALBC ProjectToAlang mismatch")
		}

		// MeasureTokenEfficiency
		eff := MeasureTokenEfficiency(src, alirText1, sum1)
		if eff.AlirMaxBracketDepth != 0 {
			t.Fatalf("expected AlirMaxBracketDepth == 0, got %d", eff.AlirMaxBracketDepth)
		}
		if eff.AlangMaxBracketDepth == 0 {
			t.Fatalf("expected AlangMaxBracketDepth > 0")
		}
		if eff.AlirTokens >= eff.AlangTokens {
			t.Fatalf("expected AlirTokens (%d) < AlangTokens (%d)", eff.AlirTokens, eff.AlangTokens)
		}
		if eff.TokenReductionPct <= 0 {
			t.Fatalf("expected positive TokenReductionPct, got %.2f", eff.TokenReductionPct)
		}

		// Flip 1 bit in ALBC payload -> E_ALBC_INTEGRITY_MISMATCH
		corruptedPayload := slices.Clone(albcBytes)
		corruptedPayload[len(corruptedPayload)-7] ^= 0x01
		if _, _, err := DecodeALBC(corruptedPayload); err == nil || !strings.Contains(err.Error(), "E_ALBC_INTEGRITY_MISMATCH") {
			t.Fatalf("expected E_ALBC_INTEGRITY_MISMATCH on 1-bit payload flip, got err=%v", err)
		}

		// Flip 1 bit in ALBC digest header -> E_ALBC_INTEGRITY_MISMATCH
		corruptedHeader := slices.Clone(albcBytes)
		corruptedHeader[20] ^= 0x80
		if _, _, err := DecodeALBC(corruptedHeader); err == nil || !strings.Contains(err.Error(), "E_ALBC_INTEGRITY_MISMATCH") {
			t.Fatalf("expected E_ALBC_INTEGRITY_MISMATCH on 1-bit header digest flip, got err=%v", err)
		}
	})
}

// ============================================================================
// 2. Epistemic Borrow Checker, Echo Chamber, Nonlinear & Postcondition (Chaos Ω-3)
// ============================================================================

func TestOmegaEpistemicBorrowAndEchoChamber(t *testing.T) {
	t.Run("unpromoted_claim_to_default_and_verified_transform_output", func(t *testing.T) {
		srcDefault := `(transform leaky_default
  (inputs (guess (int 0 100) (epistemic claim)))
  (outputs (approved (int 0 100)))
  (emit approved guess))`
		r1 := Compile(srcDefault, CompileOptions{Z3: true})
		if r1.Ok || !slices.Contains(diagCodes(r1), "E_EPISTEMIC_TAINT_VIOLATION") {
			t.Fatalf("expected E_EPISTEMIC_TAINT_VIOLATION on default output, got ok=%v diags=%+v", r1.Ok, r1.Diagnostics)
		}

		srcVerified := `(transform leaky_verified
  (inputs (guess (int 0 100) (epistemic claim)))
  (outputs (approved (int 0 100) (epistemic verified)))
  (emit approved guess))`
		r2 := Compile(srcVerified, CompileOptions{Z3: true})
		if r2.Ok || !slices.Contains(diagCodes(r2), "E_EPISTEMIC_TAINT_VIOLATION") {
			t.Fatalf("expected E_EPISTEMIC_TAINT_VIOLATION on verified output, got ok=%v diags=%+v", r2.Ok, r2.Diagnostics)
		}
	})

	t.Run("unpromoted_claim_inside_memory_invariant", func(t *testing.T) {
		src := `(memory tainted_memory
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (ai_price (int 0 1000) (epistemic claim)))
  (invariant (> ai_price 50) "ai_price_pos"))`
		r := Compile(src, CompileOptions{Z3: true})
		if r.Ok || !slices.Contains(diagCodes(r), "E_EPISTEMIC_TAINT_VIOLATION") {
			t.Fatalf("expected E_EPISTEMIC_TAINT_VIOLATION in memory invariant, got ok=%v diags=%+v", r.Ok, r.Diagnostics)
		}
	})

	t.Run("promote_quorum_without_matching_z3_require_guard", func(t *testing.T) {
		src := `(transform unproven_promo
  (inputs
    (ai_est (int 1 1000) (epistemic claim))
    (conf opinion))
  (outputs
    (out (int 1 1000)))
  (require (>= (belief conf) 500000) "weak_belief_only")
  (emit out (promote_quorum ai_est conf 800000 150000)))`
		r := Compile(src, CompileOptions{Z3: true})
		if r.Ok || !slices.Contains(diagCodes(r), "E_UNPROVEN_PROMOTION_GATE") {
			t.Fatalf("expected E_UNPROVEN_PROMOTION_GATE, got ok=%v diags=%+v", r.Ok, r.Diagnostics)
		}
	})

	t.Run("epistemic_echo_chamber_compile_and_runtime", func(t *testing.T) {
		// Compile-time direct self-consensus (consensus op op)
		srcDirect := `(rule echo_direct
  (inputs (op opinion))
  (require (>= (belief (consensus op op)) 500000) "high_b"))`
		r1 := Compile(srcDirect, CompileOptions{})
		if r1.Ok || !slices.Contains(diagCodes(r1), "E_EPISTEMIC_ECHO_CHAMBER") {
			t.Fatalf("expected E_EPISTEMIC_ECHO_CHAMBER for (consensus op op), got ok=%v diags=%+v", r1.Ok, r1.Diagnostics)
		}

		// Compile-time shared-source derived opinions (consensus (decay op ...) (decay op ...))
		srcDerived := `(rule echo_derived
  (inputs (op opinion))
  (require (>= (belief (consensus (decay op 900000) (decay op 800000))) 500000) "high_b"))`
		r2 := Compile(srcDerived, CompileOptions{})
		if r2.Ok || !slices.Contains(diagCodes(r2), "E_EPISTEMIC_ECHO_CHAMBER") {
			t.Fatalf("expected E_EPISTEMIC_ECHO_CHAMBER for shared-source derived opinions, got ok=%v diags=%+v", r2.Ok, r2.Diagnostics)
		}

		// Runtime OpinionConsensus with overlapping Ancestry bitmasks
		w1 := OpinionVal{B: 600000, D: 100000, U: 300000, A: 500000, Ancestry: 0x05}
		w2 := OpinionVal{B: 700000, D: 100000, U: 200000, A: 500000, Ancestry: 0x03}
		if _, err := OpinionConsensus(w1, w2); err == nil || !strings.Contains(err.Error(), "E_EPISTEMIC_ECHO_CHAMBER") {
			t.Fatalf("expected runtime E_EPISTEMIC_ECHO_CHAMBER for overlapping ancestry, got err=%v", err)
		}

		// Disjoint ancestry succeeds cleanly
		w3 := OpinionVal{B: 700000, D: 100000, U: 200000, A: 500000, Ancestry: 0x02}
		fused, err := OpinionConsensus(w1, w3)
		if err != nil {
			t.Fatalf("expected disjoint ancestry consensus to succeed, got %v", err)
		}
		if fused.Ancestry != 0x07 || !fused.Valid() {
			t.Fatalf("unexpected fused opinion: %+v", fused)
		}
	})

	t.Run("variable_by_variable_scale_mul_forbidden", func(t *testing.T) {
		src := `(transform nonlinear_mul
  (inputs (price (int 0 1000)) (rate (int 1 100)))
  (outputs (res (int 0 100000)))
  (emit res (scale_mul price rate 100 round_half_even)))`
		r := Compile(src, CompileOptions{})
		if r.Ok || !slices.Contains(diagCodes(r), "E_NONLINEAR_ARITH_FORBIDDEN") {
			t.Fatalf("expected E_NONLINEAR_ARITH_FORBIDDEN, got ok=%v diags=%+v", r.Ok, r.Diagnostics)
		}
	})

	t.Run("broken_ensures_postcondition_with_z3_counterexample", func(t *testing.T) {
		src := `(transform broken_ensures
  (inputs (x (int 0 100)))
  (outputs (y (int 0 200)))
  (emit y (+ x 10))
  (ensures (<= y 50) "y_must_be_le_50"))`
		r := Compile(src, CompileOptions{Z3: true})
		if r.Ok {
			t.Fatalf("expected failure on broken ensures")
		}
		var found *Diagnostic
		for i := range r.Diagnostics {
			if r.Diagnostics[i].Code == "E_POSTCONDITION_VIOLATED" {
				found = &r.Diagnostics[i]
				break
			}
		}
		if found == nil {
			t.Fatalf("expected E_POSTCONDITION_VIOLATED, got %+v", r.Diagnostics)
		}
		if found.Counterexample == nil {
			t.Fatalf("expected Z3 counterexample on E_POSTCONDITION_VIOLATED diagnostic, got nil")
		}
	})
}

// ============================================================================
// 3. Product Automaton 2-Gate Diamond Bypass & MPST Protocol Verification
// ============================================================================

func TestOmegaProductAutomatonAndMPST(t *testing.T) {
	t.Run("interleaved_two_gate_diamond_bypass_caught_with_exact_path", func(t *testing.T) {
		// Path A (valid): s0 -> s1 (passes g1) -> s2 (passes g2) -> merge -> done (effects fire)
		// Path B (bypass): s0 -> s1 (passes g1) -> s2 (passes g2) -> detour (clears_gates g1) -> merge -> done (effects fire)
		// Both paths converge at merge; stateless checks mistakenly assume merge has g1/g2, while product automaton S x 2^|G| catches it.
		src := `(flow diamond_two_gate
  (states s0 s1 s2 detour merge done)
  (start s0)
  (ends done)
  (effects fire)
  (gates g1 g2)
  (require_gate fire g1)
  (require_gate fire g2)
  (edge s0 s1 (action "pass_g1") (passes g1))
  (edge s1 s2 (action "pass_g2") (passes g2))
  (edge s2 merge (action "direct_merge"))
  (edge s2 detour (action "edit_payload") (clears_gates g1))
  (edge detour merge (action "rejoin_merge"))
  (edge merge done (action "execute") (effects fire)))`

		ast, diags := ParseProgram(src)
		if HasError(diags) {
			t.Fatalf("ParseProgram failed: %+v", diags)
		}
		if cDiags := CheckProgram(&ast); HasError(cDiags) {
			t.Fatalf("CheckProgram failed: %+v", cDiags)
		}

		flowDiags := VerifyFlows(ast)
		var bypass *Diagnostic
		for i := range flowDiags {
			if flowDiags[i].Code == "E_GATE_BYPASS" {
				bypass = &flowDiags[i]
				break
			}
		}
		if bypass == nil {
			t.Fatalf("expected VerifyFlows to catch E_GATE_BYPASS, got %+v", flowDiags)
		}

		cex, ok := bypass.Counterexample.(map[string]any)
		if !ok {
			t.Fatalf("expected map counterexample on E_GATE_BYPASS, got %T", bypass.Counterexample)
		}
		if cex["missing_gate"] != "g1" || cex["effect"] != "fire" {
			t.Fatalf("unexpected counterexample fields: %+v", cex)
		}
		gotPath, ok := cex["bypass_path"].([]string)
		if !ok {
			t.Fatalf("expected []string bypass_path, got %T (%+v)", cex["bypass_path"], cex["bypass_path"])
		}
		wantPath := []string{"s0", "s1", "s2", "detour", "merge", "done"}
		if !slices.Equal(gotPath, wantPath) {
			t.Fatalf("exact bypass_path mismatch: got %v, want %v", gotPath, wantPath)
		}
	})

	t.Run("mpst_causal_gap_and_unbounded_loop", func(t *testing.T) {
		causalGapSrc := `(protocol broken_causal
  (roles alice bob charlie)
  (step s1 (from alice) (to bob) (msg ping (int 1 10)))
  (step s2 (from charlie) (to alice) (msg surprise (int 1 10))))`
		r1 := Compile(causalGapSrc, CompileOptions{})
		if r1.Ok || !slices.Contains(diagCodes(r1), "E_PROTOCOL_CAUSAL_GAP") {
			t.Fatalf("expected E_PROTOCOL_CAUSAL_GAP, got ok=%v diags=%+v", r1.Ok, r1.Diagnostics)
		}

		unboundedSrc := `(protocol broken_loop
  (roles buyer seller)
  (budget turns 5)
  (step s1 (from buyer) (to seller) (msg offer (int 1 100)))
  (choice (at seller)
    (branch accept
      (step s2_ok (from seller) (to buyer) (msg done (int 1 100))))
    (branch counter
      (step s2_retry (from seller) (to buyer) (msg counter (int 1 100)))
      (loop_to s1))))`
		r2 := Compile(unboundedSrc, CompileOptions{})
		if r2.Ok || !slices.Contains(diagCodes(r2), "E_PROTOCOL_UNBOUNDED_LOOP") {
			t.Fatalf("expected E_PROTOCOL_UNBOUNDED_LOOP, got ok=%v diags=%+v", r2.Ok, r2.Diagnostics)
		}

		// Valid 3-role protocol in examples/omega_supply_chain.alang passes --z3 --strict
		valid := Compile(readRel(t, "examples/omega_supply_chain.alang"), CompileOptions{
			Z3: true, Strict: true, SourceName: "omega_supply_chain.alang",
		})
		if !valid.Ok || valid.Summary.Errors != 0 || valid.Summary.Warnings != 0 || valid.Summary.Z3 != "ok" {
			t.Fatalf("expected omega_supply_chain to pass --z3 --strict, got ok=%v summary=%+v diags=%+v", valid.Ok, valid.Summary, valid.Diagnostics)
		}
	})
}

// ============================================================================
// 4. Proof-Carrying Code Certificate Issuance & Tamper Detection (Chaos Ω-2)
// ============================================================================

func TestOmegaProofCertificateTamperDetection(t *testing.T) {
	src := readRel(t, "examples/omega_supply_chain.alang")
	res := Compile(src, CompileOptions{Z3: true, Strict: true, SourceName: "omega_supply_chain.alang"})
	if !res.Ok || len(res.Proofs) < 2 {
		t.Fatalf("expected omega_supply_chain compile ok with >=2 proofs, got ok=%v proofs=%d diags=%+v", res.Ok, len(res.Proofs), res.Diagnostics)
	}

	_, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		t.Fatalf("GenerateEd25519KeyPair: %v", err)
	}
	certs, err := IssueProofCertificates(res.Ast, res.Proofs, privHex)
	if err != nil {
		t.Fatalf("IssueProofCertificates: %v", err)
	}
	if len(certs) != len(res.Proofs) {
		t.Fatalf("cert count mismatch: got %d, want %d", len(certs), len(res.Proofs))
	}

	for _, c := range certs {
		if err := VerifyProofCertificate(c, res.Ast); err != nil {
			t.Fatalf("VerifyProofCertificate failed on valid cert %s: %v", c.Unit, err)
		}
	}

	cloneCert := func(c ProofCertificate) ProofCertificate {
		raw, _ := json.Marshal(c)
		var out ProofCertificate
		_ = json.Unmarshal(raw, &out)
		return out
	}

	target := certs[0]

	t.Run("tamper_witness_value", func(t *testing.T) {
		bad := cloneCert(target)
		if bad.Witness == nil {
			bad.Witness = map[string]any{}
		}
		bad.Witness["discount_bps"] = int64(4999) // Exceeds 3500 cap; tampered witness
		err := VerifyProofCertificate(bad, res.Ast)
		if err == nil || !strings.Contains(err.Error(), "E_INVALID_PROOF_CERTIFICATE") {
			t.Fatalf("expected E_INVALID_PROOF_CERTIFICATE on tampered witness, got %v", err)
		}

		// Even if an attacker strips the signature and recomputes the digest, VM replay must reject the invalid witness.
		unsignedBad := cloneCert(target)
		unsignedBad.PubKeyHex = ""
		unsignedBad.SignatureHex = ""
		if unsignedBad.Unit == "procurement_invariants" {
			unsignedBad.Witness["discount_bps"] = int64(4999)
		} else {
			unsignedBad.Witness["ai_est"] = float64(0.00)
		}
		unsignedBad.Digest, _ = computeProofCertDigest(unsignedBad)
		if err := VerifyProofCertificate(unsignedBad, res.Ast); err == nil || !strings.Contains(err.Error(), "E_INVALID_PROOF_CERTIFICATE") {
			t.Fatalf("expected VM witness replay E_INVALID_PROOF_CERTIFICATE, got %v", err)
		}
	})

	t.Run("tamper_module_hash", func(t *testing.T) {
		bad := cloneCert(target)
		if strings.HasPrefix(bad.ModuleHash, "0") {
			bad.ModuleHash = "f" + bad.ModuleHash[1:]
		} else {
			bad.ModuleHash = "0" + bad.ModuleHash[1:]
		}
		err := VerifyProofCertificate(bad, res.Ast)
		if err == nil || !strings.Contains(err.Error(), "E_INVALID_PROOF_CERTIFICATE") {
			t.Fatalf("expected E_INVALID_PROOF_CERTIFICATE on tampered module_hash, got %v", err)
		}
	})

	t.Run("tamper_signature_hex", func(t *testing.T) {
		bad := cloneCert(target)
		if strings.HasPrefix(bad.SignatureHex, "a") {
			bad.SignatureHex = "b" + bad.SignatureHex[1:]
		} else {
			bad.SignatureHex = "a" + bad.SignatureHex[1:]
		}
		err := VerifyProofCertificate(bad, res.Ast)
		if err == nil || !strings.Contains(err.Error(), "E_INVALID_PROOF_CERTIFICATE") {
			t.Fatalf("expected E_INVALID_PROOF_CERTIFICATE on tampered signature, got %v", err)
		}
	})
}

// ============================================================================
// 5. Memory Evolution Lattice, Semilattice Merge & MemoryIndex (Chaos Ω-4)
// ============================================================================

func TestOmegaMemoryLatticeSemilatticeAndIndex(t *testing.T) {
	baseMem := `(module "mem_evo")
(memory pricing_policy
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (price (int 10 1000)) (discount (int 0 50)))
  (invariant (<= discount 30) "disc_cap"))`

	t.Run("evolve_equivalent_noop", func(t *testing.T) {
		equivMem := `(module "mem_evo")
(memory pricing_policy
  (epoch 2)
  (parent_hash "h1")
  (evolution tighten)
  (inputs (price (int 10 1000)) (discount (int 0 50)))
  (invariant (and (<= discount 30) (>= discount 0)) "disc_cap"))`
		rep, err := EvolveMemory(baseMem, equivMem, "pricing_policy", false)
		if err != nil {
			t.Fatalf("EvolveMemory equiv: %v", err)
		}
		if !rep.Ok || rep.Status != MemEvoNoop {
			t.Fatalf("expected EQUIVALENT_NOOP, got %+v", rep)
		}
	})

	t.Run("evolve_strict_tightening_and_collapse_warning", func(t *testing.T) {
		normalTight := `(module "mem_evo")
(memory pricing_policy
  (epoch 2)
  (parent_hash "h1")
  (evolution tighten)
  (inputs (price (int 10 1000)) (discount (int 0 50)))
  (invariant (<= discount 20) "disc_cap"))`
		rep1, err := EvolveMemory(baseMem, normalTight, "pricing_policy", false)
		if err != nil {
			t.Fatalf("EvolveMemory tight: %v", err)
		}
		if !rep1.Ok || rep1.Status != MemEvoTighten || slices.Contains(rep1.Warnings, "W_OVERCONSTRAINED_COLLAPSE") {
			t.Fatalf("expected normal STRICT_TIGHTENING without collapse warning, got %+v", rep1)
		}

		// >95% domain shrink -> W_OVERCONSTRAINED_COLLAPSE
		collapsedTight := `(module "mem_evo")
(memory pricing_policy
  (epoch 2)
  (parent_hash "h1")
  (evolution tighten)
  (inputs (price (int 10 1000)) (discount (int 0 50)))
  (invariant (<= discount 1) "disc_tiny")
  (invariant (and (>= price 500) (<= price 505)) "price_tiny"))`
		rep2, err := EvolveMemory(baseMem, collapsedTight, "pricing_policy", false)
		if err != nil {
			t.Fatalf("EvolveMemory collapse: %v", err)
		}
		if !rep2.Ok || rep2.Status != MemEvoTighten {
			t.Fatalf("expected STRICT_TIGHTENING, got %+v", rep2)
		}
		if !slices.Contains(rep2.Warnings, "W_OVERCONSTRAINED_COLLAPSE") || rep2.DomainSurvivalRatio >= 0.05 {
			t.Fatalf("expected W_OVERCONSTRAINED_COLLAPSE with ratio < 0.05, got %+v", rep2)
		}
	})

	t.Run("evolve_unauthorized_relaxation_blocked_and_authorized_allowed", func(t *testing.T) {
		relaxWithTighten := `(module "mem_evo")
(memory pricing_policy
  (epoch 2)
  (parent_hash "h1")
  (evolution tighten)
  (inputs (price (int 10 1000)) (discount (int 0 50)))
  (invariant (<= discount 40) "disc_cap"))`

		repBlocked1, err := EvolveMemory(baseMem, relaxWithTighten, "pricing_policy", false)
		if err != nil {
			t.Fatalf("EvolveMemory blocked1: %v", err)
		}
		if repBlocked1.Ok || repBlocked1.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" || len(repBlocked1.RelaxationWitness) == 0 {
			t.Fatalf("expected E_MEMORY_ILLEGAL_RELAXATION with witness, got %+v", repBlocked1)
		}

		relaxDeclared := `(module "mem_evo")
(memory pricing_policy
  (epoch 2)
  (parent_hash "h1")
  (evolution relax)
  (inputs (price (int 10 1000)) (discount (int 0 50)))
  (invariant (<= discount 40) "disc_cap"))`

		// Without humanAuthorized -> still blocked
		repBlocked2, err := EvolveMemory(baseMem, relaxDeclared, "pricing_policy", false)
		if err != nil {
			t.Fatalf("EvolveMemory blocked2: %v", err)
		}
		if repBlocked2.Ok || repBlocked2.ErrorCode != "E_MEMORY_ILLEGAL_RELAXATION" {
			t.Fatalf("expected E_MEMORY_ILLEGAL_RELAXATION without human auth, got %+v", repBlocked2)
		}

		// With (evolution relax) + humanAuthorized=true -> passes
		repAllowed, err := EvolveMemory(baseMem, relaxDeclared, "pricing_policy", true)
		if err != nil {
			t.Fatalf("EvolveMemory allowed: %v", err)
		}
		if !repAllowed.Ok || repAllowed.Status != MemEvoRelax {
			t.Fatalf("expected authorized CONTROLLED_RELAXATION, got %+v", repAllowed)
		}
	})

	t.Run("merge_memories_semilattice_compatible_and_conflicting", func(t *testing.T) {
		branchTW := `(module "regional")
(memory regional_policy
  (epoch 2)
  (parent_hash "base")
  (evolution tighten)
  (inputs (discount (int 0 50)) (margin (int 0 100)))
  (invariant (<= discount 30) "tw_disc_cap")
  (invariant (>= margin 10) "tw_margin_floor"))`

		branchJP := `(module "regional")
(memory regional_policy
  (epoch 2)
  (parent_hash "base")
  (evolution tighten)
  (inputs (discount (int 0 50)) (margin (int 0 100)))
  (invariant (<= discount 20) "jp_disc_cap")
  (invariant (>= margin 15) "jp_margin_floor"))`

		merged, err := MergeMemoriesSemilattice(branchTW, branchJP, "regional_policy")
		if err != nil {
			t.Fatalf("MergeMemoriesSemilattice compatible: %v", err)
		}
		if !merged.Ok {
			t.Fatalf("expected compatible semilattice merge ok, got %+v", merged)
		}
		if !slices.Contains(merged.PrunedRedundant, "tw_disc_cap") || !slices.Contains(merged.PrunedRedundant, "tw_margin_floor") {
			t.Fatalf("expected redundant TW invariants pruned, got pruned=%v kept=%v", merged.PrunedRedundant, merged.KeptInvariants)
		}
		if !slices.Contains(merged.KeptInvariants, "jp_disc_cap") || !slices.Contains(merged.KeptInvariants, "jp_margin_floor") {
			t.Fatalf("expected tighter JP invariants kept, got kept=%v", merged.KeptInvariants)
		}
		if merged.MergedAlang == "" || merged.MergedAlir == "" {
			t.Fatalf("expected non-empty MergedAlang and MergedAlir")
		}
		if r := Compile(merged.MergedAlang, CompileOptions{Z3: true}); !r.Ok {
			t.Fatalf("merged alang failed to compile: %+v", r.Diagnostics)
		}

		// Contradictory regional branches -> exact ConflictUnsatCore
		conflictA := `(module "conflict")
(memory price_guard
  (epoch 2)
  (parent_hash "base")
  (evolution tighten)
  (inputs (price (int 0 1000)))
  (invariant (<= price 100) "price_max_100"))`

		conflictB := `(module "conflict")
(memory price_guard
  (epoch 2)
  (parent_hash "base")
  (evolution tighten)
  (inputs (price (int 0 1000)))
  (invariant (>= price 200) "price_min_200"))`

		badMerge, err := MergeMemoriesSemilattice(conflictA, conflictB, "price_guard")
		if err != nil {
			t.Fatalf("MergeMemoriesSemilattice conflict: %v", err)
		}
		if badMerge.Ok {
			t.Fatalf("expected contradictory merge to fail")
		}
		if !slices.Contains(badMerge.ConflictUnsatCore, "price_max_100") || !slices.Contains(badMerge.ConflictUnsatCore, "price_min_200") {
			t.Fatalf("expected exact ConflictUnsatCore containing both conflicting invariants, got %v", badMerge.ConflictUnsatCore)
		}
	})

	t.Run("memory_index_interval_and_enum_query", func(t *testing.T) {
		src := `(module "idx_demo")
(memory small_tw
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (amount (int 1 100)) (region (enum "TW" "JP")))
  (invariant (> amount 0) "pos"))
(memory large_tw
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (amount (int 500 5000)) (region (enum "TW")))
  (invariant (>= amount 500) "large"))
(memory eu_only
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (amount (int 1 10000)) (region (enum "DE" "FR")))
  (invariant (> amount 0) "pos_eu"))`

		r := Compile(src, CompileOptions{})
		if !r.Ok {
			t.Fatalf("compile index spec failed: %+v", r.Diagnostics)
		}
		idx := BuildMemoryIndex(r.Ast)

		if got := idx.QueryApplicable(map[string]any{"amount": 50, "region": "TW"}); !slices.Equal(got, []string{"small_tw"}) {
			t.Fatalf("expected [small_tw], got %v", got)
		}
		if got := idx.QueryApplicable(map[string]any{"amount": 1000, "region": "TW"}); !slices.Equal(got, []string{"large_tw"}) {
			t.Fatalf("expected [large_tw], got %v", got)
		}
		if got := idx.QueryApplicable(map[string]any{"amount": 50, "region": "DE"}); !slices.Equal(got, []string{"eu_only"}) {
			t.Fatalf("expected [eu_only], got %v", got)
		}
		// Out-of-range interval -> no false matches
		if got := idx.QueryApplicable(map[string]any{"amount": 250, "region": "TW"}); len(got) != 0 {
			t.Fatalf("expected no matches for out-of-range amount=250 in TW, got %v", got)
		}
		// Out-of-enum value -> no false matches
		if got := idx.QueryApplicable(map[string]any{"amount": 50, "region": "US"}); len(got) != 0 {
			t.Fatalf("expected no matches for out-of-enum region=US, got %v", got)
		}
	})
}

// ============================================================================
// 6. Bounded E-Graph Saturation & MDL Anti-Unification Primitive Synthesis
// ============================================================================

func TestOmegaEGraphMDLSynthesis(t *testing.T) {
	src := `(module "egraph_mdl")

(rule check_price_a
  (inputs (a (int 1 1000)) (fee (int 0 200)))
  (require (not (not (> (+ a 0) 10))) "a_gt_10")
  (require (>= (scale_mul (+ a fee) 9500 10000 round_half_even) 10) "net_ge_10"))

(rule check_price_b
  (inputs (a (int 1 1000)) (fee (int 0 200)))
  (require (<= (scale_mul (+ a fee) 9500 10000 round_half_even) 1100) "net_le_1100")
  (require (>= (min (- fee 0) (- fee 0)) 0) "fee_nonneg"))

(transform compute_net
  (inputs (a (int 1 1000)) (fee (int 0 200)))
  (outputs (net (int 0 1200)) (alt (int 0 1200)))
  (emit net (scale_mul (+ (+ a 0) fee) 9500 10000 round_half_even))
  (emit alt (if true (scale_mul (+ a fee) 9500 10000 round_half_even) 0)))

(memory price_invariants
  (epoch 1) (parent_hash "genesis") (evolution tighten)
  (inputs (a (int 1 1000)) (fee (int 0 200)))
  (invariant (> (scale_mul (+ a fee) 9500 10000 round_half_even) 0) "net_positive"))`

	res := Compile(src, CompileOptions{})
	if !res.Ok {
		t.Fatalf("compile egraph spec failed: %+v", res.Diagnostics)
	}

	rep, err := CompressAndSynthesize(res.Ast)
	if err != nil {
		t.Fatalf("CompressAndSynthesize: %v", err)
	}
	if rep.RewritesApplied <= 0 {
		t.Fatalf("expected RewritesApplied > 0, got %+v", rep)
	}
	if rep.TotalSavedTokens <= 0 {
		t.Fatalf("expected TotalSavedTokens > 0, got %+v", rep)
	}
	if len(rep.Primitives) == 0 {
		t.Fatalf("expected len(Primitives) > 0, got %+v", rep)
	}
	for i := 1; i < len(rep.Primitives); i++ {
		if rep.Primitives[i].SavedTokens > rep.Primitives[i-1].SavedTokens {
			t.Fatalf("primitives not sorted descending by SavedTokens: %+v", rep.Primitives)
		}
	}
}

// ============================================================================
// 7. A2A Residual Zero-Token Negotiation, Principal Fencing & Parallel VM (Chaos Ω-1)
// ============================================================================

func TestOmegaA2AResidualAndCapabilityFencing(t *testing.T) {
	t.Run("a2a_residual_envelope_and_zero_token_optimize", func(t *testing.T) {
		buyerSrc := `(module "negotiation")
(memory buyer_policy
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (qty (int 1 500)) (unit_price (int 10 1000)) (lead_days (int 1 30)))
  (invariant (>= qty 100) "buyer_min_qty")
  (invariant (<= unit_price 250) "buyer_max_price")
  (invariant (<= lead_days 14) "buyer_max_lead"))`

		sellerSrc := `(module "negotiation")
(memory seller_policy
  (epoch 1) (parent_hash "g") (evolution tighten)
  (inputs (qty (int 1 500)) (unit_price (int 10 1000)) (lead_days (int 1 30)))
  (invariant (>= unit_price 180) "seller_min_price")
  (invariant (>= lead_days 7) "seller_min_lead"))`

		// Short-circuit immediate UNSAT when known input violates constraint
		unsatPkt, err := PartialEvalResidual(buyerSrc, "buyer_policy", map[string]any{"qty": int64(50)})
		if err != nil {
			t.Fatalf("PartialEvalResidual unsat: %v", err)
		}
		if !unsatPkt.UnsatImmediately || unsatPkt.ViolatedCode != "buyer_min_qty" {
			t.Fatalf("expected immediate UNSAT with buyer_min_qty, got %+v", unsatPkt)
		}

		// Valid partial evaluation folding qty=200
		pkt, err := PartialEvalResidual(buyerSrc, "buyer_policy", map[string]any{"qty": int64(200)})
		if err != nil {
			t.Fatalf("PartialEvalResidual valid: %v", err)
		}
		if pkt.UnsatImmediately || slices.Contains(pkt.UnknownFields, "qty") || pkt.ResidualAlir == "" || pkt.WorldHash == "" {
			t.Fatalf("unexpected ResidualPacket: %+v", pkt)
		}

		payload, err := json.Marshal(pkt)
		if err != nil {
			t.Fatalf("marshal residual packet: %v", err)
		}

		_, privHex, err := GenerateEd25519KeyPair()
		if err != nil {
			t.Fatalf("GenerateEd25519KeyPair: %v", err)
		}
		privRaw, _ := hex.DecodeString(privHex)
		priv := ed25519.PrivateKey(privRaw)

		env := A2AEnvelope{
			FencingToken:   42,
			ProtocolHash:   sha256.Sum256([]byte("buyer_seller_negotiation")),
			MemoryHash:     sha256.Sum256([]byte(pkt.WorldHash)),
			StateID:        1,
			TurnCounter:    1,
			DeadlineMicros: 1_500_000,
			Payload:        payload,
		}
		wire, err := EncodeA2AEnvelope(env, priv)
		if err != nil {
			t.Fatalf("EncodeA2AEnvelope: %v", err)
		}
		// 128-byte header + 64-byte Ed25519 sig + 32-byte PubKey + payload
		wantWireLen := 128 + ed25519.SignatureSize + ed25519.PublicKeySize + len(payload)
		if len(wire) != wantWireLen || string(wire[:4]) != "AL2A" {
			t.Fatalf("unexpected A2A wire format: len=%d (want %d), magic=%q", len(wire), wantWireLen, string(wire[:4]))
		}

		decoded, err := DecodeAndVerifyA2AEnvelope(wire)
		if err != nil {
			t.Fatalf("DecodeAndVerifyA2AEnvelope: %v", err)
		}
		if decoded.FencingToken != 42 || decoded.StateID != 1 || !bytes.Equal(decoded.Payload, payload) {
			t.Fatalf("decoded envelope mismatch: %+v", decoded)
		}

		// Tamper with 1 bit in wire -> E_INVALID_A2A_SIGNATURE
		tampered := slices.Clone(wire)
		tampered[len(tampered)-3] ^= 0x01
		if _, err := DecodeAndVerifyA2AEnvelope(tampered); err == nil || !strings.Contains(err.Error(), "E_INVALID_A2A_SIGNATURE") {
			t.Fatalf("expected E_INVALID_A2A_SIGNATURE on tampered A2A wire, got %v", err)
		}

		// Unmarshal residual and solve with minimize & maximize objectives (0 LLM tokens)
		var recvPkt ResidualPacket
		if err := json.Unmarshal(decoded.Payload, &recvPkt); err != nil {
			t.Fatalf("unmarshal decoded payload: %v", err)
		}

		minRes, err := SolveResidualA2A(sellerSrc, "seller_policy", recvPkt, map[string]string{"unit_price": "minimize"})
		if err != nil {
			t.Fatalf("SolveResidualA2A minimize: %v", err)
		}
		if !minRes.Ok || minRes.Status != "optimal" || minRes.Witness["unit_price"] != int64(180) {
			t.Fatalf("expected optimal unit_price=180, got %+v", minRes)
		}

		maxRes, err := SolveResidualA2A(sellerSrc, "seller_policy", recvPkt, map[string]string{"unit_price": "maximize"})
		if err != nil {
			t.Fatalf("SolveResidualA2A maximize: %v", err)
		}
		if !maxRes.Ok || maxRes.Status != "optimal" || maxRes.Witness["unit_price"] != int64(250) {
			t.Fatalf("expected optimal unit_price=250, got %+v", maxRes)
		}
	})

	t.Run("step_flow_vm_principal_bound_gates_and_fencing_replay", func(t *testing.T) {
		src := readRel(t, "examples/omega_supply_chain.alang")
		res := Compile(src, CompileOptions{Z3: true, Strict: true, SourceName: "omega_supply_chain.alang"})
		if !res.Ok {
			t.Fatalf("compile omega_supply_chain failed: %+v", res.Diagnostics)
		}

		ctx, err := CreateFlowCtxVM(res.Ast, "order_execution")
		if err != nil {
			t.Fatalf("CreateFlowCtxVM: %v", err)
		}
		fencing := NewFencingTracker()

		validMemInput := map[string]any{
			"req":          map[string]any{"sku": "SKU-001", "qty": int64(10), "unit_price": 120.00},
			"cost":         100.00,
			"discount_bps": int64(1000),
		}

		// Step 1: submit_quote (passes procurement_invariants memory)
		s1 := StepFlowVM(res.Ast, "order_execution", ctx, "submit_quote", map[string]map[string]any{
			"procurement_invariants": validMemInput,
		}, nil, fencing)
		if !s1.Ok || s1.Ctx.State != "quoted" {
			t.Fatalf("submit_quote failed: %+v", s1)
		}

		_, agentPriv, _ := GenerateEd25519KeyPair()
		_, verifierPriv, _ := GenerateEd25519KeyPair()
		_, humanPriv, _ := GenerateEd25519KeyPair()
		futureExp := time.Now().Add(time.Hour).UnixMicro()

		// Agent token trying to forge verifier gate -> E_PRINCIPAL_UNAUTHORIZED
		agentTok, err := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "agent",
			PrincipalID:      "agent-rogue",
			AllowedGates:     []string{"fin_verify", "cfo_sign"},
			FencingToken:     10,
			ExpiresUnixMicro: futureExp,
		}, agentPriv)
		if err != nil {
			t.Fatalf("SignCapabilityToken agent: %v", err)
		}
		badAgentStep := StepFlowVM(res.Ast, "order_execution", s1.Ctx, "verify_finance", nil, &agentTok, fencing)
		if badAgentStep.Ok || !strings.Contains(badAgentStep.Error, "E_PRINCIPAL_UNAUTHORIZED") {
			t.Fatalf("expected E_PRINCIPAL_UNAUTHORIZED for agent on verifier gate, got %+v", badAgentStep)
		}

		// Valid verifier token with FencingToken=10 -> succeeds
		verTok, err := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "verifier",
			PrincipalID:      "verifier-z3",
			AllowedGates:     []string{"fin_verify"},
			FencingToken:     10,
			ExpiresUnixMicro: futureExp,
		}, verifierPriv)
		if err != nil {
			t.Fatalf("SignCapabilityToken verifier: %v", err)
		}
		s2 := StepFlowVM(res.Ast, "order_execution", s1.Ctx, "verify_finance", nil, &verTok, fencing)
		if !s2.Ok || s2.Ctx.State != "fin_checked" {
			t.Fatalf("verify_finance failed: %+v", s2)
		}

		// Agent token trying to forge human gate -> E_PRINCIPAL_UNAUTHORIZED
		badAgentHuman := StepFlowVM(res.Ast, "order_execution", s2.Ctx, "cfo_approve", nil, &agentTok, fencing)
		if badAgentHuman.Ok || !strings.Contains(badAgentHuman.Error, "E_PRINCIPAL_UNAUTHORIZED") {
			t.Fatalf("expected E_PRINCIPAL_UNAUTHORIZED for agent on human gate, got %+v", badAgentHuman)
		}

		// Valid human token with STALE/replayed FencingToken=10 -> E_STALE_FENCING_TOKEN
		staleHumanTok, err := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "human",
			PrincipalID:      "cfo-alice",
			AllowedGates:     []string{"cfo_sign"},
			FencingToken:     10,
			ExpiresUnixMicro: futureExp,
		}, humanPriv)
		if err != nil {
			t.Fatalf("SignCapabilityToken stale human: %v", err)
		}
		staleStep := StepFlowVM(res.Ast, "order_execution", s2.Ctx, "cfo_approve", nil, &staleHumanTok, fencing)
		if staleStep.Ok || !strings.Contains(staleStep.Error, "E_STALE_FENCING_TOKEN") {
			t.Fatalf("expected E_STALE_FENCING_TOKEN for replayed fencing token, got %+v", staleStep)
		}

		// Valid human token with strictly increasing FencingToken=11 -> succeeds
		validHumanTok, err := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "human",
			PrincipalID:      "cfo-alice",
			AllowedGates:     []string{"cfo_sign"},
			FencingToken:     11,
			ExpiresUnixMicro: futureExp,
		}, humanPriv)
		if err != nil {
			t.Fatalf("SignCapabilityToken valid human: %v", err)
		}
		s3 := StepFlowVM(res.Ast, "order_execution", s2.Ctx, "cfo_approve", nil, &validHumanTok, fencing)
		if !s3.Ok || s3.Ctx.State != "cfo_approved" {
			t.Fatalf("cfo_approve failed: %+v", s3)
		}

		// Final step fires effect erp_commit
		s4 := StepFlowVM(res.Ast, "order_execution", s3.Ctx, "commit_erp", nil, nil, fencing)
		if !s4.Ok || s4.Ctx.State != "committed" || !slices.Equal(s4.Effects, []string{"erp_commit"}) {
			t.Fatalf("commit_erp failed: %+v", s4)
		}
	})

	t.Run("eval_batch_parallel_vm_1000_rows_deterministic", func(t *testing.T) {
		src := readRel(t, "examples/omega_supply_chain.alang")
		res := Compile(src, CompileOptions{Z3: true, Strict: true, SourceName: "omega_supply_chain.alang"})
		if !res.Ok {
			t.Fatalf("compile failed: %+v", res.Diagnostics)
		}

		const N = 1000
		rows := make([]map[string]any, N)
		wantOk := make([]bool, N)
		wantErrs := make([][]string, N)
		for i := 0; i < N; i++ {
			cost := float64(50 + (i % 100))
			var unitPrice float64
			var disc int64
			switch i % 4 {
			case 0: // Valid
				unitPrice = cost + 25.00
				disc = 1500
				wantOk[i] = true
			case 1: // Price below cost
				unitPrice = cost - 5.00
				disc = 1000
				wantOk[i] = false
				wantErrs[i] = []string{"price_below_cost"}
			case 2: // Discount exceeds cap
				unitPrice = cost + 10.00
				disc = 4000
				wantOk[i] = false
				wantErrs[i] = []string{"discount_exceeds_cap"}
			case 3: // Both violations
				unitPrice = cost - 1.00
				disc = 4500
				wantOk[i] = false
				wantErrs[i] = []string{"price_below_cost", "discount_exceeds_cap"}
			}
			rows[i] = map[string]any{
				"req": map[string]any{
					"sku":        fmt.Sprintf("SKU-%04d", i),
					"qty":        int64(1 + (i % 50)),
					"unit_price": unitPrice,
				},
				"cost":         cost,
				"discount_bps": disc,
			}
		}

		run1 := EvalBatchParallelVM(res.Ast, "procurement_invariants", rows)
		run2 := EvalBatchParallelVM(res.Ast, "procurement_invariants", rows)
		if len(run1) != N || len(run2) != N {
			t.Fatalf("unexpected batch result len: %d, %d", len(run1), len(run2))
		}
		for i := 0; i < N; i++ {
			if run1[i].Ok != wantOk[i] || !slices.Equal(run1[i].Errors, wantErrs[i]) {
				t.Fatalf("row %d mismatch: got %+v, want ok=%v errs=%v", i, run1[i], wantOk[i], wantErrs[i])
			}
			if run2[i].Ok != run1[i].Ok || !slices.Equal(run2[i].Errors, run1[i].Errors) {
				t.Fatalf("row %d non-deterministic between runs: %+v vs %+v", i, run1[i], run2[i])
			}
		}
	})
}

// ============================================================================
// 8. Five-Target Bit-Exact Parity & Dual-Brain Skill E2E (Chaos Ω-5)
// ============================================================================

type parityTransformOut struct {
	Ok     bool           `json:"ok"`
	Value  map[string]any `json:"value,omitempty"`
	Errors []string       `json:"errors,omitempty"`
}

type parityCheckOut struct {
	Ok     bool     `json:"ok"`
	Errors []string `json:"errors,omitempty"`
}

type parityFlowStepOut struct {
	Ok      bool     `json:"ok"`
	State   string   `json:"state,omitempty"`
	Effects []string `json:"effects,omitempty"`
	Error   string   `json:"error,omitempty"`
}

type parityBundleResult struct {
	Rounding  []parityTransformOut `json:"rounding"`
	MemChecks []parityCheckOut     `json:"mem_checks"`
	FlowSteps []parityFlowStepOut  `json:"flow_steps"`
	SupplyMem []parityCheckOut     `json:"supply_mem"`
	SupplyTr  []parityTransformOut `json:"supply_tr"`
	SupplyFl  []parityFlowStepOut  `json:"supply_fl"`
}

func canonicalParityJSON(t *testing.T, v parityBundleResult) string {
	t.Helper()
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatalf("marshal parity result: %v", err)
	}
	// Unmarshal to generic JSON and re-marshal to normalize int64/float64 and key ordering.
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

func TestOmegaFiveTargetBitExactParityAndSkillE2E(t *testing.T) {
	paritySpec := `(module "omega_parity")
(skill "omega-parity" (when "Cross-target bit-level parity test: fixed-point banker's rounding, record, opinion, memory, and flow"))

(type ItemRec (record (sku (str 2 16)) (val (int -1000 1000)) (price (decimal -1000.00 1000.00 2))))

(memory item_guard
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs (item ItemRec) (op opinion))
  (invariant (>= (belief op) 500000) "op_belief_low")
  (invariant (>= (get item price) -500.00) "price_too_low"))

(transform round_matrix
  (inputs (item ItemRec) (op opinion))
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
  (emit decayed_b (belief (decay op 800000))))

(flow parity_flow
  (states init checked approved done)
  (start init)
  (ends done)
  (effects dispatch)
  (gates mgr_ok)
  (require_gate dispatch mgr_ok)
  (require_memory dispatch item_guard)
  (edge init checked (action "validate") (requires_memory item_guard))
  (edge checked approved (action "approve") (passes mgr_ok))
  (edge approved done (action "ship") (effects dispatch)))`

	supplySpec := readRel(t, "examples/omega_supply_chain.alang")

	parityRes := Compile(paritySpec, CompileOptions{Z3: true, Strict: true, SourceName: "omega_parity.alang"})
	if !parityRes.Ok {
		t.Fatalf("compile paritySpec failed: %+v", parityRes.Diagnostics)
	}
	supplyRes := Compile(supplySpec, CompileOptions{Z3: true, Strict: true, SourceName: "omega_supply_chain.alang"})
	if !supplyRes.Ok {
		t.Fatalf("compile supplySpec failed: %+v", supplyRes.Diagnostics)
	}

	// Shared input vectors covering positive/negative .5 banker's rounding ties: val in {1, 3, 5, -1, -3, -5} and matching decimals 0.01..0.05.
	type roundCase struct {
		SKU   string
		Val   int64
		Price float64
		Op    OpinionVal
	}
	roundCases := []roundCase{
		{SKU: "T1", Val: 1, Price: 0.01, Op: OpinionVal{B: 750000, D: 100000, U: 150000, A: 500000}},
		{SKU: "T2", Val: 3, Price: 0.03, Op: OpinionVal{B: 800000, D: 50000, U: 150000, A: 600000}},
		{SKU: "T3", Val: 5, Price: 0.05, Op: OpinionVal{B: 900000, D: 50000, U: 50000, A: 500000}},
		{SKU: "T4", Val: -1, Price: -0.01, Op: OpinionVal{B: 600000, D: 200000, U: 200000, A: 400000}},
		{SKU: "T5", Val: -3, Price: -0.03, Op: OpinionVal{B: 500000, D: 300000, U: 200000, A: 700000}},
		{SKU: "T6", Val: -5, Price: -0.05, Op: OpinionVal{B: 850000, D: 100000, U: 50000, A: 500000}},
	}

	// Verify expected banker's rounding results directly first so all five targets cannot agree on a wrong value.
	expectedHalfEven := []int64{0, 2, 2, 0, -2, -2}
	expectedFloor := []int64{0, 1, 2, -1, -2, -3}
	expectedCeil := []int64{1, 2, 3, 0, -1, -2}

	memCaseGood := map[string]any{
		"item": map[string]any{"sku": "OK1", "val": int64(3), "price": 12.50},
		"op":   map[string]any{"b": int64(800000), "d": int64(100000), "u": int64(100000), "a": int64(500000)},
	}
	memCaseBad := map[string]any{
		"item": map[string]any{"sku": "BAD", "val": int64(-3), "price": -600.00},
		"op":   map[string]any{"b": int64(300000), "d": int64(500000), "u": int64(200000), "a": int64(500000)},
	}

	supplyMemGood := map[string]any{
		"req":          map[string]any{"sku": "SC-100", "qty": int64(25), "unit_price": 150.00},
		"cost":         120.00,
		"discount_bps": int64(2000),
	}
	supplyMemBad := map[string]any{
		"req":          map[string]any{"sku": "SC-200", "qty": int64(10), "unit_price": 90.00},
		"cost":         120.00,
		"discount_bps": int64(4000),
	}
	supplyTrCases := []map[string]any{
		{"ai_est": 100.05, "confidence": map[string]any{"b": int64(850000), "d": int64(50000), "u": int64(100000), "a": int64(500000)}},
		{"ai_est": 100.03, "confidence": map[string]any{"b": int64(900000), "d": int64(50000), "u": int64(50000), "a": int64(500000)}},
		{"ai_est": 100.00, "confidence": map[string]any{"b": int64(600000), "d": int64(200000), "u": int64(200000), "a": int64(500000)}}, // fails quorum_not_met
	}

	// ============================================================
	// Target 1: Native Go VM
	// ============================================================
	var vmOut parityBundleResult
	for i, rc := range roundCases {
		r := EvalTransformVM(parityRes.Ast, "round_matrix", map[string]any{
			"item": map[string]any{"sku": rc.SKU, "val": rc.Val, "price": rc.Price},
			"op":   rc.Op,
		})
		if !r.Ok {
			t.Fatalf("VM round_matrix case %d failed: %+v", i, r)
		}
		if r.Value["half_even"] != expectedHalfEven[i] || r.Value["floor_val"] != expectedFloor[i] || r.Value["ceil_val"] != expectedCeil[i] {
			t.Fatalf("VM rounding math mismatch on val=%d: got (%v,%v,%v), want (%d,%d,%d)",
				rc.Val, r.Value["half_even"], r.Value["floor_val"], r.Value["ceil_val"],
				expectedHalfEven[i], expectedFloor[i], expectedCeil[i])
		}
		vmOut.Rounding = append(vmOut.Rounding, parityTransformOut{Ok: r.Ok, Value: r.Value, Errors: r.Errors})
	}
	for _, mc := range []map[string]any{memCaseGood, memCaseBad} {
		r := EvalMemoryVM(parityRes.Ast, "item_guard", mc)
		vmOut.MemChecks = append(vmOut.MemChecks, parityCheckOut{Ok: r.Ok, Errors: r.Errors})
	}
	{
		ctx, _ := CreateFlowCtxVM(parityRes.Ast, "parity_flow")
		s1 := StepFlowVM(parityRes.Ast, "parity_flow", ctx, "validate", map[string]map[string]any{"item_guard": memCaseGood}, nil, nil)
		s2 := StepFlowVM(parityRes.Ast, "parity_flow", s1.Ctx, "approve", nil, nil, nil)
		s3 := StepFlowVM(parityRes.Ast, "parity_flow", s2.Ctx, "ship", nil, nil, nil)
		for _, s := range []VMFlowStepResult{s1, s2, s3} {
			vmOut.FlowSteps = append(vmOut.FlowSteps, parityFlowStepOut{Ok: s.Ok, State: s.Ctx.State, Effects: s.Effects, Error: s.Error})
		}
	}
	for _, sc := range []map[string]any{supplyMemGood, supplyMemBad} {
		r := EvalMemoryVM(supplyRes.Ast, "procurement_invariants", sc)
		vmOut.SupplyMem = append(vmOut.SupplyMem, parityCheckOut{Ok: r.Ok, Errors: r.Errors})
	}
	for _, tc := range supplyTrCases {
		r := EvalTransformVM(supplyRes.Ast, "settle_ai_quote", tc)
		vmOut.SupplyTr = append(vmOut.SupplyTr, parityTransformOut{Ok: r.Ok, Value: r.Value, Errors: r.Errors})
	}
	{
		_, verPriv, _ := GenerateEd25519KeyPair()
		_, humPriv, _ := GenerateEd25519KeyPair()
		exp := time.Now().Add(time.Hour).UnixMicro()
		verTok, _ := SignCapabilityToken(CapabilityToken{PrincipalKind: "verifier", PrincipalID: "v1", AllowedGates: []string{"fin_verify"}, FencingToken: 1, ExpiresUnixMicro: exp}, verPriv)
		humTok, _ := SignCapabilityToken(CapabilityToken{PrincipalKind: "human", PrincipalID: "h1", AllowedGates: []string{"cfo_sign"}, FencingToken: 2, ExpiresUnixMicro: exp}, humPriv)
		ft := NewFencingTracker()
		ctx, _ := CreateFlowCtxVM(supplyRes.Ast, "order_execution")
		s1 := StepFlowVM(supplyRes.Ast, "order_execution", ctx, "submit_quote", map[string]map[string]any{"procurement_invariants": supplyMemGood}, nil, ft)
		s2 := StepFlowVM(supplyRes.Ast, "order_execution", s1.Ctx, "verify_finance", nil, &verTok, ft)
		s3 := StepFlowVM(supplyRes.Ast, "order_execution", s2.Ctx, "cfo_approve", nil, &humTok, ft)
		s4 := StepFlowVM(supplyRes.Ast, "order_execution", s3.Ctx, "commit_erp", nil, nil, ft)
		for _, s := range []VMFlowStepResult{s1, s2, s3, s4} {
			vmOut.SupplyFl = append(vmOut.SupplyFl, parityFlowStepOut{Ok: s.Ok, State: s.Ctx.State, Effects: s.Effects, Error: s.Error})
		}
	}
	wantJSON := canonicalParityJSON(t, vmOut)

	tmp := t.TempDir()

	// ============================================================
	// Target 2: Emitted Go (compiled & executed via `go test`)
	// ============================================================
	goDir := filepath.Join(tmp, "target_go")
	if err := os.MkdirAll(goDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(goDir, "go.mod"), []byte("module paritygo\n\ngo 1.27\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	// Use two packages to avoid duplicate AlangOpinion symbol collisions.
	goParityDir := filepath.Join(goDir, "p1")
	goSupplyDir := filepath.Join(goDir, "p2")
	_ = os.MkdirAll(goParityDir, 0o755)
	_ = os.MkdirAll(goSupplyDir, 0o755)
	if err := os.WriteFile(filepath.Join(goParityDir, "parity.go"), []byte(EmitGo(parityRes.Ast, "omega_parity.alang", "p1")), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(goSupplyDir, "supply.go"), []byte(EmitGo(supplyRes.Ast, "omega_supply_chain.alang", "p2")), 0o644); err != nil {
		t.Fatal(err)
	}
	goResultPath := filepath.Join(goDir, "go_out.json")
	goDriver := `package paritygo

import (
	"encoding/json"
	"os"
	"paritygo/p1"
	"paritygo/p2"
	"testing"
)

func TestEmitGoParity(t *testing.T) {
	type trOut struct {
		Ok     bool           ` + "`json:\"ok\"`" + `
		Value  map[string]any ` + "`json:\"value,omitempty\"`" + `
		Errors []string       ` + "`json:\"errors,omitempty\"`" + `
	}
	type chkOut struct {
		Ok     bool     ` + "`json:\"ok\"`" + `
		Errors []string ` + "`json:\"errors,omitempty\"`" + `
	}
	type flOut struct {
		Ok      bool     ` + "`json:\"ok\"`" + `
		State   string   ` + "`json:\"state,omitempty\"`" + `
		Effects []string ` + "`json:\"effects,omitempty\"`" + `
		Error   string   ` + "`json:\"error,omitempty\"`" + `
	}
	type bundle struct {
		Rounding  []trOut  ` + "`json:\"rounding\"`" + `
		MemChecks []chkOut ` + "`json:\"mem_checks\"`" + `
		FlowSteps []flOut  ` + "`json:\"flow_steps\"`" + `
		SupplyMem []chkOut ` + "`json:\"supply_mem\"`" + `
		SupplyTr  []trOut  ` + "`json:\"supply_tr\"`" + `
		SupplyFl  []flOut  ` + "`json:\"supply_fl\"`" + `
	}

	var out bundle
	rcases := []p1.RoundMatrixInput{
		{Item: p1.ItemRec{Sku: "T1", Val: 1, Price: 0.01}, Op: p1.AlangOpinion{B: 750000, D: 100000, U: 150000, A: 500000}},
		{Item: p1.ItemRec{Sku: "T2", Val: 3, Price: 0.03}, Op: p1.AlangOpinion{B: 800000, D: 50000, U: 150000, A: 600000}},
		{Item: p1.ItemRec{Sku: "T3", Val: 5, Price: 0.05}, Op: p1.AlangOpinion{B: 900000, D: 50000, U: 50000, A: 500000}},
		{Item: p1.ItemRec{Sku: "T4", Val: -1, Price: -0.01}, Op: p1.AlangOpinion{B: 600000, D: 200000, U: 200000, A: 400000}},
		{Item: p1.ItemRec{Sku: "T5", Val: -3, Price: -0.03}, Op: p1.AlangOpinion{B: 500000, D: 300000, U: 200000, A: 700000}},
		{Item: p1.ItemRec{Sku: "T6", Val: -5, Price: -0.05}, Op: p1.AlangOpinion{B: 850000, D: 100000, U: 50000, A: 500000}},
	}
	for _, rc := range rcases {
		r := p1.TransformRoundMatrix(rc)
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
		out.Rounding = append(out.Rounding, trOut{Ok: r.Ok, Value: val, Errors: r.Errors})
	}

	mgGood := p1.ItemGuardInput{Item: p1.ItemRec{Sku: "OK1", Val: 3, Price: 12.50}, Op: p1.AlangOpinion{B: 800000, D: 100000, U: 100000, A: 500000}}
	mgBad := p1.ItemGuardInput{Item: p1.ItemRec{Sku: "BAD", Val: -3, Price: -600.00}, Op: p1.AlangOpinion{B: 300000, D: 500000, U: 200000, A: 500000}}
	for _, m := range []p1.ItemGuardInput{mgGood, mgBad} {
		r := p1.CheckItemGuard(m)
		out.MemChecks = append(out.MemChecks, chkOut{Ok: r.Ok, Errors: r.Errors})
	}
	{
		ctx := p1.CreateParityFlow()
		s1 := p1.StepParityFlow(ctx, "validate", map[string]any{"item_guard": mgGood})
		s2 := p1.StepParityFlow(s1.Ctx, "approve", nil)
		s3 := p1.StepParityFlow(s2.Ctx, "ship", nil)
		for _, s := range []p1.ParityFlowStepResult{s1, s2, s3} {
			out.FlowSteps = append(out.FlowSteps, flOut{Ok: s.Ok, State: s.Ctx.State, Effects: s.Effects, Error: s.Error})
		}
	}

	smGood := p2.ProcurementInvariantsInput{Req: p2.QuoteReq{Sku: "SC-100", Qty: 25, UnitPrice: 150.00}, Cost: 120.00, DiscountBps: 2000}
	smBad := p2.ProcurementInvariantsInput{Req: p2.QuoteReq{Sku: "SC-200", Qty: 10, UnitPrice: 90.00}, Cost: 120.00, DiscountBps: 4000}
	for _, m := range []p2.ProcurementInvariantsInput{smGood, smBad} {
		r := p2.CheckProcurementInvariants(m)
		out.SupplyMem = append(out.SupplyMem, chkOut{Ok: r.Ok, Errors: r.Errors})
	}
	stCases := []p2.SettleAiQuoteInput{
		{AiEst: 100.05, Confidence: p2.AlangOpinion{B: 850000, D: 50000, U: 100000, A: 500000}},
		{AiEst: 100.03, Confidence: p2.AlangOpinion{B: 900000, D: 50000, U: 50000, A: 500000}},
		{AiEst: 100.00, Confidence: p2.AlangOpinion{B: 600000, D: 200000, U: 200000, A: 500000}},
	}
	for _, sc := range stCases {
		r := p2.TransformSettleAiQuote(sc)
		var val map[string]any
		if r.Ok {
			val = map[string]any{"approved_base": r.Value.ApprovedBase, "net_price": r.Value.NetPrice}
		}
		out.SupplyTr = append(out.SupplyTr, trOut{Ok: r.Ok, Value: val, Errors: r.Errors})
	}
	{
		ctx := p2.CreateOrderExecution()
		s1 := p2.StepOrderExecution(ctx, "submit_quote", map[string]any{"procurement_invariants": smGood})
		if deny := p2.StepOrderExecution(s1.Ctx, "verify_finance", nil); deny.Ok || deny.Error != "principal_forbidden:fin_verify:requires_verifier" {
			t.Fatalf("expected default StepOrderExecution to fail closed on verifier gate, got %+v", deny)
		}
		s2 := p2.StepOrderExecutionWithPrincipal(s1.Ctx, "verify_finance", nil, "verifier", nil)
		s3 := p2.StepOrderExecutionWithPrincipal(s2.Ctx, "cfo_approve", nil, "human", nil)
		s4 := p2.StepOrderExecution(s3.Ctx, "commit_erp", nil)
		for _, s := range []p2.OrderExecutionStepResult{s1, s2, s3, s4} {
			out.SupplyFl = append(out.SupplyFl, flOut{Ok: s.Ok, State: s.Ctx.State, Effects: s.Effects, Error: s.Error})
		}
	}

	b, err := json.Marshal(out)
	if err != nil {
		t.Fatal(err)
	}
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
		t.Fatalf("emitted Go `go test` failed:\n%s\nerr=%v", out, err)
	}
	goRaw, err := os.ReadFile(goResultPath)
	if err != nil {
		t.Fatalf("read go_out.json: %v", err)
	}
	var goOut parityBundleResult
	if err := json.Unmarshal(goRaw, &goOut); err != nil {
		t.Fatalf("unmarshal go_out.json: %v", err)
	}
	goJSON := canonicalParityJSON(t, goOut)
	if goJSON != wantJSON {
		t.Fatalf("Target 2 (Emitted Go) parity mismatch!\nVM: %s\nGo: %s", wantJSON, goJSON)
	}

	// ============================================================
	// Target 3: Emitted TypeScript (executed via `node`)
	// ============================================================
	tsDir := filepath.Join(tmp, "target_ts")
	_ = os.MkdirAll(tsDir, 0o755)
	if err := os.WriteFile(filepath.Join(tsDir, "parity.ts"), []byte(EmitTypeScript(parityRes.Ast, "omega_parity.alang")), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(tsDir, "supply.ts"), []byte(EmitTypeScript(supplyRes.Ast, "omega_supply_chain.alang")), 0o644); err != nil {
		t.Fatal(err)
	}
	tsRunner := `import * as p1 from './parity.ts';
import * as p2 from './supply.ts';

const rcases = [
  { item: { sku: 'T1', val: 1, price: 0.01 }, op: { b: 750000, d: 100000, u: 150000, a: 500000 } },
  { item: { sku: 'T2', val: 3, price: 0.03 }, op: { b: 800000, d: 50000, u: 150000, a: 600000 } },
  { item: { sku: 'T3', val: 5, price: 0.05 }, op: { b: 900000, d: 50000, u: 50000, a: 500000 } },
  { item: { sku: 'T4', val: -1, price: -0.01 }, op: { b: 600000, d: 200000, u: 200000, a: 400000 } },
  { item: { sku: 'T5', val: -3, price: -0.03 }, op: { b: 500000, d: 300000, u: 200000, a: 700000 } },
  { item: { sku: 'T6', val: -5, price: -0.05 }, op: { b: 850000, d: 100000, u: 50000, a: 500000 } },
];
const mgGood = { item: { sku: 'OK1', val: 3, price: 12.50 }, op: { b: 800000, d: 100000, u: 100000, a: 500000 } };
const mgBad = { item: { sku: 'BAD', val: -3, price: -600.00 }, op: { b: 300000, d: 500000, u: 200000, a: 500000 } };
const smGood = { req: { sku: 'SC-100', qty: 25, unit_price: 150.00 }, cost: 120.00, discount_bps: 2000 };
const smBad = { req: { sku: 'SC-200', qty: 10, unit_price: 90.00 }, cost: 120.00, discount_bps: 4000 };
const stCases = [
  { ai_est: 100.05, confidence: { b: 850000, d: 50000, u: 100000, a: 500000 } },
  { ai_est: 100.03, confidence: { b: 900000, d: 50000, u: 50000, a: 500000 } },
  { ai_est: 100.00, confidence: { b: 600000, d: 200000, u: 200000, a: 500000 } },
];

const normFlow = (s: any) => s.ok ? { ok: true, state: s.ctx.state, effects: s.effects } : { ok: false, error: s.error };

const pf0 = p1.create_parity_flow();
const pf1 = p1.step_parity_flow(pf0, 'validate', { item_guard: mgGood });
const pf2 = p1.step_parity_flow((pf1 as any).ctx, 'approve');
const pf3 = p1.step_parity_flow((pf2 as any).ctx, 'ship');

const sf0 = p2.create_order_execution();
const sf1 = p2.step_order_execution(sf0, 'submit_quote', { procurement_invariants: smGood });
const sfDeny = p2.step_order_execution((sf1 as any).ctx, 'verify_finance');
if (sfDeny.ok || sfDeny.error !== 'principal_forbidden:fin_verify:requires_verifier') {
  throw new Error('expected TS step_order_execution fail-closed on verifier gate: ' + JSON.stringify(sfDeny));
}
const sf2 = p2.step_order_execution((sf1 as any).ctx, 'verify_finance', undefined, { principal: 'verifier' });
const sf3 = p2.step_order_execution((sf2 as any).ctx, 'cfo_approve', undefined, { principal: 'human' });
const sf4 = p2.step_order_execution((sf3 as any).ctx, 'commit_erp');

const out = {
  rounding: rcases.map((c) => p1.transform_round_matrix(c)),
  mem_checks: [p1.check_item_guard(mgGood), p1.check_item_guard(mgBad)],
  flow_steps: [pf1, pf2, pf3].map(normFlow),
  supply_mem: [p2.check_procurement_invariants(smGood), p2.check_procurement_invariants(smBad)],
  supply_tr: stCases.map((c) => p2.transform_settle_ai_quote(c)),
  supply_fl: [sf1, sf2, sf3, sf4].map(normFlow),
};
console.log(JSON.stringify(out));
`
	tsRunnerPath := filepath.Join(tsDir, "runner.ts")
	if err := os.WriteFile(tsRunnerPath, []byte(tsRunner), 0o644); err != nil {
		t.Fatal(err)
	}
	tsRaw, err := exec.Command("node", tsRunnerPath).CombinedOutput()
	if err != nil {
		t.Fatalf("emitted TypeScript execution failed:\n%s\nerr=%v", tsRaw, err)
	}
	var tsOut parityBundleResult
	if err := json.Unmarshal(tsRaw, &tsOut); err != nil {
		t.Fatalf("unmarshal TS output: %v\nraw=%s", err, tsRaw)
	}
	tsJSON := canonicalParityJSON(t, tsOut)
	if tsJSON != wantJSON {
		t.Fatalf("Target 3 (Emitted TypeScript) parity mismatch!\nVM: %s\nTS: %s", wantJSON, tsJSON)
	}

	// ============================================================
	// Target 4: Emitted Python 3.12 (executed via `python`)
	// ============================================================
	pyDir := filepath.Join(tmp, "target_py")
	_ = os.MkdirAll(pyDir, 0o755)
	if err := os.WriteFile(filepath.Join(pyDir, "parity.py"), []byte(EmitPython(parityRes.Ast, "omega_parity.alang")), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(pyDir, "supply.py"), []byte(EmitPython(supplyRes.Ast, "omega_supply_chain.alang")), 0o644); err != nil {
		t.Fatal(err)
	}
	pyRunner := `import json
import parity as p1
import supply as p2

rcases = [
    {"item": {"sku": "T1", "val": 1, "price": 0.01}, "op": {"b": 750000, "d": 100000, "u": 150000, "a": 500000}},
    {"item": {"sku": "T2", "val": 3, "price": 0.03}, "op": {"b": 800000, "d": 50000, "u": 150000, "a": 600000}},
    {"item": {"sku": "T3", "val": 5, "price": 0.05}, "op": {"b": 900000, "d": 50000, "u": 50000, "a": 500000}},
    {"item": {"sku": "T4", "val": -1, "price": -0.01}, "op": {"b": 600000, "d": 200000, "u": 200000, "a": 400000}},
    {"item": {"sku": "T5", "val": -3, "price": -0.03}, "op": {"b": 500000, "d": 300000, "u": 200000, "a": 700000}},
    {"item": {"sku": "T6", "val": -5, "price": -0.05}, "op": {"b": 850000, "d": 100000, "u": 50000, "a": 500000}},
]
mg_good = {"item": {"sku": "OK1", "val": 3, "price": 12.50}, "op": {"b": 800000, "d": 100000, "u": 100000, "a": 500000}}
mg_bad = {"item": {"sku": "BAD", "val": -3, "price": -600.00}, "op": {"b": 300000, "d": 500000, "u": 200000, "a": 500000}}
sm_good = {"req": {"sku": "SC-100", "qty": 25, "unit_price": 150.00}, "cost": 120.00, "discount_bps": 2000}
sm_bad = {"req": {"sku": "SC-200", "qty": 10, "unit_price": 90.00}, "cost": 120.00, "discount_bps": 4000}
st_cases = [
    {"ai_est": 100.05, "confidence": {"b": 850000, "d": 50000, "u": 100000, "a": 500000}},
    {"ai_est": 100.03, "confidence": {"b": 900000, "d": 50000, "u": 50000, "a": 500000}},
    {"ai_est": 100.00, "confidence": {"b": 600000, "d": 200000, "u": 200000, "a": 500000}},
]

def norm_flow(s):
    if s["ok"]:
        return {"ok": True, "state": s["ctx"].state, "effects": s["effects"]}
    return {"ok": False, "error": s["error"]}

pf0 = p1.create_parity_flow()
pf1 = p1.step_parity_flow(pf0, "validate", {"item_guard": mg_good})
pf2 = p1.step_parity_flow(pf1["ctx"], "approve")
pf3 = p1.step_parity_flow(pf2["ctx"], "ship")

sf0 = p2.create_order_execution()
sf1 = p2.step_order_execution(sf0, "submit_quote", {"procurement_invariants": sm_good})
sf_deny = p2.step_order_execution(sf1["ctx"], "verify_finance")
assert not sf_deny["ok"] and sf_deny["error"] == "principal_forbidden:fin_verify:requires_verifier", sf_deny
sf2 = p2.step_order_execution(sf1["ctx"], "verify_finance", principal="verifier")
sf3 = p2.step_order_execution(sf2["ctx"], "cfo_approve", principal="human")
sf4 = p2.step_order_execution(sf3["ctx"], "commit_erp")

out = {
    "rounding": [p1.transform_round_matrix(c) for c in rcases],
    "mem_checks": [p1.check_item_guard(mg_good), p1.check_item_guard(mg_bad)],
    "flow_steps": [norm_flow(s) for s in (pf1, pf2, pf3)],
    "supply_mem": [p2.check_procurement_invariants(sm_good), p2.check_procurement_invariants(sm_bad)],
    "supply_tr": [p2.transform_settle_ai_quote(c) for c in st_cases],
    "supply_fl": [norm_flow(s) for s in (sf1, sf2, sf3, sf4)],
}
print(json.dumps(out))
`
	pyRunnerPath := filepath.Join(pyDir, "runner.py")
	if err := os.WriteFile(pyRunnerPath, []byte(pyRunner), 0o644); err != nil {
		t.Fatal(err)
	}
	pyCmd := exec.Command("python", pyRunnerPath)
	pyCmd.Dir = pyDir
	pyRaw, err := pyCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("emitted Python execution failed:\n%s\nerr=%v", pyRaw, err)
	}
	var pyOut parityBundleResult
	if err := json.Unmarshal(pyRaw, &pyOut); err != nil {
		t.Fatalf("unmarshal Python output: %v\nraw=%s", err, pyRaw)
	}
	pyJSON := canonicalParityJSON(t, pyOut)
	if pyJSON != wantJSON {
		t.Fatalf("Target 4 (Emitted Python) parity mismatch!\nVM: %s\nPy: %s", wantJSON, pyJSON)
	}

	// ============================================================
	// Target 5: Dual-Brain Skill Bundle (`node scripts/guard.mjs check|transform|step`)
	// ============================================================
	skillRoot := filepath.Join(tmp, "skills")
	pBundle, err := EmitSkillBundle(parityRes, paritySpec)
	if err != nil {
		t.Fatalf("EmitSkillBundle(parity): %v", err)
	}
	pSkillDir, err := WriteSkillBundle(pBundle, skillRoot)
	if err != nil {
		t.Fatalf("WriteSkillBundle(parity): %v", err)
	}
	sBundle, err := EmitSkillBundle(supplyRes, supplySpec)
	if err != nil {
		t.Fatalf("EmitSkillBundle(supply): %v", err)
	}
	sSkillDir, err := WriteSkillBundle(sBundle, skillRoot)
	if err != nil {
		t.Fatalf("WriteSkillBundle(supply): %v", err)
	}

	// Verify all three-state files are written and .albc passes SHA-256 integrity verification.
	for _, dir := range []string{pSkillDir, sSkillDir} {
		for _, rel := range []string{"SKILL.md", "memory.alang", "memory.alir", "memory.albc", filepath.Join("scripts", "guard.mjs")} {
			if st, err := os.Stat(filepath.Join(dir, rel)); err != nil || st.Size() == 0 {
				t.Fatalf("missing or empty skill artifact %s in %s: err=%v", rel, dir, err)
			}
		}
		albcDisk, err := os.ReadFile(filepath.Join(dir, "memory.albc"))
		if err != nil {
			t.Fatal(err)
		}
		if _, _, err := DecodeALBC(albcDisk); err != nil {
			t.Fatalf("skill memory.albc failed integrity check in %s: %v", dir, err)
		}
	}

	runGuard := func(skillDir string, args ...string) ([]byte, int) {
		cmdArgs := append([]string{filepath.Join(skillDir, "scripts", "guard.mjs")}, args...)
		cmd := exec.Command("node", cmdArgs...)
		raw, err := cmd.Output()
		code := 0
		if err != nil {
			if ee, ok := err.(*exec.ExitError); ok {
				code = ee.ExitCode()
			} else {
				t.Fatalf("exec guard.mjs %v failed: %v", args, err)
			}
		}
		return bytes.TrimSpace(raw), code
	}

	mustJSON := func(v any) string {
		b, err := json.Marshal(v)
		if err != nil {
			t.Fatal(err)
		}
		return string(b)
	}

	var skillOut parityBundleResult
	for _, rc := range roundCases {
		raw, code := runGuard(pSkillDir, "transform", "round_matrix", mustJSON(map[string]any{
			"item": map[string]any{"sku": rc.SKU, "val": rc.Val, "price": rc.Price},
			"op":   map[string]any{"b": rc.Op.B, "d": rc.Op.D, "u": rc.Op.U, "a": rc.Op.A},
		}))
		if code != 0 {
			t.Fatalf("guard.mjs transform round_matrix failed (exit %d): %s", code, raw)
		}
		var tr parityTransformOut
		if err := json.Unmarshal(raw, &tr); err != nil {
			t.Fatalf("unmarshal guard.mjs transform: %v\nraw=%s", err, raw)
		}
		skillOut.Rounding = append(skillOut.Rounding, tr)
	}
	for i, mc := range []map[string]any{memCaseGood, memCaseBad} {
		raw, code := runGuard(pSkillDir, "check", "item_guard", mustJSON(mc))
		if (i == 0 && code != 0) || (i == 1 && code == 0) {
			t.Fatalf("unexpected guard.mjs check item_guard exit=%d raw=%s", code, raw)
		}
		var chk parityCheckOut
		if err := json.Unmarshal(raw, &chk); err != nil {
			t.Fatalf("unmarshal guard.mjs check: %v\nraw=%s", err, raw)
		}
		skillOut.MemChecks = append(skillOut.MemChecks, chk)
	}
	{
		type rawStep struct {
			Ok      bool            `json:"ok"`
			Ctx     json.RawMessage `json:"ctx"`
			Effects []string        `json:"effects"`
			Error   string          `json:"error"`
		}
		type ctxState struct {
			State string `json:"state"`
		}
		stepGuard := func(dir, flow, ctxArg, action, ruleInp string) (rawStep, string) {
			args := []string{"step", flow, ctxArg, action}
			if ruleInp != "" {
				args = append(args, ruleInp)
			}
			raw, code := runGuard(dir, args...)
			if code != 0 {
				t.Fatalf("guard.mjs step %s %s failed (exit %d): %s", flow, action, code, raw)
			}
			var rs rawStep
			if err := json.Unmarshal(raw, &rs); err != nil {
				t.Fatalf("unmarshal guard.mjs step: %v\nraw=%s", err, raw)
			}
			var cs ctxState
			_ = json.Unmarshal(rs.Ctx, &cs)
			return rs, cs.State
		}

		rs1, st1 := stepGuard(pSkillDir, "parity_flow", "init", "validate", mustJSON(map[string]any{"item_guard": memCaseGood}))
		rs2, st2 := stepGuard(pSkillDir, "parity_flow", string(rs1.Ctx), "approve", "")
		rs3, st3 := stepGuard(pSkillDir, "parity_flow", string(rs2.Ctx), "ship", "")
		skillOut.FlowSteps = []parityFlowStepOut{
			{Ok: rs1.Ok, State: st1, Effects: rs1.Effects, Error: rs1.Error},
			{Ok: rs2.Ok, State: st2, Effects: rs2.Effects, Error: rs2.Error},
			{Ok: rs3.Ok, State: st3, Effects: rs3.Effects, Error: rs3.Error},
		}

		for i, sc := range []map[string]any{supplyMemGood, supplyMemBad} {
			raw, code := runGuard(sSkillDir, "check", "procurement_invariants", mustJSON(sc))
			if (i == 0 && code != 0) || (i == 1 && code == 0) {
				t.Fatalf("unexpected guard.mjs check procurement_invariants exit=%d raw=%s", code, raw)
			}
			var chk parityCheckOut
			if err := json.Unmarshal(raw, &chk); err != nil {
				t.Fatalf("unmarshal guard.mjs supply check: %v\nraw=%s", err, raw)
			}
			skillOut.SupplyMem = append(skillOut.SupplyMem, chk)
		}
		for _, tc := range supplyTrCases {
			raw, _ := runGuard(sSkillDir, "transform", "settle_ai_quote", mustJSON(tc))
			var tr parityTransformOut
			if err := json.Unmarshal(raw, &tr); err != nil {
				t.Fatalf("unmarshal guard.mjs supply transform: %v\nraw=%s", err, raw)
			}
			skillOut.SupplyTr = append(skillOut.SupplyTr, tr)
		}

		pubHex, privHex, err := GenerateEd25519KeyPair()
		if err != nil {
			t.Fatalf("GenerateEd25519KeyPair: %v", err)
		}
		verTok, err := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "verifier",
			PrincipalID:      "fin-bot-1",
			AllowedGates:     []string{"fin_verify"},
			FencingToken:     1,
			ExpiresUnixMicro: time.Now().Add(time.Hour).UnixMicro(),
		}, privHex)
		if err != nil {
			t.Fatalf("SignCapabilityToken(verifier): %v", err)
		}
		humTok, err := SignCapabilityToken(CapabilityToken{
			PrincipalKind:    "human",
			PrincipalID:      "cfo-1",
			AllowedGates:     []string{"cfo_sign"},
			FencingToken:     2,
			ExpiresUnixMicro: time.Now().Add(time.Hour).UnixMicro(),
		}, privHex)
		if err != nil {
			t.Fatalf("SignCapabilityToken(human): %v", err)
		}
		verTokPath := filepath.Join(tmp, "ver_tok.json")
		humTokPath := filepath.Join(tmp, "hum_tok.json")
		_ = os.WriteFile(verTokPath, []byte(mustJSON(verTok)), 0o644)
		_ = os.WriteFile(humTokPath, []byte(mustJSON(humTok)), 0o644)

		stepGuardWithArgs := func(dir, flow, ctxArg, action, ruleInp string, extra ...string) (rawStep, string) {
			args := []string{"step", flow, ctxArg, action}
			if ruleInp != "" {
				args = append(args, ruleInp)
			}
			args = append(args, extra...)
			raw, code := runGuard(dir, args...)
			if code != 0 {
				t.Fatalf("guard.mjs step %s %s failed (exit %d): %s", flow, action, code, raw)
			}
			var rs rawStep
			if err := json.Unmarshal(raw, &rs); err != nil {
				t.Fatalf("unmarshal guard.mjs step: %v\nraw=%s", err, raw)
			}
			var cs ctxState
			_ = json.Unmarshal(rs.Ctx, &cs)
			return rs, cs.State
		}

		ss1, sst1 := stepGuard(sSkillDir, "order_execution", "init", "submit_quote", mustJSON(map[string]any{"procurement_invariants": supplyMemGood}))
		// R14: Without a signed token, guard.mjs step must fail-closed.
		if denyRaw, denyCode := runGuard(sSkillDir, "step", "order_execution", string(ss1.Ctx), "verify_finance"); denyCode == 0 || !strings.Contains(string(denyRaw), "principal_forbidden:fin_verify:requires_verifier") {
			t.Fatalf("expected guard.mjs fail-closed without token, got exit=%d raw=%s", denyCode, denyRaw)
		}
		ss2, sst2 := stepGuardWithArgs(sSkillDir, "order_execution", string(ss1.Ctx), "verify_finance", "", "--token-file", verTokPath, "--trust-pub", pubHex)
		ss3, sst3 := stepGuardWithArgs(sSkillDir, "order_execution", string(ss2.Ctx), "cfo_approve", "", "--token-file", humTokPath, "--trust-pub", pubHex)
		ss4, sst4 := stepGuard(sSkillDir, "order_execution", string(ss3.Ctx), "commit_erp", "")
		skillOut.SupplyFl = []parityFlowStepOut{
			{Ok: ss1.Ok, State: sst1, Effects: ss1.Effects, Error: ss1.Error},
			{Ok: ss2.Ok, State: sst2, Effects: ss2.Effects, Error: ss2.Error},
			{Ok: ss3.Ok, State: sst3, Effects: ss3.Effects, Error: ss3.Error},
			{Ok: ss4.Ok, State: sst4, Effects: ss4.Effects, Error: ss4.Error},
		}
	}

	skillJSON := canonicalParityJSON(t, skillOut)
	if skillJSON != wantJSON {
		t.Fatalf("Target 5 (Skill guard.mjs) parity mismatch!\nVM:    %s\nSkill: %s", wantJSON, skillJSON)
	}

	// Final pairwise equivalence check across all five targets.
	allTargets := []string{wantJSON, goJSON, tsJSON, pyJSON, skillJSON}
	for i := 1; i < len(allTargets); i++ {
		if !reflect.DeepEqual(allTargets[0], allTargets[i]) {
			t.Fatalf("bit-exact parity failed between target 0 and target %d", i)
		}
	}
}
