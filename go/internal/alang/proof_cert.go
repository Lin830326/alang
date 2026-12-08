package alang

import (
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"slices"
	"sort"
	"strings"
)

// ProofCertificate 為攜帶式驗證證明憑證（Proof-Carrying Code Certificate），
// 綁定 ALIR 模組雜湊、Z3 rlimit、已證明性質、正反例見證與選用 Ed25519 數位簽章，
// 接收端可在無需重跑 Z3 的情況下透過 VM 獨立重驗雜湊、簽章與見證。
type ProofCertificate struct {
	Version          string                    `json:"version"`
	ModuleHash       string                    `json:"module_hash"`
	Unit             string                    `json:"unit"`
	Kind             string                    `json:"kind"`
	Rlimit           uint64                    `json:"rlimit"`
	ProvenProperties []string                  `json:"proven_properties"`
	Witness          map[string]any            `json:"witness,omitempty"`
	Counterexamples  map[string]map[string]any `json:"counterexamples,omitempty"`
	FarkasProofs     []FarkasProof             `json:"farkas_proofs,omitempty"`
	Digest           string                    `json:"digest"`
	PubKeyHex        string                    `json:"pub_key,omitempty"`
	SignatureHex     string                    `json:"signature,omitempty"`
}

const (
	proofCertVersion      = "1.0"
	proofCertDomainPrefix = "alang-proof-cert-v1:"
)

type proofCertCanonicalBody struct {
	Version          string                    `json:"version"`
	ModuleHash       string                    `json:"module_hash"`
	Unit             string                    `json:"unit"`
	Kind             string                    `json:"kind"`
	Rlimit           uint64                    `json:"rlimit"`
	ProvenProperties []string                  `json:"proven_properties,omitempty"`
	Witness          map[string]any            `json:"witness,omitempty"`
	Counterexamples  map[string]map[string]any `json:"counterexamples,omitempty"`
	FarkasProofs     []FarkasProof             `json:"farkas_proofs,omitempty"`
}

func computeProofCertDigest(cert ProofCertificate) (string, error) {
	props := cert.ProvenProperties
	if len(props) == 0 {
		props = nil
	}
	wit := cert.Witness
	if len(wit) == 0 {
		wit = nil
	}
	cex := cert.Counterexamples
	if len(cex) == 0 {
		cex = nil
	}
	fp := cert.FarkasProofs
	if len(fp) == 0 {
		fp = nil
	}
	body := proofCertCanonicalBody{
		Version:          cert.Version,
		ModuleHash:       cert.ModuleHash,
		Unit:             cert.Unit,
		Kind:             cert.Kind,
		Rlimit:           cert.Rlimit,
		ProvenProperties: props,
		Witness:          wit,
		Counterexamples:  cex,
		FarkasProofs:     fp,
	}
	raw, err := json.Marshal(body)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(append([]byte(proofCertDomainPrefix), raw...))
	return hex.EncodeToString(sum[:]), nil
}

func proofCertSignMessage(digest string) []byte {
	return []byte(proofCertDomainPrefix + digest)
}

// IssueProofCertificates 依據已編譯之 AST 與 Z3 產出的 RuleProof 簽發可攜式證明憑證。
// 若 privHex 非空，將以 Ed25519 私鑰對每份憑證的規範雜湊進行簽章。
func IssueProofCertificates(ast ProgramAst, proofs []RuleProof, privHex string) ([]ProofCertificate, error) {
	alirProg, err := CompileToALIR(ast)
	if err != nil {
		return nil, fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: failed to compile ALIR: %w", err)
	}
	moduleHash := hex.EncodeToString(alirProg.Digest[:])

	var priv ed25519.PrivateKey
	var pubHex string
	if strings.TrimSpace(privHex) != "" {
		priv, err = parseEd25519PrivateKey(privHex)
		if err != nil {
			return nil, fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: %w", err)
		}
		pub := priv.Public().(ed25519.PublicKey)
		pubHex = hex.EncodeToString(pub)
	}

	certs := make([]ProofCertificate, 0, len(proofs))
	for _, p := range proofs {
		props := slices.Clone(p.ProvenProperties)
		if props == nil {
			props = []string{}
		}
		farkasProofs := ExtractUnitFarkasProofs(ast, p.Unit)
		cert := ProofCertificate{
			Version:          proofCertVersion,
			ModuleHash:       moduleHash,
			Unit:             p.Unit,
			Kind:             p.Kind,
			Rlimit:           uint64(DefaultZ3Rlimit),
			ProvenProperties: props,
			Witness:          p.Witness,
			Counterexamples:  p.RequireCounterexamples,
			FarkasProofs:     farkasProofs,
		}
		digest, err := computeProofCertDigest(cert)
		if err != nil {
			return nil, fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: failed to compute digest for %s: %w", p.Unit, err)
		}
		cert.Digest = digest

		if priv != nil {
			cert.PubKeyHex = pubHex
			sig := ed25519.Sign(priv, proofCertSignMessage(digest))
			cert.SignatureHex = hex.EncodeToString(sig)
		}
		certs = append(certs, cert)
	}

	return certs, nil
}

// VerifyProofCertificate 獨立驗證 ProofCertificate 的 ALIR 模組雜湊、規範摘要、Ed25519 簽章，
// 並透過直譯 VM 實際回放正例 Witness（須 Ok==true）與每條反例 Counterexamples[code]（須 Ok==false 且包含 code）。
func VerifyProofCertificate(cert ProofCertificate, ast ProgramAst) error {
	alirProg, err := CompileToALIR(ast)
	if err != nil {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: failed to compile ALIR: %w", err)
	}
	expectedModHash := hex.EncodeToString(alirProg.Digest[:])
	if cert.ModuleHash != expectedModHash {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: module_hash mismatch (got %q, expected %q)", cert.ModuleHash, expectedModHash)
	}

	expectedDigest, err := computeProofCertDigest(cert)
	if err != nil {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: failed to compute canonical digest: %w", err)
	}
	if cert.Digest != expectedDigest {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: digest mismatch (got %q, expected %q)", cert.Digest, expectedDigest)
	}

	if strings.TrimSpace(cert.PubKeyHex) != "" || strings.TrimSpace(cert.SignatureHex) != "" {
		pub, err := parseEd25519PublicKey(cert.PubKeyHex)
		if err != nil {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: %w", err)
		}
		sig, err := hex.DecodeString(strings.TrimSpace(cert.SignatureHex))
		if err != nil || len(sig) != ed25519.SignatureSize {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: invalid Ed25519 signature encoding")
		}
		if !ed25519.Verify(pub, proofCertSignMessage(cert.Digest), sig) {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: Ed25519 signature verification failed")
		}
	}

	// 驗證所有零 Z3 信任之 Farkas 引理代數 UNSAT 對偶證明
	for i, fp := range cert.FarkasProofs {
		if err := VerifyFarkasProof(fp); err != nil {
			return fmt.Errorf("farkas_proofs[%d] (%s): %w", i, fp.Theorem, err)
		}
	}

	evalUnit := func(inp map[string]any) (bool, []string) {
		switch cert.Kind {
		case "rule":
			r := EvalRuleVM(ast, cert.Unit, inp)
			return r.Ok, r.Errors
		case "memory":
			r := EvalMemoryVM(ast, cert.Unit, inp)
			return r.Ok, r.Errors
		case "transform":
			r := EvalTransformVM(ast, cert.Unit, inp)
			return r.Ok, r.Errors
		default:
			return false, []string{"unknown_kind:" + cert.Kind}
		}
	}

	// 回放正例見證（Witness）
	if ok, errs := evalUnit(cert.Witness); !ok {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: witness replay failed for %s %q: %v", cert.Kind, cert.Unit, errs)
	}

	// 依序回放每條反例見證（Counterexamples[code]）
	codes := make([]string, 0, len(cert.Counterexamples))
	for code := range cert.Counterexamples {
		codes = append(codes, code)
	}
	sort.Strings(codes)
	for _, code := range codes {
		cexInput := cert.Counterexamples[code]
		ok, errs := evalUnit(cexInput)
		if ok {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: counterexample for %q unexpectedly passed in %s %q", code, cert.Kind, cert.Unit)
		}
		if !slices.Contains(errs, code) {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: counterexample for %q produced errors %v without expected code %q", code, errs, code)
		}
	}

	return nil
}
