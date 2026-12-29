package alang

import (
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"slices"
	"sort"
	"strconv"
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

func protocolStructDigestHex(pr ProtocolDecl) (string, error) {
	raw, err := json.Marshal(pr)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(append([]byte("alang-proto-struct-v1:"), raw...))
	return hex.EncodeToString(sum[:]), nil
}

func worldStructDigestHex(w WorldDecl) (string, error) {
	raw, err := json.Marshal(w)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(append([]byte("alang-world-struct-v1:"), raw...))
	return hex.EncodeToString(sum[:]), nil
}

// IssueProofCertificates 依據已編譯之 AST 與 Z3 產出的 RuleProof 簽發可攜式證明憑證（與 proofs 數量 1:1 對應）。
// 若 privHex 非空，將以 Ed25519 私鑰對每份憑證的規範雜湊進行簽章。
func IssueProofCertificates(ast ProgramAst, proofs []RuleProof, privHex string) ([]ProofCertificate, error) {
	return issueProofCertificatesInternal(ast, proofs, privHex, false)
}

// IssueAllProofCertificates 除 rule/memory/transform/flow 外，亦為 protocol 與 world 簽發 Ed25519 結構憑證（P3-3）。
func IssueAllProofCertificates(ast ProgramAst, proofs []RuleProof, privHex string) ([]ProofCertificate, error) {
	return issueProofCertificatesInternal(ast, proofs, privHex, true)
}

func issueProofCertificatesInternal(ast ProgramAst, proofs []RuleProof, privHex string, includeStructural bool) ([]ProofCertificate, error) {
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

	signAndFinalize := func(cert ProofCertificate) (ProofCertificate, error) {
		digest, err := computeProofCertDigest(cert)
		if err != nil {
			return ProofCertificate{}, fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: failed to compute digest for %s: %w", cert.Unit, err)
		}
		cert.Digest = digest
		if priv != nil {
			cert.PubKeyHex = pubHex
			sig := ed25519.Sign(priv, proofCertSignMessage(digest))
			cert.SignatureHex = hex.EncodeToString(sig)
		}
		return cert, nil
	}

	capHint := len(proofs)
	if includeStructural {
		capHint += len(ast.Protocols) + len(ast.Worlds)
	}
	certs := make([]ProofCertificate, 0, capHint)
	for _, p := range proofs {
		props := slices.Clone(p.ProvenProperties)
		if props == nil {
			props = []string{}
		}
		farkasProofs := ExtractUnitFarkasProofs(ast, p.Unit)
		cert, err := signAndFinalize(ProofCertificate{
			Version:          proofCertVersion,
			ModuleHash:       moduleHash,
			Unit:             p.Unit,
			Kind:             p.Kind,
			Rlimit:           uint64(DefaultZ3Rlimit),
			ProvenProperties: props,
			Witness:          p.Witness,
			Counterexamples:  p.RequireCounterexamples,
			FarkasProofs:     farkasProofs,
		})
		if err != nil {
			return nil, err
		}
		certs = append(certs, cert)
	}

	if includeStructural {
		for _, pr := range ast.Protocols {
			structHex, err := protocolStructDigestHex(pr)
			if err != nil {
				return nil, err
			}
			cert, err := signAndFinalize(ProofCertificate{
				Version:    proofCertVersion,
				ModuleHash: moduleHash,
				Unit:       pr.Name,
				Kind:       "protocol",
				Rlimit:     0,
				ProvenProperties: []string{
					"protocol_roles:" + strings.Join(pr.Roles, ","),
					"protocol_nodes:" + strconv.Itoa(len(pr.Nodes)),
					"protocol_struct_sha256:" + structHex,
				},
			})
			if err != nil {
				return nil, err
			}
			certs = append(certs, cert)
		}

		for _, w := range ast.Worlds {
			structHex, err := worldStructDigestHex(w)
			if err != nil {
				return nil, err
			}
			cert, err := signAndFinalize(ProofCertificate{
				Version:    proofCertVersion,
				ModuleHash: moduleHash,
				Unit:       w.Name,
				Kind:       "world",
				Rlimit:     0,
				ProvenProperties: []string{
					"world_epoch:" + strconv.FormatInt(w.Epoch, 10),
					"world_entities:" + strconv.Itoa(len(w.Entities)),
					"world_forbids:" + strconv.Itoa(len(w.Forbids)),
					"world_struct_sha256:" + structHex,
				},
			})
			if err != nil {
				return nil, err
			}
			certs = append(certs, cert)
		}
	}

	return certs, nil
}

// ProofCertVerifyOptions 控制 ProofCertificate 零信任驗真選項。
type ProofCertVerifyOptions struct {
	RequireSignature      bool
	TrustedPubKeys        []string
	RequireStrictComplete bool
}

// VerifyProofCertificate 獨立驗證 ProofCertificate 的 ALIR 模組雜湊、規範摘要、Ed25519 簽章，
// 並透過直譯 VM 實際回放正例 Witness（須 Ok==true）與每條反例 Counterexamples[code]（須 Ok==false 且包含 code）。
func VerifyProofCertificate(cert ProofCertificate, ast ProgramAst) error {
	return VerifyProofCertificateWithOptions(cert, ast, ProofCertVerifyOptions{})
}

// VerifyProofCertificateWithOptions 在 VerifyProofCertificate 基礎上額外強制簽章、受信任公鑰釘選與完整義務覆蓋檢查。
func VerifyProofCertificateWithOptions(cert ProofCertificate, ast ProgramAst, opts ProofCertVerifyOptions) error {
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

	pubHexNorm := strings.ToLower(strings.TrimSpace(cert.PubKeyHex))
	sigHexNorm := strings.TrimSpace(cert.SignatureHex)
	if pubHexNorm != "" || sigHexNorm != "" {
		pub, err := parseEd25519PublicKey(cert.PubKeyHex)
		if err != nil {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: %w", err)
		}
		sig, err := hex.DecodeString(sigHexNorm)
		if err != nil || len(sig) != ed25519.SignatureSize {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: invalid Ed25519 signature encoding")
		}
		if !ed25519.Verify(pub, proofCertSignMessage(cert.Digest), sig) {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: Ed25519 signature verification failed")
		}
	}

	// 驗證所有零 Z3 信任之 Farkas 引理代數 UNSAT 對偶證明，並綁定回 AST 單元義務（防替換成無關玩具證明）
	for i, fp := range cert.FarkasProofs {
		if err := VerifyFarkasProof(fp); err != nil {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: farkas_proofs[%d] (%s): %w", i, fp.Theorem, err)
		}
		if cert.Kind == "rule" || cert.Kind == "memory" || cert.Kind == "transform" {
			if err := ValidateFarkasProofAgainstAst(ast, cert.Unit, fp); err != nil {
				return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: farkas_proofs[%d] (%s): %w", i, fp.Theorem, err)
			}
		}
	}

	if opts.RequireSignature && (pubHexNorm == "" || sigHexNorm == "") {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: missing required Ed25519 signature")
	}
	if len(opts.TrustedPubKeys) > 0 {
		if pubHexNorm == "" || sigHexNorm == "" {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: E_UNTRUSTED_CERT_SIGNER: signed certificate required for trusted key verification")
		}
		trusted := false
		for _, tk := range opts.TrustedPubKeys {
			if strings.ToLower(strings.TrimSpace(tk)) == pubHexNorm {
				trusted = true
				break
			}
		}
		if !trusted {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: E_UNTRUSTED_CERT_SIGNER: signer %q is not in trusted public keys", pubHexNorm)
		}
	}

	if cert.Kind == "protocol" {
		for _, pr := range ast.Protocols {
			if pr.Name == cert.Unit {
				structHex, err := protocolStructDigestHex(pr)
				if err != nil {
					return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: protocol digest failed: %w", err)
				}
				wantProp := "protocol_struct_sha256:" + structHex
				if !slices.Contains(cert.ProvenProperties, wantProp) {
					return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: protocol %q structural hash mismatch", cert.Unit)
				}
				return nil
			}
		}
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: protocol %q not found in AST", cert.Unit)
	}
	if cert.Kind == "world" {
		for _, w := range ast.Worlds {
			if w.Name == cert.Unit {
				structHex, err := worldStructDigestHex(w)
				if err != nil {
					return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: world digest failed: %w", err)
				}
				wantProp := "world_struct_sha256:" + structHex
				if !slices.Contains(cert.ProvenProperties, wantProp) {
					return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: world %q structural hash mismatch", cert.Unit)
				}
				return nil
			}
		}
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: world %q not found in AST", cert.Unit)
	}

	var unitRequires []RequireClause
	var foundUnit bool
	switch cert.Kind {
	case "rule":
		for _, r := range ast.Rules {
			if r.Name == cert.Unit {
				foundUnit = true
				unitRequires = r.Requires
				break
			}
		}
	case "memory":
		for _, m := range ast.Memories {
			if m.Name == cert.Unit {
				foundUnit = true
				unitRequires = m.Invariants
				break
			}
		}
	case "transform":
		for _, tr := range ast.Transforms {
			if tr.Name == cert.Unit {
				foundUnit = true
				unitRequires = tr.Requires
				break
			}
		}
	default:
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: unknown certificate kind %q", cert.Kind)
	}
	if !foundUnit {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: %s %q not found in AST", cert.Kind, cert.Unit)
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

	// 反例見證完整性：若單元含可 SMT 驗證之 require/invariant，不可透過留空 Counterexamples 逃避覆蓋檢核
	var smtReqCodes []string
	for _, req := range unitRequires {
		if _, ok := smtClause(req.Expr, newNamespacedSmtCtx(newSmtConsensusTable()), false); ok {
			smtReqCodes = append(smtReqCodes, req.Code)
		}
	}
	if len(smtReqCodes) > 0 && (opts.RequireStrictComplete || slices.Contains(cert.ProvenProperties, "no_dead_requires") || len(cert.Counterexamples) == 0) {
		for _, reqCode := range smtReqCodes {
			if _, hasCex := cert.Counterexamples[reqCode]; !hasCex {
				return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: missing counterexample for requirement %q in %s %q", reqCode, cert.Kind, cert.Unit)
			}
		}
	}

	// R8 / CRYPTO-5：同步檢核已證明與「線性可表示但無法證明（數學違規）」之 Farkas 義務：
	// 在 RequireStrictComplete=true 下，絕不可因 len(expectedFarkas)==0 而放行數學破損的 transform；
	// 且凡憑證宣稱線性後置條件／界限卻無法產生 Farkas 證明者，一律嚴格拒絕。
	expectedFarkas, unprovenLinear := inspectUnitFarkasObligations(ast, cert.Unit)
	if opts.RequireStrictComplete {
		if len(unprovenLinear) > 0 {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: E_INVALID_FARKAS_PROOF: strict verification rejected %s %q — linear obligation(s) [%s] failed Farkas proof extraction", cert.Kind, cert.Unit, strings.Join(unprovenLinear, ", "))
		}
		if cert.Kind == "transform" && hasLinearProofClaim(cert.ProvenProperties) && len(cert.FarkasProofs) == 0 {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: E_INVALID_FARKAS_PROOF: transform %q claims linear postconditions/bounds under strict mode with empty farkas_proofs", cert.Unit)
		}
	}
	if len(unprovenLinear) > 0 && hasLinearProofClaim(cert.ProvenProperties) {
		for _, prop := range cert.ProvenProperties {
			for _, u := range unprovenLinear {
				if claimCovers(prop, u) {
					return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: E_INVALID_FARKAS_PROOF: claimed linear property %q for %s %q is mathematically unprovable via Farkas (%s)", prop, cert.Kind, cert.Unit, u)
				}
			}
		}
	}
	if len(expectedFarkas) > 0 && (opts.RequireStrictComplete || len(cert.FarkasProofs) > 0 || hasLinearProofClaim(cert.ProvenProperties)) {
		haveTheorem := make(map[string]bool, len(cert.FarkasProofs))
		for _, fp := range cert.FarkasProofs {
			haveTheorem[fp.Theorem] = true
		}
		for _, ep := range expectedFarkas {
			if !haveTheorem[ep.Theorem] {
				return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: E_INVALID_FARKAS_PROOF: missing required farkas proof %q for %s %q", ep.Theorem, cert.Kind, cert.Unit)
			}
		}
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

// claimCovers 判斷憑證宣稱的性質 prop 是否涵蓋義務 obligation。
func claimCovers(prop, obligation string) bool {
	return prop == obligation ||
		strings.HasPrefix(obligation, prop+":") ||
		((prop == "ensures_satisfied" || prop == "postcondition_proven" || strings.HasPrefix(prop, "postcondition_proven:")) && strings.HasPrefix(obligation, "ensures:")) ||
		(prop == "output_within_bounds" && strings.HasPrefix(obligation, "output_within_bounds:"))
}

// NotCertifiedClaim 是 Z3 已證明、但憑證無法讓別人不靠 Z3 重驗的性質；它不會寫進憑證。
type NotCertifiedClaim struct {
	Unit     string `json:"unit"`
	Kind     string `json:"kind"`
	Property string `json:"property"`
	Reason   string `json:"reason"`
}

// IssueCheckedProofCertificates 簽發全部憑證，並保證每一份都通過 VerifyProofCertificate：
// 驗證端無法重驗的性質不寫進憑證，另外列出；簽完再逐份自我驗證一次。
func IssueCheckedProofCertificates(ast ProgramAst, proofs []RuleProof, privHex string) ([]ProofCertificate, []NotCertifiedClaim, error) {
	var notCertified []NotCertifiedClaim
	checkable := slices.Clone(proofs)
	for i, p := range checkable {
		if !hasLinearProofClaim(p.ProvenProperties) {
			continue
		}
		_, unproven := inspectUnitFarkasObligations(ast, p.Unit)
		kept := make([]string, 0, len(p.ProvenProperties))
		for _, prop := range p.ProvenProperties {
			if !slices.ContainsFunc(unproven, func(u string) bool { return claimCovers(prop, u) }) {
				kept = append(kept, prop)
				continue
			}
			notCertified = append(notCertified, NotCertifiedClaim{
				Unit: p.Unit, Kind: p.Kind, Property: prop,
				Reason: "Z3 已證明，但無法產生可獨立重驗的證明，因此沒有寫進憑證；cert verify --strict-complete 會因為少了它而拒絕",
			})
		}
		checkable[i].ProvenProperties = kept
	}
	certs, err := IssueAllProofCertificates(ast, checkable, privHex)
	if err != nil {
		return nil, nil, err
	}
	for _, c := range certs {
		if err := VerifyProofCertificate(c, ast); err != nil {
			return nil, nil, fmt.Errorf("issued certificate for %s %q does not verify: %w", c.Kind, c.Unit, err)
		}
	}
	return certs, notCertified, nil
}

func hasLinearProofClaim(props []string) bool {
	for _, p := range props {
		if p == "output_within_bounds" ||
			p == "ensures_satisfied" ||
			p == "postcondition_proven" ||
			strings.HasPrefix(p, "output_within_bounds:") ||
			strings.HasPrefix(p, "postcondition_proven:") ||
			strings.HasPrefix(p, "ensures:") ||
			strings.HasPrefix(p, "epistemic_promotion_proven:") {
			return true
		}
	}
	return false
}
