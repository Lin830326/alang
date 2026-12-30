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

// ProofCertificate is a portable Proof-Carrying Code certificate
// binding the ALIR module hash, Z3 rlimit, proven properties, positive/negative witnesses, and an optional Ed25519 signature,
// allowing verifiers to independently re-verify hashes, signatures, and witnesses via the VM without re-running Z3.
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

// protocolClaims and worldClaims list the properties claimed by structural certificates, recomputed from the spec on both issuance and verification.
func protocolClaims(pr ProtocolDecl) ([]string, error) {
	structHex, err := protocolStructDigestHex(pr)
	if err != nil {
		return nil, err
	}
	return []string{
		"protocol_roles:" + strings.Join(pr.Roles, ","),
		"protocol_nodes:" + strconv.Itoa(len(pr.Nodes)),
		"protocol_struct_sha256:" + structHex,
	}, nil
}

func worldClaims(w WorldDecl) ([]string, error) {
	structHex, err := worldStructDigestHex(w)
	if err != nil {
		return nil, err
	}
	return []string{
		"world_epoch:" + strconv.FormatInt(w.Epoch, 10),
		"world_entities:" + strconv.Itoa(len(w.Entities)),
		"world_forbids:" + strconv.Itoa(len(w.Forbids)),
		"world_struct_sha256:" + structHex,
	}, nil
}

// checkStructuralClaims verifies that the properties claimed by a protocol/world certificate exactly match those recomputed from the spec, with no extra claims or proofs.
func checkStructuralClaims(cert ProofCertificate, want []string) error {
	if !slices.Equal(cert.ProvenProperties, want) {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: %s %q claims %q, but the specification gives %q", cert.Kind, cert.Unit, cert.ProvenProperties, want)
	}
	if len(cert.FarkasProofs) > 0 {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: %s %q cannot carry farkas_proofs", cert.Kind, cert.Unit)
	}
	return nil
}

// IssueProofCertificates issues portable proof certificates (1:1 with proofs) from the compiled AST and Z3-produced RuleProofs.
// If privHex is non-empty, each certificate's canonical hash is signed with the Ed25519 private key.
func IssueProofCertificates(ast ProgramAst, proofs []RuleProof, privHex string) ([]ProofCertificate, error) {
	return issueProofCertificatesInternal(ast, proofs, privHex, false)
}

// IssueAllProofCertificates issues Ed25519 structural certificates for protocol and world in addition to rule/memory/transform/flow (P3-3).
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
			props, err := protocolClaims(pr)
			if err != nil {
				return nil, err
			}
			cert, err := signAndFinalize(ProofCertificate{
				Version:          proofCertVersion,
				ModuleHash:       moduleHash,
				Unit:             pr.Name,
				Kind:             "protocol",
				Rlimit:           0,
				ProvenProperties: props,
			})
			if err != nil {
				return nil, err
			}
			certs = append(certs, cert)
		}

		for _, w := range ast.Worlds {
			props, err := worldClaims(w)
			if err != nil {
				return nil, err
			}
			cert, err := signAndFinalize(ProofCertificate{
				Version:          proofCertVersion,
				ModuleHash:       moduleHash,
				Unit:             w.Name,
				Kind:             "world",
				Rlimit:           0,
				ProvenProperties: props,
			})
			if err != nil {
				return nil, err
			}
			certs = append(certs, cert)
		}
	}

	return certs, nil
}

// ProofCertVerifyOptions controls zero-trust verification options for ProofCertificate.
type ProofCertVerifyOptions struct {
	RequireSignature      bool
	TrustedPubKeys        []string
	RequireStrictComplete bool
}

// VerifyProofCertificate independently verifies a ProofCertificate's ALIR module hash, canonical digest, and Ed25519 signature,
// and replays the positive Witness (must have Ok==true) and every Counterexamples[code] (must have Ok==false and contain code) through the interpreter VM.
func VerifyProofCertificate(cert ProofCertificate, ast ProgramAst) error {
	return VerifyProofCertificateWithOptions(cert, ast, ProofCertVerifyOptions{})
}

// VerifyProofCertificateWithOptions extends VerifyProofCertificate with mandatory signature, trusted public key pinning, and strict obligation coverage checks.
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

	// Verify all zero-Z3-trust Farkas lemma algebraic UNSAT dual proofs and bind them back to AST unit obligations (preventing substitution with unrelated toy proofs)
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
				want, err := protocolClaims(pr)
				if err != nil {
					return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: protocol digest failed: %w", err)
				}
				return checkStructuralClaims(cert, want)
			}
		}
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: protocol %q not found in AST", cert.Unit)
	}
	if cert.Kind == "world" {
		for _, w := range ast.Worlds {
			if w.Name == cert.Unit {
				want, err := worldClaims(w)
				if err != nil {
					return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: world digest failed: %w", err)
				}
				return checkStructuralClaims(cert, want)
			}
		}
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: world %q not found in AST", cert.Unit)
	}

	unitRequires, err := certUnitRequires(ast, cert.Kind, cert.Unit)
	if err != nil {
		return err
	}
	evalUnit := func(inp map[string]any) (bool, []string) { return evalFlowRequiredUnitVM(ast, cert.Unit, inp) }

	// Replay positive witness (Witness)
	if ok, errs := evalUnit(cert.Witness); !ok {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: witness replay failed for %s %q: %v", cert.Kind, cert.Unit, errs)
	}

	// Counterexample witness completeness: if the unit has SMT-verifiable require/invariant clauses, leaving Counterexamples empty cannot bypass coverage checks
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

	// R8 / CRYPTO-5: never trust claims in the certificate directly; only accept properties independently re-proven here.
	// Obligations that cannot be linearized are also treated as unproven and must not pass just because the checker cannot parse them; when RequireStrictComplete=true, every unit obligation must be provable.
	claims := reproveUnit(ast, cert.Unit)
	claims.addReplayed(ast, cert.Kind, cert.Unit, unitRequires, cert.Counterexamples)
	if unproven := claims.unproven(); opts.RequireStrictComplete && len(unproven) > 0 {
		return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: E_INVALID_FARKAS_PROOF: strict verification rejected %s %q: obligation(s) [%s] cannot be proven again without Z3", cert.Kind, cert.Unit, strings.Join(unproven, ", "))
	}
	for _, prop := range cert.ProvenProperties {
		if !claims.proven[prop] {
			return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: E_INVALID_FARKAS_PROOF: claimed property %q of %s %q cannot be proven again without Z3", prop, cert.Kind, cert.Unit)
		}
	}
	if expectedFarkas := claims.farkas; len(expectedFarkas) > 0 && (opts.RequireStrictComplete || len(cert.FarkasProofs) > 0 || hasLinearProofClaim(cert.ProvenProperties)) {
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

	// Replay each counterexample witness (Counterexamples[code]) in order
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

// certUnitRequires returns the preconditions of the unit referenced by the certificate (invariants for memory).
func certUnitRequires(ast ProgramAst, kind, unit string) ([]RequireClause, error) {
	switch kind {
	case "rule":
		for _, r := range ast.Rules {
			if r.Name == unit {
				return r.Requires, nil
			}
		}
	case "memory":
		for _, m := range ast.Memories {
			if m.Name == unit {
				return m.Invariants, nil
			}
		}
	case "transform":
		for _, tr := range ast.Transforms {
			if tr.Name == unit {
				return tr.Requires, nil
			}
		}
	default:
		return nil, fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: unknown certificate kind %q", kind)
	}
	return nil, fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: %s %q not found in AST", kind, unit)
}

// addReplayed adds the two properties verified by witness and counterexample replay; witnesses must be replayed separately.
// Every require must have a counterexample where only it fails to prove there are no redundant requires.
func (c *unitClaims) addReplayed(ast ProgramAst, kind, unit string, requires []RequireClause, counterexamples map[string]map[string]any) {
	c.add("all_requires_satisfiable", true)
	isCode := map[string]bool{}
	for _, req := range requires {
		isCode[req.Code] = true
		if _, ok := smtClause(req.Expr, newNamespacedSmtCtx(newSmtConsensusTable()), kind != "memory"); !ok {
			return // Requires Z3 cannot encode are deferred to runtime checks; no counterexample exists and they cannot be claimed
		}
	}
	alone := true
	for _, req := range requires {
		_, errs := evalFlowRequiredUnitVM(ast, unit, counterexamples[req.Code])
		// index_in_bounds relies only on earlier requires; so a later require going out of bounds means it depends on this one, not that it also fails
		errs = slices.DeleteFunc(errs, func(e string) bool {
			return c.proven["index_in_bounds"] && !isCode[e] && strings.HasPrefix(e, "E_INDEX_OUT_OF_BOUNDS:")
		})
		alone = alone && slices.Equal(errs, []string{req.Code})
	}
	if len(requires) > 0 {
		c.add("no_dead_requires", alone)
	}
}

// NotCertifiedClaim is a property proven by Z3 that cannot be independently re-verified without Z3; it is omitted from the certificate.
type NotCertifiedClaim struct {
	Unit     string `json:"unit"`
	Kind     string `json:"kind"`
	Property string `json:"property"`
	Reason   string `json:"reason"`
}

// IssueCheckedProofCertificates issues all certificates and guarantees every one passes VerifyProofCertificate:
// properties that cannot be re-verified are omitted from the certificate and reported separately; each issued certificate is self-verified.
func IssueCheckedProofCertificates(ast ProgramAst, proofs []RuleProof, privHex string) ([]ProofCertificate, []NotCertifiedClaim, error) {
	var notCertified []NotCertifiedClaim
	checkable := slices.Clone(proofs)
	for i, p := range checkable {
		requires, err := certUnitRequires(ast, p.Kind, p.Unit)
		if err != nil {
			return nil, nil, err
		}
		claims := reproveUnit(ast, p.Unit)
		claims.addReplayed(ast, p.Kind, p.Unit, requires, p.RequireCounterexamples)
		kept := make([]string, 0, len(p.ProvenProperties))
		for _, prop := range p.ProvenProperties {
			if claims.proven[prop] {
				kept = append(kept, prop)
				continue
			}
			notCertified = append(notCertified, NotCertifiedClaim{
				Unit: p.Unit, Kind: p.Kind, Property: prop,
				Reason: "proven by Z3, but no independently re-verifiable proof could be produced, so it was omitted from the certificate; cert verify --strict-complete will reject due to its absence",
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
