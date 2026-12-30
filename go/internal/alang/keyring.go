package alang

import (
	"crypto/ed25519"
	"crypto/rand"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
)

// KeyringKeyInfo is the read-only public metadata exposed by the MCP keyring (never includes private key bytes).
type KeyringKeyInfo struct {
	KeyRef    string `json:"key_ref"`
	PubKeyHex string `json:"pub_key"`
	Label     string `json:"label,omitempty"`
	Source    string `json:"source,omitempty"`
}

type mcpKeyringEntry struct {
	Ref       string
	PubKeyHex string
	PrivKey   ed25519.PrivateKey // Kept in memory only; never serialized directly into any tool response
	Label     string
	Source    string
}

var reValidKeyRef = regexp.MustCompile(`^[a-zA-Z0-9][a-zA-Z0-9_.:-]{0,63}$`)

func validateKeyRefName(ref string) error {
	trimmed := strings.TrimSpace(ref)
	if !reValidKeyRef.MatchString(trimmed) {
		return fmt.Errorf("E_INVALID_KEY_REF: invalid key_ref %q (expected 1..64 chars [A-Za-z0-9_.:-])", ref)
	}
	return nil
}

func zeroPrivateKeyBytes(k ed25519.PrivateKey) {
	for i := range k {
		k[i] = 0
	}
}

func parseEd25519PrivKeyHex(privHex, expectedPubHex string) (string, ed25519.PrivateKey, error) {
	cleanPriv := strings.ToLower(strings.TrimSpace(privHex))
	rawPriv, err := hex.DecodeString(cleanPriv)
	if err != nil || len(rawPriv) != ed25519.PrivateKeySize {
		return "", nil, errors.New("E_INVALID_KEYRING: priv_key must be 128-hex (64-byte) Ed25519 private key")
	}
	priv := ed25519.PrivateKey(rawPriv)
	derivedPub := strings.ToLower(hex.EncodeToString(priv.Public().(ed25519.PublicKey)))
	if strings.TrimSpace(expectedPubHex) != "" {
		normPub, pErr := normalizeEd25519PubKeyHex(expectedPubHex)
		if pErr != nil {
			zeroPrivateKeyBytes(priv)
			return "", nil, pErr
		}
		if normPub != derivedPub {
			zeroPrivateKeyBytes(priv)
			return "", nil, fmt.Errorf("E_INVALID_KEYRING: pub_key %s does not match private key public key %s", normPub, derivedPub)
		}
	}
	return derivedPub, priv, nil
}

// loadKeyringFileEntries loads Ed25519 signing keypairs read-only from a controlled local keyring JSON file (rejects symlinks and overly permissive non-Windows file modes).
func loadKeyringFileEntries(path string) (map[string]mcpKeyringEntry, error) {
	trimmed := strings.TrimSpace(path)
	if trimmed == "" {
		return nil, errors.New("E_INVALID_KEYRING: keyring path must not be empty")
	}
	absPath, err := filepath.Abs(trimmed)
	if err != nil {
		return nil, err
	}
	info, err := os.Lstat(absPath)
	if err != nil {
		return nil, fmt.Errorf("E_INVALID_KEYRING: stat %s: %w", trimmed, err)
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return nil, fmt.Errorf("E_INVALID_KEYRING: keyring file %q must not be a symlink", trimmed)
	}
	if !info.Mode().IsRegular() {
		return nil, fmt.Errorf("E_INVALID_KEYRING: keyring path %q must be a regular file", trimmed)
	}
	if runtime.GOOS != "windows" && info.Mode().Perm()&0o077 != 0 {
		return nil, fmt.Errorf("E_INVALID_KEYRING: keyring file %q has insecure permissions %04o (require 0600 or stricter)", trimmed, info.Mode().Perm())
	}

	raw, err := os.ReadFile(absPath)
	if err != nil {
		return nil, fmt.Errorf("E_INVALID_KEYRING: read %s: %w", trimmed, err)
	}
	raw = bytesTrimBOMAndSpace(raw)
	if len(raw) == 0 {
		return nil, fmt.Errorf("E_INVALID_KEYRING: keyring file %q is empty", trimmed)
	}

	var doc map[string]json.RawMessage
	if err := json.Unmarshal(raw, &doc); err != nil {
		return nil, fmt.Errorf("E_INVALID_KEYRING: parse %s: %w", trimmed, err)
	}

	entries := make(map[string]mcpKeyringEntry)
	addOne := func(refName, privHex, pubHex, label string) error {
		refName = strings.TrimSpace(refName)
		if err := validateKeyRefName(refName); err != nil {
			return err
		}
		derivedPub, priv, err := parseEd25519PrivKeyHex(privHex, pubHex)
		if err != nil {
			return fmt.Errorf("key_ref %q: %w", refName, err)
		}
		entries[refName] = mcpKeyringEntry{
			Ref:       refName,
			PubKeyHex: derivedPub,
			PrivKey:   priv,
			Label:     strings.TrimSpace(label),
			Source:    "file",
		}
		return nil
	}

	// Format A: { "keys": { "<ref>": { "priv_key": "...", "pub_key": "...", "label": "..." } | "<128-hex>" } }
	if keysRaw, hasKeys := doc["keys"]; hasKeys {
		var keyed map[string]json.RawMessage
		if err := json.Unmarshal(keysRaw, &keyed); err != nil {
			return nil, fmt.Errorf("E_INVALID_KEYRING: invalid \"keys\" object in %s: %w", trimmed, err)
		}
		for refName, itemRaw := range keyed {
			var asStr string
			if err := json.Unmarshal(itemRaw, &asStr); err == nil {
				if err := addOne(refName, asStr, "", ""); err != nil {
					return nil, err
				}
				continue
			}
			var item struct {
				PrivKey    string `json:"priv_key"`
				PrivKeyHex string `json:"priv_key_hex"`
				PrivHex    string `json:"priv_hex"`
				PubKey     string `json:"pub_key"`
				PubKeyHex  string `json:"pub_key_hex"`
				PubHex     string `json:"pub_hex"`
				Label      string `json:"label"`
			}
			if err := json.Unmarshal(itemRaw, &item); err != nil {
				return nil, fmt.Errorf("E_INVALID_KEYRING: invalid entry %q in %s: %w", refName, trimmed, err)
			}
			priv := firstNonEmpty(item.PrivKey, item.PrivKeyHex, item.PrivHex)
			pub := firstNonEmpty(item.PubKey, item.PubKeyHex, item.PubHex)
			if err := addOne(refName, priv, pub, item.Label); err != nil {
				return nil, err
			}
		}
		return entries, nil
	}

	// Format B: single key file compatible with `alang a2a keygen --out <file.json>`: { "pub_key": "...", "priv_key": "..." }
	if _, hasPriv := doc["priv_key"]; hasPriv || doc["priv_key_hex"] != nil || doc["priv_hex"] != nil {
		var single struct {
			KeyRef     string `json:"key_ref"`
			PrivKey    string `json:"priv_key"`
			PrivKeyHex string `json:"priv_key_hex"`
			PrivHex    string `json:"priv_hex"`
			PubKey     string `json:"pub_key"`
			PubKeyHex  string `json:"pub_key_hex"`
			PubHex     string `json:"pub_hex"`
			Label      string `json:"label"`
		}
		if err := json.Unmarshal(raw, &single); err != nil {
			return nil, fmt.Errorf("E_INVALID_KEYRING: parse %s: %w", trimmed, err)
		}
		refName := strings.TrimSpace(single.KeyRef)
		if refName == "" {
			stem := strings.TrimSuffix(filepath.Base(absPath), filepath.Ext(absPath))
			if validateKeyRefName(stem) == nil {
				refName = stem
			} else {
				refName = "default"
			}
		}
		priv := firstNonEmpty(single.PrivKey, single.PrivKeyHex, single.PrivHex)
		pub := firstNonEmpty(single.PubKey, single.PubKeyHex, single.PubHex)
		if err := addOne(refName, priv, pub, single.Label); err != nil {
			return nil, err
		}
		return entries, nil
	}

	// Format C: direct key-value mapping { "<ref>": "<128-hex>" | { "priv_key": "..." } }
	for refName, itemRaw := range doc {
		var asStr string
		if err := json.Unmarshal(itemRaw, &asStr); err == nil {
			if err := addOne(refName, asStr, "", ""); err != nil {
				return nil, err
			}
			continue
		}
		var item struct {
			PrivKey    string `json:"priv_key"`
			PrivKeyHex string `json:"priv_key_hex"`
			PrivHex    string `json:"priv_hex"`
			PubKey     string `json:"pub_key"`
			PubKeyHex  string `json:"pub_key_hex"`
			PubHex     string `json:"pub_hex"`
			Label      string `json:"label"`
		}
		if err := json.Unmarshal(itemRaw, &item); err != nil {
			return nil, fmt.Errorf("E_INVALID_KEYRING: invalid entry %q in %s: %w", refName, trimmed, err)
		}
		priv := firstNonEmpty(item.PrivKey, item.PrivKeyHex, item.PrivHex)
		pub := firstNonEmpty(item.PubKey, item.PubKeyHex, item.PubHex)
		if err := addOne(refName, priv, pub, item.Label); err != nil {
			return nil, err
		}
	}
	return entries, nil
}

func firstNonEmpty(vals ...string) string {
	for _, v := range vals {
		if s := strings.TrimSpace(v); s != "" {
			return s
		}
	}
	return ""
}

func bytesTrimBOMAndSpace(b []byte) []byte {
	if len(b) >= 3 && b[0] == 0xEF && b[1] == 0xBB && b[2] == 0xBF {
		b = b[3:]
	}
	return []byte(strings.TrimSpace(string(b)))
}

func (s *mcpServer) initKeyring(opts MCPServerOptions) error {
	s.keyring = make(map[string]mcpKeyringEntry)
	for ref, privHex := range opts.KeyringKeys {
		if err := validateKeyRefName(ref); err != nil {
			return err
		}
		pubHex, priv, err := parseEd25519PrivKeyHex(privHex, "")
		if err != nil {
			return fmt.Errorf("key_ref %q: %w", ref, err)
		}
		s.keyring[strings.TrimSpace(ref)] = mcpKeyringEntry{
			Ref:       strings.TrimSpace(ref),
			PubKeyHex: pubHex,
			PrivKey:   priv,
			Source:    "configured",
		}
	}

	files := append([]string(nil), opts.KeyringFiles...)
	if envKR := strings.TrimSpace(os.Getenv("ALANG_MCP_KEYRING")); envKR != "" {
		for _, p := range filepath.SplitList(envKR) {
			if strings.TrimSpace(p) != "" {
				files = append(files, p)
			}
		}
	}
	for _, f := range files {
		loaded, err := loadKeyringFileEntries(f)
		if err != nil {
			return err
		}
		for k, ent := range loaded {
			s.keyring[k] = ent
		}
	}
	return nil
}

func (s *mcpServer) generateKeyInKeyring(requestedRef, label string) (KeyringKeyInfo, error) {
	pubHex, privHex, err := GenerateEd25519KeyPair()
	if err != nil {
		return KeyringKeyInfo{}, err
	}
	derivedPub, priv, err := parseEd25519PrivKeyHex(privHex, pubHex)
	if err != nil {
		return KeyringKeyInfo{}, err
	}

	s.mu.Lock()
	defer s.mu.Unlock()
	if s.keyringInitErr != nil {
		zeroPrivateKeyBytes(priv)
		return KeyringKeyInfo{}, s.keyringInitErr
	}
	if s.keyring == nil {
		s.keyring = make(map[string]mcpKeyringEntry)
	}

	ref := strings.TrimSpace(requestedRef)
	if ref == "" || strings.EqualFold(ref, "auto") {
		for {
			var rnd [6]byte
			if _, rErr := rand.Read(rnd[:]); rErr != nil {
				zeroPrivateKeyBytes(priv)
				return KeyringKeyInfo{}, rErr
			}
			cand := "kref_" + hex.EncodeToString(rnd[:])
			if _, exists := s.keyring[cand]; !exists {
				ref = cand
				break
			}
		}
	} else {
		if err := validateKeyRefName(ref); err != nil {
			zeroPrivateKeyBytes(priv)
			return KeyringKeyInfo{}, err
		}
		if _, exists := s.keyring[ref]; exists {
			zeroPrivateKeyBytes(priv)
			return KeyringKeyInfo{}, fmt.Errorf("E_KEY_REF_EXISTS: key_ref %q already exists in keyring", ref)
		}
	}

	ent := mcpKeyringEntry{
		Ref:       ref,
		PubKeyHex: derivedPub,
		PrivKey:   priv,
		Label:     strings.TrimSpace(label),
		Source:    "generated",
	}
	s.keyring[ref] = ent
	return KeyringKeyInfo{
		KeyRef:    ent.Ref,
		PubKeyHex: ent.PubKeyHex,
		Label:     ent.Label,
		Source:    ent.Source,
	}, nil
}

func (s *mcpServer) resolveKeyRef(ref string) (pubHex, privHex string, err error) {
	trimmed := strings.TrimSpace(ref)
	if err := validateKeyRefName(trimmed); err != nil {
		return "", "", err
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.keyringInitErr != nil {
		return "", "", s.keyringInitErr
	}
	ent, ok := s.keyring[trimmed]
	if !ok || len(ent.PrivKey) != ed25519.PrivateKeySize {
		return "", "", fmt.Errorf("E_UNKNOWN_KEY_REF: key_ref %q not found in MCP keyring", trimmed)
	}
	return ent.PubKeyHex, hex.EncodeToString(ent.PrivKey), nil
}

func (s *mcpServer) resolveKeyRefPubHex(ref string) (string, error) {
	pubHex, _, err := s.resolveKeyRef(ref)
	return pubHex, err
}

func (s *mcpServer) listKeyringKeys() ([]KeyringKeyInfo, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.keyringInitErr != nil {
		return nil, s.keyringInitErr
	}
	out := make([]KeyringKeyInfo, 0, len(s.keyring))
	for _, ent := range s.keyring {
		out = append(out, KeyringKeyInfo{
			KeyRef:    ent.Ref,
			PubKeyHex: ent.PubKeyHex,
			Label:     ent.Label,
			Source:    ent.Source,
		})
	}
	sort.Slice(out, func(i, j int) bool {
		return out[i].KeyRef < out[j].KeyRef
	})
	return out, nil
}

func (s *mcpServer) deleteKeyringKey(ref string) error {
	trimmed := strings.TrimSpace(ref)
	if err := validateKeyRefName(trimmed); err != nil {
		return err
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.keyringInitErr != nil {
		return s.keyringInitErr
	}
	ent, ok := s.keyring[trimmed]
	if !ok {
		return fmt.Errorf("E_UNKNOWN_KEY_REF: key_ref %q not found in MCP keyring", trimmed)
	}
	zeroPrivateKeyBytes(ent.PrivKey)
	delete(s.keyring, trimmed)
	return nil
}

// resolveEffectivePrivHex supports both legacy plaintext private keys and MCP key_ref keyring references; rejects when both are provided to avoid ambiguity.
func (s *mcpServer) resolveEffectivePrivHex(rawPrivHex, keyRef string) (string, error) {
	rawTrim := strings.TrimSpace(rawPrivHex)
	refTrim := strings.TrimSpace(keyRef)
	if rawTrim != "" && refTrim != "" {
		return "", errors.New("E_AMBIGUOUS_KEY_SOURCE: provide either key_ref or raw private key, not both")
	}
	if refTrim != "" {
		_, privHex, err := s.resolveKeyRef(refTrim)
		return privHex, err
	}
	return rawTrim, nil
}
