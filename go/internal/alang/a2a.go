package alang

import (
	"bytes"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"reflect"
	"slices"
	"strings"
	"unicode/utf8"
)

const (
	a2aMagic      = "AL2A"
	a2aVersion    = uint8(2)
	a2aHeaderSize = 128
)

// A2AEnvelope is the zero-hallucination binary packet for Agent-to-Agent communication:
// fixed 128-byte header ("AL2A") + 64-byte Ed25519 signature + 32-byte public key + arbitrary binary payload.
type A2AEnvelope struct {
	FencingToken   uint64   `json:"fencing_token"`
	ProtocolHash   [32]byte `json:"protocol_hash"`
	MemoryHash     [32]byte `json:"memory_hash"`
	StateID        uint16   `json:"state_id"`
	TurnCounter    uint16   `json:"turn_counter"`
	DeadlineMicros uint32   `json:"deadline_micros"`
	AncestryMask   uint64   `json:"ancestry_mask,omitempty"`
	SessionHash    [16]byte `json:"session_hash,omitempty"`
	PubKey         []byte   `json:"pub_key"`
	Payload        []byte   `json:"payload"`
	Signature      []byte   `json:"signature"`
}

// ComputeSessionHash16 computes a 16-byte hash digest of the session ID for the reserved AL2A 128-byte header field [100:116] to bind sessions and prevent cross-session replay.
func ComputeSessionHash16(sessionID string) [16]byte {
	var out [16]byte
	if strings.TrimSpace(sessionID) == "" {
		return out
	}
	sum := sha256.Sum256([]byte("alang-sess-v1:" + strings.TrimSpace(sessionID)))
	copy(out[:], sum[:16])
	return out
}

// JoinPoPMessage builds the canonical Proof-of-Possession message signed for /v1/a2a/session/join (R11 shared protocol contract):
// "ALANG_JOIN_POP_V1:" + sessionID + "|" + role + "|" + strings.ToLower(pubKeyHex)
func JoinPoPMessage(sessionID, role, pubKeyHex string) []byte {
	return []byte("ALANG_JOIN_POP_V1:" + strings.TrimSpace(sessionID) + "|" + strings.TrimSpace(role) + "|" + strings.ToLower(strings.TrimSpace(pubKeyHex)))
}

// SignJoinPoP signs the pop_sig_hex (64-byte hex signature) required for /v1/a2a/session/join with the role's Ed25519 private key.
func SignJoinPoP(sessionID, role string, privKey ed25519.PrivateKey) string {
	if len(privKey) != ed25519.PrivateKeySize {
		return ""
	}
	pub, ok := privKey.Public().(ed25519.PublicKey)
	if !ok || len(pub) != ed25519.PublicKeySize {
		return ""
	}
	pubHex := strings.ToLower(hex.EncodeToString(pub))
	sig := ed25519.Sign(privKey, JoinPoPMessage(sessionID, role, pubHex))
	return hex.EncodeToString(sig)
}

// VerifyJoinPoP verifies the Ed25519 Proof-of-Possession signature for /v1/a2a/session/join.
func VerifyJoinPoP(sessionID, role, pubKeyHex, popSigHex string) error {
	pub, err := parseEd25519PublicKey(pubKeyHex)
	if err != nil {
		return fmt.Errorf("E_INVALID_PUBKEY: %w", err)
	}
	sigRaw, err := hex.DecodeString(strings.TrimSpace(popSigHex))
	if err != nil || len(sigRaw) != ed25519.SignatureSize {
		return fmt.Errorf("E_INVALID_JOIN_POP: invalid pop_sig_hex length (expected %d hex chars)", ed25519.SignatureSize*2)
	}
	msg := JoinPoPMessage(sessionID, role, strings.ToLower(strings.TrimSpace(pubKeyHex)))
	if !ed25519.Verify(pub, msg, sigRaw) {
		return errors.New("E_INVALID_JOIN_POP: ed25519 proof-of-possession signature verification failed")
	}
	return nil
}

// EncodeA2AEnvelope encodes an A2AEnvelope into wire format: 128-byte header + Ed25519 signature + public key + payload.
// The signature covers the full 128-byte header, public key, and payload; any 1-bit tampering fails decoding verification.
func EncodeA2AEnvelope(env A2AEnvelope, priv ed25519.PrivateKey) ([]byte, error) {
	if len(priv) != ed25519.PrivateKeySize {
		return nil, fmt.Errorf("E_INVALID_A2A_SIGNATURE: invalid ed25519 private key length %d", len(priv))
	}
	pub := priv.Public().(ed25519.PublicKey)
	if len(env.PubKey) > 0 && !bytes.Equal(env.PubKey, pub) {
		return nil, errors.New("E_INVALID_A2A_SIGNATURE: envelope PubKey does not match private key")
	}

	// Build exact 128-byte fixed header:
	// [0:4]   Magic "AL2A" (4)
	// [4]     Version uint8 (1)
	// [5]     Flags uint8 (1)
	// [6:8]   StateID uint16 (2)
	// [8:10]  TurnCounter uint16 (2)
	// [10:12] PubKeyLen uint16 (2)
	// [12:16] DeadlineMicros uint32 (4)
	// [16:24] FencingToken uint64 (8)
	// [24:56] ProtocolHash [32]byte (32)
	// [56:88] MemoryHash [32]byte (32)
	// [88:92] PayloadLen uint32 (4)
	// [92:128] Reserved [36]byte (36)
	var header [a2aHeaderSize]byte
	copy(header[0:4], a2aMagic)
	header[4] = a2aVersion
	header[5] = 0 // flags
	binary.LittleEndian.PutUint16(header[6:8], env.StateID)
	binary.LittleEndian.PutUint16(header[8:10], env.TurnCounter)
	binary.LittleEndian.PutUint16(header[10:12], uint16(len(pub)))
	binary.LittleEndian.PutUint32(header[12:16], env.DeadlineMicros)
	binary.LittleEndian.PutUint64(header[16:24], env.FencingToken)
	copy(header[24:56], env.ProtocolHash[:])
	copy(header[56:88], env.MemoryHash[:])
	binary.LittleEndian.PutUint32(header[88:92], uint32(len(env.Payload)))
	binary.LittleEndian.PutUint64(header[92:100], env.AncestryMask)
	copy(header[100:116], env.SessionHash[:])
	// header[116:128] reserved bytes are fixed to 0

	// Assemble signing message: Header(128) || PubKey(32) || Payload
	signed := make([]byte, 0, a2aHeaderSize+len(pub)+len(env.Payload))
	signed = append(signed, header[:]...)
	signed = append(signed, pub...)
	signed = append(signed, env.Payload...)
	sig := ed25519.Sign(priv, signed)

	// Wire output: Header(128) || Signature(64) || PubKey(32) || Payload
	wire := make([]byte, 0, a2aHeaderSize+len(sig)+len(pub)+len(env.Payload))
	wire = append(wire, header[:]...)
	wire = append(wire, sig...)
	wire = append(wire, pub...)
	wire = append(wire, env.Payload...)
	return wire, nil
}

// DecodeAndVerifyA2AEnvelope verifies the 128-byte AL2A header and Ed25519 signature, returning an error containing E_INVALID_A2A_SIGNATURE on failure.
func DecodeAndVerifyA2AEnvelope(wire []byte) (A2AEnvelope, error) {
	if len(wire) < a2aHeaderSize+ed25519.SignatureSize {
		return A2AEnvelope{}, errors.New("E_INVALID_A2A_SIGNATURE: truncated A2A envelope")
	}
	header := wire[:a2aHeaderSize]
	if string(header[0:4]) != a2aMagic {
		return A2AEnvelope{}, fmt.Errorf("E_INVALID_A2A_SIGNATURE: invalid magic %q", string(header[0:4]))
	}
	if header[4] != a2aVersion {
		return A2AEnvelope{}, fmt.Errorf("E_INVALID_A2A_SIGNATURE: unsupported version %d", header[4])
	}

	stateID := binary.LittleEndian.Uint16(header[6:8])
	turn := binary.LittleEndian.Uint16(header[8:10])
	pubLen := binary.LittleEndian.Uint16(header[10:12])
	deadline := binary.LittleEndian.Uint32(header[12:16])
	fencing := binary.LittleEndian.Uint64(header[16:24])
	var protoHash, memHash [32]byte
	copy(protoHash[:], header[24:56])
	copy(memHash[:], header[56:88])
	payloadLen := binary.LittleEndian.Uint32(header[88:92])
	ancestryMask := binary.LittleEndian.Uint64(header[92:100])
	var sessionHash [16]byte
	copy(sessionHash[:], header[100:116])

	if int(pubLen) != ed25519.PublicKeySize {
		return A2AEnvelope{}, fmt.Errorf("E_INVALID_A2A_SIGNATURE: invalid public key length %d", pubLen)
	}
	expectedLen := uint64(a2aHeaderSize+ed25519.SignatureSize) + uint64(pubLen) + uint64(payloadLen)
	if uint64(len(wire)) != expectedLen {
		return A2AEnvelope{}, fmt.Errorf("E_INVALID_A2A_SIGNATURE: wire length mismatch (%d != %d)", len(wire), expectedLen)
	}

	sigStart := a2aHeaderSize
	sigEnd := sigStart + ed25519.SignatureSize
	pubEnd := sigEnd + int(pubLen)

	sig := slices.Clone(wire[sigStart:sigEnd])
	pub := slices.Clone(wire[sigEnd:pubEnd])
	payload := slices.Clone(wire[pubEnd:])

	if err := validateEd25519PublicKeyBytes(pub); err != nil {
		return A2AEnvelope{}, fmt.Errorf("E_INVALID_A2A_SIGNATURE: %w", err)
	}

	signed := make([]byte, 0, a2aHeaderSize+len(pub)+len(payload))
	signed = append(signed, header...)
	signed = append(signed, pub...)
	signed = append(signed, payload...)

	if !ed25519.Verify(ed25519.PublicKey(pub), signed, sig) {
		return A2AEnvelope{}, errors.New("E_INVALID_A2A_SIGNATURE: ed25519 signature verification failed")
	}

	return A2AEnvelope{
		FencingToken:   fencing,
		ProtocolHash:   protoHash,
		MemoryHash:     memHash,
		StateID:        stateID,
		TurnCounter:    turn,
		DeadlineMicros: deadline,
		AncestryMask:   ancestryMask,
		SessionHash:    sessionHash,
		PubKey:         pub,
		Payload:        payload,
		Signature:      sig,
	}, nil
}

// ---------- Partial Evaluation Residual Packet ----------

// ResidualPacket encapsulates residual constraints after partial evaluation, retaining only unknown inputs and unfolded residual clauses for zero-token A2A negotiation.
type ResidualPacket struct {
	Unit             string         `json:"unit"`
	Known            map[string]any `json:"known"`
	UnknownFields    []string       `json:"unknown_fields"`
	UnsatImmediately bool           `json:"unsat_immediately"`
	ViolatedCode     string         `json:"violated_code,omitempty"`
	ResidualAlang    string         `json:"residual_alang"`
	ResidualAlir     string         `json:"residual_alir"`
	WorldHash        string         `json:"world_hash"`
	PrivacyNotice    string         `json:"privacy_notice,omitempty"`
}

// ResidualSolveResult holds the peer constraint intersection and deterministic optimization result from SolveResidualA2A.
type ResidualSolveResult struct {
	Ok                bool           `json:"ok"`
	Status            string         `json:"status"`
	Witness           map[string]any `json:"witness,omitempty"`
	PublicProposal    map[string]any `json:"public_proposal,omitempty"`
	UnsatCore         []string       `json:"unsat_core,omitempty"`
	UnboundPeerInputs []string       `json:"unbound_peer_inputs,omitempty"`
}

type peEnv struct {
	vars      map[string]*Expr
	recFields map[string]map[string]*Expr
}

func a2aValueToConstExpr(v any, ty RType) (*Expr, bool) {
	switch ty.Kind {
	case TyInt:
		n, ok := meConvertInt(v)
		if !ok {
			return nil, false
		}
		return &Expr{Kind: ExprInt, Int: n, Ty: &RType{Kind: TyInt, Min: n, Max: n}}, true
	case TyDecimal:
		sv, ok := meConvertScaledDec(v, ty.Scale)
		if !ok {
			return nil, false
		}
		return &Expr{
			Kind: ExprDec,
			Str:  meFormatScaledDecimal(sv, ty.Scale),
			Ty:   &RType{Kind: TyDecimal, Min: sv, Max: sv, Scale: ty.Scale},
		}, true
	case TyStr:
		s, ok := v.(string)
		if !ok {
			return nil, false
		}
		return &Expr{Kind: ExprStr, Str: s, Ty: &RType{Kind: TyStrLit, Lit: s}}, true
	case TyEnum:
		s, ok := v.(string)
		if !ok {
			return nil, false
		}
		return &Expr{Kind: ExprStr, Str: s, Ty: &RType{Kind: TyStrLit, Lit: s}}, true
	case TyBool:
		b, ok := v.(bool)
		if !ok {
			return nil, false
		}
		return &Expr{Kind: ExprBool, Bool: b, Ty: &RType{Kind: TyBool}}, true
	case TyDate:
		s, ok := v.(string)
		if !ok || !reIsoDate.MatchString(s) {
			return nil, false
		}
		return &Expr{
			Kind: ExprCall,
			Op:   "date",
			Args: []*Expr{{Kind: ExprStr, Str: s, Ty: &RType{Kind: TyStrLit, Lit: s}}},
			Ty:   &RType{Kind: TyDate},
		}, true
	case TyOpinion:
		var ov OpinionVal
		if x, ok := v.(OpinionVal); ok {
			ov = x
		} else if m, ok := v.(map[string]any); ok {
			b, okB := meConvertInt(m["b"])
			d, okD := meConvertInt(m["d"])
			u, okU := meConvertInt(m["u"])
			a, okA := meConvertInt(m["a"])
			if !okB || !okD || !okU || !okA {
				return nil, false
			}
			ov = OpinionVal{B: b, D: d, U: u, A: a}
		} else {
			return nil, false
		}
		if !ov.Valid() {
			return nil, false
		}
		return &Expr{
			Kind: ExprCall,
			Op:   "opinion",
			Args: []*Expr{
				{Kind: ExprInt, Int: ov.B, Ty: &RType{Kind: TyInt, Min: ov.B, Max: ov.B}},
				{Kind: ExprInt, Int: ov.D, Ty: &RType{Kind: TyInt, Min: ov.D, Max: ov.D}},
				{Kind: ExprInt, Int: ov.U, Ty: &RType{Kind: TyInt, Min: ov.U, Max: ov.U}},
				{Kind: ExprInt, Int: ov.A, Ty: &RType{Kind: TyInt, Min: ov.A, Max: ov.A}},
			},
			Ty: &RType{Kind: TyOpinion},
		}, true
	}
	return nil, false
}

func a2aIsConstDate(e *Expr) (string, bool) {
	if e != nil && e.Kind == ExprCall && e.Op == "date" && len(e.Args) == 1 && e.Args[0].Kind == ExprStr {
		return e.Args[0].Str, true
	}
	return "", false
}

func a2aConstDecVal(e *Expr) (int64, int, bool) {
	if e == nil || e.Kind != ExprDec {
		return 0, 0, false
	}
	if e.Ty != nil && e.Ty.Kind == TyDecimal {
		return e.Ty.Min, e.Ty.Scale, true
	}
	scale := max(fracLength(e.Str), 1)
	sv, reason := scaleDecimalRaw(e.Str, scale)
	if reason != "" {
		return 0, 0, false
	}
	return sv, scale, true
}

func a2aIsConstExpr(e *Expr) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case ExprInt, ExprDec, ExprStr, ExprBool:
		return true
	case ExprCall:
		if _, ok := a2aIsConstDate(e); ok {
			return true
		}
		if e.Op == "opinion" && len(e.Args) == 4 {
			return e.Args[0].Kind == ExprInt && e.Args[1].Kind == ExprInt && e.Args[2].Kind == ExprInt && e.Args[3].Kind == ExprInt
		}
	}
	return false
}

func a2aConstEqual(a, b *Expr) (bool, bool) {
	if !a2aIsConstExpr(a) || !a2aIsConstExpr(b) {
		return false, false
	}
	if a.Kind == ExprInt && b.Kind == ExprInt {
		return a.Int == b.Int, true
	}
	if a.Kind == ExprStr && b.Kind == ExprStr {
		return a.Str == b.Str, true
	}
	if a.Kind == ExprBool && b.Kind == ExprBool {
		return a.Bool == b.Bool, true
	}
	if a.Kind == ExprDec && b.Kind == ExprDec {
		va, sa, oka := a2aConstDecVal(a)
		vb, sb, okb := a2aConstDecVal(b)
		if oka && okb && sa == sb {
			return va == vb, true
		}
	}
	if da, oka := a2aIsConstDate(a); oka {
		if db, okb := a2aIsConstDate(b); okb {
			return IsoToDay(da) == IsoToDay(db), true
		}
	}
	return false, false
}

func a2aConstOrd(a, b *Expr) (int64, int64, bool) {
	if a.Kind == ExprInt && b.Kind == ExprInt {
		return a.Int, b.Int, true
	}
	if a.Kind == ExprDec && b.Kind == ExprDec {
		va, sa, oka := a2aConstDecVal(a)
		vb, sb, okb := a2aConstDecVal(b)
		if oka && okb && sa == sb {
			return va, vb, true
		}
	}
	if da, oka := a2aIsConstDate(a); oka {
		if db, okb := a2aIsConstDate(b); okb {
			return IsoToDay(da), IsoToDay(db), true
		}
	}
	return 0, 0, false
}

func a2aConstOpinion(e *Expr) (OpinionVal, bool) {
	if e != nil && e.Kind == ExprCall && e.Op == "opinion" && len(e.Args) == 4 &&
		e.Args[0].Kind == ExprInt && e.Args[1].Kind == ExprInt && e.Args[2].Kind == ExprInt && e.Args[3].Kind == ExprInt {
		return OpinionVal{B: e.Args[0].Int, D: e.Args[1].Int, U: e.Args[2].Int, A: e.Args[3].Int}, true
	}
	return OpinionVal{}, false
}

// a2aPartialEvalExpr performs substitution and pure constant folding, simplifying expressions as much as possible without altering semantics.
func a2aPartialEvalExpr(e *Expr, env *peEnv) *Expr {
	if e == nil {
		return nil
	}
	switch e.Kind {
	case ExprInt, ExprDec, ExprStr, ExprBool:
		return egCloneExpr(e)
	case ExprVar:
		if rep, ok := env.vars[e.Name]; ok {
			return egCloneExpr(rep)
		}
		return egCloneExpr(e)
	case ExprCall:
		// Handle known field substitution in (get rec field) first
		if e.Op == "get" && len(e.Args) == 1 {
			if e.Args[0].Kind == ExprVar {
				if fm, ok := env.recFields[e.Args[0].Name]; ok {
					if rep, has := fm[e.Name]; has {
						return egCloneExpr(rep)
					}
				}
			}
			inner := a2aPartialEvalExpr(e.Args[0], env)
			if inner.Kind == ExprCall && inner.Op == "record_lit" {
				for i, fn := range inner.FieldNames {
					if fn == e.Name && i < len(inner.Args) {
						return egCloneExpr(inner.Args[i])
					}
				}
			}
			cp := *e
			cp.Args = []*Expr{inner}
			return &cp
		}

		if e.Op == "let" && len(e.Args) == 2 {
			val := a2aPartialEvalExpr(e.Args[0], env)
			subEnv := &peEnv{
				vars:      map[string]*Expr{},
				recFields: map[string]map[string]*Expr{},
			}
			if env != nil {
				for k, v := range env.vars {
					subEnv.vars[k] = v
				}
				for k, v := range env.recFields {
					subEnv.recFields[k] = v
				}
			}
			delete(subEnv.recFields, e.Name)
			// If val evaluated to a constant, substitute directly; otherwise keep let and prevent outer same-named known from shadowing inner bindings
			if val.Kind == ExprInt || val.Kind == ExprDec || val.Kind == ExprStr || val.Kind == ExprBool {
				subEnv.vars[e.Name] = val
				return a2aPartialEvalExpr(e.Args[1], subEnv)
			}
			delete(subEnv.vars, e.Name)
			body := a2aPartialEvalExpr(e.Args[1], subEnv)
			cp := *e
			cp.Args = []*Expr{val, body}
			return &cp
		}

		args := make([]*Expr, len(e.Args))
		for i, a := range e.Args {
			args[i] = a2aPartialEvalExpr(a, env)
		}

		boolExpr := func(b bool) *Expr {
			return &Expr{Kind: ExprBool, Bool: b, Ty: &RType{Kind: TyBool}}
		}
		intExpr := func(n int64) *Expr {
			return &Expr{Kind: ExprInt, Int: n, Ty: &RType{Kind: TyInt, Min: n, Max: n}}
		}
		strExpr := func(s string) *Expr {
			return &Expr{Kind: ExprStr, Str: s, Ty: &RType{Kind: TyStrLit, Lit: s}}
		}
		decExpr := func(sv int64, scale int) *Expr {
			return &Expr{
				Kind: ExprDec,
				Str:  meFormatScaledDecimal(sv, scale),
				Ty:   &RType{Kind: TyDecimal, Min: sv, Max: sv, Scale: scale},
			}
		}

		switch e.Op {
		case "and":
			var kept []*Expr
			for _, a := range args {
				if a.Kind == ExprBool {
					if !a.Bool {
						return boolExpr(false)
					}
					continue
				}
				if a.Kind == ExprCall && a.Op == "and" {
					kept = append(kept, a.Args...)
					continue
				}
				kept = append(kept, a)
			}
			if len(kept) == 0 {
				return boolExpr(true)
			}
			if len(kept) == 1 {
				return kept[0]
			}
			return &Expr{Kind: ExprCall, Op: "and", Args: kept, Ty: &RType{Kind: TyBool}}

		case "or":
			var kept []*Expr
			for _, a := range args {
				if a.Kind == ExprBool {
					if a.Bool {
						return boolExpr(true)
					}
					continue
				}
				if a.Kind == ExprCall && a.Op == "or" {
					kept = append(kept, a.Args...)
					continue
				}
				kept = append(kept, a)
			}
			if len(kept) == 0 {
				return boolExpr(false)
			}
			if len(kept) == 1 {
				return kept[0]
			}
			return &Expr{Kind: ExprCall, Op: "or", Args: kept, Ty: &RType{Kind: TyBool}}

		case "not":
			if args[0].Kind == ExprBool {
				return boolExpr(!args[0].Bool)
			}
			if args[0].Kind == ExprCall && args[0].Op == "not" && len(args[0].Args) == 1 {
				return args[0].Args[0]
			}

		case "implies":
			if args[0].Kind == ExprBool {
				if !args[0].Bool {
					return boolExpr(true)
				}
				return args[1]
			}
			if args[1].Kind == ExprBool {
				if args[1].Bool {
					return boolExpr(true)
				}
				return a2aPartialEvalExpr(&Expr{Kind: ExprCall, Op: "not", Args: []*Expr{args[0]}, Ty: &RType{Kind: TyBool}}, env)
			}

		case "if":
			if args[0].Kind == ExprBool {
				if args[0].Bool {
					return args[1]
				}
				return args[2]
			}
			if FormatExprSExpr(args[1]) == FormatExprSExpr(args[2]) {
				return args[1]
			}

		case "=", "!=":
			if eq, ok := a2aConstEqual(args[0], args[1]); ok {
				if e.Op == "!=" {
					return boolExpr(!eq)
				}
				return boolExpr(eq)
			}
			if FormatExprSExpr(args[0]) == FormatExprSExpr(args[1]) {
				return boolExpr(e.Op == "=")
			}
			if norm := a2aNormalizeLinearComparison(e.Op, args[0], args[1]); norm != nil {
				return norm
			}

		case "<", "<=", ">", ">=":
			if l, r, ok := a2aConstOrd(args[0], args[1]); ok {
				switch e.Op {
				case "<":
					return boolExpr(l < r)
				case "<=":
					return boolExpr(l <= r)
				case ">":
					return boolExpr(l > r)
				case ">=":
					return boolExpr(l >= r)
				}
			}
			if norm := a2aNormalizeLinearComparison(e.Op, args[0], args[1]); norm != nil {
				return norm
			}

		case "+":
			if len(args) > 2 {
				acc := args[0]
				for i := 1; i < len(args); i++ {
					acc = a2aPartialEvalExpr(&Expr{Kind: ExprCall, Op: "+", Args: []*Expr{acc, args[i]}, Ty: e.Ty}, nil)
				}
				return acc
			}
			if args[0].Kind == ExprInt && args[1].Kind == ExprInt {
				if sum, ok := a2aAddInt64(args[0].Int, args[1].Int); ok {
					return intExpr(sum)
				}
			}
			if args[0].Kind == ExprDec && args[1].Kind == ExprDec {
				va, sa, oka := a2aConstDecVal(args[0])
				vb, sb, okb := a2aConstDecVal(args[1])
				if oka && okb && sa == sb {
					if sum, ok := a2aAddInt64(va, vb); ok {
						return decExpr(sum, sa)
					}
				}
			}
			if (args[1].Kind == ExprInt && args[1].Int == 0) || (args[1].Kind == ExprDec && egIsZeroDec(args[1].Str)) {
				return args[0]
			}
			if (args[0].Kind == ExprInt && args[0].Int == 0) || (args[0].Kind == ExprDec && egIsZeroDec(args[0].Str)) {
				return args[1]
			}
			if folded := a2aFoldLinearArith("+", args[0], args[1]); folded != nil {
				return folded
			}

		case "-":
			if args[0].Kind == ExprInt && args[1].Kind == ExprInt {
				if diff, ok := a2aSubInt64(args[0].Int, args[1].Int); ok {
					return intExpr(diff)
				}
			}
			if args[0].Kind == ExprDec && args[1].Kind == ExprDec {
				va, sa, oka := a2aConstDecVal(args[0])
				vb, sb, okb := a2aConstDecVal(args[1])
				if oka && okb && sa == sb {
					if diff, ok := a2aSubInt64(va, vb); ok {
						return decExpr(diff, sa)
					}
				}
			}
			if (args[1].Kind == ExprInt && args[1].Int == 0) || (args[1].Kind == ExprDec && egIsZeroDec(args[1].Str)) {
				return args[0]
			}
			if folded := a2aFoldLinearArith("-", args[0], args[1]); folded != nil {
				return folded
			}

		case "mul_bounded":
			if args[0].Kind == ExprInt && args[1].Kind == ExprInt {
				if p, err := checkedMulInt64(args[0].Int, args[1].Int); err == nil {
					return intExpr(p)
				}
			}
			if args[0].Kind == ExprDec && args[1].Kind == ExprInt {
				if va, sa, oka := a2aConstDecVal(args[0]); oka {
					if p, err := checkedMulInt64(va, args[1].Int); err == nil {
						return decExpr(p, sa)
					}
				}
			}
			if args[0].Kind == ExprInt && args[1].Kind == ExprDec {
				if vb, sb, okb := a2aConstDecVal(args[1]); okb {
					if p, err := checkedMulInt64(args[0].Int, vb); err == nil {
						return decExpr(p, sb)
					}
				}
			}

		case "min", "max":
			if args[0].Kind == ExprInt && args[1].Kind == ExprInt {
				if e.Op == "min" {
					return intExpr(min(args[0].Int, args[1].Int))
				}
				return intExpr(max(args[0].Int, args[1].Int))
			}
			if args[0].Kind == ExprDec && args[1].Kind == ExprDec {
				va, sa, oka := a2aConstDecVal(args[0])
				vb, sb, okb := a2aConstDecVal(args[1])
				if oka && okb && sa == sb {
					if e.Op == "min" {
						return decExpr(min(va, vb), sa)
					}
					return decExpr(max(va, vb), sa)
				}
			}
			if FormatExprSExpr(args[0]) == FormatExprSExpr(args[1]) {
				return args[0]
			}

		case "abs":
			if args[0].Kind == ExprInt {
				v := args[0].Int
				if v < 0 {
					v = -v
				}
				return intExpr(v)
			}
			if args[0].Kind == ExprDec {
				va, sa, oka := a2aConstDecVal(args[0])
				if oka {
					if va < 0 {
						va = -va
					}
					return decExpr(va, sa)
				}
			}

		case "scale_mul":
			if args[1].Kind == ExprInt && args[2].Kind == ExprInt && args[2].Int > 0 {
				if args[0].Kind == ExprInt {
					return intExpr(ScaleMulExact(args[0].Int, args[1].Int, args[2].Int, e.RoundMode))
				}
				if args[0].Kind == ExprDec {
					va, sa, oka := a2aConstDecVal(args[0])
					if oka {
						return decExpr(ScaleMulExact(va, args[1].Int, args[2].Int, e.RoundMode), sa)
					}
				}
			}

		case "len":
			if args[0].Kind == ExprStr {
				return intExpr(int64(utf8.RuneCountInString(args[0].Str)))
			}

		case "trim":
			if args[0].Kind == ExprStr {
				return strExpr(strings.TrimSpace(args[0].Str))
			}
		case "upper":
			if args[0].Kind == ExprStr {
				return strExpr(strings.ToUpper(args[0].Str))
			}
		case "lower":
			if args[0].Kind == ExprStr {
				return strExpr(strings.ToLower(args[0].Str))
			}

		case "date_diff":
			if d0, ok0 := a2aIsConstDate(args[0]); ok0 {
				if d1, ok1 := a2aIsConstDate(args[1]); ok1 {
					return intExpr(IsoToDay(d0) - IsoToDay(d1))
				}
			}

		case "in":
			if a2aIsConstExpr(args[0]) {
				allConst := true
				for _, cand := range args[1:] {
					eq, ok := a2aConstEqual(args[0], cand)
					if ok && eq {
						return boolExpr(true)
					}
					if !ok {
						allConst = false
					}
				}
				if allConst {
					return boolExpr(false)
				}
			}

		case "belief", "disbelief", "uncertainty", "expected_prob":
			if ov, ok := a2aConstOpinion(args[0]); ok {
				switch e.Op {
				case "belief":
					return intExpr(ov.B)
				case "disbelief":
					return intExpr(ov.D)
				case "uncertainty":
					return intExpr(ov.U)
				case "expected_prob":
					return intExpr(ov.ExpectedProb())
				}
			}

		case "decay":
			if ov, ok := a2aConstOpinion(args[0]); ok && args[1].Kind == ExprInt {
				d := OpinionDecay(ov, args[1].Int)
				if expr, okE := a2aValueToConstExpr(d, RType{Kind: TyOpinion}); okE {
					return expr
				}
			}

		case "consensus":
			o1, ok1 := a2aConstOpinion(args[0])
			o2, ok2 := a2aConstOpinion(args[1])
			if ok1 && ok2 {
				if res, err := OpinionConsensus(o1, o2); err == nil {
					if expr, okE := a2aValueToConstExpr(res, RType{Kind: TyOpinion}); okE {
						return expr
					}
				}
			}
		}

		cp := *e
		cp.Args = args
		return &cp
	}
	return egCloneExpr(e)
}

func a2aAddInt64(a, b int64) (int64, bool) {
	if (b > 0 && a > math.MaxInt64-b) || (b < 0 && a < math.MinInt64-b) {
		return 0, false
	}
	return a + b, true
}

func a2aSubInt64(a, b int64) (int64, bool) {
	if (b < 0 && a > math.MaxInt64+b) || (b > 0 && a < math.MinInt64+b) {
		return 0, false
	}
	return a - b, true
}

type a2aLinTerm struct {
	key  string
	expr *Expr
	sign int64 // +1 or -1
}

type a2aLinForm struct {
	terms    []a2aLinTerm
	constVal int64
	constCnt int
	isDec    bool
	scale    int
	hasArith bool
}

func a2aExprNumericKind(e *Expr) (isNum bool, isDec bool, scale int) {
	if e == nil {
		return false, false, 0
	}
	switch e.Kind {
	case ExprInt:
		return true, false, 0
	case ExprDec:
		_, sc, ok := a2aConstDecVal(e)
		if ok {
			return true, true, sc
		}
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return true, true, e.Ty.Scale
		}
		return false, false, 0
	default:
		if e.Ty == nil {
			return false, false, 0
		}
		if e.Ty.Kind == TyInt {
			return true, false, 0
		}
		if e.Ty.Kind == TyDecimal {
			return true, true, e.Ty.Scale
		}
		return false, false, 0
	}
}

func a2aExtractLinearForm(e *Expr, sign int64, form *a2aLinForm) bool {
	if e == nil {
		return false
	}
	if e.Kind == ExprInt {
		if form.isDec {
			return false
		}
		delta := e.Int
		if sign < 0 {
			if delta == math.MinInt64 {
				return false
			}
			delta = -delta
		}
		sum, ok := a2aAddInt64(form.constVal, delta)
		if !ok {
			return false
		}
		form.constVal = sum
		form.constCnt++
		return true
	}
	if e.Kind == ExprDec {
		v, sc, ok := a2aConstDecVal(e)
		if !ok || !form.isDec || sc != form.scale {
			return false
		}
		delta := v
		if sign < 0 {
			if delta == math.MinInt64 {
				return false
			}
			delta = -delta
		}
		sum, okAdd := a2aAddInt64(form.constVal, delta)
		if !okAdd {
			return false
		}
		form.constVal = sum
		form.constCnt++
		return true
	}
	if e.Kind == ExprCall && (e.Op == "+" || e.Op == "-") && len(e.Args) == 2 {
		form.hasArith = true
		if !a2aExtractLinearForm(e.Args[0], sign, form) {
			return false
		}
		rhsSign := sign
		if e.Op == "-" {
			rhsSign = -sign
		}
		return a2aExtractLinearForm(e.Args[1], rhsSign, form)
	}
	form.terms = append(form.terms, a2aLinTerm{
		key:  FormatExprSExpr(e),
		expr: egCloneExpr(e),
		sign: sign,
	})
	return true
}

func a2aCancelLinearTerms(terms []a2aLinTerm) ([]*Expr, []*Expr) {
	// Combine positive/negative coefficients of identical subexpressions (supports x - x cancellation)
	counts := map[string]int64{}
	exprByKey := map[string]*Expr{}
	order := make([]string, 0, len(terms))
	for _, t := range terms {
		if _, seen := exprByKey[t.key]; !seen {
			exprByKey[t.key] = t.expr
			order = append(order, t.key)
		}
		counts[t.key] += t.sign
	}
	var pos, neg []*Expr
	for _, k := range order {
		c := counts[k]
		for c > 0 {
			pos = append(pos, egCloneExpr(exprByKey[k]))
			c--
		}
		for c < 0 {
			neg = append(neg, egCloneExpr(exprByKey[k]))
			c++
		}
	}
	return pos, neg
}

func a2aMakeNumConst(val int64, isDec bool, scale int) *Expr {
	if isDec {
		return &Expr{
			Kind: ExprDec,
			Str:  meFormatScaledDecimal(val, scale),
			Ty:   &RType{Kind: TyDecimal, Min: val, Max: val, Scale: scale},
		}
	}
	return &Expr{Kind: ExprInt, Int: val, Ty: &RType{Kind: TyInt, Min: val, Max: val}}
}

func a2aMakeArithNode(op string, l, r *Expr, isDec bool, scale int) *Expr {
	ty := &RType{Kind: TyInt, Min: math.MinInt64 / 4, Max: math.MaxInt64 / 4}
	if isDec {
		ty = &RType{Kind: TyDecimal, Min: math.MinInt64 / 4, Max: math.MaxInt64 / 4, Scale: scale}
	}
	return &Expr{Kind: ExprCall, Op: op, Args: []*Expr{l, r}, Ty: ty}
}

func a2aBuildSignedSum(pos, neg []*Expr, constVal int64, isDec bool, scale int) *Expr {
	var cur *Expr
	if len(pos) > 0 {
		cur = pos[0]
		for _, p := range pos[1:] {
			cur = a2aMakeArithNode("+", cur, p, isDec, scale)
		}
		for _, n := range neg {
			cur = a2aMakeArithNode("-", cur, n, isDec, scale)
		}
		if constVal > 0 {
			cur = a2aMakeArithNode("+", cur, a2aMakeNumConst(constVal, isDec, scale), isDec, scale)
		} else if constVal < 0 && constVal != math.MinInt64 {
			cur = a2aMakeArithNode("-", cur, a2aMakeNumConst(-constVal, isDec, scale), isDec, scale)
		} else if constVal == math.MinInt64 {
			cur = a2aMakeArithNode("+", cur, a2aMakeNumConst(constVal, isDec, scale), isDec, scale)
		}
		return cur
	}
	// Only negative terms (no positive terms)
	if len(neg) == 0 {
		return a2aMakeNumConst(constVal, isDec, scale)
	}
	cur = a2aMakeNumConst(constVal, isDec, scale)
	for _, n := range neg {
		cur = a2aMakeArithNode("-", cur, n, isDec, scale)
	}
	return cur
}

// a2aFoldLinearArith merges constants inside nested additions/subtractions (e.g. (+ (- x 6900) 1500)) into a single constant so raw private constants do not leak into residuals.
func a2aFoldLinearArith(op string, lhs, rhs *Expr) *Expr {
	okL, decL, scL := a2aExprNumericKind(lhs)
	okR, decR, scR := a2aExprNumericKind(rhs)
	if !okL || !okR || decL != decR || scL != scR {
		return nil
	}
	form := a2aLinForm{isDec: decL, scale: scL}
	if !a2aExtractLinearForm(lhs, 1, &form) {
		return nil
	}
	rSign := int64(1)
	if op == "-" {
		rSign = -1
	}
	if !a2aExtractLinearForm(rhs, rSign, &form) {
		return nil
	}
	// Rewrite only when multiple constants actually merge or variables cancel, avoiding pointless reshaping
	pos, neg := a2aCancelLinearTerms(form.terms)
	cancelled := len(pos)+len(neg) < len(form.terms)
	if form.constCnt < 2 && !cancelled {
		return nil
	}
	return a2aBuildSignedSum(pos, neg, form.constVal, decL, scL)
}

func a2aFlipCmpOp(op string) string {
	switch op {
	case "<":
		return ">"
	case "<=":
		return ">="
	case ">":
		return "<"
	case ">=":
		return "<="
	default:
		return op
	}
}

// a2aNormalizeLinearComparison moves and merges all known constants in linear comparisons to the right-hand side (e.g. (>= (- price 6900) 1500) -> (>= price 8400)),
// eliminating leakage of individual private constants (like secret_cost=6900) through subtraction/transposition forms (CRYPTO-10).
func a2aNormalizeLinearComparison(op string, lhs, rhs *Expr) *Expr {
	okL, decL, scL := a2aExprNumericKind(lhs)
	okR, decR, scR := a2aExprNumericKind(rhs)
	if !okL || !okR || decL != decR || scL != scR {
		return nil
	}
	form := a2aLinForm{isDec: decL, scale: scL}
	if !a2aExtractLinearForm(lhs, 1, &form) || !a2aExtractLinearForm(rhs, -1, &form) {
		return nil
	}
	// Normalize linearly only when addition/subtraction with at least one constant is present or variables cancel
	pos, neg := a2aCancelLinearTerms(form.terms)
	cancelled := len(pos)+len(neg) < len(form.terms)
	if !(form.hasArith && form.constCnt >= 1) && !cancelled {
		return nil
	}
	// Current form represents: (sum(pos) - sum(neg)) + constVal <op> 0  <=>  (sum(pos) - sum(neg)) <op> -constVal
	if form.constVal == math.MinInt64 {
		return nil
	}
	rhsConst := -form.constVal
	if len(pos) == 0 && len(neg) == 0 {
		var res bool
		switch op {
		case "=":
			res = 0 == rhsConst
		case "!=":
			res = 0 != rhsConst
		case "<":
			res = 0 < rhsConst
		case "<=":
			res = 0 <= rhsConst
		case ">":
			res = 0 > rhsConst
		case ">=":
			res = 0 >= rhsConst
		}
		return &Expr{Kind: ExprBool, Bool: res, Ty: &RType{Kind: TyBool}}
	}
	effOp := op
	if len(pos) == 0 && len(neg) > 0 {
		// (-x) op c  <=>  x flippedOp (-c)
		if rhsConst == math.MinInt64 {
			return nil
		}
		pos, neg = neg, nil
		rhsConst = -rhsConst
		effOp = a2aFlipCmpOp(op)
	}
	lhsExpr := a2aBuildSignedSum(pos, neg, 0, decL, scL)
	rhsExpr := a2aMakeNumConst(rhsConst, decL, scL)
	return &Expr{
		Kind: ExprCall,
		Op:   effOp,
		Args: []*Expr{lhsExpr, rhsExpr},
		Ty:   &RType{Kind: TyBool},
	}
}

func a2aCanonicalWorldHash(residualAlang, residualAlir string, known map[string]any) string {
	if known == nil {
		known = map[string]any{}
	}
	kb, _ := json.Marshal(known)
	h := sha256.Sum256([]byte(residualAlang + "\x00" + residualAlir + "\x00" + string(kb)))
	return hex.EncodeToString(h[:])
}

// VerifyResidualPacketIntegrity verifies that ResidualPacket's WorldHash covers ResidualAlang, ResidualAlir, and Known,
// and when both exist, verifies their semantics and canonical ALIR match exactly, preventing ResidualAlang vs ResidualAlir split-brain tampering (R2-CRYPTO-3).
func VerifyResidualPacketIntegrity(pkt ResidualPacket) error {
	alangStr := pkt.ResidualAlang
	alirStr := pkt.ResidualAlir
	hasAlang := strings.TrimSpace(alangStr) != ""
	hasAlir := strings.TrimSpace(alirStr) != ""
	wantHash := strings.TrimSpace(pkt.WorldHash)

	if wantHash != "" {
		computed := a2aCanonicalWorldHash(alangStr, alirStr, pkt.Known)
		if !strings.EqualFold(wantHash, computed) {
			return fmt.Errorf("E_RESIDUAL_HASH_MISMATCH: residual world_hash %s does not match computed %s", wantHash, computed)
		}
	} else if hasAlang && hasAlir {
		return errors.New("E_RESIDUAL_HASH_MISMATCH: residual packet containing both residual_alang and residual_alir must include world_hash")
	}

	if hasAlang && hasAlir {
		astAlang, errA := meParseAndCheck(alangStr)
		if errA != nil {
			return fmt.Errorf("E_RESIDUAL_MISMATCH: invalid residual_alang: %w", errA)
		}
		astAlir, errR := meParseAndCheck(alirStr)
		if errR != nil {
			return fmt.Errorf("E_RESIDUAL_MISMATCH: invalid residual_alir: %w", errR)
		}
		progA, errCA := CompileToALIR(astAlang)
		if errCA != nil {
			return fmt.Errorf("E_RESIDUAL_MISMATCH: compile residual_alang: %w", errCA)
		}
		progR, errCR := CompileToALIR(astAlir)
		if errCR != nil {
			return fmt.Errorf("E_RESIDUAL_MISMATCH: compile residual_alir: %w", errCR)
		}
		if FormatALIR(progA) != FormatALIR(progR) {
			return errors.New("E_RESIDUAL_MISMATCH: residual_alang and residual_alir diverge in canonical ALIR")
		}
	}
	return nil
}

// PartialEvalOptions controls the output behavior of partial evaluation residual packets.
type PartialEvalOptions struct {
	KeepKnown bool
	BaseDir   string
}

// SanitizeResidualKnownAny strips private known fields from a residual packet wrapper (defense in depth),
// recomputing world_hash when residual_alir or residual_alang is present to keep packet consistency.
func SanitizeResidualKnownAny(raw any) any {
	switch v := raw.(type) {
	case ResidualPacket:
		cp := v
		cp.Known = map[string]any{}
		if strings.TrimSpace(cp.ResidualAlir) != "" || strings.TrimSpace(cp.ResidualAlang) != "" {
			cp.WorldHash = a2aCanonicalWorldHash(cp.ResidualAlang, cp.ResidualAlir, cp.Known)
		}
		return cp
	case *ResidualPacket:
		if v == nil {
			return nil
		}
		cp := *v
		cp.Known = map[string]any{}
		if strings.TrimSpace(cp.ResidualAlir) != "" || strings.TrimSpace(cp.ResidualAlang) != "" {
			cp.WorldHash = a2aCanonicalWorldHash(cp.ResidualAlang, cp.ResidualAlir, cp.Known)
		}
		return &cp
	case map[string]any:
		cp := make(map[string]any, len(v))
		for k, val := range v {
			cp[k] = val
		}
		hadKnown := false
		if km, ok := cp["known"].(map[string]any); ok && len(km) > 0 {
			hadKnown = true
		} else if cp["known"] != nil {
			if _, isMap := cp["known"].(map[string]any); !isMap {
				hadKnown = true
			}
		}
		cp["known"] = map[string]any{}
		if hadKnown {
			resAlang, _ := cp["residual_alang"].(string)
			resAlir, _ := cp["residual_alir"].(string)
			if strings.TrimSpace(resAlir) != "" || strings.TrimSpace(resAlang) != "" {
				cp["world_hash"] = a2aCanonicalWorldHash(resAlang, resAlir, map[string]any{})
			}
		}
		return cp
	default:
		return raw
	}
}

// PartialEvalResidual substitutes known input values into all clauses of a rule/memory and constant-folds:
// - Tautological clauses are eliminated
// - If any clause folds to false or a known value violates its type range, short-circuits immediately with UnsatImmediately=true and ViolatedCode
// - Remaining unknown inputs and residual clauses are compiled into compact ResidualAlang, ResidualAlir, and SHA-256 WorldHash
// - Redacts Known from the output packet by default (preventing private cost leaks); call PartialEvalResidualWithOptions to keep Known.
func PartialEvalResidual(src, unitName string, known map[string]any) (ResidualPacket, error) {
	return PartialEvalResidualWithOptions(src, unitName, known, PartialEvalOptions{KeepKnown: false})
}

// PartialEvalResidualWithOptions performs partial evaluation with options controlling whether Known is retained and the import base directory.
func PartialEvalResidualWithOptions(src, unitName string, known map[string]any, opts PartialEvalOptions) (ResidualPacket, error) {
	ast, err := meParseAndCheckWithBaseDir(src, opts.BaseDir)
	if err != nil {
		return ResidualPacket{}, err
	}
	unit, ok := meFindUnit(ast, unitName)
	if !ok {
		return ResidualPacket{}, fmt.Errorf("unit %q not found", unitName)
	}

	knownCopy := make(map[string]any, len(known))
	for k, v := range known {
		knownCopy[k] = v
	}

	env := &peEnv{
		vars:      map[string]*Expr{},
		recFields: map[string]map[string]*Expr{},
	}

	inDeclByName := make(map[string]InputDecl, len(unit.inputs))
	for _, in := range unit.inputs {
		inDeclByName[in.Name] = in
	}

	var unknownFields []string
	var remainingInputs []InputDecl
	unsatNow := false
	violatedCode := ""

	for _, rf := range unit.resolved {
		if rf.Ty.Kind == TyRecord {
			// Support partial or complete known values via nested map[string]any and dotted keys (e.g. "order.amount")
			recKnown := map[string]any{}
			if rawRec, exists := known[rf.Name]; exists {
				if m, isMap := rawRec.(map[string]any); isMap {
					for fk, fv := range m {
						recKnown[fk] = fv
					}
				} else {
					unsatNow = true
					violatedCode = "E_DOMAIN_" + rf.Name
					break
				}
			}
			prefix := rf.Name + "."
			for k, v := range known {
				if strings.HasPrefix(k, prefix) {
					recKnown[strings.TrimPrefix(k, prefix)] = v
				}
			}

			knownFieldCnt := 0
			for _, sub := range rf.Ty.Fields {
				if fv, has := recKnown[sub.Name]; has {
					if !meValueInRType(fv, sub.Ty) {
						unsatNow = true
						violatedCode = "E_DOMAIN_" + rf.Name + "_" + sub.Name
						break
					}
					if cExpr, okC := a2aValueToConstExpr(fv, sub.Ty); okC {
						if env.recFields[rf.Name] == nil {
							env.recFields[rf.Name] = map[string]*Expr{}
						}
						env.recFields[rf.Name][sub.Name] = cExpr
						knownFieldCnt++
					}
				}
			}
			if unsatNow {
				break
			}
			if knownFieldCnt < len(rf.Ty.Fields) {
				unknownFields = append(unknownFields, rf.Name)
				remainingInputs = append(remainingInputs, inDeclByName[rf.Name])
			}
			continue
		}

		if v, exists := known[rf.Name]; exists {
			if !meValueInRType(v, rf.Ty) {
				unsatNow = true
				violatedCode = "E_DOMAIN_" + rf.Name
				break
			}
			if cExpr, okC := a2aValueToConstExpr(v, rf.Ty); okC {
				env.vars[rf.Name] = cExpr
				continue
			}
		}
		unknownFields = append(unknownFields, rf.Name)
		remainingInputs = append(remainingInputs, inDeclByName[rf.Name])
	}

	var residualClauses []RequireClause
	if !unsatNow {
		for _, cl := range unit.clauses {
			folded := a2aPartialEvalExpr(cl.Expr, env)
			if folded != nil && folded.Kind == ExprBool {
				if !folded.Bool {
					unsatNow = true
					violatedCode = cl.Code
					residualClauses = []RequireClause{{
						Expr:   &Expr{Kind: ExprBool, Bool: false, Ty: &RType{Kind: TyBool}},
						Code:   cl.Code,
						Note:   cl.Note,
						Author: cl.Author,
					}}
					break
				}
				// Eliminate tautological clause directly
				continue
			}
			residualClauses = append(residualClauses, RequireClause{
				Expr:   folded,
				Code:   cl.Code,
				Note:   cl.Note,
				Author: cl.Author,
			})
		}
	} else {
		residualClauses = []RequireClause{{
			Expr: &Expr{Kind: ExprBool, Bool: false, Ty: &RType{Kind: TyBool}},
			Code: violatedCode,
		}}
	}

	if unknownFields == nil {
		unknownFields = []string{}
	}

	resAst := ProgramAst{
		Module: unit.module,
		Types:  unit.types,
	}
	if unit.isMemory {
		resAst.Memories = []MemoryDecl{{
			Name:       unit.name,
			Epoch:      unit.epoch,
			ParentHash: unit.parentHash,
			Evolution:  unit.evolution,
			Inputs:     remainingInputs,
			Invariants: residualClauses,
		}}
	} else {
		resAst.Rules = []RuleDecl{{
			Name:     unit.name,
			Inputs:   remainingInputs,
			Requires: residualClauses,
		}}
	}

	alirProg, err := CompileToALIR(resAst)
	if err != nil {
		return ResidualPacket{}, err
	}
	resAlang := ProjectToAlang(alirProg)
	resAlir := FormatALIR(alirProg)
	outKnown := map[string]any{}
	if opts.KeepKnown {
		outKnown = knownCopy
	}
	worldHash := a2aCanonicalWorldHash(resAlang, resAlir, outKnown)

	privacyNotice := ""
	if !unsatNow && len(known) > 0 && len(residualClauses) > 0 {
		privacyNotice = "symbolic residual exposes derived threshold inequalities; keep seller rules private and verify proposals via alang run if zero threshold disclosure is required"
	}

	return ResidualPacket{
		Unit:             unit.name,
		Known:            outKnown,
		UnknownFields:    unknownFields,
		UnsatImmediately: unsatNow,
		ViolatedCode:     violatedCode,
		ResidualAlang:    resAlang,
		ResidualAlir:     resAlir,
		WorldHash:        worldHash,
		PrivacyNotice:    privacyNotice,
	}, nil
}

// ---------- Zero-Token Peer Constraint Intersection and Binary-Search Optimization ----------

func a2aAssertKnownBindings(known map[string]any, resolved []ResolvedField) ([]string, []string) {
	if len(known) == 0 {
		return nil, nil
	}
	var asserts []string
	var conflicts []string
	for _, rf := range resolved {
		if rf.Ty.Kind == TyRecord {
			recVals := map[string]any{}
			if raw, exists := known[rf.Name]; exists {
				if m, ok := raw.(map[string]any); ok {
					for k, v := range m {
						recVals[k] = v
					}
				}
			}
			prefix := rf.Name + "."
			for k, v := range known {
				if strings.HasPrefix(k, prefix) {
					recVals[strings.TrimPrefix(k, prefix)] = v
				}
			}
			for _, sf := range rf.Ty.Fields {
				if fv, has := recVals[sf.Name]; has {
					if !meValueInRType(fv, sf.Ty) {
						conflicts = append(conflicts, "known_domain_conflict:"+rf.Name+"."+sf.Name)
						continue
					}
					if cExpr, okC := a2aValueToConstExpr(fv, sf.Ty); okC && canSmt(cExpr) {
						asserts = append(asserts, fmt.Sprintf("(assert (= %s__%s %s))", rf.Name, sf.Name, smtExpr(cExpr)))
					}
				}
			}
			continue
		}
		if v, exists := known[rf.Name]; exists {
			if !meValueInRType(v, rf.Ty) {
				conflicts = append(conflicts, "known_domain_conflict:"+rf.Name)
				continue
			}
			if cExpr, okC := a2aValueToConstExpr(v, rf.Ty); okC && canSmt(cExpr) {
				asserts = append(asserts, fmt.Sprintf("(assert (= %s %s))", rf.Name, smtExpr(cExpr)))
			}
		}
	}
	return asserts, conflicts
}

// SolveResidualA2A solves the logical intersection of a peer agent's memory/rule and a received ResidualPacket in Z3.
func SolveResidualA2A(peerSrc, peerUnit string, residual ResidualPacket, objective map[string]string) (ResidualSolveResult, error) {
	return SolveResidualA2AWithKnown(peerSrc, peerUnit, nil, residual, objective, nil)
}

// SolveResidualA2AWithKnown substitutes local private inputs (peerKnown), supports multi-objective optimization priority,
// and reports unbound non-negotiated free variables in UnboundPeerInputs.
func SolveResidualA2AWithKnown(peerSrc, peerUnit string, peerKnown map[string]any, residual ResidualPacket, objective map[string]string, priority []string) (ResidualSolveResult, error) {
	return SolveResidualA2AWithBaseDir(peerSrc, "", peerUnit, peerKnown, residual, objective, priority)
}

func a2aBuildPublicProposal(witness map[string]any, peerKnown map[string]any) map[string]any {
	if len(witness) == 0 {
		return nil
	}
	pub := make(map[string]any, len(witness))
	for k, v := range witness {
		if _, isPrivate := peerKnown[k]; isPrivate {
			continue
		}
		if recMap, isMap := v.(map[string]any); isMap {
			prefix := k + "."
			filtered := make(map[string]any, len(recMap))
			for fk, fv := range recMap {
				if _, isSubPriv := peerKnown[prefix+fk]; isSubPriv {
					continue
				}
				filtered[fk] = fv
			}
			pub[k] = filtered
			continue
		}
		pub[k] = v
	}
	return pub
}

// SolveResidualA2AWithBaseDir extends SolveResidualA2AWithKnown with peerBaseDir for peer specs containing (import ...),
// enforces ResidualPacket WorldHash and ALANG/ALIR consistency (R2-CRYPTO-3), and excludes caller private known keys from PublicProposal (F24).
func SolveResidualA2AWithBaseDir(peerSrc, peerBaseDir, peerUnit string, peerKnown map[string]any, residual ResidualPacket, objective map[string]string, priority []string) (result ResidualSolveResult, err error) {
	defer catchSmtGiveUp(&err, "E_A2A_SMT_UNSUPPORTED: ")
	if err := VerifyResidualPacketIntegrity(residual); err != nil {
		return ResidualSolveResult{}, err
	}
	if residual.UnsatImmediately {
		var core []string
		if residual.ViolatedCode != "" {
			core = []string{residual.ViolatedCode}
		}
		return ResidualSolveResult{
			Ok:        false,
			Status:    "unsat",
			UnsatCore: core,
		}, nil
	}

	peerAst, err := meParseAndCheckWithBaseDir(peerSrc, peerBaseDir)
	if err != nil {
		return ResidualSolveResult{}, fmt.Errorf("peer source error: %w", err)
	}
	pUnit, okP := meFindUnit(peerAst, peerUnit)
	if !okP {
		return ResidualSolveResult{}, fmt.Errorf("peer unit %q not found", peerUnit)
	}

	resSrc := residual.ResidualAlang
	if strings.TrimSpace(resSrc) == "" {
		resSrc = residual.ResidualAlir
	}
	var rUnit meUnitSpec
	hasResUnit := false
	if strings.TrimSpace(resSrc) != "" {
		resAst, rErr := meParseAndCheck(resSrc)
		if rErr != nil {
			return ResidualSolveResult{}, fmt.Errorf("residual source error: %w", rErr)
		}
		rUnit, hasResUnit = meFindUnit(resAst, residual.Unit)
		if !hasResUnit {
			rUnit, hasResUnit = meFindUnit(resAst, "")
		}
	}

	if !defaultZ3Pool.Available() {
		return ResidualSolveResult{}, ErrZ3Unavailable
	}

	var combinedResolved []ResolvedField
	if hasResUnit {
		_, mergedRes, domConflicts := meMergeInputs(pUnit, rUnit)
		if len(domConflicts) > 0 {
			return ResidualSolveResult{
				Ok:        false,
				Status:    "unsat",
				UnsatCore: domConflicts,
			}, nil
		}
		combinedResolved = mergedRes
	} else {
		combinedResolved = pUnit.resolved
	}

	// Merge residual.Known and peerKnown (peerKnown takes precedence)
	mergedKnown := make(map[string]any, len(residual.Known)+len(peerKnown))
	for k, v := range residual.Known {
		mergedKnown[k] = v
	}
	for k, v := range peerKnown {
		mergedKnown[k] = v
	}

	// Detect local rule inputs that appear neither in residual nor in --known
	resInputSet := map[string]bool{}
	if hasResUnit {
		for _, rf := range rUnit.resolved {
			resInputSet[rf.Name] = true
		}
	}
	for _, uf := range residual.UnknownFields {
		resInputSet[uf] = true
	}
	var unboundPeer []string
	for _, pf := range pUnit.resolved {
		if resInputSet[pf.Name] {
			continue
		}
		if _, has := mergedKnown[pf.Name]; !has {
			unboundPeer = append(unboundPeer, pf.Name)
		}
	}
	slices.Sort(unboundPeer)

	knownAsserts, knownConflicts := a2aAssertKnownBindings(mergedKnown, combinedResolved)
	if len(knownConflicts) > 0 {
		return ResidualSolveResult{
			Ok:                false,
			Status:            "unsat",
			UnsatCore:         knownConflicts,
			UnboundPeerInputs: unboundPeer,
		}, nil
	}

	// Build base SMT-LIB2 script
	var leaves []smtLeafVar
	baseLines := []string{"(set-option :produce-unsat-cores true)", "(set-logic ALL)"}
	for _, f := range combinedResolved {
		baseLines = append(baseLines, smtDeclareLeaves(f.Name, f.Ty, &leaves)...)
	}
	baseLines = append(baseLines, knownAsserts...)

	leafTypes := make(map[string]RType, len(leaves))
	leafByName := make(map[string]smtLeafVar, len(leaves))
	varNames := make([]string, 0, len(leaves))
	for _, lf := range leaves {
		leafTypes[lf.smtName] = lf.ty
		leafByName[lf.smtName] = lf
		varNames = append(varNames, smtGetValueTerm(lf.smtName))
	}
	varList := strings.Join(varNames, " ")

	bySym := map[string]string{}
	var allSyms []string
	var hardClauseLines []string

	addUnitClauses := func(prefix string, list []RequireClause) {
		for idx, c := range list {
			if canSmt(c.Expr) {
				sym := fmt.Sprintf("__%s%d", prefix, idx)
				bySym[sym] = c.Code
				allSyms = append(allSyms, sym)
				exprStr := smtExpr(c.Expr)
				baseLines = append(baseLines, "(declare-const "+sym+" Bool)", "(assert (= "+sym+" "+exprStr+"))")
				hardClauseLines = append(hardClauseLines, "(assert "+exprStr+")")
			}
		}
	}
	addUnitClauses("peer_", pUnit.clauses)
	if hasResUnit {
		addUnitClauses("res_", rUnit.clauses)
	}

	// 1. Feasibility check and initial witness
	checkLines := slices.Clone(baseLines)
	assumeAll := "()"
	if len(allSyms) > 0 {
		assumeAll = "(" + strings.Join(allSyms, " ") + ")"
	}
	checkLines = append(checkLines, `(echo "__Q_main__")`, "(check-sat-assuming "+assumeAll+")")
	if len(varNames) > 0 {
		checkLines = append(checkLines, `(echo "__V_main__")`, "(get-value ("+varList+"))")
	}
	checkLines = append(checkLines, `(echo "__C_main__")`, "(get-unsat-core)")

	stdout, _, err := defaultZ3Pool.Query(strings.Join(checkLines, "\n"))
	if err != nil {
		return ResidualSolveResult{}, err
	}
	sec := splitSections(stdout)
	ans := firstWord(sec["__Q_main__"])
	if ans == "unsat" {
		var core []string
		if parsed, ok := parseSmtSx(sec["__C_main__"]); ok && parsed.isLst {
			for _, it := range parsed.items {
				if !it.isLst && !it.isStr {
					if code, exists := bySym[it.atom]; exists {
						core = append(core, code)
					}
				}
			}
		}
		return ResidualSolveResult{
			Ok:        false,
			Status:    "unsat",
			UnsatCore: core,
		}, nil
	}
	if ans != "sat" {
		return ResidualSolveResult{Ok: false, Status: ans}, nil
	}

	witness := map[string]any{}
	if len(varNames) > 0 {
		witness = parseGetValueStructured(sec["__V_main__"], combinedResolved, leafTypes)
	}
	if len(objective) == 0 {
		return ResidualSolveResult{
			Ok:                true,
			Status:            "sat",
			Witness:           witness,
			PublicProposal:    a2aBuildPublicProposal(witness, peerKnown),
			UnboundPeerInputs: unboundPeer,
		}, nil
	}

	// 2. Deterministic binary-search optimization (100% compatible with Z3 -in -smt2 rlimit mode)
	optBase := []string{"(set-logic ALL)"}
	for _, f := range combinedResolved {
		optBase = append(optBase, smtDeclare(f.Name, f.Ty)...)
	}
	optBase = append(optBase, knownAsserts...)
	optBase = append(optBase, hardClauseLines...)

	// Zero-friction normalization: accept both {"price":"minimize"} and {"minimize":"price"}
	isDirWord := func(s string) bool {
		switch strings.ToLower(strings.TrimSpace(s)) {
		case "maximize", "max", "minimize", "min":
			return true
		}
		return false
	}
	normObj := make(map[string]string, len(objective))
	for k, v := range objective {
		if isDirWord(k) && !isDirWord(v) {
			normObj[strings.TrimSpace(v)] = strings.ToLower(strings.TrimSpace(k))
		} else {
			normObj[strings.TrimSpace(k)] = strings.ToLower(strings.TrimSpace(v))
		}
	}

	// Optimize in --priority order first, then remaining variables in lexicographical order
	seenObj := map[string]bool{}
	objKeys := make([]string, 0, len(normObj))
	for _, pk := range priority {
		pk = strings.TrimSpace(pk)
		if pk == "" || seenObj[pk] {
			continue
		}
		if _, exists := normObj[pk]; exists {
			objKeys = append(objKeys, pk)
			seenObj[pk] = true
		}
	}
	var restKeys []string
	for k := range normObj {
		if !seenObj[k] {
			restKeys = append(restKeys, k)
		}
	}
	slices.Sort(restKeys)
	objKeys = append(objKeys, restKeys...)

	optimizedAny := false
	for _, rawKey := range objKeys {
		dir := normObj[rawKey]
		if !isDirWord(dir) {
			return ResidualSolveResult{}, fmt.Errorf(`invalid objective for variable %q: direction %q must be "maximize" or "minimize" (format: {"%s":"minimize"})`, rawKey, dir, rawKey)
		}
		maximize := dir == "maximize" || dir == "max"

		smtKey := strings.ReplaceAll(rawKey, ".", "__")
		lf, exists := leafByName[smtKey]
		if !exists {
			return ResidualSolveResult{}, fmt.Errorf("objective variable %q not found in intersected inputs", rawKey)
		}
		if lf.ty.Kind != TyInt && lf.ty.Kind != TyDecimal && lf.ty.Kind != TyDate {
			return ResidualSolveResult{}, fmt.Errorf("objective variable %q has non-numeric type %s", rawKey, lf.ty.Kind)
		}

		lo, hi := lf.ty.Min, lf.ty.Max
		if lf.ty.Kind == TyDate {
			lo, hi = dayMin, dayMax
		}

		probeWithWitness := func(cond string) (int64, map[string]any, bool) {
			lines := slices.Clone(optBase)
			lines = append(lines,
				"(assert "+cond+")",
				`(echo "__Q__")`,
				"(check-sat)",
				`(echo "__V__")`,
				"(get-value ("+varList+"))",
			)
			out, _, qErr := defaultZ3Pool.Query(strings.Join(lines, "\n"))
			if qErr != nil {
				return 0, nil, false
			}
			qSec := splitSections(out)
			if firstWord(qSec["__Q__"]) != "sat" {
				return 0, nil, false
			}
			vBlock := qSec["__V__"]
			w := parseGetValueStructured(vBlock, combinedResolved, leafTypes)
			// Extract raw integer directly from S-expr (preserving exact scaled int64 for decimal and integer day count for date)
			rawVal, okV := a2aExtractRawLeafInt(vBlock, smtKey)
			if !okV {
				return 0, nil, false
			}
			return rawVal, w, true
		}

		// Narrow initial search bounds using current feasible witness
		curVal, curW, okCur := probeWithWitness("true")
		if !okCur {
			return ResidualSolveResult{Ok: false, Status: "unsat"}, nil
		}
		witness = curW
		bestVal := curVal

		if maximize {
			if curVal > lo {
				lo = curVal
			}
			for lo < hi {
				mid := lo + (hi-lo+1)/2
				val, w, sat := probeWithWitness(fmt.Sprintf("(>= %s %s)", smtKey, smtInt(mid)))
				if sat {
					if val < mid {
						val = mid
					}
					bestVal = val
					witness = w
					lo = val
				} else {
					hi = mid - 1
				}
			}
		} else {
			if curVal < hi {
				hi = curVal
			}
			for lo < hi {
				mid := lo + (hi-lo)/2
				val, w, sat := probeWithWitness(fmt.Sprintf("(<= %s %s)", smtKey, smtInt(mid)))
				if sat {
					if val > mid {
						val = mid
					}
					bestVal = val
					witness = w
					hi = val
				} else {
					lo = mid + 1
				}
			}
		}

		// Pin optimal value for this objective to support lexicographical multi-objective optimization
		optBase = append(optBase, fmt.Sprintf("(assert (= %s %s))", smtKey, smtInt(bestVal)))
		optimizedAny = true
	}

	status := "sat"
	if optimizedAny {
		status = "optimal"
	}
	return ResidualSolveResult{
		Ok:                true,
		Status:            status,
		Witness:           witness,
		PublicProposal:    a2aBuildPublicProposal(witness, peerKnown),
		UnboundPeerInputs: unboundPeer,
	}, nil
}

func a2aExtractRawLeafInt(block, smtName string) (int64, bool) {
	idx := strings.IndexByte(block, '(')
	if idx < 0 {
		return 0, false
	}
	sx, ok := parseSmtSx(block[idx:])
	if !ok || !sx.isLst {
		return 0, false
	}
	for _, pair := range sx.items {
		if !pair.isLst || len(pair.items) != 2 || pair.items[0].isLst || pair.items[0].isStr {
			continue
		}
		if pair.items[0].atom == smtName {
			raw := smtValToGo(pair.items[1], RType{Kind: TyInt})
			if n, okI := raw.(int64); okI {
				return n, true
			}
		}
	}
	return 0, false
}

// ---------- MPST Protocol Hash and Typed Wire Payload Validation (v2.1.0) ----------

// ComputeProtocolHash computes a deterministic, zero-dependency SHA-256 hash over protocol source and name,
// binding the session protocol topology in the AL2A binary envelope's ProtocolHash field.
func ComputeProtocolHash(src, protoName string) ([32]byte, error) {
	trimmedSrc := strings.TrimSpace(src)
	if trimmedSrc == "" {
		return [32]byte{}, errors.New("empty protocol source")
	}
	trimmedName := strings.TrimSpace(protoName)
	if trimmedName == "" {
		return [32]byte{}, errors.New("empty protocol name")
	}
	normSrc := strings.ReplaceAll(trimmedSrc, "\r\n", "\n")
	return sha256.Sum256([]byte("alang-mpst-v2.1\x00" + trimmedName + "\x00" + normSrc)), nil
}

// ValidatePayloadValue recursively validates an arbitrary JSON-deserialized payload against a resolved A-Lang RType,
// covering int / decimal / str / bool / date / enum / record / vec / opinion, returning a list of clear errors (empty slice means valid).
func ValidatePayloadValue(val any, ty RType, path string) []string {
	p := strings.TrimSpace(path)
	if p == "" {
		p = "payload"
	}
	var errs []string
	if val == nil {
		return []string{fmt.Sprintf("%s: value is required (got null)", p)}
	}

	switch ty.Kind {
	case TyInt:
		v, ok := toInt64Strict(val)
		if !ok {
			errs = append(errs, fmt.Sprintf("%s: expected integer, got %T", p, val))
			return errs
		}
		if (ty.Min != 0 || ty.Max != 0) && (v < ty.Min || v > ty.Max) {
			errs = append(errs, fmt.Sprintf("%s: integer %d out of range [%d, %d]", p, v, ty.Min, ty.Max))
		}

	case TyDecimal:
		var scaled int64
		var ok bool
		switch raw := val.(type) {
		case string:
			trimmed := strings.TrimSpace(raw)
			if !reInt.MatchString(trimmed) && !reDecimal.MatchString(trimmed) {
				errs = append(errs, fmt.Sprintf("%s: invalid decimal string %q", p, raw))
				return errs
			}
			sv, reason := scaleDecimalRaw(trimmed, ty.Scale)
			if reason != "" {
				errs = append(errs, fmt.Sprintf("%s: decimal %q failed %s check (scale=%d)", p, raw, reason, ty.Scale))
				return errs
			}
			scaled, ok = sv, true
		case json.Number:
			trimmed := strings.TrimSpace(raw.String())
			if reInt.MatchString(trimmed) || reDecimal.MatchString(trimmed) {
				sv, reason := scaleDecimalRaw(trimmed, ty.Scale)
				if reason != "" {
					errs = append(errs, fmt.Sprintf("%s: decimal %s failed %s check (scale=%d)", p, trimmed, reason, ty.Scale))
					return errs
				}
				scaled, ok = sv, true
			} else {
				sv, reason := toDecimalVM(raw, ty.Scale)
				if reason != "" {
					errs = append(errs, fmt.Sprintf("%s: invalid decimal %s (%s)", p, trimmed, reason))
					return errs
				}
				scaled, ok = sv, true
			}
		default:
			sv, reason := toDecimalVM(val, ty.Scale)
			if reason != "" {
				errs = append(errs, fmt.Sprintf("%s: invalid decimal (%s)", p, reason))
				return errs
			}
			scaled, ok = sv, true
		}
		if ok && (ty.Min != 0 || ty.Max != 0) && (scaled < ty.Min || scaled > ty.Max) {
			errs = append(errs, fmt.Sprintf("%s: decimal %s out of range [%s, %s]",
				p,
				meFormatScaledDecimal(scaled, ty.Scale),
				meFormatScaledDecimal(ty.Min, ty.Scale),
				meFormatScaledDecimal(ty.Max, ty.Scale),
			))
		}

	case TyStr:
		s, ok := val.(string)
		if !ok {
			errs = append(errs, fmt.Sprintf("%s: expected string, got %T", p, val))
			return errs
		}
		rLen := int64(utf8.RuneCountInString(s))
		if ty.Min > 0 && rLen < ty.Min {
			errs = append(errs, fmt.Sprintf("%s: string length %d < min %d", p, rLen, ty.Min))
		}
		if ty.Max > 0 && rLen > ty.Max {
			errs = append(errs, fmt.Sprintf("%s: string length %d > max %d", p, rLen, ty.Max))
		}

	case TyStrLit:
		s, ok := val.(string)
		if !ok || s != ty.Lit {
			errs = append(errs, fmt.Sprintf("%s: expected literal %q", p, ty.Lit))
		}

	case TyBool:
		if _, ok := val.(bool); !ok {
			errs = append(errs, fmt.Sprintf("%s: expected boolean, got %T", p, val))
		}

	case TyDate:
		s, ok := val.(string)
		if !ok || !isIsoDateVM(s) {
			errs = append(errs, fmt.Sprintf("%s: expected ISO date YYYY-MM-DD", p))
		}

	case TyEnum:
		s, ok := val.(string)
		if !ok {
			errs = append(errs, fmt.Sprintf("%s: expected enum string, got %T", p, val))
			return errs
		}
		if !slices.Contains(ty.Values, s) {
			errs = append(errs, fmt.Sprintf("%s: %q not in enum [%s]", p, s, strings.Join(ty.Values, ", ")))
		}

	case TyRecord:
		m, ok := val.(map[string]any)
		if !ok || m == nil {
			errs = append(errs, fmt.Sprintf("%s: expected record object, got %T", p, val))
			return errs
		}
		for _, f := range ty.Fields {
			fv, exists := m[f.Name]
			if !exists || fv == nil {
				errs = append(errs, fmt.Sprintf("%s.%s: missing required field", p, f.Name))
				continue
			}
			errs = append(errs, ValidatePayloadValue(fv, f.Ty, p+"."+f.Name)...)
		}

	case TyVec:
		rv := reflect.ValueOf(val)
		if rv.Kind() != reflect.Slice {
			errs = append(errs, fmt.Sprintf("%s: expected array/vec, got %T", p, val))
			return errs
		}
		n := int64(rv.Len())
		if ty.Min > 0 && n < ty.Min {
			errs = append(errs, fmt.Sprintf("%s: vec length %d < min %d", p, n, ty.Min))
		}
		if ty.Max > 0 && n > ty.Max {
			errs = append(errs, fmt.Sprintf("%s: vec length %d > max %d", p, n, ty.Max))
		}
		if ty.Elem != nil {
			for i := 0; i < rv.Len(); i++ {
				elem := rv.Index(i).Interface()
				errs = append(errs, ValidatePayloadValue(elem, *ty.Elem, fmt.Sprintf("%s[%d]", p, i))...)
			}
		}

	case TyOpinion:
		switch ov := val.(type) {
		case OpinionVal:
			if !ov.Valid() {
				errs = append(errs, fmt.Sprintf("%s: invalid opinion simplex (b+d+u must equal %d)", p, OpinionScale))
			}
		case *OpinionVal:
			if ov == nil || !ov.Valid() {
				errs = append(errs, fmt.Sprintf("%s: invalid opinion simplex", p))
			}
		case map[string]any:
			bf, okB := toFloat64Strict(ov["b"])
			df, okD := toFloat64Strict(ov["d"])
			uf, okU := toFloat64Strict(ov["u"])
			af, okA := toFloat64Strict(ov["a"])
			if !okB || !okD || !okU || !okA {
				errs = append(errs, fmt.Sprintf("%s: opinion requires numeric fields b, d, u, a", p))
				return errs
			}
			// Support both normalized floats [0,1] (|b+d+u-1| <= 1e-6) and A-Lang fixed-point PPM integers [0..1_000_000] (b+d+u == 1_000_000)
			floatUnitValid := bf >= 0 && bf <= 1 && df >= 0 && df <= 1 && uf >= 0 && uf <= 1 && af >= 0 && af <= 1 &&
				math.Abs((bf+df+uf)-1.0) <= 1e-6
			bi, okBI := toInt64Strict(ov["b"])
			di, okDI := toInt64Strict(ov["d"])
			ui, okUI := toInt64Strict(ov["u"])
			ai, okAI := toInt64Strict(ov["a"])
			ppmValid := okBI && okDI && okUI && okAI && OpinionVal{B: bi, D: di, U: ui, A: ai}.Valid()
			if !floatUnitValid && !ppmValid {
				errs = append(errs, fmt.Sprintf("%s: opinion (b,d,u,a) must satisfy [0,1] with |b+d+u-1|<=1e-6 or PPM [0,%d] with b+d+u=%d", p, OpinionScale, OpinionScale))
			}
			if rawAnc, hasAnc := ov["ancestry"]; hasAnc && rawAnc != nil {
				if _, okAnc := toUint64Strict(rawAnc); !okAnc {
					errs = append(errs, fmt.Sprintf("%s: opinion ancestry must be a non-negative uint64 bitmask", p))
				}
			}
		default:
			errs = append(errs, fmt.Sprintf("%s: expected opinion object, got %T", p, val))
		}
	}

	return errs
}
