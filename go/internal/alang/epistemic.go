package alang

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"slices"
	"strings"
)

// ErrInt64Overflow indicates an exact fixed-point or integer calculation overflowed int64 (silent truncation is forbidden).
var ErrInt64Overflow = errors.New("E_INT64_OVERFLOW: integer result overflows int64")

// EpistemicLevel represents the five-level Epistemic Security Lattice:
// EpAxiom (0) < EpVerified (1) < EpGrounded (2) < EpClaim (3) < EpUntrusted (4)
// Smaller values indicate higher trust; the output epistemic level of a pure operation is the join (maximum) of all inputs.
type EpistemicLevel uint8

const (
	EpAxiom     EpistemicLevel = 0
	EpVerified  EpistemicLevel = 1
	EpGrounded  EpistemicLevel = 2
	EpClaim     EpistemicLevel = 3
	EpUntrusted EpistemicLevel = 4
)

func (e EpistemicLevel) String() string {
	switch e {
	case EpAxiom:
		return "axiom"
	case EpVerified:
		return "verified"
	case EpGrounded:
		return "grounded"
	case EpClaim:
		return "claim"
	case EpUntrusted:
		return "untrusted"
	default:
		return "grounded"
	}
}

func ParseEpistemicLevel(s string) (EpistemicLevel, bool) {
	switch strings.ToLower(strings.TrimSpace(s)) {
	case "axiom":
		return EpAxiom, true
	case "verified":
		return EpVerified, true
	case "grounded":
		return EpGrounded, true
	case "claim":
		return EpClaim, true
	case "untrusted":
		return EpUntrusted, true
	default:
		return EpGrounded, false
	}
}

// EpistemicJoin computes the least upper bound on the security lattice (returning the less trusted level).
func EpistemicJoin(a, b EpistemicLevel) EpistemicLevel {
	if a >= b {
		return a
	}
	return b
}

// OpinionScale is the fixed-point denominator for Josang subjective logic opinion tuples (1,000,000 = 1.000000).
const OpinionScale int64 = 1_000_000

// OpinionVal is a runtime and verification subjective logic opinion value: (b, d, u, a) are all in [0..1_000_000] and b+d+u = 1_000_000.
type OpinionVal struct {
	B        int64  `json:"b"`
	D        int64  `json:"d"`
	U        int64  `json:"u"`
	A        int64  `json:"a"`
	Ancestry uint64 `json:"ancestry,omitempty"`
}

func (o OpinionVal) Valid() bool {
	if o.B < 0 || o.B > OpinionScale || o.D < 0 || o.D > OpinionScale || o.U < 0 || o.U > OpinionScale || o.A < 0 || o.A > OpinionScale {
		return false
	}
	return o.B+o.D+o.U == OpinionScale
}

// ExpectedProb returns the projected probability expectation P(w) = b + floor((u * a) / 1_000_000).
func (o OpinionVal) ExpectedProb() int64 {
	ua := new(big.Int).Mul(big.NewInt(o.U), big.NewInt(o.A))
	q := new(big.Int).Div(ua, big.NewInt(OpinionScale))
	return o.B + q.Int64()
}

// OpinionDecay decays belief and disbelief into uncertainty u using constant decay factorPPM (0..1_000_000).
func OpinionDecay(o OpinionVal, factorPPM int64) OpinionVal {
	if factorPPM < 0 {
		factorPPM = 0
	}
	if factorPPM > OpinionScale {
		factorPPM = OpinionScale
	}
	nb := ScaleMulExact(o.B, factorPPM, OpinionScale, "round_floor")
	nd := ScaleMulExact(o.D, factorPPM, OpinionScale, "round_floor")
	nu := OpinionScale - nb - nd
	if nu < 0 {
		nu = 0
	}
	return OpinionVal{B: nb, D: nd, U: nu, A: o.A, Ancestry: o.Ancestry}
}

// OpinionConsensus implements Josang's cumulative consensus operator w1 (+) w2, enforcing disjoint evidence ancestry bitmasks to prevent Sybil echo chambers.
func OpinionConsensus(w1, w2 OpinionVal) (OpinionVal, error) {
	if w1.Ancestry != 0 && w2.Ancestry != 0 && (w1.Ancestry&w2.Ancestry) != 0 {
		return OpinionVal{}, fmt.Errorf("E_EPISTEMIC_ECHO_CHAMBER: overlapping evidence ancestry mask (0x%x & 0x%x)", w1.Ancestry, w2.Ancestry)
	}
	anc := w1.Ancestry | w2.Ancestry
	if w1.U == 0 && w2.U == 0 {
		// Both sides are dogmatic (u == 0): take equal-weight average (zero-uncertainty limit).
		b := (w1.B + w2.B) / 2
		d := OpinionScale - b
		return OpinionVal{B: b, D: d, U: 0, A: (w1.A + w2.A) / 2, Ancestry: anc}, nil
	}
	// kappa = u1*S + u2*S - u1*u2 (computed with big.Int to avoid int64 overflow)
	S := big.NewInt(OpinionScale)
	u1 := big.NewInt(w1.U)
	u2 := big.NewInt(w2.U)
	b1 := big.NewInt(w1.B)
	b2 := big.NewInt(w2.B)
	d1 := big.NewInt(w1.D)
	d2 := big.NewInt(w2.D)

	k := new(big.Int).Add(new(big.Int).Mul(u1, S), new(big.Int).Mul(u2, S))
	k.Sub(k, new(big.Int).Mul(u1, u2))
	if k.Sign() <= 0 {
		return OpinionVal{B: (w1.B + w2.B) / 2, D: OpinionScale - (w1.B+w2.B)/2, U: 0, A: (w1.A + w2.A) / 2, Ancestry: anc}, nil
	}

	bNum := new(big.Int).Add(new(big.Int).Mul(b1, u2), new(big.Int).Mul(b2, u1))
	bNum.Mul(bNum, S)
	nb := new(big.Int).Div(bNum, k).Int64()

	dNum := new(big.Int).Add(new(big.Int).Mul(d1, u2), new(big.Int).Mul(d2, u1))
	dNum.Mul(dNum, S)
	nd := new(big.Int).Div(dNum, k).Int64()

	nu := OpinionScale - nb - nd
	if nu < 0 {
		nu = 0
		if nb+nd > OpinionScale {
			nd = OpinionScale - nb
		}
	}
	na := (w1.A + w2.A) / 2
	return OpinionVal{B: nb, D: nd, U: nu, A: na, Ancestry: anc}, nil
}

// ScaleMulBig performs arbitrary-precision big.Int Euclidean division and deterministic rounding, returning the untruncated exact integer result.
func ScaleMulBig(val, num, denom int64, mode string) (*big.Int, error) {
	if denom <= 0 {
		return nil, fmt.Errorf("scale_mul denom must be > 0, got %d", denom)
	}
	p := new(big.Int).Mul(big.NewInt(val), big.NewInt(num))
	d := big.NewInt(denom)
	q, r := new(big.Int), new(big.Int)
	// big.Int.DivMod uses Euclidean division: when d > 0, 0 <= r < d and p = q*d + r.
	q.DivMod(p, d, r)
	switch mode {
	case "round_floor":
		return q, nil
	case "round_ceil":
		if r.Sign() != 0 {
			q.Add(q, big.NewInt(1))
		}
		return q, nil
	case "round_half_even":
		twoR := new(big.Int).Lsh(r, 1)
		cmp := twoR.Cmp(d)
		if cmp > 0 {
			q.Add(q, big.NewInt(1))
		} else if cmp == 0 {
			// If q is odd, round up to even (banker's rounding).
			if q.Bit(0) == 1 {
				q.Add(q, big.NewInt(1))
			}
		}
		return q, nil
	default:
		return q, nil
	}
}

// ScaleMulExactChecked performs arbitrary-precision fixed-point multiplication and strictly checks whether the result fits in int64, returning ErrInt64Overflow on overflow.
func ScaleMulExactChecked(val, num, denom int64, mode string) (int64, error) {
	q, err := ScaleMulBig(val, num, denom, mode)
	if err != nil {
		return 0, err
	}
	if !q.IsInt64() {
		return 0, fmt.Errorf("%w: scale_mul(%d, %d, %d, %s) = %s", ErrInt64Overflow, val, num, denom, mode, q.String())
	}
	return q.Int64(), nil
}

// ScaleMulExact performs arbitrary-precision big.Int Euclidean division and deterministic rounding,
// guaranteeing 100% bit-exact parity with Z3 SMT-LIB2 (div/mod), TypeScript BigInt, and Python // % on signed values and .5 banker's rounding;
// if the final quotient exceeds int64 range it saturates to MaxInt64/MinInt64 (never silently truncating or flipping sign); use ScaleMulExactChecked for exact overflow detection.
func ScaleMulExact(val, num, denom int64, mode string) int64 {
	q, err := ScaleMulBig(val, num, denom, mode)
	if err != nil {
		return 0
	}
	if !q.IsInt64() {
		if q.Sign() < 0 {
			return math.MinInt64
		}
		return math.MaxInt64
	}
	return q.Int64()
}

func unionSources(a, b []string) []string {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	seen := make(map[string]bool, len(a)+len(b))
	var out []string
	for _, s := range a {
		if !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	for _, s := range b {
		if !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	slices.Sort(out)
	return out
}

func intersectSources(a, b []string) []string {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	setA := make(map[string]bool, len(a))
	for _, s := range a {
		setA[s] = true
	}
	var out []string
	for _, s := range b {
		if setA[s] && !slices.Contains(out, s) {
			out = append(out, s)
		}
	}
	slices.Sort(out)
	return out
}

func splitSourcePathTokens(p string) []string {
	var toks []string
	start := 0
	for i := 0; i < len(p); i++ {
		if p[i] == '.' || p[i] == '[' {
			if i > start {
				toks = append(toks, p[start:i])
			}
			if p[i] == '[' {
				start = i
			} else {
				start = i + 1
			}
		}
	}
	if start < len(p) {
		toks = append(toks, p[start:])
	}
	return toks
}

func sourcePathsOverlap(p1, p2 string) bool {
	if p1 == p2 {
		return true
	}
	t1 := splitSourcePathTokens(p1)
	t2 := splitSourcePathTokens(p2)
	if len(t1) != len(t2) {
		return false
	}
	for i := range t1 {
		if t1[i] == t2[i] {
			continue
		}
		if (t1[i] == "[*]" && strings.HasPrefix(t2[i], "[")) ||
			(t2[i] == "[*]" && strings.HasPrefix(t1[i], "[")) {
			continue
		}
		return false
	}
	return true
}

// sourcesOverlap checks whether two subjective logic evidence source sets share any identical or potentially aliased ancestor (e.g., vec[*] and vec[0]).
func sourcesOverlap(a, b []string) []string {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	var out []string
	seen := map[string]bool{}
	for _, sa := range a {
		for _, sb := range b {
			if sourcePathsOverlap(sa, sb) {
				label := sa
				if sa != sb {
					if strings.Contains(sa, "[*]") {
						label = sa
					} else {
						label = sb
					}
				}
				if !seen[label] {
					seen[label] = true
					out = append(out, label)
				}
			}
		}
	}
	slices.Sort(out)
	return out
}
