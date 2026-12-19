package alang

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"slices"
	"strings"
)

// ErrInt64Overflow 表示定點或整數精確計算結果超出 int64 範圍（禁止靜默截斷）。
var ErrInt64Overflow = errors.New("E_INT64_OVERFLOW: integer result overflows int64")

// EpistemicLevel 表示五階認知安全格（Epistemic Security Lattice）：
// EpAxiom (0) < EpVerified (1) < EpGrounded (2) < EpClaim (3) < EpUntrusted (4)
// 數值越小代表可信度越高；純運算的輸出認知等級為所有輸入之 Join（最大值）。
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

// EpistemicJoin 計算安全格上的上確界（取較不可信者）。
func EpistemicJoin(a, b EpistemicLevel) EpistemicLevel {
	if a >= b {
		return a
	}
	return b
}

// OpinionScale 為 Jøsang 主觀邏輯意見元組的定點分母（1,000,000 = 1.000000）。
const OpinionScale int64 = 1_000_000

// OpinionVal 為執行期與驗證期的主觀邏輯意見值：(b, d, u, a) 皆在 [0..1_000_000] 且 b+d+u = 1_000_000。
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

// ExpectedProb 回傳期望機率投影 P(w) = b + floor((u * a) / 1_000_000)。
func (o OpinionVal) ExpectedProb() int64 {
	ua := new(big.Int).Mul(big.NewInt(o.U), big.NewInt(o.A))
	q := new(big.Int).Div(ua, big.NewInt(OpinionScale))
	return o.B + q.Int64()
}

// OpinionDecay 以常數衰減係數 factorPPM (0..1_000_000) 將信任與不信任衰減轉回無知度 u。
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

// OpinionConsensus 實作 Jøsang 累積共識算子 w1 ⊕ w2，並強制檢查證據祖先位元集不相交（防女巫回音室）。
func OpinionConsensus(w1, w2 OpinionVal) (OpinionVal, error) {
	if w1.Ancestry != 0 && w2.Ancestry != 0 && (w1.Ancestry&w2.Ancestry) != 0 {
		return OpinionVal{}, fmt.Errorf("E_EPISTEMIC_ECHO_CHAMBER: overlapping evidence ancestry mask (0x%x & 0x%x)", w1.Ancestry, w2.Ancestry)
	}
	anc := w1.Ancestry | w2.Ancestry
	if w1.U == 0 && w2.U == 0 {
		// 雙邊皆完全確定：取等權平均（無不確定度極限）
		b := (w1.B + w2.B) / 2
		d := OpinionScale - b
		return OpinionVal{B: b, D: d, U: 0, A: (w1.A + w2.A) / 2, Ancestry: anc}, nil
	}
	// κ = u1*S + u2*S - u1*u2 (皆以 big.Int 精確計算避免 int64 溢位)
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

// ScaleMulBig 以任意精度 big.Int 執行歐幾里得除法與確定性捨入，回傳未截斷的精確整數結果。
func ScaleMulBig(val, num, denom int64, mode string) (*big.Int, error) {
	if denom <= 0 {
		return nil, fmt.Errorf("scale_mul denom must be > 0, got %d", denom)
	}
	p := new(big.Int).Mul(big.NewInt(val), big.NewInt(num))
	d := big.NewInt(denom)
	q, r := new(big.Int), new(big.Int)
	// big.Int.DivMod 採歐幾里得除法：當 d > 0 時，0 <= r < d 且 p = q*d + r。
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
			// 若 q 為奇數則進位至偶數（銀行家捨入）
			if q.Bit(0) == 1 {
				q.Add(q, big.NewInt(1))
			}
		}
		return q, nil
	default:
		return q, nil
	}
}

// ScaleMulExactChecked 執行任意精度定點乘法並嚴格檢查結果是否超出 int64 範圍，若溢位則回傳 ErrInt64Overflow。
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

// ScaleMulExact 以任意精度 big.Int 執行歐幾里得除法與確定性捨入，
// 保證與 Z3 SMT-LIB2 (div/mod)、TypeScript BigInt 及 Python // % 在正負數與 .5 銀行家捨入上 100% 位元一致；
// 若最終商超出 int64 範圍則飽和至 MaxInt64/MinInt64（絕不靜默位元截斷或變號），精確錯誤偵測請使用 ScaleMulExactChecked。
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

// sourcesOverlap 檢查兩組主觀邏輯證據來源是否存在相同或可能別名（如 vec[*] 與 vec[0]）之祖先。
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
