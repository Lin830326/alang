package alang

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"maps"
	"math"
	"math/big"
	"slices"
	"sort"
	"strings"
	"unicode/utf8"
)

// LinearConstraint represents a single linear inequality: sum_j a_j * x_j <= rhs (exact integer coefficients).
type LinearConstraint struct {
	Label  string           `json:"label"`
	Coeffs map[string]int64 `json:"coeffs"`
	RHS    int64            `json:"rhs"`
}

// FarkasProof is a zero-Z3-trust linear UNSAT dual proof based on Farkas' lemma:
// there exist non-negative integer multipliers lambda_i >= 0 (not all zero) such that
// sum_i lambda_i * A_{i,j} = 0 and sum_i lambda_i * b_i < 0,
// yielding a pure algebraic contradiction 0 <= contradiction_rhs < 0 => false.
type FarkasProof struct {
	Theorem          string             `json:"theorem"`
	Variables        []string           `json:"variables"`
	Constraints      []LinearConstraint `json:"constraints"`
	Multipliers      []string           `json:"multipliers"`
	ContradictionRHS string             `json:"contradiction_rhs"`
}

func farkasErr(format string, args ...any) error {
	return fmt.Errorf("E_INVALID_PROOF_CERTIFICATE: E_INVALID_FARKAS_PROOF: "+format, args...)
}

const (
	maxFarkasConstraints = 4096
	maxFarkasIntDigits   = 256
	maxFarkasBitLen      = 1024
)

// VerifyFarkasProof is a minimal, auditable, zero-Z3-trust mathematical verifier
// that checks the four algebraic axioms of a Farkas dual proof using only math/big.Int Add/Mul/Cmp.
func VerifyFarkasProof(fp FarkasProof) error {
	if len(fp.Constraints) == 0 || len(fp.Multipliers) != len(fp.Constraints) {
		return farkasErr("constraints/multipliers length invalid (%d vs %d)", len(fp.Constraints), len(fp.Multipliers))
	}
	if len(fp.Constraints) > maxFarkasConstraints {
		return farkasErr("too many constraints (%d > %d)", len(fp.Constraints), maxFarkasConstraints)
	}

	zero := big.NewInt(0)
	lambdas := make([]*big.Int, len(fp.Multipliers))
	anyPositive := false
	for i, raw := range fp.Multipliers {
		if raw == "" || strings.TrimSpace(raw) != raw {
			return farkasErr("invalid multiplier[%d]: %q", i, raw)
		}
		if len(raw) > maxFarkasIntDigits {
			return farkasErr("multiplier[%d] exceeds max digit length (%d > %d)", i, len(raw), maxFarkasIntDigits)
		}
		lam, ok := new(big.Int).SetString(raw, 10)
		if !ok {
			return farkasErr("non-integer multiplier[%d]: %q", i, raw)
		}
		if lam.BitLen() > maxFarkasBitLen {
			return farkasErr("multiplier[%d] exceeds max bit length (%d > %d)", i, lam.BitLen(), maxFarkasBitLen)
		}
		if lam.Cmp(zero) < 0 {
			return farkasErr("negative multiplier[%d]: %s", i, raw)
		}
		if lam.Cmp(zero) > 0 {
			anyPositive = true
		}
		lambdas[i] = lam
	}
	if !anyPositive {
		return farkasErr("all multipliers are zero")
	}

	if fp.ContradictionRHS == "" || strings.TrimSpace(fp.ContradictionRHS) != fp.ContradictionRHS {
		return farkasErr("invalid contradiction_rhs: %q", fp.ContradictionRHS)
	}
	if len(fp.ContradictionRHS) > maxFarkasIntDigits+1 {
		return farkasErr("contradiction_rhs exceeds max digit length (%d > %d)", len(fp.ContradictionRHS), maxFarkasIntDigits+1)
	}
	claimedRHS, ok := new(big.Int).SetString(fp.ContradictionRHS, 10)
	if !ok {
		return farkasErr("non-integer contradiction_rhs: %q", fp.ContradictionRHS)
	}
	if claimedRHS.BitLen() > maxFarkasBitLen+64 {
		return farkasErr("contradiction_rhs exceeds max bit length (%d)", claimedRHS.BitLen())
	}
	if claimedRHS.Cmp(zero) >= 0 {
		return farkasErr("contradiction_rhs must be < 0, got %s", fp.ContradictionRHS)
	}

	varSet := make(map[string]struct{})
	for _, c := range fp.Constraints {
		for v := range c.Coeffs {
			varSet[v] = struct{}{}
		}
	}
	vars := make([]string, 0, len(varSet))
	for v := range varSet {
		vars = append(vars, v)
	}
	sort.Strings(vars)

	sum := new(big.Int)
	term := new(big.Int)
	valBig := new(big.Int)
	for _, v := range vars {
		sum.SetInt64(0)
		for i, c := range fp.Constraints {
			if a, exists := c.Coeffs[v]; exists && a != 0 {
				valBig.SetInt64(a)
				term.Mul(lambdas[i], valBig)
				sum.Add(sum, term)
			}
		}
		if sum.Cmp(zero) != 0 {
			return farkasErr("variable %q failed to cancel (residual=%s)", v, sum.String())
		}
	}

	rhsSum := new(big.Int)
	for i, c := range fp.Constraints {
		if c.RHS != 0 {
			valBig.SetInt64(c.RHS)
			term.Mul(lambdas[i], valBig)
			rhsSum.Add(rhsSum, term)
		}
	}
	if rhsSum.Cmp(zero) >= 0 {
		return farkasErr("weighted RHS sum must be < 0, got %s", rhsSum.String())
	}
	if rhsSum.Cmp(claimedRHS) != 0 {
		return farkasErr("contradiction_rhs mismatch (computed %s, claimed %s)", rhsSum.String(), claimedRHS.String())
	}

	return nil
}

func cloneLinearConstraints(src []LinearConstraint) []LinearConstraint {
	out := make([]LinearConstraint, len(src))
	for i, c := range src {
		cp := make(map[string]int64, len(c.Coeffs))
		for k, v := range c.Coeffs {
			if v != 0 {
				cp[k] = v
			}
		}
		out[i] = LinearConstraint{
			Label:  c.Label,
			Coeffs: cp,
			RHS:    c.RHS,
		}
	}
	return out
}

// ExtractFarkasProof solves for dual multipliers lambda >= 0 over a linear inequality system A*x <= b
// that is unsatisfiable over Q, using an exact big.Rat Phase-I simplex method (with Bland's anti-cycling rule),
// then clears denominators via LCM and reduces via GCD to produce a minimal positive integer Farkas proof.
// Returns (nil, false) if the system is satisfiable over Q.
func ExtractFarkasProof(theorem string, constraints []LinearConstraint) (*FarkasProof, bool) {
	m := len(constraints)
	if m == 0 {
		return nil, false
	}

	cloned := cloneLinearConstraints(constraints)

	// Collect and sort all variables appearing with non-zero coefficients
	varSet := make(map[string]struct{})
	for _, c := range cloned {
		for v, a := range c.Coeffs {
			if a != 0 {
				varSet[v] = struct{}{}
			}
		}
	}
	vars := make([]string, 0, len(varSet))
	for v := range varSet {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	n := len(vars)

	// Fast path: if a zero-variable contradiction row exists (0 <= b_i < 0), return a unit-multiplier proof directly
	for i, c := range cloned {
		if len(c.Coeffs) == 0 && c.RHS < 0 {
			mults := make([]string, m)
			for k := range mults {
				mults[k] = "0"
			}
			mults[i] = "1"
			fp := &FarkasProof{
				Theorem:          theorem,
				Variables:        vars,
				Constraints:      cloned,
				Multipliers:      mults,
				ContradictionRHS: big.NewInt(c.RHS).String(),
			}
			if VerifyFarkasProof(*fp) == nil {
				return fp, true
			}
			return nil, false
		}
	}

	if n == 0 {
		// No variables and all RHS >= 0 => trivially satisfiable
		return nil, false
	}

	// Find minimum RHS; if all b_i >= 0, x = 0 is already feasible
	minIdx := 0
	for i := 1; i < m; i++ {
		if cloned[i].RHS < cloned[minIdx].RHS {
			minIdx = i
		}
	}
	if cloned[minIdx].RHS >= 0 {
		return nil, false
	}

	varIdx := make(map[string]int, n)
	for j, v := range vars {
		varIdx[v] = j
	}

	// Phase-I simplex tableau layout:
	// Let free variables x_j = u_j - v (u_j >= 0, v >= 0), with auxiliary t >= 0 and slack s_i >= 0:
	//   Σ_j A_{i,j} u_j - (Σ_j A_{i,j}) v - t + s_i = b_i
	// Objective: minimize z = t (bottom row stores sum_k r_k y_k - z = -z_0).
	// At optimum, if t* > 0 (i.e., T[m][rhsCol] = -t* < 0), the dual multipliers are read directly from slack reduced costs:
	//   lambda_i = T[m][colS(i)] >= 0, automatically satisfying lambda^T A = 0 and lambda^T b = -t* < 0.
	colV := n
	colT := n + 1
	colS0 := n + 2
	rhsCol := n + 2 + m
	numCols := rhsCol + 1

	T := make([][]big.Rat, m+1)
	for r := 0; r <= m; r++ {
		T[r] = make([]big.Rat, numCols)
		for c := 0; c < numCols; c++ {
			T[r][c].SetInt64(0)
		}
	}

	basis := make([]int, m)
	sumA := new(big.Int)
	negSumA := new(big.Int)
	tmpInt := new(big.Int)
	for i, c := range cloned {
		sumA.SetInt64(0)
		for v, a := range c.Coeffs {
			if a != 0 {
				j := varIdx[v]
				T[i][j].SetInt64(a)
				tmpInt.SetInt64(a)
				sumA.Add(sumA, tmpInt)
			}
		}
		negSumA.Neg(sumA)
		T[i][colV].SetInt(negSumA)
		T[i][colT].SetInt64(-1)
		T[i][colS0+i].SetInt64(1)
		T[i][rhsCol].SetInt64(c.RHS)
		basis[i] = colS0 + i
	}
	// Objective row: 1*t - z = 0
	T[m][colT].SetInt64(1)

	pivVal := new(big.Rat)
	invPiv := new(big.Rat)
	factor := new(big.Rat)
	prod := new(big.Rat)
	pivot := func(pRow, pCol int) {
		pivVal.Set(&T[pRow][pCol])
		invPiv.Inv(pivVal)
		for c := 0; c < numCols; c++ {
			if T[pRow][c].Sign() != 0 {
				T[pRow][c].Mul(&T[pRow][c], invPiv)
			}
		}
		for r := 0; r <= m; r++ {
			if r == pRow || T[r][pCol].Sign() == 0 {
				continue
			}
			factor.Set(&T[r][pCol])
			for c := 0; c < numCols; c++ {
				if T[pRow][c].Sign() != 0 {
					prod.Mul(factor, &T[pRow][c])
					T[r][c].Sub(&T[r][c], prod)
				}
			}
			T[r][pCol].SetInt64(0)
		}
		basis[pRow] = pCol
	}

	// Initial Phase-I pivot: replace the slack variable of the most negative RHS row with t to enter a valid BFS in one step
	pivot(minIdx, colT)

	const maxSimplexIter = 20000
	ratio := new(big.Rat)
	bestRatio := new(big.Rat)
	optimal := false
	for iter := 0; iter < maxSimplexIter; iter++ {
		// Bland's entering rule: pick the smallest column index with a strictly negative reduced cost
		enterCol := -1
		for c := 0; c < rhsCol; c++ {
			if T[m][c].Sign() < 0 {
				enterCol = c
				break
			}
		}
		if enterCol == -1 {
			optimal = true
			break
		}

		// Bland's leaving rule: pick the minimum ratio among positive pivot rows, breaking ties by smallest basic variable index
		leaveRow := -1
		for i := 0; i < m; i++ {
			if T[i][enterCol].Sign() <= 0 {
				continue
			}
			ratio.Quo(&T[i][rhsCol], &T[i][enterCol])
			if leaveRow == -1 {
				leaveRow = i
				bestRatio.Set(ratio)
			} else {
				cmp := ratio.Cmp(bestRatio)
				if cmp < 0 || (cmp == 0 && basis[i] < basis[leaveRow]) {
					leaveRow = i
					bestRatio.Set(ratio)
				}
			}
		}
		if leaveRow == -1 {
			return nil, false
		}
		pivot(leaveRow, enterCol)
	}

	if !optimal || T[m][rhsCol].Sign() >= 0 {
		// System is satisfiable over Q (t* == 0) or iteration limit exceeded
		return nil, false
	}

	// Clear denominators using the LCM of all slack reduced-cost denominators to obtain exact non-negative integer multipliers
	lcm := big.NewInt(1)
	g := new(big.Int)
	q := new(big.Int)
	for i := 0; i < m; i++ {
		r := &T[m][colS0+i]
		if r.Sign() < 0 {
			return nil, false
		}
		d := r.Denom()
		g.GCD(nil, nil, lcm, d)
		q.Div(d, g)
		lcm.Mul(lcm, q)
	}

	intLams := make([]*big.Int, m)
	overallGcd := new(big.Int)
	for i := 0; i < m; i++ {
		r := &T[m][colS0+i]
		q.Div(lcm, r.Denom())
		lam := new(big.Int).Mul(r.Num(), q)
		intLams[i] = lam
		if lam.Sign() > 0 {
			if overallGcd.Sign() == 0 {
				overallGcd.Set(lam)
			} else {
				overallGcd.GCD(nil, nil, overallGcd, lam)
			}
		}
	}
	one := big.NewInt(1)
	if overallGcd.Cmp(one) > 0 {
		for _, lam := range intLams {
			lam.Div(lam, overallGcd)
		}
	}

	mults := make([]string, m)
	rhsSum := new(big.Int)
	term := new(big.Int)
	for i := 0; i < m; i++ {
		mults[i] = intLams[i].String()
		if cloned[i].RHS != 0 && intLams[i].Sign() != 0 {
			tmpInt.SetInt64(cloned[i].RHS)
			term.Mul(intLams[i], tmpInt)
			rhsSum.Add(rhsSum, term)
		}
	}

	fp := &FarkasProof{
		Theorem:          theorem,
		Variables:        vars,
		Constraints:      cloned,
		Multipliers:      mults,
		ContradictionRHS: rhsSum.String(),
	}
	if err := VerifyFarkasProof(*fp); err != nil {
		return nil, false
	}
	return fp, true
}

// pruneZeroMultipliers drops irrelevant constraints with zero multiplier, producing a minimal UNSAT-core Farkas proof.
func pruneZeroMultipliers(fp *FarkasProof) FarkasProof {
	var activeConstraints []LinearConstraint
	var activeMults []string
	varSet := make(map[string]struct{})
	for i, m := range fp.Multipliers {
		if m == "0" {
			continue
		}
		c := fp.Constraints[i]
		activeConstraints = append(activeConstraints, c)
		activeMults = append(activeMults, m)
		for v, a := range c.Coeffs {
			if a != 0 {
				varSet[v] = struct{}{}
			}
		}
	}
	vars := make([]string, 0, len(varSet))
	for v := range varSet {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	pruned := FarkasProof{
		Theorem:          fp.Theorem,
		Variables:        vars,
		Constraints:      activeConstraints,
		Multipliers:      activeMults,
		ContradictionRHS: fp.ContradictionRHS,
	}
	if VerifyFarkasProof(pruned) != nil {
		return *fp
	}
	return pruned
}

// ---------- AST Linear Constraint Extractor (for ExtractUnitFarkasProofs) ----------

type linExpr struct {
	coeffs map[string]*big.Int
	offset *big.Int
}

func linConst(n int64) linExpr {
	return linExpr{
		coeffs: map[string]*big.Int{},
		offset: big.NewInt(n),
	}
}

func linVar(name string) linExpr {
	return linExpr{
		coeffs: map[string]*big.Int{name: big.NewInt(1)},
		offset: big.NewInt(0),
	}
}

func (e linExpr) clone() linExpr {
	cp := make(map[string]*big.Int, len(e.coeffs))
	for k, v := range e.coeffs {
		if v != nil && v.Sign() != 0 {
			cp[k] = new(big.Int).Set(v)
		}
	}
	off := big.NewInt(0)
	if e.offset != nil {
		off.Set(e.offset)
	}
	return linExpr{coeffs: cp, offset: off}
}

func linAdd(a, b linExpr) linExpr {
	res := a.clone()
	if b.offset != nil {
		res.offset.Add(res.offset, b.offset)
	}
	for k, v := range b.coeffs {
		if v == nil || v.Sign() == 0 {
			continue
		}
		if cur, ok := res.coeffs[k]; ok {
			cur.Add(cur, v)
			if cur.Sign() == 0 {
				delete(res.coeffs, k)
			}
		} else {
			res.coeffs[k] = new(big.Int).Set(v)
		}
	}
	return res
}

func linSub(a, b linExpr) linExpr {
	res := a.clone()
	if b.offset != nil {
		res.offset.Sub(res.offset, b.offset)
	}
	for k, v := range b.coeffs {
		if v == nil || v.Sign() == 0 {
			continue
		}
		if cur, ok := res.coeffs[k]; ok {
			cur.Sub(cur, v)
			if cur.Sign() == 0 {
				delete(res.coeffs, k)
			}
		} else {
			res.coeffs[k] = new(big.Int).Neg(v)
		}
	}
	return res
}

func linScale(a linExpr, factor int64) linExpr {
	if factor == 0 {
		return linConst(0)
	}
	f := big.NewInt(factor)
	cp := make(map[string]*big.Int, len(a.coeffs))
	for k, v := range a.coeffs {
		if v != nil && v.Sign() != 0 {
			cp[k] = new(big.Int).Mul(v, f)
		}
	}
	off := big.NewInt(0)
	if a.offset != nil {
		off.Mul(a.offset, f)
	}
	return linExpr{coeffs: cp, offset: off}
}

// linLeConstraint constructs the linear inequality a <= b + extra (i.e., a - b <= extra).
func linLeConstraint(a, b linExpr, extra int64, label string) (LinearConstraint, bool) {
	diff := linSub(a, b)
	// diff.coeffs * x + diff.offset <= extra  <=>  diff.coeffs * x <= extra - diff.offset
	rhsBig := new(big.Int).Sub(big.NewInt(extra), diff.offset)
	if !rhsBig.IsInt64() {
		return LinearConstraint{}, false
	}
	coeffs := make(map[string]int64, len(diff.coeffs))
	for k, v := range diff.coeffs {
		if v == nil || v.Sign() == 0 {
			continue
		}
		if !v.IsInt64() {
			return LinearConstraint{}, false
		}
		coeffs[k] = v.Int64()
	}
	return LinearConstraint{
		Label:  label,
		Coeffs: coeffs,
		RHS:    rhsBig.Int64(),
	}, true
}

type linBuilder struct {
	constraints []LinearConstraint
	emitMap     map[string]linExpr
	emitExprs   map[string]*Expr
	// sharedNames tracks outputs that share a name with an input; in postconditions, that name refers to the output, not the input
	sharedNames map[string]bool
	auxCounter  int
	// scaleTerms records the canonical expression summary for each scale_mul auxiliary variable (var name -> expr key)
	scaleTerms map[string]string
}

func newLinBuilder() *linBuilder {
	return &linBuilder{
		emitMap:     map[string]linExpr{},
		emitExprs:   map[string]*Expr{},
		sharedNames: map[string]bool{},
		scaleTerms:  map[string]string{},
	}
}

func (b *linBuilder) clone() *linBuilder {
	em := make(map[string]linExpr, len(b.emitMap))
	for k, v := range b.emitMap {
		em[k] = v.clone()
	}
	ee := make(map[string]*Expr, len(b.emitExprs))
	for k, v := range b.emitExprs {
		ee[k] = v
	}
	return &linBuilder{
		constraints: cloneLinearConstraints(b.constraints),
		emitMap:     em,
		emitExprs:   ee,
		sharedNames: b.sharedNames,
		auxCounter:  b.auxCounter,
		scaleTerms:  maps.Clone(b.scaleTerms),
	}
}

func (b *linBuilder) addBound(varName string, minVal, maxVal int64) {
	b.constraints = append(b.constraints, LinearConstraint{
		Label:  fmt.Sprintf("domain %s <= %d", varName, maxVal),
		Coeffs: map[string]int64{varName: 1},
		RHS:    maxVal,
	})
	negMin := new(big.Int).Neg(big.NewInt(minVal))
	if negMin.IsInt64() {
		b.constraints = append(b.constraints, LinearConstraint{
			Label:  fmt.Sprintf("domain %s >= %d", varName, minVal),
			Coeffs: map[string]int64{varName: -1},
			RHS:    negMin.Int64(),
		})
	}
}

// ---------- R1 Structured Collision-Free Variable Keys (u:<name> / o:<name> / f:<parent>.<field> / len:<base> / op:<base>.<comp> / elem:<base>.<i> / aux:<kind>:<n>) ----------

func structuredUserKey(name string) string {
	return "u:" + name
}

// structuredOutputKey is used for an output sharing an input's name when it cannot be linearized: only known as a distinct value.
func structuredOutputKey(name string) string {
	return "o:" + name
}

func structuredFieldKey(parentKey, field string) string {
	return "f:" + parentKey + "." + field
}

func structuredLenKey(baseKey string) string {
	return "len:" + baseKey
}

func structuredOpinionCompKey(baseKey, comp string) string {
	return "op:" + baseKey + "." + comp
}

func structuredElemKey(baseKey string, idx int64) string {
	return fmt.Sprintf("elem:%s.%d", baseKey, idx)
}

func structuredAuxKey(kind string, idx int) string {
	return fmt.Sprintf("aux:%s:%d", kind, idx)
}

func isStructuredAuxKey(key string) bool {
	return strings.HasPrefix(key, "aux:")
}

// extractStructuredKeyIdentifiers recovers user identifiers from a structured key (used for session-context symbol checks).
func extractStructuredKeyIdentifiers(key string) []string {
	k := strings.TrimSpace(key)
	if k == "" || isStructuredAuxKey(k) {
		return nil
	}
	var out []string
	var walk func(s string)
	walk = func(s string) {
		switch {
		case strings.HasPrefix(s, "u:"), strings.HasPrefix(s, "o:"):
			if id := s[len("u:"):]; id != "" {
				out = append(out, id)
			}
		case strings.HasPrefix(s, "f:"):
			rest := strings.TrimPrefix(s, "f:")
			if dot := strings.LastIndexByte(rest, '.'); dot > 0 {
				walk(rest[:dot])
				if fld := rest[dot+1:]; fld != "" {
					out = append(out, fld)
				}
			}
		case strings.HasPrefix(s, "op:"):
			rest := strings.TrimPrefix(s, "op:")
			if dot := strings.LastIndexByte(rest, '.'); dot > 0 {
				walk(rest[:dot])
			}
		case strings.HasPrefix(s, "len:"):
			walk(strings.TrimPrefix(s, "len:"))
		case strings.HasPrefix(s, "elem:"):
			rest := strings.TrimPrefix(s, "elem:")
			if dot := strings.LastIndexByte(rest, '.'); dot > 0 {
				walk(rest[:dot])
			}
		default:
			out = append(out, s)
		}
	}
	walk(k)
	return out
}

func (b *linBuilder) addDomain(key string, ty RType) {
	switch ty.Kind {
	case TyInt, TyDecimal:
		b.addBound(key, ty.Min, ty.Max)
	case TyDate:
		b.addBound(key, dayMin, dayMax)
	case TyStr, TyVec:
		b.addBound(structuredLenKey(key), ty.Min, ty.Max)
	case TyOpinion:
		bKey := structuredOpinionCompKey(key, "b")
		dKey := structuredOpinionCompKey(key, "d")
		uKey := structuredOpinionCompKey(key, "u")
		aKey := structuredOpinionCompKey(key, "a")
		for _, ck := range []string{bKey, dKey, uKey, aKey} {
			b.addBound(ck, 0, OpinionScale)
		}
		// Subjective logic simplex axiom: b + d + u = OpinionScale
		b.constraints = append(b.constraints,
			LinearConstraint{
				Label: fmt.Sprintf("domain %s simplex_ub", key),
				Coeffs: map[string]int64{
					bKey: 1,
					dKey: 1,
					uKey: 1,
				},
				RHS: OpinionScale,
			},
			LinearConstraint{
				Label: fmt.Sprintf("domain %s simplex_lb", key),
				Coeffs: map[string]int64{
					bKey: -1,
					dKey: -1,
					uKey: -1,
				},
				RHS: -OpinionScale,
			},
		)
	case TyRecord:
		for _, f := range ty.Fields {
			b.addDomain(structuredFieldKey(key, f.Name), f.Ty)
		}
	}
}

// linearPath returns the constraint variable name for e; useEmits indicates e is in a postcondition where outputs are visible.
func (b *linBuilder) linearPath(e *Expr, useEmits bool) (string, bool) {
	if e == nil {
		return "", false
	}
	if e.Kind == ExprVar {
		if useEmits && b.sharedNames[e.Name] {
			if p, ok := b.linearPath(b.emitExprs[e.Name], false); ok {
				return p, true // emits an input unchanged
			}
			return structuredOutputKey(e.Name), true
		}
		return structuredUserKey(e.Name), true
	}
	if e.Kind == ExprCall && e.Op == "get" && len(e.Args) == 1 {
		parent, ok := b.linearPath(e.Args[0], useEmits)
		if !ok {
			return "", false
		}
		return structuredFieldKey(parent, e.Name), true
	}
	if e.Kind == ExprCall && (e.Op == "promote_quorum" || e.Op == "promote_verified") && len(e.Args) >= 1 {
		return b.linearPath(e.Args[0], useEmits)
	}
	return "", false
}

// addScaleMulAux introduces exact linear rounding-envelope constraints for y = scale_mul(lx, num, denom, mode).
func (b *linBuilder) addScaleMulAux(lx linExpr, num, denom int64, mode, tag string) (linExpr, bool) {
	if denom <= 0 {
		return linExpr{}, false
	}
	yName := structuredAuxKey("sm", b.auxCounter)
	b.auxCounter++
	ly := linVar(yName)
	dy := linScale(ly, denom)
	nx := linScale(lx, num)

	var c1, c2 LinearConstraint
	var ok1, ok2 bool
	switch mode {
	case "round_ceil":
		// 0 <= d*y - n*x <= d - 1
		c1, ok1 = linLeConstraint(nx, dy, 0, tag+":ceil_lb")
		c2, ok2 = linLeConstraint(dy, nx, denom-1, tag+":ceil_ub")
	case "round_half_even":
		// -floor(d/2) <= d*y - n*x <= floor(d/2)
		half := denom / 2
		c1, ok1 = linLeConstraint(dy, nx, half, tag+":half_even_ub")
		c2, ok2 = linLeConstraint(nx, dy, half, tag+":half_even_lb")
	default: // round_floor
		// 0 <= n*x - d*y <= d - 1
		c1, ok1 = linLeConstraint(dy, nx, 0, tag+":floor_ub")
		c2, ok2 = linLeConstraint(nx, dy, denom-1, tag+":floor_lb")
	}
	if !ok1 || !ok2 {
		return linExpr{}, false
	}
	b.constraints = append(b.constraints, c1, c2)
	b.scaleTerms[yName] = b.scaleTermKey(lx, num, denom, mode)
	return ly, true
}

// scaleTermKey returns a canonical expression key: identical only when input, numerator, denominator, and rounding mode all match.
// Nested scale_mul calls are substituted by their keys so results are independent of auxiliary variable numbering.
func (b *linBuilder) scaleTermKey(lx linExpr, num, denom int64, mode string) string {
	if mode != "round_ceil" && mode != "round_half_even" {
		mode = "round_floor"
	}
	byTerm := map[string]*big.Int{}
	for name, coeff := range lx.coeffs {
		if inner, ok := b.scaleTerms[name]; ok {
			name = "term:" + inner
		}
		if byTerm[name] == nil {
			byTerm[name] = new(big.Int)
		}
		byTerm[name].Add(byTerm[name], coeff)
	}
	h := sha256.New()
	fmt.Fprintf(h, "%d/%d %s %s", num, denom, mode, lx.offset)
	for _, name := range slices.Sorted(maps.Keys(byTerm)) {
		fmt.Fprintf(h, "\n%s*%q", byTerm[name], name)
	}
	return hex.EncodeToString(h.Sum(nil))
}

// sameTermConstraints adds equality constraints between repeated occurrences of the same scale_mul expression.
// Each occurrence gets its own auxiliary variable and rounding envelope; without this, two identical expressions could differ by 1.
func (b *linBuilder) sameTermConstraints() []LinearConstraint {
	live := map[string]bool{}
	for _, c := range b.constraints {
		for name := range c.Coeffs {
			if _, ok := b.scaleTerms[name]; ok {
				live[name] = true
			}
		}
	}
	var out []LinearConstraint
	first := map[string]string{}
	for _, name := range slices.Sorted(maps.Keys(live)) {
		key := b.scaleTerms[name]
		prev, seen := first[key]
		if !seen {
			first[key] = name
			continue
		}
		out = append(out,
			LinearConstraint{Label: "same_term:" + name + "<=" + prev, Coeffs: map[string]int64{name: 1, prev: -1}},
			LinearConstraint{Label: "same_term:" + prev + "<=" + name, Coeffs: map[string]int64{prev: 1, name: -1}},
		)
	}
	return out
}

// proveUnsat first tries proving with the original constraints and only adds same-term equalities on retry,
// so previously provable items keep identical output and existing certificates remain verifiable.
func (b *linBuilder) proveUnsat(theorem string, constraints []LinearConstraint) (*FarkasProof, bool) {
	if fp, ok := ExtractFarkasProof(theorem, constraints); ok {
		return fp, true
	}
	same := b.sameTermConstraints()
	if len(same) == 0 {
		return nil, false
	}
	return ExtractFarkasProof(theorem, append(cloneLinearConstraints(constraints), same...))
}

func (b *linBuilder) linearizeOpinionComp(e *Expr, comp string, useEmits bool) (linExpr, bool) {
	if e == nil {
		return linExpr{}, false
	}
	if e.Kind == ExprVar {
		if useEmits {
			if emExpr, ok := b.emitExprs[e.Name]; ok && emExpr != nil {
				return b.linearizeOpinionComp(emExpr, comp, false)
			}
		}
		return linVar(structuredOpinionCompKey(structuredUserKey(e.Name), comp)), true
	}
	if e.Kind == ExprCall {
		switch e.Op {
		case "get":
			p, ok := b.linearPath(e, useEmits)
			if !ok {
				return linExpr{}, false
			}
			return linVar(structuredOpinionCompKey(p, comp)), true
		case "promote_quorum", "promote_verified":
			if len(e.Args) >= 1 {
				return b.linearizeOpinionComp(e.Args[0], comp, useEmits)
			}
		case "opinion":
			if len(e.Args) != 4 {
				return linExpr{}, false
			}
			switch comp {
			case "b":
				return b.linearizeExpr(e.Args[0], useEmits)
			case "d":
				return b.linearizeExpr(e.Args[1], useEmits)
			case "u":
				return b.linearizeExpr(e.Args[2], useEmits)
			case "a":
				return b.linearizeExpr(e.Args[3], useEmits)
			}
		case "decay":
			if len(e.Args) != 2 || e.Args[1].Kind != ExprInt {
				return linExpr{}, false
			}
			f := e.Args[1].Int
			switch comp {
			case "b":
				b0, ok := b.linearizeOpinionComp(e.Args[0], "b", useEmits)
				if !ok {
					return linExpr{}, false
				}
				return b.addScaleMulAux(b0, f, OpinionScale, "round_floor", "decay_b")
			case "d":
				d0, ok := b.linearizeOpinionComp(e.Args[0], "d", useEmits)
				if !ok {
					return linExpr{}, false
				}
				return b.addScaleMulAux(d0, f, OpinionScale, "round_floor", "decay_d")
			case "u":
				b0, okB := b.linearizeOpinionComp(e.Args[0], "b", useEmits)
				d0, okD := b.linearizeOpinionComp(e.Args[0], "d", useEmits)
				if !okB || !okD {
					return linExpr{}, false
				}
				nb, okNB := b.addScaleMulAux(b0, f, OpinionScale, "round_floor", "decay_b")
				nd, okND := b.addScaleMulAux(d0, f, OpinionScale, "round_floor", "decay_d")
				if !okNB || !okND {
					return linExpr{}, false
				}
				return linSub(linConst(OpinionScale), linAdd(nb, nd)), true
			case "a":
				return b.linearizeOpinionComp(e.Args[0], "a", useEmits)
			}
		}
	}
	return linExpr{}, false
}

func (b *linBuilder) linearizeExpr(e *Expr, useEmits bool) (linExpr, bool) {
	if e == nil {
		return linExpr{}, false
	}
	switch e.Kind {
	case ExprInt:
		return linConst(e.Int), true
	case ExprDec:
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return linConst(e.Ty.Min), true
		}
		return linExpr{}, false
	case ExprVar:
		if useEmits {
			if bound, ok := b.emitMap[e.Name]; ok {
				return bound.clone(), true
			}
		}
		if e.Ty != nil && e.Ty.Kind != TyInt && e.Ty.Kind != TyDecimal && e.Ty.Kind != TyDate {
			return linExpr{}, false
		}
		p, _ := b.linearPath(e, useEmits)
		return linVar(p), true
	case ExprCall:
		switch e.Op {
		case "date":
			if len(e.Args) == 1 && e.Args[0].Kind == ExprStr {
				return linConst(IsoToDay(e.Args[0].Str)), true
			}
		case "get":
			if e.Ty != nil && e.Ty.Kind != TyInt && e.Ty.Kind != TyDecimal && e.Ty.Kind != TyDate {
				return linExpr{}, false
			}
			p, ok := b.linearPath(e, useEmits)
			if !ok {
				return linExpr{}, false
			}
			return linVar(p), true
		case "len":
			if len(e.Args) != 1 {
				return linExpr{}, false
			}
			if e.Args[0].Kind == ExprStr {
				return linConst(int64(utf8.RuneCountInString(e.Args[0].Str))), true
			}
			if p, ok := b.linearPath(e.Args[0], useEmits); ok {
				return linVar(structuredLenKey(p)), true
			}
		case "+":
			if len(e.Args) == 0 {
				return linExpr{}, false
			}
			acc, ok := b.linearizeExpr(e.Args[0], useEmits)
			if !ok {
				return linExpr{}, false
			}
			for _, arg := range e.Args[1:] {
				cur, ok := b.linearizeExpr(arg, useEmits)
				if !ok {
					return linExpr{}, false
				}
				acc = linAdd(acc, cur)
			}
			return acc, true
		case "-":
			if len(e.Args) == 1 {
				a, ok := b.linearizeExpr(e.Args[0], useEmits)
				if !ok {
					return linExpr{}, false
				}
				return linScale(a, -1), true
			}
			if len(e.Args) == 2 {
				l, okL := b.linearizeExpr(e.Args[0], useEmits)
				r, okR := b.linearizeExpr(e.Args[1], useEmits)
				if !okL || !okR {
					return linExpr{}, false
				}
				return linSub(l, r), true
			}
		case "date_diff":
			if len(e.Args) == 2 {
				l, okL := b.linearizeExpr(e.Args[0], useEmits)
				r, okR := b.linearizeExpr(e.Args[1], useEmits)
				if !okL || !okR {
					return linExpr{}, false
				}
				return linSub(l, r), true
			}
		case "scale_mul":
			if len(e.Args) == 3 && e.Args[1].Kind == ExprInt && e.Args[2].Kind == ExprInt && e.Args[2].Int > 0 {
				lx, ok := b.linearizeExpr(e.Args[0], useEmits)
				if !ok {
					return linExpr{}, false
				}
				return b.addScaleMulAux(lx, e.Args[1].Int, e.Args[2].Int, e.RoundMode, "scale_mul")
			}
		case "belief":
			if len(e.Args) == 1 {
				return b.linearizeOpinionComp(e.Args[0], "b", useEmits)
			}
		case "disbelief":
			if len(e.Args) == 1 {
				return b.linearizeOpinionComp(e.Args[0], "d", useEmits)
			}
		case "uncertainty":
			if len(e.Args) == 1 {
				return b.linearizeOpinionComp(e.Args[0], "u", useEmits)
			}
		case "expected_prob":
			if len(e.Args) == 1 && e.Args[0].Kind == ExprCall && e.Args[0].Op == "opinion" && len(e.Args[0].Args) == 4 && e.Args[0].Args[3].Kind == ExprInt {
				lb, okB := b.linearizeOpinionComp(e.Args[0], "b", useEmits)
				lu, okU := b.linearizeOpinionComp(e.Args[0], "u", useEmits)
				if !okB || !okU {
					return linExpr{}, false
				}
				scaledU, okS := b.addScaleMulAux(lu, e.Args[0].Args[3].Int, OpinionScale, "round_floor", "expected_prob")
				if !okS {
					return linExpr{}, false
				}
				return linAdd(lb, scaledU), true
			}
		case "promote_quorum", "promote_verified":
			if len(e.Args) >= 1 {
				return b.linearizeExpr(e.Args[0], useEmits)
			}
		case "min":
			if len(e.Args) == 2 {
				l, okL := b.linearizeExpr(e.Args[0], useEmits)
				r, okR := b.linearizeExpr(e.Args[1], useEmits)
				if !okL || !okR {
					return linExpr{}, false
				}
				yName := structuredAuxKey("min", b.auxCounter)
				b.auxCounter++
				ly := linVar(yName)
				c1, ok1 := linLeConstraint(ly, l, 0, "min_le_lhs")
				c2, ok2 := linLeConstraint(ly, r, 0, "min_le_rhs")
				if !ok1 || !ok2 {
					return linExpr{}, false
				}
				b.constraints = append(b.constraints, c1, c2)
				return ly, true
			}
		case "max":
			if len(e.Args) == 2 {
				l, okL := b.linearizeExpr(e.Args[0], useEmits)
				r, okR := b.linearizeExpr(e.Args[1], useEmits)
				if !okL || !okR {
					return linExpr{}, false
				}
				yName := structuredAuxKey("max", b.auxCounter)
				b.auxCounter++
				ly := linVar(yName)
				c1, ok1 := linLeConstraint(l, ly, 0, "max_ge_lhs")
				c2, ok2 := linLeConstraint(r, ly, 0, "max_ge_rhs")
				if !ok1 || !ok2 {
					return linExpr{}, false
				}
				b.constraints = append(b.constraints, c1, c2)
				return ly, true
			}
		case "abs":
			if len(e.Args) == 1 {
				a, ok := b.linearizeExpr(e.Args[0], useEmits)
				if !ok {
					return linExpr{}, false
				}
				yName := structuredAuxKey("abs", b.auxCounter)
				b.auxCounter++
				ly := linVar(yName)
				c1, ok1 := linLeConstraint(a, ly, 0, "abs_ge_pos")
				c2, ok2 := linLeConstraint(linScale(a, -1), ly, 0, "abs_ge_neg")
				c3, ok3 := linLeConstraint(linConst(0), ly, 0, "abs_ge_zero")
				if !ok1 || !ok2 || !ok3 {
					return linExpr{}, false
				}
				b.constraints = append(b.constraints, c1, c2, c3)
				return ly, true
			}
		case "if":
			if len(e.Args) == 3 && e.Args[0].Kind == ExprBool {
				if e.Args[0].Bool {
					return b.linearizeExpr(e.Args[1], useEmits)
				}
				return b.linearizeExpr(e.Args[2], useEmits)
			}
		}
	}
	return linExpr{}, false
}

// impossible proves that x <= y + extra cannot hold under the current constraints.
func (b *linBuilder) impossible(x, y linExpr, extra int64) bool {
	c, ok := linLeConstraint(x, y, extra, "negated_goal")
	if !ok {
		return false
	}
	_, ok = b.proveUnsat("", append(cloneLinearConstraints(b.constraints), c))
	return ok
}

// provesRange proves that e's value lies within lo..hi. Both branches of an if are proven separately with their branch conditions.
func (b *linBuilder) provesRange(e *Expr, lo, hi int64, useEmits bool) bool {
	if r, ok := valueRange(e, nil); ok && r.within(lo, hi) {
		return true
	}
	if e != nil && e.Kind == ExprCall && e.Op == "if" {
		yes, no := b.clone(), b.clone()
		yes.addPremiseBool(e.Args[0], false, "if", useEmits)
		no.addPremiseBool(e.Args[0], true, "else", useEmits)
		return yes.provesRange(e.Args[1], lo, hi, useEmits) && no.provesRange(e.Args[2], lo, hi, useEmits)
	}
	b = b.clone()
	v, ok := b.linearizeExpr(e, useEmits)
	return ok && b.impossible(v, linConst(lo), -1) && b.impossible(linConst(hi), v, -1)
}

// intRange is the inclusive lower and upper bound of an integer value (scaled units for decimals).
type intRange struct{ lo, hi *big.Int }

func (r intRange) within(lo, hi int64) bool {
	return r.lo.Cmp(big.NewInt(lo)) >= 0 && r.hi.Cmp(big.NewInt(hi)) <= 0
}

// hull returns the smallest range enclosing both r and q; times returns the product range of two intervals.
func (r intRange) hull(q intRange) intRange { return intRange{minBig(r.lo, q.lo), maxBig(r.hi, q.hi)} }

func (r intRange) times(q intRange) intRange {
	at := func(x, y *big.Int) intRange { p := new(big.Int).Mul(x, y); return intRange{p, p} }
	return at(r.lo, q.lo).hull(at(r.lo, q.hi)).hull(at(r.hi, q.lo)).hull(at(r.hi, q.hi))
}

// valueRange computes e's bounds bottom-up from declared input ranges without considering clauses; ok is false if unknown.
// Outputs in postconditions may also use their declared ranges, because execution stops before postconditions if an output is out of range.
// let maps currently visible let-bound names to their ranges (nil if unknown); do not fall back to e.Ty, because type inference assigns a fixed range to vec_sum that may not enclose the actual value.
func valueRange(e *Expr, let map[string]*intRange) (r intRange, ok bool) {
	if e == nil {
		return r, false
	}
	typed := func(ty *RType) (intRange, bool) {
		if ty == nil || ty.Kind != TyInt && ty.Kind != TyDecimal {
			return intRange{}, false
		}
		return intRange{big.NewInt(ty.Min), big.NewInt(ty.Max)}, true
	}
	// Values read directly from inputs always satisfy their declared type bounds
	fromInput := func(e *Expr) bool {
		for e.Kind == ExprCall && (e.Op == "get" || e.Op == "at") {
			e = e.Args[0]
		}
		_, bound := let[e.Name]
		return e.Kind == ExprVar && !bound
	}
	switch e.Kind {
	case ExprInt:
		return intRange{big.NewInt(e.Int), big.NewInt(e.Int)}, true
	case ExprDec:
		return typed(e.Ty)
	case ExprVar:
		if v := let[e.Name]; v != nil {
			return *v, true
		}
		if fromInput(e) {
			return typed(e.Ty)
		}
		return r, false
	case ExprCall:
	default:
		return r, false
	}

	switch e.Op {
	case "get", "at":
		if fromInput(e) {
			return typed(e.Ty)
		}
	case "belief", "disbelief", "uncertainty", "expected_prob", "date_diff":
		return typed(e.Ty) // opinion and date values are always valid; inferred type gives exact bounds
	case "len", "vec_sum", "vec_map_sum":
		vec := e.Args[0]
		if !fromInput(vec) || vec.Ty == nil || vec.Ty.Kind != TyVec || vec.Ty.Elem == nil {
			return r, false
		}
		size := intRange{big.NewInt(vec.Ty.Min), big.NewInt(vec.Ty.Max)}
		if e.Op == "len" {
			return size, true
		}
		elem := vec.Ty.Elem
		for i := range elem.Fields {
			if e.Op == "vec_map_sum" && elem.Fields[i].Name == e.Name {
				elem = &elem.Fields[i].Ty
				break
			}
		}
		one, ok := typed(elem)
		if !ok {
			return r, false
		}
		return size.times(one), true
	case "let":
		inner := maps.Clone(let)
		if inner == nil {
			inner = map[string]*intRange{}
		}
		inner[e.Name] = nil
		if v, ok := valueRange(e.Args[0], let); ok {
			inner[e.Name] = &v
		}
		return valueRange(e.Args[1], inner)
	case "if":
		yes, ok1 := valueRange(e.Args[1], let)
		no, ok2 := valueRange(e.Args[2], let)
		if ok1 && ok2 {
			return yes.hull(no), true
		}
	case "promote_quorum", "promote_verified":
		return valueRange(e.Args[0], let)
	case "+", "-", "min", "max", "mul_bounded":
		r, ok = valueRange(e.Args[0], let)
		for _, arg := range e.Args[1:] {
			q, okQ := valueRange(arg, let)
			if !ok || !okQ {
				return r, false
			}
			switch e.Op {
			case "+":
				r = intRange{new(big.Int).Add(r.lo, q.lo), new(big.Int).Add(r.hi, q.hi)}
			case "-":
				r = intRange{new(big.Int).Sub(r.lo, q.hi), new(big.Int).Sub(r.hi, q.lo)}
			case "min":
				r = intRange{minBig(r.lo, q.lo), minBig(r.hi, q.hi)}
			case "max":
				r = intRange{maxBig(r.lo, q.lo), maxBig(r.hi, q.hi)}
			case "mul_bounded":
				r = r.times(q)
			}
		}
		return r, ok
	case "abs":
		if v, ok := valueRange(e.Args[0], let); ok {
			neg := intRange{new(big.Int).Neg(v.hi), new(big.Int).Neg(v.lo)}
			return intRange{maxBig(new(big.Int), maxBig(v.lo, neg.lo)), maxBig(v.hi, neg.hi)}, true
		}
	case "scale_mul": // rounding preserves monotonicity, so endpoint values give the bounds
		if v, ok := valueRange(e.Args[0], let); ok && v.lo.IsInt64() && v.hi.IsInt64() {
			x, err1 := ScaleMulBig(v.lo.Int64(), e.Args[1].Int, e.Args[2].Int, e.RoundMode)
			y, err2 := ScaleMulBig(v.hi.Int64(), e.Args[1].Int, e.Args[2].Int, e.RoundMode)
			if err1 == nil && err2 == nil {
				return intRange{x, x}.hull(intRange{y, y}), true
			}
		}
	}
	return r, false
}

// provesIndex proves that the index in (at vec idx) is always within the vector's length.
func (b *linBuilder) provesIndex(vec, idx *Expr, useEmits bool) bool {
	b = b.clone()
	i, okIdx := b.linearizeExpr(idx, useEmits)
	size, okSize := b.linearizeExpr(&Expr{Kind: ExprCall, Op: "len", Args: []*Expr{vec}}, useEmits)
	return okIdx && okSize && b.impossible(i, linConst(0), -1) && b.impossible(size, i, 0)
}

func negateCmpOp(op string) string {
	switch op {
	case "<=":
		return ">"
	case "<":
		return ">="
	case ">=":
		return "<"
	case ">":
		return "<="
	case "=":
		return "!="
	case "!=":
		return "="
	default:
		return op
	}
}

func (b *linBuilder) addLinearComparison(op string, lExpr, rExpr *Expr, label string, useEmits bool) bool {
	if op != "<=" && op != "<" && op != ">=" && op != ">" && op != "=" {
		return false
	}
	snapLen := len(b.constraints)
	snapAux := b.auxCounter
	l, okL := b.linearizeExpr(lExpr, useEmits)
	r, okR := b.linearizeExpr(rExpr, useEmits)
	if !okL || !okR {
		b.constraints = b.constraints[:snapLen]
		b.auxCounter = snapAux
		return false
	}
	switch op {
	case "<=":
		c, ok := linLeConstraint(l, r, 0, label)
		if !ok {
			b.constraints = b.constraints[:snapLen]
			b.auxCounter = snapAux
			return false
		}
		b.constraints = append(b.constraints, c)
	case "<":
		c, ok := linLeConstraint(l, r, -1, label)
		if !ok {
			b.constraints = b.constraints[:snapLen]
			b.auxCounter = snapAux
			return false
		}
		b.constraints = append(b.constraints, c)
	case ">=":
		c, ok := linLeConstraint(r, l, 0, label)
		if !ok {
			b.constraints = b.constraints[:snapLen]
			b.auxCounter = snapAux
			return false
		}
		b.constraints = append(b.constraints, c)
	case ">":
		c, ok := linLeConstraint(r, l, -1, label)
		if !ok {
			b.constraints = b.constraints[:snapLen]
			b.auxCounter = snapAux
			return false
		}
		b.constraints = append(b.constraints, c)
	case "=":
		c1, ok1 := linLeConstraint(l, r, 0, label+":le")
		c2, ok2 := linLeConstraint(r, l, 0, label+":ge")
		if !ok1 || !ok2 {
			b.constraints = b.constraints[:snapLen]
			b.auxCounter = snapAux
			return false
		}
		b.constraints = append(b.constraints, c1, c2)
	}
	return true
}

// addPremiseBool soundly extracts conjunctive linear constraints from a premise;
// nonlinear or disjunctive clauses are safely skipped (only relaxes premises, never introduces spurious contradictions).
func (b *linBuilder) addPremiseBool(e *Expr, negated bool, label string, useEmits bool) {
	if e == nil {
		return
	}
	if e.Kind == ExprBool {
		val := e.Bool
		if negated {
			val = !val
		}
		if !val {
			b.constraints = append(b.constraints, LinearConstraint{
				Label:  label,
				Coeffs: map[string]int64{},
				RHS:    -1,
			})
		}
		return
	}
	if e.Kind != ExprCall {
		return
	}
	switch e.Op {
	case "not":
		if len(e.Args) == 1 {
			b.addPremiseBool(e.Args[0], !negated, label, useEmits)
		}
	case "and":
		if !negated {
			for _, arg := range e.Args {
				b.addPremiseBool(arg, false, label, useEmits)
			}
		}
	case "or":
		if negated {
			for _, arg := range e.Args {
				b.addPremiseBool(arg, true, label, useEmits)
			}
		}
	case "implies":
		if negated && len(e.Args) == 2 {
			b.addPremiseBool(e.Args[0], false, label, useEmits)
			b.addPremiseBool(e.Args[1], true, label, useEmits)
		}
	case "<=", "<", ">=", ">", "=", "!=":
		if len(e.Args) != 2 {
			return
		}
		op := e.Op
		if negated {
			op = negateCmpOp(op)
		}
		b.addLinearComparison(op, e.Args[0], e.Args[1], label, useEmits)
	}
}

// buildNegatedGoalBranches expands !goal into DNF branches (each branch gets its own linBuilder copy).
// To preserve soundness, returns (nil, false) if any disjunctive branch cannot be represented exactly as linear constraints.
func buildNegatedGoalBranches(base *linBuilder, goal *Expr, label string, useEmits bool) ([]*linBuilder, bool) {
	if goal == nil {
		return nil, false
	}
	if goal.Kind == ExprBool {
		if goal.Bool {
			// !true == false (immediate contradiction)
			nb := base.clone()
			nb.constraints = append(nb.constraints, LinearConstraint{
				Label:  label,
				Coeffs: map[string]int64{},
				RHS:    -1,
			})
			return []*linBuilder{nb}, true
		}
		// !false == true (adds no contradictory constraint)
		return []*linBuilder{base.clone()}, true
	}
	if goal.Kind != ExprCall {
		return nil, false
	}
	switch goal.Op {
	case "not":
		if len(goal.Args) != 1 {
			return nil, false
		}
		// !(not g) == g: only pure conjunctive linear goals are supported
		return buildPositiveGoalBranches(base, goal.Args[0], label, useEmits)
	case "and":
		// ¬(g1 ∧ g2 ∧ ...) == (¬g1) ∨ (¬g2) ∨ ...
		if len(goal.Args) == 0 {
			return nil, false
		}
		var all []*linBuilder
		for _, arg := range goal.Args {
			sub, ok := buildNegatedGoalBranches(base, arg, label, useEmits)
			if !ok {
				return nil, false
			}
			all = append(all, sub...)
		}
		return all, true
	case "implies":
		// ¬(p => q) == p ∧ ¬q
		if len(goal.Args) != 2 {
			return nil, false
		}
		withPrem := base.clone()
		withPrem.addPremiseBool(goal.Args[0], false, label+":premise", useEmits)
		return buildNegatedGoalBranches(withPrem, goal.Args[1], label, useEmits)
	case "<=", "<", ">=", ">", "!=":
		if len(goal.Args) != 2 {
			return nil, false
		}
		nb := base.clone()
		if !nb.addLinearComparison(negateCmpOp(goal.Op), goal.Args[0], goal.Args[1], label, useEmits) {
			return nil, false
		}
		return []*linBuilder{nb}, true
	case "=":
		// ¬(l = r) == (l < r) ∨ (l > r)
		if len(goal.Args) != 2 {
			return nil, false
		}
		bLt := base.clone()
		bGt := base.clone()
		if !bLt.addLinearComparison("<", goal.Args[0], goal.Args[1], label+":lt", useEmits) ||
			!bGt.addLinearComparison(">", goal.Args[0], goal.Args[1], label+":gt", useEmits) {
			return nil, false
		}
		return []*linBuilder{bLt, bGt}, true
	case "or":
		// ¬(g1 ∨ g2 ∨ ...) == (¬g1) ∧ (¬g2) ∧ ...
		if len(goal.Args) == 0 {
			return nil, false
		}
		cur := []*linBuilder{base.clone()}
		for _, arg := range goal.Args {
			var next []*linBuilder
			for _, st := range cur {
				sub, ok := buildNegatedGoalBranches(st, arg, label, useEmits)
				if !ok {
					return nil, false
				}
				next = append(next, sub...)
			}
			cur = next
		}
		return cur, true
	}
	return nil, false
}

func buildPositiveGoalBranches(base *linBuilder, expr *Expr, label string, useEmits bool) ([]*linBuilder, bool) {
	if expr == nil {
		return nil, false
	}
	if expr.Kind == ExprBool {
		if !expr.Bool {
			nb := base.clone()
			nb.constraints = append(nb.constraints, LinearConstraint{
				Label:  label,
				Coeffs: map[string]int64{},
				RHS:    -1,
			})
			return []*linBuilder{nb}, true
		}
		return []*linBuilder{base.clone()}, true
	}
	if expr.Kind != ExprCall {
		return nil, false
	}
	switch expr.Op {
	case "not":
		if len(expr.Args) != 1 {
			return nil, false
		}
		return buildNegatedGoalBranches(base, expr.Args[0], label, useEmits)
	case "<=", "<", ">=", ">", "=":
		if len(expr.Args) != 2 {
			return nil, false
		}
		nb := base.clone()
		if !nb.addLinearComparison(expr.Op, expr.Args[0], expr.Args[1], label, useEmits) {
			return nil, false
		}
		return []*linBuilder{nb}, true
	case "!=":
		if len(expr.Args) != 2 {
			return nil, false
		}
		bLt := base.clone()
		bGt := base.clone()
		if !bLt.addLinearComparison("<", expr.Args[0], expr.Args[1], label+":lt", useEmits) ||
			!bGt.addLinearComparison(">", expr.Args[0], expr.Args[1], label+":gt", useEmits) {
			return nil, false
		}
		return []*linBuilder{bLt, bGt}, true
	case "and":
		cur := []*linBuilder{base.clone()}
		for _, arg := range expr.Args {
			var next []*linBuilder
			for _, st := range cur {
				sub, ok := buildPositiveGoalBranches(st, arg, label, useEmits)
				if !ok {
					return nil, false
				}
				next = append(next, sub...)
			}
			cur = next
		}
		return cur, true
	case "or":
		var all []*linBuilder
		for _, arg := range expr.Args {
			sub, ok := buildPositiveGoalBranches(base, arg, label, useEmits)
			if !ok {
				return nil, false
			}
			all = append(all, sub...)
		}
		return all, true
	}
	return nil, false
}

// ExtractUnitFarkasProofs extracts linear constraints from a rule / memory / transform unit
// and attempts to synthesize zero-Z3-trust Farkas lemma algebraic UNSAT proofs for:
//   - rule_contradiction (contradictory rule / memory invariants)
//   - output_within_bounds:<field> (transform output bound safety)
//   - postcondition_proven:<code> (transform ensures postconditions)
//   - epistemic_promotion_proven:quorum (subjective-logic quorum promotion gate)
func ExtractUnitFarkasProofs(ast ProgramAst, unitName string) []FarkasProof {
	return reproveUnit(ast, unitName).farkas
}

// unitClaims holds the result of re-proving a unit independently without Z3.
type unitClaims struct {
	farkas []FarkasProof   // proofs written into the certificate
	names  []string        // properties the unit must satisfy, in order of appearance
	proven map[string]bool // true only when every obligation under this name is proven
}

func (c *unitClaims) add(name string, proven bool) {
	before, seen := c.proven[name]
	if !seen {
		c.names = append(c.names, name)
	}
	c.proven[name] = proven && (before || !seen)
}

// leaveToRuntime records bounds deferred to runtime checks: cannot be claimed as proven, but (like check --strict) is not a missing obligation.
func (c *unitClaims) leaveToRuntime(name string) { c.proven[name] = false }

func (c *unitClaims) unproven() []string {
	return slices.DeleteFunc(slices.Clone(c.names), func(name string) bool { return c.proven[name] })
}

// reproveUnit proves each obligation of a unit. Non-linearizable obligations are still listed and marked unproven:
// a certificate's claimed property may only be trusted when proven[name] is true (R8 / CRYPTO-5).
func reproveUnit(ast ProgramAst, unitName string) unitClaims {
	claims := unitClaims{proven: map[string]bool{}}
	var u *verifiableUnit
	for _, r := range ast.Rules {
		if r.Name == unitName {
			u = &verifiableUnit{
				unit:        r.Name,
				kind:        "rule",
				span:        r.Span,
				inputs:      r.Resolved,
				requires:    r.Requires,
				promotions:  r.Promotions,
				indexBounds: r.IndexBounds,

				scaleMulOverflows: r.ScaleMulOverflows,
			}
			break
		}
	}
	if u == nil {
		for _, m := range ast.Memories {
			if m.Name == unitName {
				u = &verifiableUnit{
					unit:        m.Name,
					kind:        "memory",
					span:        m.Span,
					inputs:      m.Resolved,
					requires:    m.Invariants,
					promotions:  m.Promotions,
					indexBounds: m.IndexBounds,

					scaleMulOverflows: m.ScaleMulOverflows,
				}
				break
			}
		}
	}
	if u == nil {
		for _, t := range ast.Transforms {
			if t.Name == unitName {
				u = &verifiableUnit{
					unit:        t.Name,
					kind:        "transform",
					span:        t.Span,
					inputs:      t.ResolvedInputs,
					requires:    t.Requires,
					outputs:     t.ResolvedOutputs,
					emits:       t.Emits,
					ensures:     t.Ensures,
					promotions:  t.Promotions,
					indexBounds: t.IndexBounds,

					scaleMulOverflows: t.ScaleMulOverflows,
				}
				break
			}
		}
	}
	if u == nil {
		return claims
	}

	// assuming returns type bounds plus the first n require constraints
	assuming := func(n int) *linBuilder {
		b := newLinBuilder()
		for _, f := range u.inputs {
			b.addDomain(structuredUserKey(f.Name), f.Ty)
		}
		for _, req := range u.requires[:n] {
			label := `require "` + req.Code + `"`
			if u.kind == "memory" {
				label = `invariant "` + req.Code + `"`
			}
			b.addPremiseBool(req.Expr, false, label, false)
		}
		return b
	}
	base := assuming(len(u.requires))

	// 1. Check whether unit preconditions are self-contradictory (rule_contradiction)
	if fp, ok := ExtractFarkasProof("rule_contradiction", base.constraints); ok {
		claims.farkas = []FarkasProof{pruneZeroMultipliers(fp)}
		claims.add("all_requires_satisfiable", false)
		return claims
	}

	names := map[string]bool{}
	for _, f := range u.inputs {
		names[f.Name] = true
	}

	// 2. Transform: linearize all emit bindings and prove output_within_bounds:<field> and postcondition_proven:<code>
	if u.kind == "transform" {
		for _, em := range u.emits {
			base.emitExprs[em.Field] = em.Expr
			snapLen := len(base.constraints)
			snapAux := base.auxCounter
			if le, ok := base.linearizeExpr(em.Expr, false); ok {
				base.emitMap[em.Field] = le
			} else {
				base.constraints = base.constraints[:snapLen]
				base.auxCounter = snapAux
			}
		}

		for _, o := range u.outputs {
			base.sharedNames[o.Name] = names[o.Name]
		}

		// 2a. output_within_bounds:<field> (must prove both emit < min and emit > max are UNSAT)
		for _, o := range u.outputs {
			proven := false
			if o.Ty.Kind == TyInt || o.Ty.Kind == TyDecimal || o.Ty.Kind == TyDate {
				minVal, maxVal := o.Ty.Min, o.Ty.Max
				if o.Ty.Kind == TyDate {
					minVal, maxVal = dayMin, dayMax
				}
				if emitLin, ok := base.emitMap[o.Name]; ok {
					// Lower-bound violation: emit < minVal <=> emit - minVal <= -1
					cLo, okLo := linLeConstraint(emitLin, linConst(minVal), -1, fmt.Sprintf("negated_goal: %s < %d", o.Name, minVal))
					// Upper-bound violation: emit > maxVal <=> maxVal - emit <= -1
					cHi, okHi := linLeConstraint(linConst(maxVal), emitLin, -1, fmt.Sprintf("negated_goal: %s > %d", o.Name, maxVal))
					if okLo && okHi {
						fpLo, provenLo := base.proveUnsat("output_within_bounds:"+o.Name+":lower", append(cloneLinearConstraints(base.constraints), cLo))
						fpHi, provenHi := base.proveUnsat("output_within_bounds:"+o.Name+":upper", append(cloneLinearConstraints(base.constraints), cHi))
						if proven = provenLo && provenHi; proven {
							claims.farkas = append(claims.farkas, pruneZeroMultipliers(fpLo), pruneZeroMultipliers(fpHi))
						}
					}
				}
				proven = proven || base.provesRange(base.emitExprs[o.Name], minVal, maxVal, false)
			}
			if proven {
				claims.add("output_within_bounds:"+o.Name, true)
				continue
			}
			checked, leftToRuntime := emitRangeFields(o, base.emitExprs[o.Name])
			for _, field := range checked {
				claims.add("output_within_bounds:"+field, false)
			}
			for _, field := range leftToRuntime {
				claims.leaveToRuntime("output_within_bounds:" + field)
			}
		}

		// 2b. postcondition_proven:<code> (dom && req && !ensures is UNSAT)
		for _, ens := range u.ensures {
			branches, ok := buildNegatedGoalBranches(base, ens.Expr, fmt.Sprintf(`negated_ensures "%s"`, ens.Code), true)
			if !ok || len(branches) == 0 {
				claims.add("postcondition_proven:"+ens.Code, false)
				continue
			}
			branchProofs := make([]FarkasProof, 0, len(branches))
			allProven := true
			for idx, br := range branches {
				thm := "postcondition_proven:" + ens.Code
				if len(branches) > 1 {
					thm = fmt.Sprintf("postcondition_proven:%s:branch_%d", ens.Code, idx)
				}
				fp, ok := br.proveUnsat(thm, br.constraints)
				if !ok {
					allProven = false
					break
				}
				branchProofs = append(branchProofs, pruneZeroMultipliers(fp))
			}
			if allProven {
				claims.farkas = append(claims.farkas, branchProofs...)
			}
			claims.add("postcondition_proven:"+ens.Code, allProven)
		}
	}

	// 3. epistemic_promotion_proven:quorum (and verified)
	seenQuorum := map[string]bool{}
	quorumCount := 0
	verifiedCount := 0
	for _, p := range u.promotions {
		name := "epistemic_promotion_proven:" + p.Kind
		inEnsures := p.Scope == "ensures"
		if p.Kind == "quorum" && p.OpExpr != nil {
			bProm := base.clone()
			bExpr, okB := bProm.linearizeOpinionComp(p.OpExpr, "b", inEnsures)
			uExpr, okU := bProm.linearizeOpinionComp(p.OpExpr, "u", inEnsures)
			if !okB || !okU {
				claims.add(name, false)
				continue
			}
			// Avoid duplicate proofs when the same promote_quorum appears multiple times in one transform
			opPath, _ := bProm.linearPath(p.OpExpr, inEnsures)
			dedupKey := fmt.Sprintf("%s|%d|%d", opPath, p.MinBelief, p.MaxUncertainty)
			if opPath != "" && seenQuorum[dedupKey] {
				continue
			}

			cBeliefViol, okBV := linLeConstraint(bExpr, linConst(p.MinBelief), -1, fmt.Sprintf("negated_goal: belief < %d", p.MinBelief))
			cUncViol, okUV := linLeConstraint(linConst(p.MaxUncertainty), uExpr, -1, fmt.Sprintf("negated_goal: uncertainty > %d", p.MaxUncertainty))
			if !okBV || !okUV {
				claims.add(name, false)
				continue
			}

			quorumCount++
			prefix := "epistemic_promotion_proven:quorum"
			if quorumCount > 1 {
				prefix = fmt.Sprintf("epistemic_promotion_proven:quorum#%d", quorumCount)
			}

			fpB, provenB := bProm.proveUnsat(prefix+":belief", append(cloneLinearConstraints(bProm.constraints), cBeliefViol))
			fpU, provenU := bProm.proveUnsat(prefix+":uncertainty", append(cloneLinearConstraints(bProm.constraints), cUncViol))
			if provenB && provenU {
				if opPath != "" {
					seenQuorum[dedupKey] = true
				}
				claims.farkas = append(claims.farkas, pruneZeroMultipliers(fpB), pruneZeroMultipliers(fpU))
			} else {
				quorumCount--
			}
			claims.add(name, provenB && provenU)
		} else if p.Kind == "verified" && p.GuardExpr != nil {
			// No need to re-prove when the condition is literally in require; names in postconditions may be outputs so skip there
			required := !inEnsures && impliedByRequires(u.requires, p.GuardExpr)
			branches, ok := buildNegatedGoalBranches(base, p.GuardExpr, "negated_promote_verified", inEnsures)
			if !ok || len(branches) == 0 {
				claims.add(name, required)
				continue
			}
			verifiedCount++
			prefix := "epistemic_promotion_proven:verified"
			if verifiedCount > 1 {
				prefix = fmt.Sprintf("epistemic_promotion_proven:verified#%d", verifiedCount)
			}
			branchProofs := make([]FarkasProof, 0, len(branches))
			allProven := true
			for idx, br := range branches {
				thm := prefix
				if len(branches) > 1 {
					thm = fmt.Sprintf("%s:branch_%d", prefix, idx)
				}
				fp, ok := br.proveUnsat(thm, br.constraints)
				if !ok {
					allProven = false
					break
				}
				branchProofs = append(branchProofs, pruneZeroMultipliers(fp))
			}
			if allProven {
				claims.farkas = append(claims.farkas, branchProofs...)
			} else {
				verifiedCount--
			}
			claims.add(name, allProven || required)
		} else {
			claims.add(name, false)
		}
	}

	// 4. index_in_bounds and no_int64_overflow. at returns the constraints available at an expression's position
	// and a predicate checking whether an expression only uses inputs and outputs;
	// quantifier loop variables are excluded because nested loops may reuse the same name.
	at := func(scope string, requireIdx int, guards []PathGuard) (*linBuilder, func(*Expr) bool) {
		b, visible := base.clone(), maps.Clone(names)
		switch scope {
		case "require":
			b = assuming(max(requireIdx, 0)) // may only rely on preceding requires
		case "ensures":
			for _, o := range u.outputs {
				visible[o.Name] = true
			}
		}
		known := func(e *Expr) bool { return exprFreeVarsDefined(e, visible) }
		for _, g := range guards {
			if known(g.Expr) {
				b.addPremiseBool(g.Expr, g.Negated, "path_guard", scope == "ensures")
			}
		}
		return b, known
	}
	for _, ib := range u.indexBounds {
		b, known := at(ib.Scope, ib.RequireIdx, ib.PathGuards)
		claims.add("index_in_bounds", known(ib.VecExpr) && known(ib.IdxExpr) && b.provesIndex(ib.VecExpr, ib.IdxExpr, ib.Scope == "ensures"))
	}
	for _, ob := range u.scaleMulOverflows {
		b, known := at(ob.Scope, ob.RequireIdx, ob.PathGuards)
		claims.add("no_int64_overflow", known(ob.Expr) && b.provesRange(ob.Expr, math.MinInt64+1, math.MaxInt64-1, ob.Scope == "ensures"))
	}

	return claims
}

// emitRangeFields lists output fields whose types do not statically guarantee bounds: checked are verified by Z3, leftToRuntime are deferred to runtime.
func emitRangeFields(o ResolvedField, emit *Expr) (checked, leftToRuntime []string) {
	var checks []oobCheck
	var labels []string
	collectEmitRangeChecks(o.Name, emit, o.Ty, newNamespacedSmtCtx(newSmtConsensusTable()), nil, &checks, &labels, map[string]bool{}, true, true)
	for _, c := range checks {
		checked = append(checked, c.field)
	}
	for _, label := range labels {
		leftToRuntime = append(leftToRuntime, strings.TrimPrefix(label, "runtime_enforced:emit:"))
	}
	return checked, leftToRuntime
}

// impliedByRequires reports whether every conjunct of goal appears verbatim in some require clause.
func impliedByRequires(requires []RequireClause, goal *Expr) bool {
	required := map[string]bool{}
	for _, req := range requires {
		for _, part := range andParts(req.Expr) {
			required[FormatExprSExpr(part)] = true
		}
	}
	return !slices.ContainsFunc(andParts(goal), func(part *Expr) bool { return !required[FormatExprSExpr(part)] })
}

func andParts(e *Expr) []*Expr {
	if e == nil || e.Kind != ExprCall || e.Op != "and" {
		return []*Expr{e}
	}
	var parts []*Expr
	for _, arg := range e.Args {
		parts = append(parts, andParts(arg)...)
	}
	return parts
}

func gcdInt64(a, b int64) int64 {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	if a == 0 {
		return 1
	}
	return a
}

func canonicalLinearConstraintKey(c LinearConstraint) string {
	g := int64(0)
	keys := make([]string, 0, len(c.Coeffs))
	for k, v := range c.Coeffs {
		if v == 0 {
			continue
		}
		keys = append(keys, k)
		if g == 0 {
			g = v
			if g < 0 {
				g = -g
			}
		} else {
			g = gcdInt64(g, v)
		}
	}
	if c.RHS != 0 {
		if g == 0 {
			g = c.RHS
			if g < 0 {
				g = -g
			}
		} else {
			g = gcdInt64(g, c.RHS)
		}
	}
	if g <= 0 {
		g = 1
	}
	sort.Strings(keys)
	var sb strings.Builder
	for i, k := range keys {
		if i > 0 {
			sb.WriteByte(';')
		}
		fmt.Fprintf(&sb, "%s=%d", k, c.Coeffs[k]/g)
	}
	fmt.Fprintf(&sb, "|<=%d", c.RHS/g)
	return sb.String()
}

// addAstUnitConstraints extracts only positive premise constraints and type bounds from a unit (R8 / CRYPTO-4: never add both P and !P to prevent universal contradiction forgery).
func addAstUnitConstraints(lb *linBuilder, ast ProgramAst, unitFilter map[string]bool) {
	for _, r := range ast.Rules {
		if unitFilter != nil && !unitFilter[r.Name] {
			continue
		}
		for _, rf := range r.Resolved {
			lb.addDomain(structuredUserKey(rf.Name), rf.Ty)
		}
		for _, req := range r.Requires {
			lb.addPremiseBool(req.Expr, false, req.Code, false)
		}
	}
	for _, m := range ast.Memories {
		if unitFilter != nil && !unitFilter[m.Name] {
			continue
		}
		for _, rf := range m.Resolved {
			lb.addDomain(structuredUserKey(rf.Name), rf.Ty)
		}
		for _, inv := range m.Invariants {
			lb.addPremiseBool(inv.Expr, false, inv.Code, false)
		}
	}
}

// GenerateFarkasRefutation combines only local public rule/memory constraints with a verified peer ResidualPacket
// to synthesize a zero-Z3-trust Farkas dual infeasibility proof (used by `alang a2a refute`, never incorporating private rules or known values) (R8).
func GenerateFarkasRefutation(specSrc, unitName string, residual ResidualPacket, baseDir string) (*FarkasProof, error) {
	if err := VerifyResidualPacketIntegrity(residual); err != nil {
		return nil, err
	}
	specAst, err := meParseAndCheckWithBaseDir(specSrc, baseDir)
	if err != nil {
		return nil, fmt.Errorf("spec source error: %w", err)
	}
	targetUnit, ok := meFindUnit(specAst, unitName)
	if !ok {
		return nil, fmt.Errorf("unit %q not found in spec source", unitName)
	}

	lb := newLinBuilder()
	addAstUnitConstraints(lb, specAst, map[string]bool{targetUnit.name: true})

	resSrc := strings.TrimSpace(residual.ResidualAlang)
	if resSrc == "" {
		resSrc = strings.TrimSpace(residual.ResidualAlir)
	}
	if resSrc != "" {
		resAst, rErr := meParseAndCheck(resSrc)
		if rErr != nil {
			return nil, fmt.Errorf("residual source error: %w", rErr)
		}
		addAstUnitConstraints(lb, resAst, nil)
	} else if residual.UnsatImmediately {
		lb.constraints = append(lb.constraints, LinearConstraint{
			Label:  "residual_unsat:" + residual.ViolatedCode,
			Coeffs: map[string]int64{},
			RHS:    -1,
		})
	}

	fp, found := ExtractFarkasProof("a2a_refutation:"+targetUnit.name, lb.constraints)
	if !found || fp == nil {
		return nil, fmt.Errorf("E_FARKAS_NOT_INFEASIBLE: public unit %q combined with peer residual is linearly feasible (or non-linear); no Farkas refutation exists", targetUnit.name)
	}
	pruned := pruneZeroMultipliers(fp)
	if err := VerifyFarkasProof(pruned); err != nil {
		return nil, err
	}
	return &pruned, nil
}

// ValidateFarkasConstraintsAgainstStep verifies that every active constraint in a Farkas proof originates from
// step-bound rule/memory clauses, type bounds, ResidualPacket, or signed payload, preventing forged inequalities
// using real variable names or fake proofs on unconstrained steps (V9b / R8).
func ValidateFarkasConstraintsAgainstStep(
	ast ProgramAst,
	step ProtoNode,
	hasStep bool,
	residual *ResidualPacket,
	payloadInts map[string]int64,
	fp FarkasProof,
) error {
	// R8 / CRYPTO-4: strictly reject Farkas proofs submitted on protocol steps with no bound requires_rule/requires_memory
	if hasStep && len(step.RequiresRules) == 0 {
		return farkasErr("protocol step %q has no requires_rule or requires_memory to ground a Farkas proof", step.ID)
	}
	if !hasStep && residual == nil {
		return farkasErr("Farkas proof requires step requires_rule/requires_memory or a verified ResidualPacket")
	}

	lb := newLinBuilder()
	want := make(map[string]bool, len(step.RequiresRules))
	if hasStep && len(step.RequiresRules) > 0 {
		for _, rn := range step.RequiresRules {
			want[rn] = true
		}
		addAstUnitConstraints(lb, ast, want)
	}
	if residual != nil {
		if err := VerifyResidualPacketIntegrity(*residual); err != nil {
			return farkasErr("residual integrity check failed: %v", err)
		}
		resSrc := strings.TrimSpace(residual.ResidualAlang)
		if resSrc == "" && strings.TrimSpace(residual.ResidualAlir) != "" {
			resSrc = residual.ResidualAlir
		}
		if resSrc != "" {
			resComp := Compile(resSrc, CompileOptions{Z3: false, Strict: false})
			if !resComp.Ok {
				return farkasErr("residual source failed compilation")
			}
			addAstUnitConstraints(lb, resComp.Ast, nil)
		}
	}
	if hasStep && step.ResolvedPayload != nil && len(payloadInts) > 0 {
		lb.addDomain(structuredUserKey("payload"), *step.ResolvedPayload)
	}
	for k, v := range payloadInts {
		lb.addBound(structuredUserKey(k), v, v)
		if hasStep && step.ResolvedPayload != nil && step.ResolvedPayload.Kind == TyRecord {
			lb.addBound(structuredFieldKey(structuredUserKey("payload"), k), v, v)
			// Also bind signed payload fields matching record fields of step-bound rules/memories
			for _, rn := range step.RequiresRules {
				_, resolved, found := requiredUnitInputs(ast, rn)
				if !found {
					continue
				}
				for _, rf := range resolved {
					if rf.Ty.Kind == TyRecord {
						for _, sub := range rf.Ty.Fields {
							if sub.Name == k {
								lb.addBound(structuredFieldKey(structuredUserKey(rf.Name), k), v, v)
							}
						}
					}
				}
			}
		}
	}

	allowed := make(map[string]bool, len(lb.constraints))
	for _, c := range lb.constraints {
		allowed[canonicalLinearConstraintKey(c)] = true
	}

	for i, c := range fp.Constraints {
		if i < len(fp.Multipliers) && strings.TrimSpace(fp.Multipliers[i]) == "0" {
			continue
		}
		key := canonicalLinearConstraintKey(c)
		if !allowed[key] {
			return farkasErr("constraint #%d (%s) is not derived from step rules, type bounds, residual, or payload", i, c.Label)
		}
	}
	return nil
}

// ValidateFarkasProofAgainstAst verifies that a Farkas proof in a ProofCertificate actually derives from
// the specified AST unit's linear constraints and negated goal, preventing attackers from substituting
// an unrelated self-contradictory toy inequality system.
func ValidateFarkasProofAgainstAst(ast ProgramAst, unitName string, fp FarkasProof) error {
	expectedProofs := ExtractUnitFarkasProofs(ast, unitName)
	if len(expectedProofs) == 0 {
		return farkasErr("unit %q has no linearizable Farkas proof obligations in AST", unitName)
	}
	var matched []FarkasProof
	for _, ep := range expectedProofs {
		if ep.Theorem == fp.Theorem {
			matched = append(matched, ep)
		}
	}
	if len(matched) == 0 {
		return farkasErr("farkas theorem %q does not match any obligation of AST unit %q", fp.Theorem, unitName)
	}
	for _, ep := range matched {
		allowed := make(map[string]bool, len(ep.Constraints))
		for _, c := range ep.Constraints {
			allowed[canonicalLinearConstraintKey(c)] = true
		}
		allAllowed := true
		for i, c := range fp.Constraints {
			if i < len(fp.Multipliers) && strings.TrimSpace(fp.Multipliers[i]) == "0" {
				continue
			}
			if !allowed[canonicalLinearConstraintKey(c)] {
				allAllowed = false
				break
			}
		}
		if allAllowed {
			return nil
		}
	}
	return farkasErr("farkas constraints for theorem %q do not match AST unit %q obligations", fp.Theorem, unitName)
}
