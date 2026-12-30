package alang

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

type dEdge struct {
	from  string
	to    string
	w     *big.Int
	label string
	code  string
}

type dTerm struct {
	node string
	off  *big.Int
}

type verifiableUnit struct {
	unit              string
	kind              string
	span              Span
	sourceFile        string
	inputs            []ResolvedField
	requires          []RequireClause
	outputs           []ResolvedField
	emits             []EmitClause
	ensures           []RequireClause
	promotions        []PromotionObligation
	indexBounds       []IndexBoundObligation
	scaleMulOverflows []ScaleMulOverflowObligation
}

// Test-injectable Z3 solver hook (defaults to defaultZ3Pool in production).
var (
	ruleZ3Available = func() bool { return defaultZ3Pool.Available() }
	ruleZ3Query     = func(script string) (string, bool, error) { return defaultZ3Pool.query(script, false) }
)

const (
	dZero = "ZERO"
	// 0001-01-01 to 9999-12-31, days relative to 2000-01-01. Must match the dates accepted at runtime:
	// if the proof range were narrower, removing out-of-range date constraints would be treated as equivalent.
	dayMin       = int64(-730119)
	dayMax       = int64(2921939)
	maxVecUnroll = int64(32)
	maxSmtDepth  = 256
	smtMaxChar   = 0x2FFFF      // Maximum character representable in SMT-LIB strings
	epoch2000Off = int64(10957) // Days from 1970-01-01 to 2000-01-01
)

func isLeapYear(y int64) bool {
	return (y%4 == 0 && y%100 != 0) || y%400 == 0
}

func daysInMonth(y, m int64) int64 {
	switch m {
	case 1, 3, 5, 7, 8, 10, 12:
		return 31
	case 4, 6, 9, 11:
		return 30
	case 2:
		if isLeapYear(y) {
			return 29
		}
		return 28
	default:
		return 0
	}
}

// daysFromCivil uses Howard Hinnant's pure-integer algorithm to compute exact days since 1970-01-01 (no 290-year time.Duration overflow).
func daysFromCivil(y, m, d int64) int64 {
	if m <= 2 {
		y--
	}
	era := y / 400
	if y < 0 && y%400 != 0 {
		era--
	}
	yoe := y - era*400 // [0, 399]
	var mp int64
	if m > 2 {
		mp = m - 3
	} else {
		mp = m + 9
	}
	doy := (153*mp+2)/5 + d - 1 // [0, 365]
	doe := yoe*365 + yoe/4 - yoe/100 + doy
	return era*146097 + doe - 719468
}

// civilFromDays is the pure-integer inverse of daysFromCivil, restoring (year, month, day) from days since 1970-01-01.
func civilFromDays(z int64) (int64, int64, int64) {
	z += 719468
	era := z / 146097
	if z < 0 && z%146097 != 0 {
		era--
	}
	doe := z - era*146097
	yoe := (doe - doe/1460 + doe/36524 - doe/146096) / 365
	y := yoe + era*400
	doy := doe - (365*yoe + yoe/4 - yoe/100)
	mp := (5*doy + 2) / 153
	d := doy - (153*mp+2)/5 + 1
	var m int64
	if mp < 10 {
		m = mp + 3
	} else {
		m = mp - 9
	}
	if m <= 2 {
		y++
	}
	return y, m, d
}

// ParseIsoDateDays strictly validates a YYYY-MM-DD civil date (year 0001..9999 and valid month/day) and returns exact integer days relative to 2000-01-01.
func ParseIsoDateDays(iso string) (int64, bool) {
	if len(iso) != 10 || iso[4] != '-' || iso[7] != '-' {
		return 0, false
	}
	for i := 0; i < 10; i++ {
		if i == 4 || i == 7 {
			continue
		}
		if iso[i] < '0' || iso[i] > '9' {
			return 0, false
		}
	}
	y, errY := strconv.ParseInt(iso[0:4], 10, 64)
	m, errM := strconv.ParseInt(iso[5:7], 10, 64)
	d, errD := strconv.ParseInt(iso[8:10], 10, 64)
	if errY != nil || errM != nil || errD != nil {
		return 0, false
	}
	if y < 1 || y > 9999 || m < 1 || m > 12 {
		return 0, false
	}
	if d < 1 || d > daysInMonth(y, m) {
		return 0, false
	}
	return daysFromCivil(y, m, d) - epoch2000Off, true
}

func IsoToDay(iso string) int64 {
	days, ok := ParseIsoDateDays(iso)
	if !ok {
		return 0
	}
	return days
}

func DayToIso(day int64) string {
	if day < dayMin {
		day = dayMin
	} else if day > dayMax {
		day = dayMax
	}
	y, m, d := civilFromDays(day + epoch2000Off)
	return fmt.Sprintf("%04d-%02d-%02d", y, m, d)
}

// ---------- Difference constraints (Bellman-Ford, using big.Int throughout to prevent MinInt64/large-number overflow false negative cycles) ----------

func pow10(scale int) int64 {
	p := int64(1)
	for range scale {
		p *= 10
	}
	return p
}

func termOf(e *Expr) (dTerm, bool) {
	return termOfEnv(e, nil)
}

func termOfEnv(e *Expr, letEnv map[string]dTerm) (dTerm, bool) {
	if e == nil {
		return dTerm{}, false
	}
	switch e.Kind {
	case ExprInt:
		return dTerm{node: dZero, off: big.NewInt(e.Int)}, true
	case ExprDec:
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return dTerm{node: dZero, off: big.NewInt(e.Ty.Min)}, true
		}
		return dTerm{}, false
	case ExprVar:
		if letEnv != nil {
			if dt, exists := letEnv[e.Name]; exists {
				if dt.node == "" {
					return dTerm{}, false
				}
				return dTerm{node: dt.node, off: new(big.Int).Set(dt.off)}, true
			}
		}
		if e.Ty == nil {
			return dTerm{}, false
		}
		if e.Ty.Kind == TyInt {
			return dTerm{node: "v:" + e.Name, off: big.NewInt(0)}, true
		}
		if e.Ty.Kind == TyDecimal {
			return dTerm{node: "dcm:" + e.Name, off: big.NewInt(0)}, true
		}
		if e.Ty.Kind == TyDate {
			return dTerm{node: "d:" + e.Name, off: big.NewInt(0)}, true
		}
		return dTerm{}, false
	case ExprCall:
		switch e.Op {
		case "let":
			if len(e.Args) == 2 {
				vt, okV := termOfEnv(e.Args[0], letEnv)
				next := make(map[string]dTerm, len(letEnv)+1)
				for k, v := range letEnv {
					next[k] = v
				}
				if okV {
					next[e.Name] = vt
				} else {
					next[e.Name] = dTerm{node: ""}
				}
				return termOfEnv(e.Args[1], next)
			}
		case "date":
			if e.Args[0].Kind == ExprStr {
				return dTerm{node: dZero, off: big.NewInt(IsoToDay(e.Args[0].Str))}, true
			}
		case "len":
			a := e.Args[0]
			if a.Kind == ExprVar && a.Ty != nil && a.Ty.Kind == TyStr {
				if letEnv == nil {
					return dTerm{node: "len:" + a.Name, off: big.NewInt(0)}, true
				}
				if _, shadowed := letEnv[a.Name]; !shadowed {
					return dTerm{node: "len:" + a.Name, off: big.NewInt(0)}, true
				}
			}
			if a.Kind == ExprStr {
				return dTerm{node: dZero, off: big.NewInt(int64(utf8.RuneCountInString(a.Str)))}, true
			}
		case "+":
			acc := dTerm{node: dZero, off: big.NewInt(0)}
			for _, arg := range e.Args {
				t, ok := termOfEnv(arg, letEnv)
				if !ok {
					return dTerm{}, false
				}
				if t.node == dZero {
					acc.off.Add(acc.off, t.off)
				} else if acc.node == dZero {
					acc.node = t.node
					acc.off.Add(acc.off, t.off)
				} else {
					return dTerm{}, false
				}
			}
			return acc, true
		case "-":
			l, okL := termOfEnv(e.Args[0], letEnv)
			r, okR := termOfEnv(e.Args[1], letEnv)
			if !okL || !okR {
				return dTerm{}, false
			}
			if r.node == dZero {
				return dTerm{node: l.node, off: new(big.Int).Sub(l.off, r.off)}, true
			}
		case "mul_bounded":
			l, okL := termOfEnv(e.Args[0], letEnv)
			r, okR := termOfEnv(e.Args[1], letEnv)
			if okL && okR && l.node == dZero && r.node == dZero {
				return dTerm{node: dZero, off: new(big.Int).Mul(l.off, r.off)}, true
			}
		}
	}
	return dTerm{}, false
}

func dLe(a, b dTerm, k int64, label, code string) dEdge {
	w := new(big.Int).Sub(b.off, a.off)
	if k != 0 {
		w.Add(w, big.NewInt(k))
	}
	return dEdge{from: b.node, to: a.node, w: w, label: label, code: code}
}

func extractDiffEdges(e *Expr, out *[]dEdge, code string) {
	if e.Kind != ExprCall {
		return
	}
	if e.Op == "and" {
		for _, a := range e.Args {
			extractDiffEdges(a, out, code)
		}
		return
	}
	if e.Op != "<=" && e.Op != "<" && e.Op != ">=" && e.Op != ">" && e.Op != "=" {
		return
	}
	l, r := e.Args[0], e.Args[1]
	if l.Ty == nil || r.Ty == nil {
		return
	}
	okInt := l.Ty.Kind == TyInt && r.Ty.Kind == TyInt
	okDate := l.Ty.Kind == TyDate && r.Ty.Kind == TyDate
	okDec := l.Ty.Kind == TyDecimal && r.Ty.Kind == TyDecimal && l.Ty.Scale == r.Ty.Scale
	if !okInt && !okDate && !okDec {
		return
	}
	a, okA := termOf(l)
	b, okB := termOf(r)
	if !okA || !okB {
		return
	}
	label := `require "` + code + `"`
	switch e.Op {
	case "<=":
		*out = append(*out, dLe(a, b, 0, label, code))
	case "<":
		*out = append(*out, dLe(a, b, -1, label, code))
	case ">=":
		*out = append(*out, dLe(b, a, 0, label, code))
	case ">":
		*out = append(*out, dLe(b, a, -1, label, code))
	case "=":
		*out = append(*out, dLe(a, b, 0, label, code), dLe(b, a, 0, label, code))
	}
}

func domainGraph(inputs []ResolvedField) ([]string, []dEdge) {
	nodes := []string{dZero}
	var edges []dEdge
	for _, f := range inputs {
		switch f.Ty.Kind {
		case TyInt:
			n := "v:" + f.Name
			nodes = append(nodes, n)
			edges = append(edges,
				dEdge{from: dZero, to: n, w: big.NewInt(f.Ty.Max), label: fmt.Sprintf("domain %s <= %d", f.Name, f.Ty.Max)},
				dEdge{from: n, to: dZero, w: new(big.Int).Neg(big.NewInt(f.Ty.Min)), label: fmt.Sprintf("domain %s >= %d", f.Name, f.Ty.Min)},
			)
		case TyDecimal:
			n := "dcm:" + f.Name
			div := float64(pow10(f.Ty.Scale))
			nodes = append(nodes, n)
			edges = append(edges,
				dEdge{from: dZero, to: n, w: big.NewInt(f.Ty.Max), label: "domain " + f.Name + " <= " + strconv.FormatFloat(float64(f.Ty.Max)/div, 'f', -1, 64)},
				dEdge{from: n, to: dZero, w: new(big.Int).Neg(big.NewInt(f.Ty.Min)), label: "domain " + f.Name + " >= " + strconv.FormatFloat(float64(f.Ty.Min)/div, 'f', -1, 64)},
			)
		case TyStr:
			n := "len:" + f.Name
			nodes = append(nodes, n)
			edges = append(edges,
				dEdge{from: dZero, to: n, w: big.NewInt(f.Ty.Max), label: fmt.Sprintf("domain len(%s) <= %d", f.Name, f.Ty.Max)},
				dEdge{from: n, to: dZero, w: new(big.Int).Neg(big.NewInt(f.Ty.Min)), label: fmt.Sprintf("domain len(%s) >= %d", f.Name, f.Ty.Min)},
			)
		case TyDate:
			n := "d:" + f.Name
			nodes = append(nodes, n)
			edges = append(edges,
				dEdge{from: dZero, to: n, w: big.NewInt(dayMax), label: "domain " + f.Name + " <= " + DayToIso(dayMax)},
				dEdge{from: n, to: dZero, w: big.NewInt(-dayMin), label: "domain " + f.Name + " >= " + DayToIso(dayMin)},
			)
		}
	}
	return nodes, edges
}

func findNegativeCycle(nodes []string, edges []dEdge) []dEdge {
	dist := make(map[string]*big.Int, len(nodes))
	for _, n := range nodes {
		dist[n] = big.NewInt(0)
	}
	pred := make(map[string]dEdge, len(nodes))
	var last string
	cand := new(big.Int)
	for range len(nodes) {
		last = ""
		for _, e := range edges {
			df := dist[e.from]
			dt := dist[e.to]
			if df == nil || dt == nil || e.w == nil {
				continue
			}
			cand.Add(df, e.w)
			if cand.Cmp(dt) < 0 {
				dist[e.to] = new(big.Int).Set(cand)
				pred[e.to] = e
				last = e.to
			}
		}
		if last == "" {
			return nil
		}
	}
	v := last
	for range len(nodes) {
		v = pred[v].from
	}
	var cycle []dEdge
	cur := v
	for {
		e := pred[cur]
		cycle = append(cycle, e)
		cur = e.from
		if cur == v {
			break
		}
	}
	slices.Reverse(cycle)
	return cycle
}

func cycleInfo(cycle []dEdge) map[string]any {
	seen := map[string]bool{}
	var codes []string
	var desc []string
	total := new(big.Int)
	for _, e := range cycle {
		if e.code != "" && !seen[e.code] {
			seen[e.code] = true
			codes = append(codes, e.code)
		}
		desc = append(desc, fmt.Sprintf("%s  [%s -> %s, w=%s]", e.label, e.from, e.to, e.w.String()))
		total.Add(total, e.w)
	}
	var totalOut any = total.String()
	if total.IsInt64() {
		totalOut = total.Int64()
	}
	return map[string]any{
		"conflicting_requires": codes,
		"constraint_cycle":     desc,
		"total_weight":         totalOut,
	}
}

// ---------- SMT-LIB2 (collision-free namespaces, record / opinion / consensus / vec / scale_mul / decay / ensures / promotion) ----------

func canSmtElemOpt(e *Expr, allowConsensus bool) bool {
	if e == nil {
		return false
	}
	if e.Ty != nil {
		switch e.Ty.Kind {
		case TyVec:
			return canSmtVecOpt(e, allowConsensus)
		case TyRecord:
			return canSmtRecordExprOpt(e, allowConsensus)
		}
	}
	if e.Kind == ExprCall {
		if e.Op == "record_lit" {
			for _, a := range e.Args {
				if !canSmtElemOpt(a, allowConsensus) {
					return false
				}
			}
			return true
		}
		if e.Op == "vec_lit" {
			return canSmtVecOpt(e, allowConsensus)
		}
	}
	return canSmtOpt(e, allowConsensus)
}

func canSmtElem(e *Expr) bool {
	return canSmtElemOpt(e, false)
}

func canSmtRecordExprOpt(e *Expr, allowConsensus bool) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case ExprVar:
		return true
	case ExprCall:
		switch e.Op {
		case "get":
			return canSmtRecordExprOpt(e.Args[0], allowConsensus)
		case "at":
			return canSmtVecOpt(e.Args[0], allowConsensus) && canSmtOpt(e.Args[1], allowConsensus)
		case "record_lit":
			for _, a := range e.Args {
				if !canSmtElemOpt(a, allowConsensus) {
					return false
				}
			}
			return true
		case "if":
			return canSmtOpt(e.Args[0], allowConsensus) && canSmtRecordExprOpt(e.Args[1], allowConsensus) && canSmtRecordExprOpt(e.Args[2], allowConsensus)
		case "let":
			return canSmtElemOpt(e.Args[0], allowConsensus) && canSmtRecordExprOpt(e.Args[1], allowConsensus)
		case "promote_quorum", "promote_verified":
			return canSmtRecordExprOpt(e.Args[0], allowConsensus)
		}
	}
	return false
}

func canSmtRecordExpr(e *Expr) bool {
	return canSmtRecordExprOpt(e, false)
}

func canSmtVecLenOpt(e *Expr, allowConsensus bool) bool {
	if e == nil || e.Ty == nil || e.Ty.Kind != TyVec {
		return false
	}
	switch e.Kind {
	case ExprVar:
		return true
	case ExprCall:
		switch e.Op {
		case "vec_lit":
			return true
		case "get":
			return canSmtRecordExprOpt(e.Args[0], allowConsensus)
		case "at":
			return canSmtVecOpt(e.Args[0], allowConsensus) && canSmtOpt(e.Args[1], allowConsensus)
		case "if":
			return canSmtOpt(e.Args[0], allowConsensus) && canSmtVecLenOpt(e.Args[1], allowConsensus) && canSmtVecLenOpt(e.Args[2], allowConsensus)
		case "let":
			return canSmtElemOpt(e.Args[0], allowConsensus) && canSmtVecLenOpt(e.Args[1], allowConsensus)
		case "promote_quorum", "promote_verified":
			return canSmtVecLenOpt(e.Args[0], allowConsensus)
		}
	}
	return false
}

func canSmtVecLen(e *Expr) bool {
	return canSmtVecLenOpt(e, false)
}

func typeHasLargeVec(ty *RType) bool {
	if ty == nil {
		return false
	}
	switch ty.Kind {
	case TyVec:
		return ty.Max > maxVecUnroll || typeHasLargeVec(ty.Elem)
	case TyRecord:
		for i := range ty.Fields {
			if typeHasLargeVec(&ty.Fields[i].Ty) {
				return true
			}
		}
	}
	return false
}

func canSmtVecOpt(e *Expr, allowConsensus bool) bool {
	if e == nil || e.Ty == nil || e.Ty.Kind != TyVec {
		return false
	}
	if e.Ty.Max > maxVecUnroll {
		if e.Ty.Elem == nil || typeHasLargeVec(e.Ty.Elem) || !canSmtStructType(e.Ty.Elem) {
			return false
		}
	}
	switch e.Kind {
	case ExprVar:
		return true
	case ExprCall:
		switch e.Op {
		case "vec_lit":
			for _, a := range e.Args {
				if !canSmtElemOpt(a, allowConsensus) {
					return false
				}
			}
			return true
		case "get":
			return canSmtRecordExprOpt(e.Args[0], allowConsensus)
		case "at":
			return canSmtVecOpt(e.Args[0], allowConsensus) && canSmtOpt(e.Args[1], allowConsensus)
		case "if":
			return canSmtOpt(e.Args[0], allowConsensus) && canSmtVecOpt(e.Args[1], allowConsensus) && canSmtVecOpt(e.Args[2], allowConsensus)
		case "let":
			return canSmtElemOpt(e.Args[0], allowConsensus) && canSmtVecOpt(e.Args[1], allowConsensus)
		case "promote_quorum", "promote_verified":
			return canSmtVecOpt(e.Args[0], allowConsensus)
		}
	}
	return false
}

func canSmtVec(e *Expr) bool {
	return canSmtVecOpt(e, false)
}

func canSmtStructType(ty *RType) bool {
	if ty == nil {
		return true
	}
	switch ty.Kind {
	case TyVec:
		if ty.Elem == nil {
			return false
		}
		if ty.Max > maxVecUnroll && typeHasLargeVec(ty.Elem) {
			return false
		}
		return canSmtStructType(ty.Elem)
	case TyRecord:
		for _, f := range ty.Fields {
			if !canSmtStructType(&f.Ty) {
				return false
			}
		}
		return true
	default:
		return true
	}
}

func canSmtComparableOpt(e *Expr, allowConsensus bool) bool {
	if e == nil {
		return false
	}
	if e.Ty != nil {
		switch e.Ty.Kind {
		case TyVec:
			return canSmtVecOpt(e, allowConsensus) && canSmtStructType(e.Ty)
		case TyRecord:
			return canSmtRecordExprOpt(e, allowConsensus) && canSmtStructType(e.Ty)
		case TyOpinion:
			return canSmtOpt(e, allowConsensus)
		}
	}
	return canSmtOpt(e, allowConsensus)
}

func canSmtComparable(e *Expr) bool {
	return canSmtComparableOpt(e, false)
}

func canSmtOpt(e *Expr, allowConsensus bool) bool {
	if e == nil {
		return false
	}
	if e.Kind == ExprVar {
		if e.Ty != nil && e.Ty.Kind == TyVec && !canSmtStructType(e.Ty) {
			return false
		}
		return true
	}
	if e.Kind != ExprCall {
		return true
	}
	switch e.Op {
	case "trim", "upper", "lower", "record_lit":
		return false
	case "consensus":
		if !allowConsensus {
			return false
		}
		return canSmtOpt(e.Args[0], allowConsensus) && canSmtOpt(e.Args[1], allowConsensus)
	case "expected_prob":
		// expected_prob = b + floor(u*a/1e6): remains linear QF_LIA only when a is constant
		if e.Args[0].Kind == ExprCall && e.Args[0].Op == "opinion" && e.Args[0].Args[3].Kind == ExprInt {
			return canSmtOpt(e.Args[0], allowConsensus)
		}
		return false
	case "=", "!=", "in":
		for _, a := range e.Args {
			if !canSmtComparableOpt(a, allowConsensus) {
				return false
			}
		}
		return true
	case "len":
		if e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
			return canSmtVecLenOpt(e.Args[0], allowConsensus)
		}
		return canSmtOpt(e.Args[0], allowConsensus)
	case "get":
		return canSmtRecordExprOpt(e.Args[0], allowConsensus)
	case "vec_lit":
		return canSmtVecOpt(e, allowConsensus)
	case "at":
		return canSmtVecOpt(e.Args[0], allowConsensus) && canSmtOpt(e.Args[1], allowConsensus)
	case "vec_sum", "vec_map_sum":
		if !canSmtVecOpt(e.Args[0], allowConsensus) {
			return false
		}
		if e.Args[0].Kind != ExprCall || e.Args[0].Op != "vec_lit" {
			if e.Args[0].Ty != nil && e.Args[0].Ty.Max > maxVecUnroll {
				return false
			}
		}
		return true
	case "forall_vec", "exists_vec":
		return canSmtVecOpt(e.Args[0], allowConsensus) && canSmtOpt(e.Args[1], allowConsensus)
	case "let":
		return canSmtElemOpt(e.Args[0], allowConsensus) && canSmtOpt(e.Args[1], allowConsensus)
	}
	for _, a := range e.Args {
		if !canSmtOpt(a, allowConsensus) {
			return false
		}
	}
	return true
}

func canSmt(e *Expr) bool {
	return canSmtOpt(e, false)
}

func sanitizeSmtComment(s string) string {
	var sb strings.Builder
	sb.Grow(len(s))
	for _, r := range s {
		if r < 0x20 || r == 0x7f || r == '\u2028' || r == '\u2029' {
			sb.WriteByte(' ')
		} else {
			sb.WriteRune(r)
		}
	}
	return sb.String()
}

func smtStr(s string) string {
	if !utf8.ValidString(s) {
		return smtGiveUp("the text is not valid UTF-8")
	}
	var sb strings.Builder
	sb.Grow(len(s) + 2)
	sb.WriteByte('"')
	for _, r := range s {
		switch {
		case r == '"':
			sb.WriteString(`""`)
		case r > smtMaxChar:
			return smtGiveUp(fmt.Sprintf("the text contains U+%X, and Z3 has no character above U+%X", r, smtMaxChar))
		case r == '\\' || r < 0x20 || r >= 0x7f:
			// Backslash: SMT-LIB 2.6 treats \u{...} as an escape, so writing it verbatim would make \u{61} equal "a".
			// Control characters: Ctrl-Z, newline, and NUL would truncate input to the resident Z3 process.
			// Non-ASCII: Z3 treats raw UTF-8 as a byte sequence, counting one 3-byte UTF-8 character as three characters.
			fmt.Fprintf(&sb, `\u{%x}`, r)
		default:
			sb.WriteRune(r)
		}
	}
	sb.WriteByte('"')
	return sb.String()
}

func smtInt(n int64) string {
	if n == math.MinInt64 {
		return "(- 9223372036854775808)"
	}
	if n < 0 {
		return fmt.Sprintf("(- %d)", -n)
	}
	return strconv.FormatInt(n, 10)
}

func smtQuoteSym(raw string) string {
	var sb strings.Builder
	sb.Grow(len(raw) + 2)
	sb.WriteByte('|')
	for _, r := range raw {
		if r == '|' || r == '\\' || r < 0x20 || r == 0x7f {
			sb.WriteByte('_')
		} else {
			sb.WriteRune(r)
		}
	}
	sb.WriteByte('|')
	return sb.String()
}

type smtPath struct {
	rootKind string   // "u" | "o"
	segments []string // Non-empty path segments
	hasVec   bool     // Whether the path traverses any vector segment (.len or .<i>)
}

func smtUserPath(name string) smtPath {
	return smtPath{rootKind: "u", segments: []string{name}}
}

func smtOutputSym(name string) string {
	return smtQuoteSym("o:" + name)
}

func (p smtPath) leafSym() string {
	if len(p.segments) == 1 && !p.hasVec {
		rk := p.rootKind
		if rk == "" {
			rk = "u"
		}
		return smtQuoteSym(rk + ":" + p.segments[0])
	}
	if p.hasVec {
		return smtQuoteSym("v:" + strings.Join(p.segments, "."))
	}
	return smtQuoteSym("f:" + strings.Join(p.segments, "."))
}

func (p smtPath) childField(name string) smtPath {
	segs := make([]string, len(p.segments)+1)
	copy(segs, p.segments)
	segs[len(p.segments)] = name
	return smtPath{rootKind: p.rootKind, segments: segs, hasVec: p.hasVec}
}

func (p smtPath) childFields(fields []string) smtPath {
	if len(fields) == 0 {
		return p
	}
	segs := make([]string, len(p.segments)+len(fields))
	copy(segs, p.segments)
	copy(segs[len(p.segments):], fields)
	return smtPath{rootKind: p.rootKind, segments: segs, hasVec: p.hasVec}
}

func (p smtPath) childVecLen() smtPath {
	segs := make([]string, len(p.segments)+1)
	copy(segs, p.segments)
	segs[len(p.segments)] = "len"
	return smtPath{rootKind: p.rootKind, segments: segs, hasVec: true}
}

func (p smtPath) childVecElem(idx int) smtPath {
	segs := make([]string, len(p.segments)+1)
	copy(segs, p.segments)
	segs[len(p.segments)] = strconv.Itoa(idx)
	return smtPath{rootKind: p.rootKind, segments: segs, hasVec: true}
}

func (p smtPath) childVecArr() smtPath {
	segs := make([]string, len(p.segments)+1)
	copy(segs, p.segments)
	segs[len(p.segments)] = "arr"
	return smtPath{rootKind: p.rootKind, segments: segs, hasVec: true}
}

func (p smtPath) arrLeafSym() string {
	return smtQuoteSym("a:" + strings.Join(p.segments, "."))
}

type smtConsensusEntry struct {
	id    int
	bSym  string
	dSym  string
	uSym  string
	aSym  string
	a1Smt string
	a2Smt string
}

func (e *smtConsensusEntry) comp(c string) string {
	switch c {
	case "b":
		return e.bSym
	case "d":
		return e.dSym
	case "u":
		return e.uSym
	case "a":
		return e.aSym
	default:
		return "0"
	}
}

type smtConsensusTable struct {
	byKey   map[string]*smtConsensusEntry
	entries []*smtConsensusEntry
}

func newSmtConsensusTable() *smtConsensusTable {
	return &smtConsensusTable{byKey: map[string]*smtConsensusEntry{}}
}

func (t *smtConsensusTable) getOrAdd(b0, d0, u0, a0, b1, d1, u1, a1 string) *smtConsensusEntry {
	k0 := b0 + "|" + d0 + "|" + u0 + "|" + a0
	k1 := b1 + "|" + d1 + "|" + u1 + "|" + a1
	if k0 > k1 {
		k0, k1 = k1, k0
		a0, a1 = a1, a0
	}
	key := k0 + "\x00" + k1
	if ent, ok := t.byKey[key]; ok {
		return ent
	}
	id := len(t.entries)
	prefix := fmt.Sprintf("s:cons:%d", id)
	ent := &smtConsensusEntry{
		id:    id,
		bSym:  smtQuoteSym(prefix + ".b"),
		dSym:  smtQuoteSym(prefix + ".d"),
		uSym:  smtQuoteSym(prefix + ".u"),
		aSym:  smtQuoteSym(prefix + ".a"),
		a1Smt: a0,
		a2Smt: a1,
	}
	t.byKey[key] = ent
	t.entries = append(t.entries, ent)
	return ent
}

func (t *smtConsensusTable) declLines() []string {
	if t == nil || len(t.entries) == 0 {
		return nil
	}
	var lines []string
	for _, ent := range t.entries {
		for _, cn := range []string{ent.bSym, ent.dSym, ent.uSym, ent.aSym} {
			lines = append(lines,
				"(declare-const "+cn+" Int)",
				fmt.Sprintf("(assert (and (>= %s 0) (<= %s %d)))", cn, cn, OpinionScale),
			)
		}
		lines = append(lines,
			fmt.Sprintf("(assert (= (+ %s (+ %s %s)) %d))", ent.bSym, ent.dSym, ent.uSym, OpinionScale),
			fmt.Sprintf("(assert (= %s (div (+ %s %s) 2)))", ent.aSym, ent.a1Smt, ent.a2Smt),
		)
	}
	return lines
}

func smtScaleMulD(valExpr string, num, denom int64, mode string, depth int, namespaced bool) string {
	prod := fmt.Sprintf("(* %s %s)", valExpr, smtInt(num))
	d := smtInt(denom)
	q := fmt.Sprintf("(div %s %s)", prod, d)
	r := fmt.Sprintf("(mod %s %s)", prod, d)
	qv, rv := "__q", "__r"
	if namespaced {
		qv = smtQuoteSym(fmt.Sprintf("q:%d:q", depth))
		rv = smtQuoteSym(fmt.Sprintf("q:%d:r", depth))
	}
	switch mode {
	case "round_floor":
		return q
	case "round_ceil":
		return fmt.Sprintf("(let ((%s %s) (%s %s)) (ite (= %s 0) %s (+ %s 1)))", qv, q, rv, r, rv, qv, qv)
	case "round_half_even":
		return fmt.Sprintf("(let ((%s %s) (%s %s)) (ite (< (* 2 %s) %s) %s (ite (> (* 2 %s) %s) (+ %s 1) (ite (= (mod %s 2) 0) %s (+ %s 1)))))",
			qv, q, rv, r, rv, d, qv, rv, d, qv, qv, qv, qv)
	default:
		return q
	}
}

func smtScaleMul(valExpr string, num, denom int64, mode string) string {
	return smtScaleMulD(valExpr, num, denom, mode, 0, false)
}

type boundExpr struct {
	e   *Expr
	ctx *smtCtx
}

type smtArrElemRef struct {
	basePath smtPath
	idxSmt   string
	ty       RType
}

type smtCtx struct {
	sym        map[string]string
	expr       map[string]boundExpr
	path       map[string]smtPath
	arrElem    map[string]smtArrElemRef
	namespaced bool
	cons       *smtConsensusTable
	lets       []smtLetBinding // Outer let bindings, from outermost to innermost
	loops      []string        // Index symbols of outer long-list quantifiers
}

type smtLetBinding struct{ sym, val string }

// closed wraps outer let bindings around expr so it retains the same meaning outside its original scope; fails if values depend on quantifier loop variables.
func (c *smtCtx) closed(text string) string {
	for _, l := range slices.Backward(c.lets) {
		if strings.Contains(text, l.sym) {
			text = fmt.Sprintf("(let ((%s %s)) %s)", l.sym, l.val, text)
		}
	}
	for _, sym := range c.loops {
		if strings.Contains(text, sym) {
			return smtNoExactForm()
		}
	}
	return text
}

func newSmtCtx(subst map[string]string) *smtCtx {
	if len(subst) == 0 {
		return nil
	}
	return &smtCtx{sym: subst}
}

func newNamespacedSmtCtx(cons *smtConsensusTable) *smtCtx {
	return &smtCtx{
		sym:        map[string]string{},
		expr:       map[string]boundExpr{},
		path:       map[string]smtPath{},
		arrElem:    map[string]smtArrElemRef{},
		namespaced: true,
		cons:       cons,
	}
}

func (c *smtCtx) isNamespaced() bool {
	return c != nil && c.namespaced
}

func (c *smtCtx) clone() *smtCtx {
	nc := &smtCtx{
		sym:        map[string]string{},
		expr:       map[string]boundExpr{},
		path:       map[string]smtPath{},
		arrElem:    map[string]smtArrElemRef{},
		namespaced: c != nil && c.namespaced,
	}
	if c != nil {
		nc.cons = c.cons
		nc.lets = slices.Clip(c.lets)
		nc.loops = slices.Clip(c.loops)
		for k, v := range c.sym {
			nc.sym[k] = v
		}
		for k, v := range c.expr {
			nc.expr[k] = v
		}
		for k, v := range c.path {
			nc.path[k] = v
		}
		for k, v := range c.arrElem {
			nc.arrElem[k] = v
		}
	}
	return nc
}

func (c *smtCtx) lookupSym(name string) (string, bool) {
	if c == nil || c.sym == nil {
		return "", false
	}
	v, ok := c.sym[name]
	return v, ok
}

func (c *smtCtx) lookupExpr(name string) (boundExpr, bool) {
	if c == nil || c.expr == nil {
		return boundExpr{}, false
	}
	v, ok := c.expr[name]
	return v, ok
}

func (c *smtCtx) lookupPath(name string) (smtPath, bool) {
	if c == nil || c.path == nil {
		return smtPath{}, false
	}
	v, ok := c.path[name]
	return v, ok
}

func (c *smtCtx) lookupArrElem(name string) (smtArrElemRef, bool) {
	if c == nil || c.arrElem == nil {
		return smtArrElemRef{}, false
	}
	v, ok := c.arrElem[name]
	return v, ok
}

func smtDefaultVal(ty *RType) string {
	if ty == nil {
		return "0"
	}
	switch ty.Kind {
	case TyBool:
		return "false"
	case TyStr, TyEnum:
		return smtStr("")
	default:
		return "0"
	}
}

// rebind returns a copy of the environment with all old bindings for name removed so the caller can install a new one.
// let, quantifier, and temporary variables may shadow outer names; keeping old bindings would cause expressions to read outer values.
func (c *smtCtx) rebind(name string) *smtCtx {
	nc := c.clone()
	delete(nc.sym, name)
	delete(nc.expr, name)
	delete(nc.path, name)
	delete(nc.arrElem, name)
	return nc
}

func (c *smtCtx) withBoundExpr(name string, val *Expr) *smtCtx {
	nc := c.rebind(name)
	nc.expr[name] = boundExpr{e: val, ctx: c}
	return nc
}

func isSmtScalarExpr(e *Expr) bool {
	if e == nil {
		return false
	}
	if e.Ty != nil {
		switch e.Ty.Kind {
		case TyRecord, TyVec, TyOpinion:
			return false
		default:
			return true
		}
	}
	switch e.Kind {
	case ExprInt, ExprDec, ExprStr, ExprBool:
		return true
	case ExprCall:
		switch e.Op {
		case "record_lit", "vec_lit", "opinion", "consensus", "decay":
			return false
		}
	}
	return true
}

func resolveVecExpr(e *Expr, ctx *smtCtx) (*Expr, *smtCtx) {
	return resolveVecExprCtx(e, ctx, 0)
}

func resolveVecExprCtx(e *Expr, ctx *smtCtx, depth int) (*Expr, *smtCtx) {
	for steps := depth; e != nil && steps < maxSmtDepth; steps++ {
		if e.Kind == ExprCall && (e.Op == "promote_quorum" || e.Op == "promote_verified") {
			e = e.Args[0]
			continue
		}
		if e.Kind == ExprCall && e.Op == "let" && len(e.Args) == 2 {
			// If the body is non-scalar (or compares composite structures for equality), expand the let closure so inner composite types and variables resolve directly.
			if !isSmtScalarExpr(e.Args[1]) || !isSmtScalarExpr(e.Args[0]) {
				ctx = ctx.withBoundExpr(e.Name, e.Args[0])
				e = e.Args[1]
				continue
			}
		}
		if e.Kind == ExprVar {
			if be, ok := ctx.lookupExpr(e.Name); ok {
				e = be.e
				ctx = be.ctx
				continue
			}
		}
		if e.Kind == ExprCall && e.Op == "get" {
			rec, rctx := resolveVecExprCtx(e.Args[0], ctx, steps+1)
			if rec != nil && rec.Kind == ExprCall && rec.Op == "record_lit" {
				found := false
				for i, fn := range rec.FieldNames {
					if fn == e.Name && i < len(rec.Args) {
						e = rec.Args[i]
						ctx = rctx
						found = true
						break
					}
				}
				if found {
					continue
				}
			}
		}
		break
	}
	return e, ctx
}

func smtExprPathCtx(e *Expr, ctx *smtCtx) (smtPath, bool) {
	if e == nil {
		return smtPath{}, false
	}
	switch e.Kind {
	case ExprVar:
		// let or quantifier-bound names may shadow input fields; check bindings first instead of treating them directly as input fields.
		if be, ok := ctx.lookupExpr(e.Name); ok {
			return smtExprPathCtx(be.e, be.ctx)
		}
		if _, ok := ctx.lookupArrElem(e.Name); ok {
			return smtPath{}, false
		}
		if p, ok := ctx.lookupPath(e.Name); ok {
			return p, true
		}
		if _, ok := ctx.lookupSym(e.Name); ok {
			return smtPath{}, false
		}
		return smtUserPath(e.Name), true
	case ExprCall:
		switch e.Op {
		case "get":
			base, ok := smtExprPathCtx(e.Args[0], ctx)
			if !ok {
				return smtPath{}, false
			}
			return base.childField(e.Name), true
		case "promote_quorum", "promote_verified":
			return smtExprPathCtx(e.Args[0], ctx)
		}
	}
	return smtPath{}, false
}

func smtPathExprCtx(e *Expr, ctx *smtCtx) string {
	if e.Kind == ExprVar {
		if be, ok := ctx.lookupExpr(e.Name); ok {
			return smtPathExprCtx(be.e, be.ctx)
		}
		if rep, ok := ctx.lookupSym(e.Name); ok {
			return rep
		}
		return e.Name
	}
	if e.Kind == ExprCall {
		switch e.Op {
		case "get":
			return smtPathExprCtx(e.Args[0], ctx) + "__" + e.Name
		case "promote_quorum", "promote_verified":
			return smtPathExprCtx(e.Args[0], ctx)
		}
	}
	return smtNoExactForm()
}

func smtPathExpr(e *Expr, subst map[string]string) string {
	return smtPathExprCtx(e, newSmtCtx(subst))
}

func smtBuildAtIteD(idxSmt string, elems []string, fallbackTy *RType, depth int, namespaced bool) string {
	if len(elems) == 0 {
		return smtDefaultVal(fallbackTy)
	}
	idxVar := "__idx"
	if namespaced {
		idxVar = smtQuoteSym(fmt.Sprintf("q:%d:idx", depth))
	}
	acc := smtDefaultVal(fallbackTy)
	for i := len(elems) - 1; i >= 0; i-- {
		acc = fmt.Sprintf("(ite (= %s %d) %s %s)", idxVar, i, elems[i], acc)
	}
	return fmt.Sprintf("(let ((%s %s)) %s)", idxVar, idxSmt, acc)
}

func smtBuildAtIte(idxSmt string, elems []string, fallbackTy *RType) string {
	return smtBuildAtIteD(idxSmt, elems, fallbackTy, 0, false)
}

func smtVecLen(e *Expr, ctx *smtCtx) string {
	return smtVecLenCtx(e, ctx, 0)
}

func smtVecLenCtx(e *Expr, ctx *smtCtx, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	v, vctx := resolveVecExprCtx(e, ctx, depth)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprVar {
		if ar, ok := vctx.lookupArrElem(v.Name); ok {
			return fmt.Sprintf("(%s %s)", ar.basePath.childVecLen().arrLeafSym(), ar.idxSmt)
		}
	}
	if v.Kind == ExprCall {
		switch v.Op {
		case "vec_lit":
			return smtInt(int64(len(v.Args)))
		case "if":
			return fmt.Sprintf("(ite %s %s %s)", smtExprCtxD(v.Args[0], vctx, depth+1), smtVecLenCtx(v.Args[1], vctx, depth+1), smtVecLenCtx(v.Args[2], vctx, depth+1))
		case "get":
			if vctx.isNamespaced() {
				if p, ok := smtExprPathCtx(v, vctx); ok {
					return p.childVecLen().leafSym()
				}
			}
			return smtFieldAccessCtx(v.Args[0], []string{v.Name, "len"}, &RType{Kind: TyInt}, vctx, depth+1)
		case "at":
			idxSmt := smtExprCtxD(v.Args[1], vctx, depth+1)
			return smtAtFieldAccessWithIdx(v.Args[0], idxSmt, []string{"len"}, &RType{Kind: TyInt}, vctx, depth+1)
		}
	}
	if vctx.isNamespaced() {
		if p, ok := smtExprPathCtx(v, vctx); ok {
			return p.childVecLen().leafSym()
		}
		return smtNoExactForm()
	}
	return smtPathExprCtx(v, vctx) + "__len"
}

func smtAtFieldAccess(vecExpr, idxExpr *Expr, fields []string, resTy *RType, ctx *smtCtx) string {
	idxSmt := smtExprCtxD(idxExpr, ctx, 0)
	return smtAtFieldAccessWithIdx(vecExpr, idxSmt, fields, resTy, ctx, 0)
}

func smtAtFieldAccessWithIdx(vecExpr *Expr, idxSmt string, fields []string, resTy *RType, ctx *smtCtx, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	v, vctx := resolveVecExprCtx(vecExpr, ctx, depth)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprCall && v.Op == "if" {
		// Key invariant: v is already expanded in vctx (e.g. output shadowing input); both recursive branches must pass vctx (not outer ctx) and reuse the evaluated idxSmt to prevent infinite recursion.
		return fmt.Sprintf("(ite %s %s %s)",
			smtExprCtxD(v.Args[0], vctx, depth+1),
			smtAtFieldAccessWithIdx(v.Args[1], idxSmt, fields, resTy, vctx, depth+1),
			smtAtFieldAccessWithIdx(v.Args[2], idxSmt, fields, resTy, vctx, depth+1),
		)
	}
	if v.Kind == ExprCall && v.Op == "vec_lit" {
		elems := make([]string, len(v.Args))
		for i, arg := range v.Args {
			if len(fields) == 0 {
				elems[i] = smtExprCtxD(arg, vctx, depth+1)
			} else if len(fields) == 1 && fields[0] == "len" && arg.Ty != nil && arg.Ty.Kind == TyVec {
				elems[i] = smtVecLenCtx(arg, vctx, depth+1)
			} else {
				elems[i] = smtFieldAccessCtx(arg, fields, resTy, vctx, depth+1)
			}
		}
		return smtBuildAtIteD(idxSmt, elems, resTy, depth, vctx.isNamespaced())
	}
	if v.Kind == ExprCall && v.Op == "at" && v.Args[0].Ty != nil && v.Args[0].Ty.Kind == TyVec && v.Args[0].Ty.Max > 0 && v.Args[0].Ty.Max <= maxVecUnroll {
		outerIdx := smtExprCtxD(v.Args[1], vctx, depth+1)
		outerMax := int(v.Args[0].Ty.Max)
		outerElems := make([]string, outerMax)
		for k := 0; k < outerMax; k++ {
			var elemExpr *Expr
			var elemCtx *smtCtx
			if v.Args[0].Kind == ExprCall && v.Args[0].Op == "vec_lit" && k < len(v.Args[0].Args) {
				elemExpr = v.Args[0].Args[k]
				elemCtx = vctx
			} else if vctx.isNamespaced() {
				if bp, ok := smtExprPathCtx(v.Args[0], vctx); ok {
					sub := vctx.rebind("__outer")
					sub.path["__outer"] = bp.childVecElem(k)
					elemExpr = &Expr{Kind: ExprVar, Name: "__outer", Ty: v.Ty}
					elemCtx = sub
				}
			}
			if elemExpr == nil {
				return smtNoExactForm()
			}
			outerElems[k] = smtAtFieldAccessWithIdx(elemExpr, idxSmt, fields, resTy, elemCtx, depth+1)
		}
		return smtBuildAtIteD(outerIdx, outerElems, resTy, depth+1, vctx.isNamespaced())
	}
	if v.Kind == ExprVar {
		if ar, ok := vctx.lookupArrElem(v.Name); ok && v.Ty != nil && v.Ty.Kind == TyVec && v.Ty.Max <= maxVecUnroll {
			maxN := int(v.Ty.Max)
			elems := make([]string, maxN)
			for i := 0; i < maxN; i++ {
				ep := ar.basePath.childVecElem(i).childFields(fields)
				if len(fields) >= 2 && fields[len(fields)-1] == "len" && v.Ty.Elem != nil && smtFieldChainEndsInVec(v.Ty.Elem, fields[:len(fields)-1]) {
					ep.hasVec = true
				}
				elems[i] = fmt.Sprintf("(%s %s)", ep.arrLeafSym(), ar.idxSmt)
			}
			return smtBuildAtIteD(idxSmt, elems, resTy, depth, true)
		}
	}
	if v.Ty == nil || v.Ty.Kind != TyVec {
		return smtNoExactForm()
	}
	if v.Ty.Max <= 0 {
		return smtDefaultVal(resTy)
	}
	if v.Ty.Max > maxVecUnroll {
		if vctx.isNamespaced() {
			if basePath, ok := smtExprPathCtx(v, vctx); ok {
				arrPath := basePath.childVecArr().childFields(fields)
				if len(fields) >= 2 && fields[len(fields)-1] == "len" && v.Ty.Elem != nil && smtFieldChainEndsInVec(v.Ty.Elem, fields[:len(fields)-1]) {
					arrPath.hasVec = true
				}
				return fmt.Sprintf("(%s %s)", arrPath.arrLeafSym(), idxSmt)
			}
			if v.Kind == ExprCall && v.Op == "get" && v.Args[0].Kind == ExprCall && v.Args[0].Op == "if" {
				g1 := &Expr{Kind: ExprCall, Op: "get", Name: v.Name, Args: []*Expr{v.Args[0].Args[1]}, Ty: v.Ty}
				g2 := &Expr{Kind: ExprCall, Op: "get", Name: v.Name, Args: []*Expr{v.Args[0].Args[2]}, Ty: v.Ty}
				return fmt.Sprintf("(ite %s %s %s)",
					smtExprCtxD(v.Args[0].Args[0], vctx, depth+1),
					smtAtFieldAccessWithIdx(g1, idxSmt, fields, resTy, vctx, depth+1),
					smtAtFieldAccessWithIdx(g2, idxSmt, fields, resTy, vctx, depth+1),
				)
			}
			return smtNoExactForm()
		}
		base := smtPathExprCtx(v, vctx)
		suffix := ""
		if len(fields) > 0 {
			suffix = "__" + strings.Join(fields, "__")
		}
		return fmt.Sprintf("(select %s__arr%s %s)", base, suffix, idxSmt)
	}
	maxN := int(v.Ty.Max)
	if vctx.isNamespaced() {
		if basePath, ok := smtExprPathCtx(v, vctx); ok {
			elems := make([]string, maxN)
			for i := 0; i < maxN; i++ {
				ep := basePath.childVecElem(i).childFields(fields)
				elems[i] = ep.leafSym()
			}
			return smtBuildAtIteD(idxSmt, elems, resTy, depth, true)
		}
		if v.Kind == ExprCall && v.Op == "get" && v.Args[0].Kind == ExprCall && v.Args[0].Op == "if" {
			g1 := &Expr{Kind: ExprCall, Op: "get", Name: v.Name, Args: []*Expr{v.Args[0].Args[1]}, Ty: v.Ty}
			g2 := &Expr{Kind: ExprCall, Op: "get", Name: v.Name, Args: []*Expr{v.Args[0].Args[2]}, Ty: v.Ty}
			return fmt.Sprintf("(ite %s %s %s)",
				smtExprCtxD(v.Args[0].Args[0], vctx, depth+1),
				smtAtFieldAccessWithIdx(g1, idxSmt, fields, resTy, vctx, depth+1),
				smtAtFieldAccessWithIdx(g2, idxSmt, fields, resTy, vctx, depth+1),
			)
		}
		return smtNoExactForm()
	}
	base := smtPathExprCtx(v, vctx)
	suffix := ""
	if len(fields) > 0 {
		suffix = "__" + strings.Join(fields, "__")
	}
	elems := make([]string, maxN)
	for i := 0; i < maxN; i++ {
		elems[i] = fmt.Sprintf("%s__elem_%d%s", base, i, suffix)
	}
	return smtBuildAtIteD(idxSmt, elems, resTy, depth, false)
}

func smtFieldAccess(e *Expr, fields []string, resTy *RType, ctx *smtCtx) string {
	return smtFieldAccessCtx(e, fields, resTy, ctx, 0)
}

func smtFieldAccessCtx(e *Expr, fields []string, resTy *RType, ctx *smtCtx, depth int) string {
	if e == nil {
		return smtNoExactForm()
	}
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	if len(fields) == 0 {
		return smtExprCtxD(e, ctx, depth+1)
	}
	if len(fields) == 1 && fields[0] == "len" && e.Ty != nil && e.Ty.Kind == TyVec {
		return smtVecLenCtx(e, ctx, depth+1)
	}
	switch e.Kind {
	case ExprVar:
		if be, ok := ctx.lookupExpr(e.Name); ok {
			return smtFieldAccessCtx(be.e, fields, resTy, be.ctx, depth+1)
		}
		if ar, ok := ctx.lookupArrElem(e.Name); ok {
			fp := ar.basePath.childFields(fields)
			if len(fields) >= 2 && fields[len(fields)-1] == "len" && smtFieldChainEndsInVec(&ar.ty, fields[:len(fields)-1]) {
				fp.hasVec = true
			}
			return fmt.Sprintf("(%s %s)", fp.arrLeafSym(), ar.idxSmt)
		}
		if ctx.isNamespaced() {
			p, ok := ctx.lookupPath(e.Name)
			if !ok {
				p = smtUserPath(e.Name)
			}
			// If the field access chain ends at vector .len, mark hasVec to stay exact with |v:<path>.len|.
			fp := p.childFields(fields)
			if len(fields) >= 2 && fields[len(fields)-1] == "len" && e.Ty != nil && smtFieldChainEndsInVec(e.Ty, fields[:len(fields)-1]) {
				fp.hasVec = true
			}
			return fp.leafSym()
		}
		base := e.Name
		if rep, ok := ctx.lookupSym(e.Name); ok {
			base = rep
		}
		return base + "__" + strings.Join(fields, "__")
	case ExprCall:
		switch e.Op {
		case "get":
			next := make([]string, 0, len(fields)+1)
			next = append(next, e.Name)
			next = append(next, fields...)
			return smtFieldAccessCtx(e.Args[0], next, resTy, ctx, depth+1)
		case "record_lit":
			for i, fn := range e.FieldNames {
				if fn == fields[0] {
					if len(fields) == 1 {
						return smtExprCtxD(e.Args[i], ctx, depth+1)
					}
					return smtFieldAccessCtx(e.Args[i], fields[1:], resTy, ctx, depth+1)
				}
			}
			return smtNoExactForm()
		case "at":
			idxSmt := smtExprCtxD(e.Args[1], ctx, depth+1)
			return smtAtFieldAccessWithIdx(e.Args[0], idxSmt, fields, resTy, ctx, depth+1)
		case "if":
			return fmt.Sprintf("(ite %s %s %s)",
				smtExprCtxD(e.Args[0], ctx, depth+1),
				smtFieldAccessCtx(e.Args[1], fields, resTy, ctx, depth+1),
				smtFieldAccessCtx(e.Args[2], fields, resTy, ctx, depth+1),
			)
		case "let":
			return smtFieldAccessCtx(e.Args[1], fields, resTy, ctx.withBoundExpr(e.Name, e.Args[0]), depth+1)
		case "promote_quorum", "promote_verified":
			return smtFieldAccessCtx(e.Args[0], fields, resTy, ctx, depth+1)
		}
	}
	return smtNoExactForm()
}

func smtFieldChainEndsInVec(ty *RType, fields []string) bool {
	cur := ty
	for _, f := range fields {
		if cur == nil || cur.Kind != TyRecord {
			return false
		}
		var next *RType
		for i := range cur.Fields {
			if cur.Fields[i].Name == f {
				next = &cur.Fields[i].Ty
				break
			}
		}
		cur = next
	}
	return cur != nil && cur.Kind == TyVec
}

func smtVecSum(vecExpr *Expr, field string, ctx *smtCtx) string {
	return smtVecSumCtx(vecExpr, field, ctx, 0)
}

func smtVecSumCtx(vecExpr *Expr, field string, ctx *smtCtx, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	v, vctx := resolveVecExprCtx(vecExpr, ctx, depth)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprCall && v.Op == "if" {
		return fmt.Sprintf("(ite %s %s %s)",
			smtExprCtxD(v.Args[0], vctx, depth+1),
			smtVecSumCtx(v.Args[1], field, vctx, depth+1),
			smtVecSumCtx(v.Args[2], field, vctx, depth+1),
		)
	}
	if v.Kind == ExprCall && v.Op == "vec_lit" {
		if len(v.Args) == 0 {
			return "0"
		}
		terms := make([]string, len(v.Args))
		for i, arg := range v.Args {
			if field == "" {
				terms[i] = smtExprCtxD(arg, vctx, depth+1)
			} else {
				terms[i] = smtFieldAccessCtx(arg, []string{field}, &RType{Kind: TyInt}, vctx, depth+1)
			}
		}
		if len(terms) == 1 {
			return terms[0]
		}
		return "(+ " + strings.Join(terms, " ") + ")"
	}
	if v.Ty == nil || v.Ty.Kind != TyVec {
		return smtNoExactForm()
	}
	if v.Ty.Max <= 0 {
		return "0"
	}
	maxN := int(v.Ty.Max)
	if int64(maxN) > maxVecUnroll {
		return smtNoExactForm()
	}
	if vctx.isNamespaced() {
		basePath, ok := smtExprPathCtx(v, vctx)
		if !ok {
			return smtNoExactForm()
		}
		lenSmt := basePath.childVecLen().leafSym()
		terms := make([]string, maxN)
		for i := 0; i < maxN; i++ {
			ep := basePath.childVecElem(i)
			if field != "" {
				ep = ep.childField(field)
			}
			terms[i] = fmt.Sprintf("(ite (< %d %s) %s 0)", i, lenSmt, ep.leafSym())
		}
		if len(terms) == 1 {
			return terms[0]
		}
		return "(+ " + strings.Join(terms, " ") + ")"
	}
	base := smtPathExprCtx(v, vctx)
	lenSmt := base + "__len"
	suffix := ""
	if field != "" {
		suffix = "__" + field
	}
	terms := make([]string, maxN)
	for i := 0; i < maxN; i++ {
		terms[i] = fmt.Sprintf("(ite (< %d %s) %s__elem_%d%s 0)", i, lenSmt, base, i, suffix)
	}
	if len(terms) == 1 {
		return terms[0]
	}
	return "(+ " + strings.Join(terms, " ") + ")"
}

func smtVecQuant(isForall bool, varName string, vecExpr, bodyExpr *Expr, ctx *smtCtx) string {
	return smtVecQuantCtx(isForall, varName, vecExpr, ctx, bodyExpr, ctx, 0)
}

func smtVecQuantCtx(isForall bool, varName string, vecExpr *Expr, vecCtx *smtCtx, bodyExpr *Expr, bodyCtx *smtCtx, depth int) string {
	emptyVal := "false"
	if isForall {
		emptyVal = "true"
	}
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	v, vctx := resolveVecExprCtx(vecExpr, vecCtx, depth)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprCall && v.Op == "if" {
		// Key invariant: vec branch uses vctx to avoid same-name shadowing infinite recursion, while keeping bodyCtx so the quantifier body resolves other output variables.
		return fmt.Sprintf("(ite %s %s %s)",
			smtExprCtxD(v.Args[0], vctx, depth+1),
			smtVecQuantCtx(isForall, varName, v.Args[1], vctx, bodyExpr, bodyCtx, depth+1),
			smtVecQuantCtx(isForall, varName, v.Args[2], vctx, bodyExpr, bodyCtx, depth+1),
		)
	}
	if v.Kind == ExprCall && v.Op == "vec_lit" {
		if len(v.Args) == 0 {
			return emptyVal
		}
		clauses := make([]string, len(v.Args))
		for i, arg := range v.Args {
			sub := bodyCtx.rebind(varName)
			sub.expr[varName] = boundExpr{e: arg, ctx: vctx}
			clauses[i] = smtExprCtxD(bodyExpr, sub, depth+1)
		}
		if len(clauses) == 1 {
			return clauses[0]
		}
		if isForall {
			return "(and " + strings.Join(clauses, " ") + ")"
		}
		return "(or " + strings.Join(clauses, " ") + ")"
	}
	if v.Ty == nil || v.Ty.Kind != TyVec {
		return smtNoExactForm()
	}
	if v.Ty.Max <= 0 {
		return emptyVal
	}
	if v.Ty.Max > maxVecUnroll {
		if vctx.isNamespaced() {
			basePath, ok := smtExprPathCtx(v, vctx)
			if !ok || v.Ty.Elem == nil {
				return smtNoExactForm()
			}
			lenSmt := basePath.childVecLen().leafSym()
			qSym := smtQuoteSym(fmt.Sprintf("q:%d:%s", depth, varName))
			sub := bodyCtx.rebind(varName)
			sub.arrElem[varName] = smtArrElemRef{basePath: basePath.childVecArr(), idxSmt: qSym, ty: *v.Ty.Elem}
			sub.loops = append(sub.loops, qSym)
			p := smtExprCtxD(bodyExpr, sub, depth+1)
			if isForall {
				return fmt.Sprintf("(forall ((%s Int)) (=> (and (>= %s 0) (< %s %s)) %s))", qSym, qSym, qSym, lenSmt, p)
			}
			return fmt.Sprintf("(exists ((%s Int)) (and (>= %s 0) (< %s %s) %s))", qSym, qSym, qSym, lenSmt, p)
		}
		base := smtPathExprCtx(v, vctx)
		lenSmt := base + "__len"
		qSym := smtQuoteSym(fmt.Sprintf("q:%d:%s", depth, varName))
		sub := bodyCtx.rebind(varName)
		sub.sym[varName] = fmt.Sprintf("(select %s__arr %s)", base, qSym)
		p := smtExprCtxD(bodyExpr, sub, depth+1)
		if isForall {
			return fmt.Sprintf("(forall ((%s Int)) (=> (and (>= %s 0) (< %s %s)) %s))", qSym, qSym, qSym, lenSmt, p)
		}
		return fmt.Sprintf("(exists ((%s Int)) (and (>= %s 0) (< %s %s) %s))", qSym, qSym, qSym, lenSmt, p)
	}
	if v.Kind == ExprVar {
		if ar, ok := vctx.lookupArrElem(v.Name); ok && v.Ty.Max <= maxVecUnroll {
			lenSmt := fmt.Sprintf("(%s %s)", ar.basePath.childVecLen().arrLeafSym(), ar.idxSmt)
			maxN := int(v.Ty.Max)
			clauses := make([]string, maxN)
			for i := 0; i < maxN; i++ {
				sub := bodyCtx.rebind(varName)
				sub.arrElem[varName] = smtArrElemRef{basePath: ar.basePath.childVecElem(i), idxSmt: ar.idxSmt, ty: *v.Ty.Elem}
				p := smtExprCtxD(bodyExpr, sub, depth+1)
				if isForall {
					clauses[i] = fmt.Sprintf("(=> (< %d %s) %s)", i, lenSmt, p)
				} else {
					clauses[i] = fmt.Sprintf("(and (< %d %s) %s)", i, lenSmt, p)
				}
			}
			if len(clauses) == 1 {
				return clauses[0]
			}
			if isForall {
				return "(and " + strings.Join(clauses, " ") + ")"
			}
			return "(or " + strings.Join(clauses, " ") + ")"
		}
	}
	maxN := int(v.Ty.Max)
	if vctx.isNamespaced() {
		basePath, ok := smtExprPathCtx(v, vctx)
		if !ok {
			return smtNoExactForm()
		}
		lenSmt := basePath.childVecLen().leafSym()
		clauses := make([]string, maxN)
		for i := 0; i < maxN; i++ {
			sub := bodyCtx.rebind(varName)
			sub.path[varName] = basePath.childVecElem(i)
			p := smtExprCtxD(bodyExpr, sub, depth+1)
			if isForall {
				clauses[i] = fmt.Sprintf("(=> (< %d %s) %s)", i, lenSmt, p)
			} else {
				clauses[i] = fmt.Sprintf("(and (< %d %s) %s)", i, lenSmt, p)
			}
		}
		if len(clauses) == 1 {
			return clauses[0]
		}
		if isForall {
			return "(and " + strings.Join(clauses, " ") + ")"
		}
		return "(or " + strings.Join(clauses, " ") + ")"
	}
	base := smtPathExprCtx(v, vctx)
	lenSmt := base + "__len"
	clauses := make([]string, maxN)
	for i := 0; i < maxN; i++ {
		sub := bodyCtx.rebind(varName)
		sub.sym[varName] = fmt.Sprintf("%s__elem_%d", base, i)
		p := smtExprCtxD(bodyExpr, sub, depth+1)
		if isForall {
			clauses[i] = fmt.Sprintf("(=> (< %d %s) %s)", i, lenSmt, p)
		} else {
			clauses[i] = fmt.Sprintf("(and (< %d %s) %s)", i, lenSmt, p)
		}
	}
	if len(clauses) == 1 {
		return clauses[0]
	}
	if isForall {
		return "(and " + strings.Join(clauses, " ") + ")"
	}
	return "(or " + strings.Join(clauses, " ") + ")"
}

func extractConstOpinionLit(e *Expr) (OpinionVal, bool) {
	if e == nil || e.Kind != ExprCall || e.Op != "opinion" || len(e.Args) != 4 {
		return OpinionVal{}, false
	}
	for _, a := range e.Args {
		if a.Kind != ExprInt {
			return OpinionVal{}, false
		}
	}
	ov := OpinionVal{B: e.Args[0].Int, D: e.Args[1].Int, U: e.Args[2].Int, A: e.Args[3].Int}
	if !ov.Valid() {
		return OpinionVal{}, false
	}
	return ov, true
}

// smtOpinionCompCtx returns the SMT-LIB2 representation of the specified component ("b" | "d" | "u" | "a") of an opinion expression.
func smtOpinionCompCtx(e *Expr, comp string, ctx *smtCtx) string {
	return smtOpinionCompCtxD(e, comp, ctx, 0)
}

func smtOpinionCompCtxD(e *Expr, comp string, ctx *smtCtx, depth int) string {
	if e == nil {
		return smtNoExactForm()
	}
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	if e.Kind == ExprVar {
		if be, ok := ctx.lookupExpr(e.Name); ok {
			return smtOpinionCompCtxD(be.e, comp, be.ctx, depth+1)
		}
		if ar, ok := ctx.lookupArrElem(e.Name); ok {
			return fmt.Sprintf("(%s %s)", ar.basePath.childField(comp).arrLeafSym(), ar.idxSmt)
		}
		if ctx.isNamespaced() {
			p, ok := ctx.lookupPath(e.Name)
			if !ok {
				p = smtUserPath(e.Name)
			}
			return p.childField(comp).leafSym()
		}
		name := e.Name
		if rep, ok := ctx.lookupSym(name); ok {
			name = rep
		}
		return name + "__" + comp
	}
	if e.Kind == ExprCall {
		switch e.Op {
		case "get":
			return smtFieldAccessCtx(e, []string{comp}, &RType{Kind: TyInt}, ctx, depth+1)
		case "at":
			idxSmt := smtExprCtxD(e.Args[1], ctx, depth+1)
			return smtAtFieldAccessWithIdx(e.Args[0], idxSmt, []string{comp}, &RType{Kind: TyInt}, ctx, depth+1)
		case "opinion":
			switch comp {
			case "b":
				return smtExprCtxD(e.Args[0], ctx, depth+1)
			case "d":
				return smtExprCtxD(e.Args[1], ctx, depth+1)
			case "u":
				return smtExprCtxD(e.Args[2], ctx, depth+1)
			case "a":
				return smtExprCtxD(e.Args[3], ctx, depth+1)
			}
		case "consensus":
			if w1, ok1 := extractConstOpinionLit(e.Args[0]); ok1 {
				if w2, ok2 := extractConstOpinionLit(e.Args[1]); ok2 {
					if fused, err := OpinionConsensus(w1, w2); err == nil {
						switch comp {
						case "b":
							return smtInt(fused.B)
						case "d":
							return smtInt(fused.D)
						case "u":
							return smtInt(fused.U)
						case "a":
							return smtInt(fused.A)
						}
					}
				}
			}
			if ctx != nil && ctx.cons != nil {
				// Result is declared at top level and keyed by text, so its content must not depend on locally-scoped names.
				part := func(arg int, comp string) string {
					return ctx.closed(smtOpinionCompCtxD(e.Args[arg], comp, ctx, depth+1))
				}
				ent := ctx.cons.getOrAdd(part(0, "b"), part(0, "d"), part(0, "u"), part(0, "a"),
					part(1, "b"), part(1, "d"), part(1, "u"), part(1, "a"))
				return ent.comp(comp)
			}
			return smtNoExactForm()
		case "decay":
			f := e.Args[1].Int
			b0 := smtOpinionCompCtxD(e.Args[0], "b", ctx, depth+1)
			d0 := smtOpinionCompCtxD(e.Args[0], "d", ctx, depth+1)
			nb := smtScaleMulD(b0, f, OpinionScale, "round_floor", depth+1, ctx.isNamespaced())
			nd := smtScaleMulD(d0, f, OpinionScale, "round_floor", depth+1, ctx.isNamespaced())
			switch comp {
			case "b":
				return nb
			case "d":
				return nd
			case "u":
				return fmt.Sprintf("(- %d (+ %s %s))", OpinionScale, nb, nd)
			case "a":
				return smtOpinionCompCtxD(e.Args[0], "a", ctx, depth+1)
			}
		case "if":
			c := smtExprCtxD(e.Args[0], ctx, depth+1)
			t := smtOpinionCompCtxD(e.Args[1], comp, ctx, depth+1)
			el := smtOpinionCompCtxD(e.Args[2], comp, ctx, depth+1)
			return fmt.Sprintf("(ite %s %s %s)", c, t, el)
		case "let":
			return smtOpinionCompCtxD(e.Args[1], comp, ctx.withBoundExpr(e.Name, e.Args[0]), depth+1)
		case "promote_quorum", "promote_verified":
			return smtOpinionCompCtxD(e.Args[0], comp, ctx, depth+1)
		}
	}
	return smtNoExactForm()
}

// smtEqCtx emits exact SMT-LIB2 structural equality constraints for scalars, TyVec (with element-wise vec_lit unrolling), TyRecord (field-wise), and TyOpinion (four components).
func smtEqCtx(l, r *Expr, lctx, rctx *smtCtx, depth int) string {
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	l, lctx = resolveVecExprCtx(l, lctx, depth)
	r, rctx = resolveVecExprCtx(r, rctx, depth)
	if l == nil || r == nil {
		return smtNoExactForm()
	}
	ty := l.Ty
	if ty == nil {
		ty = r.Ty
	}
	if ty != nil && (ty.Kind == TyVec || ty.Kind == TyRecord || ty.Kind == TyOpinion) {
		if l.Kind == ExprCall && l.Op == "if" {
			return fmt.Sprintf("(ite %s %s %s)",
				smtExprCtxD(l.Args[0], lctx, depth+1),
				smtEqCtx(l.Args[1], r, lctx, rctx, depth+1),
				smtEqCtx(l.Args[2], r, lctx, rctx, depth+1),
			)
		}
		if r.Kind == ExprCall && r.Op == "if" {
			return fmt.Sprintf("(ite %s %s %s)",
				smtExprCtxD(r.Args[0], rctx, depth+1),
				smtEqCtx(l, r.Args[1], lctx, rctx, depth+1),
				smtEqCtx(l, r.Args[2], lctx, rctx, depth+1),
			)
		}
	}

	if ty != nil {
		switch ty.Kind {
		case TyVec:
			// When both sides are vec_lit, compare lengths directly and unroll element-wise.
			if l.Kind == ExprCall && l.Op == "vec_lit" && r.Kind == ExprCall && r.Op == "vec_lit" {
				if len(l.Args) != len(r.Args) {
					return "false"
				}
				if len(l.Args) == 0 {
					return "true"
				}
				clauses := make([]string, len(l.Args))
				for i := range l.Args {
					clauses[i] = smtEqCtx(l.Args[i], r.Args[i], lctx, rctx, depth+1)
				}
				if len(clauses) == 1 {
					return clauses[0]
				}
				return "(and " + strings.Join(clauses, " ") + ")"
			}
			if l.Ty == nil || r.Ty == nil {
				return smtNoExactForm()
			}
			lenL := smtVecLenCtx(l, lctx, depth+1)
			lenR := smtVecLenCtx(r, rctx, depth+1)
			isLargeVec := func(v *Expr) bool {
				return v != nil && (v.Kind != ExprCall || v.Op != "vec_lit") && v.Ty != nil && v.Ty.Kind == TyVec && v.Ty.Max > maxVecUnroll
			}
			if isLargeVec(l) || isLargeVec(r) {
				qSym := smtQuoteSym(fmt.Sprintf("eq:%d", depth))
				idxVarName := fmt.Sprintf("__eq_idx_%d", depth)
				vecElemSymAt := func(v *Expr, vctx *smtCtx) (*Expr, *smtCtx) {
					if (v.Kind == ExprVar || (v.Kind == ExprCall && v.Op == "get")) && vctx.isNamespaced() {
						if v.Kind == ExprVar {
							if _, ok := vctx.lookupArrElem(v.Name); ok && v.Ty != nil && v.Ty.Max <= maxVecUnroll {
								return &Expr{
									Kind: ExprCall,
									Op:   "at",
									Args: []*Expr{v, {Kind: ExprVar, Name: idxVarName, Ty: &RType{Kind: TyInt, Min: 0, Max: v.Ty.Max}}},
									Ty:   v.Ty.Elem,
								}, &smtCtx{namespaced: true, cons: vctx.cons, sym: map[string]string{idxVarName: qSym}, arrElem: vctx.arrElem}
							}
						}
						if basePath, ok := smtExprPathCtx(v, vctx); ok && v.Ty.Max > maxVecUnroll && v.Ty.Elem != nil {
							return &Expr{Kind: ExprVar, Name: "__elem", Ty: v.Ty.Elem}, &smtCtx{
								namespaced: true,
								cons:       vctx.cons,
								arrElem:    map[string]smtArrElemRef{"__elem": {basePath: basePath.childVecArr(), idxSmt: qSym, ty: *v.Ty.Elem}},
							}
						}
					}
					sub := vctx.rebind(idxVarName)
					sub.sym[idxVarName] = qSym
					return &Expr{
						Kind: ExprCall,
						Op:   "at",
						Args: []*Expr{v, {Kind: ExprVar, Name: idxVarName, Ty: &RType{Kind: TyInt, Min: 0, Max: 1024}}},
						Ty:   v.Ty.Elem,
					}, sub
				}
				elExpr, elCtx := vecElemSymAt(l, lctx)
				erExpr, erCtx := vecElemSymAt(r, rctx)
				elemEq := smtEqCtx(elExpr, erExpr, elCtx, erCtx, depth+1)
				return fmt.Sprintf("(and (= %s %s) (forall ((%s Int)) (=> (and (>= %s 0) (< %s %s)) %s)))",
					lenL, lenR, qSym, qSym, qSym, lenL, elemEq)
			}
			maxOf := func(v *Expr) int {
				if v.Kind == ExprCall && v.Op == "vec_lit" {
					return len(v.Args)
				}
				if v.Ty != nil && v.Ty.Max > 0 {
					m := int(v.Ty.Max)
					if int64(m) > maxVecUnroll {
						m = int(maxVecUnroll)
					}
					return m
				}
				return 0
			}
			maxN := min(maxOf(l), maxOf(r))
			vecElemAt := func(v *Expr, vctx *smtCtx, idx int) (*Expr, *smtCtx) {
				if v.Kind == ExprCall && v.Op == "vec_lit" && idx < len(v.Args) {
					return v.Args[idx], vctx
				}
				if v.Kind == ExprVar || (v.Kind == ExprCall && v.Op == "get") {
					if vctx.isNamespaced() {
						if basePath, ok := smtExprPathCtx(v, vctx); ok {
							return &Expr{Kind: ExprVar, Name: "__elem", Ty: v.Ty.Elem}, &smtCtx{
								namespaced: true,
								cons:       vctx.cons,
								path:       map[string]smtPath{"__elem": basePath.childVecElem(idx)},
							}
						}
					} else {
						base := smtPathExprCtx(v, vctx)
						return &Expr{Kind: ExprVar, Name: "__elem", Ty: v.Ty.Elem}, &smtCtx{sym: map[string]string{"__elem": fmt.Sprintf("%s__elem_%d", base, idx)}}
					}
				}
				return &Expr{
					Kind: ExprCall,
					Op:   "at",
					Args: []*Expr{v, {Kind: ExprInt, Int: int64(idx), Ty: &RType{Kind: TyInt, Min: int64(idx), Max: int64(idx)}}},
					Ty:   v.Ty.Elem,
				}, vctx
			}
			clauses := make([]string, 0, maxN+1)
			clauses = append(clauses, "(= "+lenL+" "+lenR+")")
			for i := 0; i < maxN; i++ {
				elExpr, elCtx := vecElemAt(l, lctx, i)
				erExpr, erCtx := vecElemAt(r, rctx, i)
				eqI := smtEqCtx(elExpr, erExpr, elCtx, erCtx, depth+1)
				clauses = append(clauses, fmt.Sprintf("(=> (< %d %s) %s)", i, lenL, eqI))
			}
			if len(clauses) == 1 {
				return clauses[0]
			}
			return "(and " + strings.Join(clauses, " ") + ")"

		case TyOpinion:
			comps := []string{"b", "d", "u", "a"}
			clauses := make([]string, 4)
			for i, c := range comps {
				clauses[i] = fmt.Sprintf("(= %s %s)",
					smtOpinionCompCtxD(l, c, lctx, depth+1),
					smtOpinionCompCtxD(r, c, rctx, depth+1),
				)
			}
			return "(and " + strings.Join(clauses, " ") + ")"

		case TyRecord:
			if len(ty.Fields) == 0 {
				return "true"
			}
			fieldOf := func(rec *Expr, rc *smtCtx, f ResolvedField) (*Expr, *smtCtx) {
				if rec.Kind == ExprCall && rec.Op == "record_lit" {
					for i, fn := range rec.FieldNames {
						if fn == f.Name && i < len(rec.Args) {
							return rec.Args[i], rc
						}
					}
				}
				ft := f.Ty
				return &Expr{Kind: ExprCall, Op: "get", Name: f.Name, Args: []*Expr{rec}, Ty: &ft}, rc
			}
			clauses := make([]string, len(ty.Fields))
			for i, f := range ty.Fields {
				fl, flc := fieldOf(l, lctx, f)
				fr, frc := fieldOf(r, rctx, f)
				clauses[i] = smtEqCtx(fl, fr, flc, frc, depth+1)
			}
			if len(clauses) == 1 {
				return clauses[0]
			}
			return "(and " + strings.Join(clauses, " ") + ")"
		}
	}

	return "(= " + smtExprCtxD(l, lctx, depth+1) + " " + smtExprCtxD(r, rctx, depth+1) + ")"
}

// smtOpinionComp returns the SMT-LIB2 representation of the specified component ("b" | "d" | "u" | "a") of an opinion expression.
func smtOpinionComp(e *Expr, comp string, subst map[string]string) string {
	return smtOpinionCompCtx(e, comp, newSmtCtx(subst))
}

func smtExpr(e *Expr) string {
	return smtExprCtxD(e, nil, 0)
}

func smtExprSubst(e *Expr, subst map[string]string) string {
	return smtExprCtxD(e, newSmtCtx(subst), 0)
}

func smtExprCtx(e *Expr, ctx *smtCtx) string {
	return smtExprCtxD(e, ctx, 0)
}

func smtExprCtxD(e *Expr, ctx *smtCtx, depth int) string {
	if e == nil {
		return smtNoExactForm()
	}
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	switch e.Kind {
	case ExprInt:
		return smtInt(e.Int)
	case ExprDec:
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return smtInt(e.Ty.Min)
		}
		return smtNoExactForm()
	case ExprStr:
		return smtStr(e.Str)
	case ExprBool:
		if e.Bool {
			return "true"
		}
		return "false"
	case ExprVar:
		if be, ok := ctx.lookupExpr(e.Name); ok {
			return smtExprCtxD(be.e, be.ctx, depth+1)
		}
		if ar, ok := ctx.lookupArrElem(e.Name); ok {
			return fmt.Sprintf("(%s %s)", ar.basePath.arrLeafSym(), ar.idxSmt)
		}
		if rep, ok := ctx.lookupSym(e.Name); ok {
			return rep
		}
		if ctx.isNamespaced() {
			if p, ok := ctx.lookupPath(e.Name); ok {
				return p.leafSym()
			}
			return smtUserPath(e.Name).leafSym()
		}
		return e.Name
	case ExprCall:
		switch e.Op {
		case "date":
			return smtInt(IsoToDay(e.Args[0].Str))
		case "let":
			valExpr := e.Args[0]
			if isSmtScalarExpr(valExpr) {
				valSmt := smtExprCtxD(valExpr, ctx, depth+1)
				letSym := "__let_" + e.Name
				if ctx.isNamespaced() {
					letSym = smtQuoteSym(fmt.Sprintf("l:%d:%s", depth, e.Name))
				} else {
					letSym = fmt.Sprintf("__let_%d_%s", depth, e.Name)
				}
				next := ctx.rebind(e.Name)
				next.sym[e.Name] = letSym
				next.lets = append(next.lets, smtLetBinding{letSym, valSmt})
				bodySmt := smtExprCtxD(e.Args[1], next, depth+1)
				return fmt.Sprintf("(let ((%s %s)) %s)", letSym, valSmt, bodySmt)
			}
			return smtExprCtxD(e.Args[1], ctx.withBoundExpr(e.Name, valExpr), depth+1)
		case "get":
			return smtFieldAccessCtx(e.Args[0], []string{e.Name}, e.Ty, ctx, depth+1)
		case "at":
			idxSmt := smtExprCtxD(e.Args[1], ctx, depth+1)
			return smtAtFieldAccessWithIdx(e.Args[0], idxSmt, nil, e.Ty, ctx, depth+1)
		case "vec_sum":
			return smtVecSumCtx(e.Args[0], "", ctx, depth+1)
		case "vec_map_sum":
			return smtVecSumCtx(e.Args[0], e.Name, ctx, depth+1)
		case "forall_vec":
			return smtVecQuantCtx(true, e.Name, e.Args[0], ctx, e.Args[1], ctx, depth+1)
		case "exists_vec":
			return smtVecQuantCtx(false, e.Name, e.Args[0], ctx, e.Args[1], ctx, depth+1)
		case "len":
			if e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				return smtVecLenCtx(e.Args[0], ctx, depth+1)
			}
			return "(str.len " + smtExprCtxD(e.Args[0], ctx, depth+1) + ")"
		case "scale_mul":
			return smtScaleMulD(smtExprCtxD(e.Args[0], ctx, depth+1), e.Args[1].Int, e.Args[2].Int, e.RoundMode, depth+1, ctx.isNamespaced())
		case "belief":
			return smtOpinionCompCtxD(e.Args[0], "b", ctx, depth+1)
		case "disbelief":
			return smtOpinionCompCtxD(e.Args[0], "d", ctx, depth+1)
		case "uncertainty":
			return smtOpinionCompCtxD(e.Args[0], "u", ctx, depth+1)
		case "expected_prob":
			b := smtOpinionCompCtxD(e.Args[0], "b", ctx, depth+1)
			u := smtOpinionCompCtxD(e.Args[0], "u", ctx, depth+1)
			aConst := smtBaseRate(e.Args[0])
			return fmt.Sprintf("(+ %s %s)", b, smtScaleMulD(u, aConst, OpinionScale, "round_floor", depth+1, ctx.isNamespaced()))
		case "promote_quorum", "promote_verified":
			return smtExprCtxD(e.Args[0], ctx, depth+1)
		case "=":
			return smtEqCtx(e.Args[0], e.Args[1], ctx, ctx, depth+1)
		case "!=":
			return "(not " + smtEqCtx(e.Args[0], e.Args[1], ctx, ctx, depth+1) + ")"
		case "in":
			if len(e.Args) == 2 {
				return smtEqCtx(e.Args[0], e.Args[1], ctx, ctx, depth+1)
			}
			eqs := make([]string, len(e.Args)-1)
			for i := 1; i < len(e.Args); i++ {
				eqs[i-1] = smtEqCtx(e.Args[0], e.Args[i], ctx, ctx, depth+1)
			}
			return "(or " + strings.Join(eqs, " ") + ")"
		}

		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = smtExprCtxD(arg, ctx, depth+1)
		}
		switch e.Op {
		case "<", "<=", ">", ">=", "-":
			return "(" + e.Op + " " + a[0] + " " + a[1] + ")"
		case "+":
			return "(+ " + strings.Join(a, " ") + ")"
		case "mul_bounded":
			return "(* " + a[0] + " " + a[1] + ")"
		case "date_diff":
			return "(- " + a[0] + " " + a[1] + ")"
		case "min":
			va, vb := "__a", "__b"
			if ctx.isNamespaced() {
				va = smtQuoteSym(fmt.Sprintf("q:%d:a", depth))
				vb = smtQuoteSym(fmt.Sprintf("q:%d:b", depth))
			}
			return fmt.Sprintf("(let ((%s %s) (%s %s)) (ite (<= %s %s) %s %s))", va, a[0], vb, a[1], va, vb, va, vb)
		case "max":
			va, vb := "__a", "__b"
			if ctx.isNamespaced() {
				va = smtQuoteSym(fmt.Sprintf("q:%d:a", depth))
				vb = smtQuoteSym(fmt.Sprintf("q:%d:b", depth))
			}
			return fmt.Sprintf("(let ((%s %s) (%s %s)) (ite (>= %s %s) %s %s))", va, a[0], vb, a[1], va, vb, va, vb)
		case "abs":
			va := "__a"
			if ctx.isNamespaced() {
				va = smtQuoteSym(fmt.Sprintf("q:%d:a", depth))
			}
			return fmt.Sprintf("(let ((%s %s)) (ite (< %s 0) (- %s) %s))", va, a[0], va, va, va)
		case "and":
			return "(and " + strings.Join(a, " ") + ")"
		case "or":
			return "(or " + strings.Join(a, " ") + ")"
		case "not":
			return "(not " + a[0] + ")"
		case "implies":
			return "(=> " + a[0] + " " + a[1] + ")"
		case "if":
			return "(ite " + a[0] + " " + a[1] + " " + a[2] + ")"
		}
	}
	return smtNoExactForm()
}

// smtLeafVar records a flattened SMT leaf variable and its type so get-value can reconstruct nested structures.
type smtLeafVar struct {
	smtName string
	ty      RType
}

func smtDeclareLeaves(name string, ty RType, leaves *[]smtLeafVar) []string {
	switch ty.Kind {
	case TyInt, TyDecimal:
		*leaves = append(*leaves, smtLeafVar{smtName: name, ty: ty})
		return []string{
			"(declare-const " + name + " Int)",
			fmt.Sprintf("(assert (and (>= %s %s) (<= %s %s)))", name, smtInt(ty.Min), name, smtInt(ty.Max)),
		}
	case TyStr:
		*leaves = append(*leaves, smtLeafVar{smtName: name, ty: ty})
		return []string{
			"(declare-const " + name + " String)",
			fmt.Sprintf("(assert (and (>= (str.len %s) %d) (<= (str.len %s) %d)))", name, ty.Min, name, ty.Max),
		}
	case TyBool:
		*leaves = append(*leaves, smtLeafVar{smtName: name, ty: ty})
		return []string{"(declare-const " + name + " Bool)"}
	case TyDate:
		*leaves = append(*leaves, smtLeafVar{smtName: name, ty: ty})
		return []string{
			"(declare-const " + name + " Int)",
			fmt.Sprintf("(assert (and (>= %s %s) (<= %s %s)))", name, smtInt(dayMin), name, smtInt(dayMax)),
		}
	case TyEnum:
		*leaves = append(*leaves, smtLeafVar{smtName: name, ty: ty})
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = "(= " + name + " " + smtStr(v) + ")"
		}
		return []string{
			"(declare-const " + name + " String)",
			"(assert (or " + strings.Join(parts, " ") + "))",
		}
	case TyOpinion:
		var out []string
		for _, c := range []string{"b", "d", "u", "a"} {
			cn := name + "__" + c
			*leaves = append(*leaves, smtLeafVar{smtName: cn, ty: RType{Kind: TyInt, Min: 0, Max: OpinionScale}})
			out = append(out,
				"(declare-const "+cn+" Int)",
				fmt.Sprintf("(assert (and (>= %s 0) (<= %s %d)))", cn, cn, OpinionScale),
			)
		}
		out = append(out, fmt.Sprintf("(assert (= (+ %s__b (+ %s__d %s__u)) %d))", name, name, name, OpinionScale))
		return out
	case TyRecord:
		var out []string
		for _, f := range ty.Fields {
			out = append(out, smtDeclareLeaves(name+"__"+f.Name, f.Ty, leaves)...)
		}
		return out
	case TyVec:
		ln := name + "__len"
		*leaves = append(*leaves, smtLeafVar{smtName: ln, ty: RType{Kind: TyInt, Min: ty.Min, Max: ty.Max}})
		out := []string{
			"(declare-const " + ln + " Int)",
			fmt.Sprintf("(assert (and (>= %s %d) (<= %s %d)))", ln, ty.Min, ln, ty.Max),
		}
		if ty.Elem != nil && ty.Max <= maxVecUnroll {
			for i := int64(0); i < ty.Max; i++ {
				elemName := fmt.Sprintf("%s__elem_%d", name, i)
				out = append(out, smtDeclareLeaves(elemName, *ty.Elem, leaves)...)
			}
		}
		return out
	}
	return nil
}

func smtDeclareLeavesNS(p smtPath, ty RType, leaves *[]smtLeafVar, maxLeaves int64) ([]string, error) {
	addLeaf := func(sym string, leafTy RType) error {
		if maxLeaves > 0 && int64(len(*leaves)) >= maxLeaves {
			return fmt.Errorf("E_TYPE_EXPANSION_LIMIT: SMT leaf count exceeded limit %d", maxLeaves)
		}
		*leaves = append(*leaves, smtLeafVar{smtName: sym, ty: leafTy})
		return nil
	}
	switch ty.Kind {
	case TyInt, TyDecimal:
		sym := p.leafSym()
		if err := addLeaf(sym, ty); err != nil {
			return nil, err
		}
		return []string{
			"(declare-const " + sym + " Int)",
			fmt.Sprintf("(assert (and (>= %s %s) (<= %s %s)))", sym, smtInt(ty.Min), sym, smtInt(ty.Max)),
		}, nil
	case TyStr:
		sym := p.leafSym()
		if err := addLeaf(sym, ty); err != nil {
			return nil, err
		}
		return []string{
			"(declare-const " + sym + " String)",
			fmt.Sprintf("(assert (and (>= (str.len %s) %d) (<= (str.len %s) %d)))", sym, ty.Min, sym, ty.Max),
		}, nil
	case TyBool:
		sym := p.leafSym()
		if err := addLeaf(sym, ty); err != nil {
			return nil, err
		}
		return []string{"(declare-const " + sym + " Bool)"}, nil
	case TyDate:
		sym := p.leafSym()
		if err := addLeaf(sym, ty); err != nil {
			return nil, err
		}
		return []string{
			"(declare-const " + sym + " Int)",
			fmt.Sprintf("(assert (and (>= %s %s) (<= %s %s)))", sym, smtInt(dayMin), sym, smtInt(dayMax)),
		}, nil
	case TyEnum:
		sym := p.leafSym()
		if err := addLeaf(sym, ty); err != nil {
			return nil, err
		}
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = "(= " + sym + " " + smtStr(v) + ")"
		}
		return []string{
			"(declare-const " + sym + " String)",
			"(assert (or " + strings.Join(parts, " ") + "))",
		}, nil
	case TyOpinion:
		var out []string
		compSyms := make(map[string]string, 4)
		for _, c := range []string{"b", "d", "u", "a"} {
			cn := p.childField(c).leafSym()
			compSyms[c] = cn
			if err := addLeaf(cn, RType{Kind: TyInt, Min: 0, Max: OpinionScale}); err != nil {
				return nil, err
			}
			out = append(out,
				"(declare-const "+cn+" Int)",
				fmt.Sprintf("(assert (and (>= %s 0) (<= %s %d)))", cn, cn, OpinionScale),
			)
		}
		out = append(out, fmt.Sprintf("(assert (= (+ %s (+ %s %s)) %d))", compSyms["b"], compSyms["d"], compSyms["u"], OpinionScale))
		return out, nil
	case TyRecord:
		var out []string
		for _, f := range ty.Fields {
			sub, err := smtDeclareLeavesNS(p.childField(f.Name), f.Ty, leaves, maxLeaves)
			if err != nil {
				return nil, err
			}
			out = append(out, sub...)
		}
		return out, nil
	case TyVec:
		ln := p.childVecLen().leafSym()
		if err := addLeaf(ln, RType{Kind: TyInt, Min: ty.Min, Max: ty.Max}); err != nil {
			return nil, err
		}
		out := []string{
			"(declare-const " + ln + " Int)",
			fmt.Sprintf("(assert (and (>= %s %d) (<= %s %d)))", ln, ty.Min, ln, ty.Max),
		}
		if ty.Elem != nil && ty.Max <= maxVecUnroll {
			for i := int64(0); i < ty.Max; i++ {
				sub, err := smtDeclareLeavesNS(p.childVecElem(int(i)), *ty.Elem, leaves, maxLeaves)
				if err != nil {
					return nil, err
				}
				out = append(out, sub...)
			}
		} else if ty.Elem != nil && ty.Max > maxVecUnroll && !typeHasLargeVec(ty.Elem) {
			if err := smtCollectArrayLeafDecls(p.childVecArr(), *ty.Elem, leaves, maxLeaves, &out); err != nil {
				return nil, err
			}
		}
		return out, nil
	}
	return nil, nil
}

func smtCollectArrayLeafDecls(arrPath smtPath, ty RType, leaves *[]smtLeafVar, maxLeaves int64, out *[]string) error {
	addArrLeaf := func(sym string, leafTy RType) error {
		if maxLeaves > 0 && int64(len(*leaves)) >= maxLeaves {
			return fmt.Errorf("E_TYPE_EXPANSION_LIMIT: SMT leaf count exceeded limit %d", maxLeaves)
		}
		*leaves = append(*leaves, smtLeafVar{smtName: sym, ty: leafTy})
		return nil
	}
	qVar := func(suffix string) string {
		return smtQuoteSym("q:arr_dom:" + strings.Join(arrPath.segments, ".") + suffix)
	}
	switch ty.Kind {
	case TyInt, TyDecimal:
		sym := arrPath.arrLeafSym()
		if err := addArrLeaf(sym, ty); err != nil {
			return err
		}
		idxVar := qVar("")
		sel := fmt.Sprintf("(%s %s)", sym, idxVar)
		*out = append(*out,
			"(declare-fun "+sym+" (Int) Int)",
			fmt.Sprintf("(assert (forall ((%s Int)) (and (>= %s %s) (<= %s %s))))", idxVar, sel, smtInt(ty.Min), sel, smtInt(ty.Max)),
		)
	case TyStr:
		sym := arrPath.arrLeafSym()
		if err := addArrLeaf(sym, ty); err != nil {
			return err
		}
		idxVar := qVar("")
		sel := fmt.Sprintf("(%s %s)", sym, idxVar)
		*out = append(*out,
			"(declare-fun "+sym+" (Int) String)",
			fmt.Sprintf("(assert (forall ((%s Int)) (and (>= (str.len %s) %d) (<= (str.len %s) %d))))", idxVar, sel, ty.Min, sel, ty.Max),
		)
	case TyBool:
		sym := arrPath.arrLeafSym()
		if err := addArrLeaf(sym, ty); err != nil {
			return err
		}
		*out = append(*out, "(declare-fun "+sym+" (Int) Bool)")
	case TyDate:
		sym := arrPath.arrLeafSym()
		if err := addArrLeaf(sym, ty); err != nil {
			return err
		}
		idxVar := qVar("")
		sel := fmt.Sprintf("(%s %s)", sym, idxVar)
		*out = append(*out,
			"(declare-fun "+sym+" (Int) Int)",
			fmt.Sprintf("(assert (forall ((%s Int)) (and (>= %s %s) (<= %s %s))))", idxVar, sel, smtInt(dayMin), sel, smtInt(dayMax)),
		)
	case TyEnum:
		sym := arrPath.arrLeafSym()
		if err := addArrLeaf(sym, ty); err != nil {
			return err
		}
		idxVar := qVar("")
		sel := fmt.Sprintf("(%s %s)", sym, idxVar)
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = "(= " + sel + " " + smtStr(v) + ")"
		}
		*out = append(*out,
			"(declare-fun "+sym+" (Int) String)",
			fmt.Sprintf("(assert (forall ((%s Int)) (or %s)))", idxVar, strings.Join(parts, " ")),
		)
	case TyOpinion:
		idxVar := qVar(":op")
		compSels := make(map[string]string, 4)
		var opPreds []string
		for _, c := range []string{"b", "d", "u", "a"} {
			sym := arrPath.childField(c).arrLeafSym()
			if err := addArrLeaf(sym, RType{Kind: TyInt, Min: 0, Max: OpinionScale}); err != nil {
				return err
			}
			*out = append(*out, "(declare-fun "+sym+" (Int) Int)")
			sel := fmt.Sprintf("(%s %s)", sym, idxVar)
			compSels[c] = sel
			opPreds = append(opPreds, fmt.Sprintf("(and (>= %s 0) (<= %s %d))", sel, sel, OpinionScale))
		}
		opPreds = append(opPreds, fmt.Sprintf("(= (+ %s (+ %s %s)) %d)", compSels["b"], compSels["d"], compSels["u"], OpinionScale))
		*out = append(*out, fmt.Sprintf("(assert (forall ((%s Int)) (and %s)))", idxVar, strings.Join(opPreds, " ")))
	case TyRecord:
		for _, f := range ty.Fields {
			if err := smtCollectArrayLeafDecls(arrPath.childField(f.Name), f.Ty, leaves, maxLeaves, out); err != nil {
				return err
			}
		}
	case TyVec:
		lnSym := arrPath.childVecLen().arrLeafSym()
		if err := addArrLeaf(lnSym, RType{Kind: TyInt, Min: ty.Min, Max: ty.Max}); err != nil {
			return err
		}
		idxVar := qVar(":len")
		lnSel := fmt.Sprintf("(%s %s)", lnSym, idxVar)
		*out = append(*out,
			"(declare-fun "+lnSym+" (Int) Int)",
			fmt.Sprintf("(assert (forall ((%s Int)) (and (>= %s %d) (<= %s %d))))", idxVar, lnSel, ty.Min, lnSel, ty.Max),
		)
		if ty.Elem != nil && ty.Max <= maxVecUnroll {
			for i := int64(0); i < ty.Max; i++ {
				if err := smtCollectArrayLeafDecls(arrPath.childVecElem(int(i)), *ty.Elem, leaves, maxLeaves, out); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

// smtDeclareInput declares an input field; returns an error if the type contains enum strings Z3 cannot represent.
func smtDeclareInput(f ResolvedField, leaves *[]smtLeafVar) (decls []string, err error) {
	defer catchSmtGiveUp(&err, "")
	return smtDeclareLeavesNS(smtUserPath(f.Name), f.Ty, leaves, MaxTypeSmtLeaves)
}

func smtDeclare(name string, ty RType) []string {
	var dummy []smtLeafVar
	return smtDeclareLeaves(name, ty, &dummy)
}

func GenerateSmtLib2(name string, inputs []ResolvedField, requires []RequireClause) string {
	header := []string{"; alang -> SMT-LIB2: " + sanitizeSmtComment(name), "(set-logic ALL)"}
	var leaves []smtLeafVar
	for _, f := range inputs {
		decls, err := smtDeclareInput(f, &leaves)
		if err != nil {
			header = append(header, "; (error: "+sanitizeSmtComment(err.Error())+")")
			break
		}
		header = append(header, decls...)
	}
	consTbl := newSmtConsensusTable()
	inCtx := newNamespacedSmtCtx(consTbl)
	var body []string
	for _, req := range requires {
		body = append(body, `; require "`+sanitizeSmtComment(req.Code)+`"`)
		if reqSmt, ok := smtClause(req.Expr, inCtx, true); ok {
			body = append(body, "(assert "+reqSmt+")")
		} else {
			body = append(body, "; (runtime_enforced: contains non-SMT operators or large vectors)")
		}
	}
	lines := append(header, consTbl.declLines()...)
	lines = append(lines, body...)
	lines = append(lines, "(check-sat)", "(get-model)")
	return strings.Join(lines, "\n") + "\n"
}

// ---------- Z3 output S-expr parsing and value decoding ----------

type smtSx struct {
	atom  string
	isStr bool
	items []smtSx
	isLst bool
}

func parseSmtSx(text string) (smtSx, bool) {
	type tok struct {
		k byte // '(', ')', 'a', 's'
		v string
	}
	var toks []tok
	for i := 0; i < len(text); {
		c := text[i]
		if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
			i++
			continue
		}
		if c == '(' || c == ')' {
			toks = append(toks, tok{k: c})
			i++
			continue
		}
		if c == '"' {
			i++
			var sb strings.Builder
			for i < len(text) {
				if text[i] == '"' {
					if i+1 < len(text) && text[i+1] == '"' {
						sb.WriteByte('"')
						i += 2
					} else {
						i++
						break
					}
				} else if text[i] == '\\' && i+1 < len(text) && text[i+1] == 'u' {
					// Decode SMT-LIB 2.6 \u{hex} and \uXXXX string escape sequences.
					if i+2 < len(text) && text[i+2] == '{' {
						end := strings.IndexByte(text[i+3:], '}')
						if end >= 1 && end <= 6 {
							hexStr := text[i+3 : i+3+end]
							if cp, err := strconv.ParseUint(hexStr, 16, 32); err == nil && cp <= 0x10FFFF {
								sb.WriteRune(rune(cp))
								i += 4 + end
								continue
							}
						}
					} else if i+6 <= len(text) {
						hexStr := text[i+2 : i+6]
						if cp, err := strconv.ParseUint(hexStr, 16, 32); err == nil {
							sb.WriteRune(rune(cp))
							i += 6
							continue
						}
					}
					sb.WriteByte(text[i])
					i++
				} else {
					sb.WriteByte(text[i])
					i++
				}
			}
			toks = append(toks, tok{k: 's', v: sb.String()})
			continue
		}
		if c == '|' {
			start := i
			i++
			for i < len(text) && text[i] != '|' {
				i++
			}
			if i < len(text) {
				i++
			}
			toks = append(toks, tok{k: 'a', v: text[start:i]})
			continue
		}
		start := i
		for i < len(text) && text[i] != ' ' && text[i] != '\t' && text[i] != '\n' && text[i] != '\r' && text[i] != '(' && text[i] != ')' && text[i] != '"' && text[i] != '|' {
			i++
		}
		toks = append(toks, tok{k: 'a', v: text[start:i]})
	}
	pos := 0
	var read func() (smtSx, bool)
	read = func() (smtSx, bool) {
		if pos >= len(toks) {
			return smtSx{}, false
		}
		t := toks[pos]
		pos++
		switch t.k {
		case 'a':
			return smtSx{atom: t.v}, true
		case 's':
			return smtSx{atom: t.v, isStr: true}, true
		case ')':
			return smtSx{}, false
		default:
			var arr []smtSx
			for pos < len(toks) && toks[pos].k != ')' {
				if it, ok := read(); ok {
					arr = append(arr, it)
				}
			}
			if pos < len(toks) {
				pos++
			}
			return smtSx{isLst: true, items: arr}, true
		}
	}
	return read()
}

func smtValToGo(sx smtSx, ty RType) any {
	var raw any
	if sx.isStr {
		raw = sx.atom
	} else if !sx.isLst {
		switch sx.atom {
		case "true":
			raw = true
		case "false":
			raw = false
		default:
			if reInt.MatchString(sx.atom) {
				n, _ := strconv.ParseInt(sx.atom, 10, 64)
				raw = n
			} else {
				raw = sx.atom
			}
		}
	} else if len(sx.items) == 2 && !sx.items[0].isLst && sx.items[0].atom == "-" && !sx.items[1].isLst {
		n, _ := strconv.ParseInt("-"+sx.items[1].atom, 10, 64)
		raw = n
	}
	if ty.Kind == TyDate {
		if n, ok := raw.(int64); ok {
			return DayToIso(n)
		}
	}
	if ty.Kind == TyDecimal {
		if n, ok := raw.(int64); ok {
			return float64(n) / float64(pow10(ty.Scale))
		}
	}
	return raw
}

func reconstructFieldVal(prefix string, ty RType, flat map[string]any) any {
	switch ty.Kind {
	case TyRecord:
		m := make(map[string]any, len(ty.Fields))
		for _, f := range ty.Fields {
			m[f.Name] = reconstructFieldVal(prefix+"__"+f.Name, f.Ty, flat)
		}
		return m
	case TyOpinion:
		toI := func(k string) int64 {
			if v, ok := flat[k].(int64); ok {
				return v
			}
			return 0
		}
		return map[string]any{
			"b": toI(prefix + "__b"),
			"d": toI(prefix + "__d"),
			"u": toI(prefix + "__u"),
			"a": toI(prefix + "__a"),
		}
	case TyVec:
		n := int64(0)
		if v, ok := flat[prefix+"__len"].(int64); ok {
			n = v
		}
		if n < 0 {
			n = 0
		}
		if ty.Elem != nil && ty.Max <= maxVecUnroll {
			if n > ty.Max {
				n = ty.Max
			}
			res := make([]any, n)
			for i := int64(0); i < n; i++ {
				res[i] = reconstructFieldVal(fmt.Sprintf("%s__elem_%d", prefix, i), *ty.Elem, flat)
			}
			return res
		}
		if n > 8 {
			n = 8
		}
		return make([]any, n)
	default:
		return flat[prefix]
	}
}

func smtDefaultGoVal(ty RType) any {
	switch ty.Kind {
	case TyBool:
		return false
	case TyStr:
		if ty.Min > 0 {
			n := int(ty.Min)
			if n > 64 {
				n = 64
			}
			return strings.Repeat("a", n)
		}
		return ""
	case TyEnum:
		if len(ty.Values) > 0 {
			return ty.Values[0]
		}
		return ""
	case TyDate:
		return DayToIso(dayMin)
	case TyDecimal:
		return float64(ty.Min) / float64(pow10(ty.Scale))
	case TyInt:
		return ty.Min
	case TyOpinion:
		return map[string]any{"b": int64(OpinionScale), "d": int64(0), "u": int64(0), "a": int64(OpinionScale / 2)}
	case TyRecord:
		m := make(map[string]any, len(ty.Fields))
		for _, f := range ty.Fields {
			m[f.Name] = smtDefaultGoVal(f.Ty)
		}
		return m
	case TyVec:
		n := int(ty.Min)
		if n < 0 {
			n = 0
		}
		res := make([]any, n)
		if ty.Elem != nil {
			for i := 0; i < n; i++ {
				res[i] = smtDefaultGoVal(*ty.Elem)
			}
		}
		return res
	default:
		return int64(0)
	}
}

func evalSmtSxRaw(sx smtSx, env map[string]any) (any, bool) {
	if sx.isStr {
		return sx.atom, true
	}
	if !sx.isLst {
		switch sx.atom {
		case "true":
			return true, true
		case "false":
			return false, true
		default:
			if v, ok := env[sx.atom]; ok {
				return v, true
			}
			if reInt.MatchString(sx.atom) {
				n, err := strconv.ParseInt(sx.atom, 10, 64)
				if err == nil {
					return n, true
				}
			}
			return nil, false
		}
	}
	if len(sx.items) == 0 {
		return nil, false
	}
	op := sx.items[0].atom
	if sx.items[0].isLst {
		return nil, false
	}
	toInt := func(s smtSx) (int64, bool) {
		v, ok := evalSmtSxRaw(s, env)
		if !ok {
			return 0, false
		}
		n, ok := v.(int64)
		return n, ok
	}
	toBool := func(s smtSx) (bool, bool) {
		v, ok := evalSmtSxRaw(s, env)
		if !ok {
			return false, false
		}
		b, ok := v.(bool)
		return b, ok
	}
	switch op {
	case "let":
		if len(sx.items) != 3 || !sx.items[1].isLst {
			return nil, false
		}
		next := make(map[string]any, len(env)+len(sx.items[1].items))
		for k, v := range env {
			next[k] = v
		}
		for _, b := range sx.items[1].items {
			if !b.isLst || len(b.items) != 2 || b.items[0].isLst {
				continue
			}
			if val, ok := evalSmtSxRaw(b.items[1], env); ok {
				next[b.items[0].atom] = val
			}
		}
		return evalSmtSxRaw(sx.items[2], next)
	case "ite":
		if len(sx.items) != 4 {
			return nil, false
		}
		cond, ok := toBool(sx.items[1])
		if !ok {
			return nil, false
		}
		if cond {
			return evalSmtSxRaw(sx.items[2], env)
		}
		return evalSmtSxRaw(sx.items[3], env)
	case "and":
		for _, it := range sx.items[1:] {
			b, ok := toBool(it)
			if !ok {
				return nil, false
			}
			if !b {
				return false, true
			}
		}
		return true, true
	case "or":
		for _, it := range sx.items[1:] {
			b, ok := toBool(it)
			if !ok {
				return nil, false
			}
			if b {
				return true, true
			}
		}
		return false, true
	case "not":
		if len(sx.items) != 2 {
			return nil, false
		}
		b, ok := toBool(sx.items[1])
		return !b, ok
	case "=>":
		if len(sx.items) != 3 {
			return nil, false
		}
		a, okA := toBool(sx.items[1])
		if !okA {
			return nil, false
		}
		if !a {
			return true, true
		}
		return evalSmtSxRaw(sx.items[2], env)
	case "=":
		if len(sx.items) != 3 {
			return nil, false
		}
		a, okA := evalSmtSxRaw(sx.items[1], env)
		b, okB := evalSmtSxRaw(sx.items[2], env)
		if !okA || !okB {
			return nil, false
		}
		return a == b, true
	case "distinct":
		if len(sx.items) != 3 {
			return nil, false
		}
		a, okA := evalSmtSxRaw(sx.items[1], env)
		b, okB := evalSmtSxRaw(sx.items[2], env)
		if !okA || !okB {
			return nil, false
		}
		return a != b, true
	case "<", "<=", ">", ">=":
		if len(sx.items) != 3 {
			return nil, false
		}
		a, okA := toInt(sx.items[1])
		b, okB := toInt(sx.items[2])
		if !okA || !okB {
			return nil, false
		}
		switch op {
		case "<":
			return a < b, true
		case "<=":
			return a <= b, true
		case ">":
			return a > b, true
		case ">=":
			return a >= b, true
		}
	case "+":
		var sum int64
		for _, it := range sx.items[1:] {
			v, ok := toInt(it)
			if !ok {
				return nil, false
			}
			sum += v
		}
		return sum, true
	case "-":
		if len(sx.items) == 2 {
			v, ok := toInt(sx.items[1])
			return -v, ok
		}
		if len(sx.items) >= 3 {
			acc, ok := toInt(sx.items[1])
			if !ok {
				return nil, false
			}
			for _, it := range sx.items[2:] {
				v, ok := toInt(it)
				if !ok {
					return nil, false
				}
				acc -= v
			}
			return acc, true
		}
	case "*":
		prod := int64(1)
		for _, it := range sx.items[1:] {
			v, ok := toInt(it)
			if !ok {
				return nil, false
			}
			prod *= v
		}
		return prod, true
	case "div":
		if len(sx.items) == 3 {
			a, okA := toInt(sx.items[1])
			b, okB := toInt(sx.items[2])
			if okA && okB && b != 0 {
				q := a / b
				if (a < 0) != (b < 0) && a%b != 0 {
					q--
				}
				return q, true
			}
		}
	case "mod":
		if len(sx.items) == 3 {
			a, okA := toInt(sx.items[1])
			b, okB := toInt(sx.items[2])
			if okA && okB && b != 0 {
				m := a % b
				if m < 0 {
					if b < 0 {
						m -= b
					} else {
						m += b
					}
				}
				return m, true
			}
		}
	case "str.len":
		if len(sx.items) == 2 {
			v, ok := evalSmtSxRaw(sx.items[1], env)
			if ok {
				if s, isS := v.(string); isS {
					return int64(len(s)), true
				}
			}
		}
	}
	return nil, false
}

func convertRawSmtValToGo(raw any, ty RType) any {
	if raw == nil {
		return smtDefaultGoVal(ty)
	}
	switch ty.Kind {
	case TyDate:
		if n, ok := raw.(int64); ok {
			return DayToIso(n)
		}
	case TyDecimal:
		if n, ok := raw.(int64); ok {
			return float64(n) / float64(pow10(ty.Scale))
		}
	}
	return raw
}

func evalSmtArraySx(arrSx smtSx, idx int64, ty RType) (any, bool) {
	if !arrSx.isLst || len(arrSx.items) == 0 {
		return nil, false
	}
	// ((as const (Array Int T)) val)
	if len(arrSx.items) == 2 && arrSx.items[0].isLst && len(arrSx.items[0].items) >= 2 && arrSx.items[0].items[0].atom == "as" && arrSx.items[0].items[1].atom == "const" {
		if raw, ok := evalSmtSxRaw(arrSx.items[1], nil); ok {
			return convertRawSmtValToGo(raw, ty), true
		}
		return nil, false
	}
	// (store base idxExpr valExpr)
	if !arrSx.items[0].isLst && arrSx.items[0].atom == "store" && len(arrSx.items) == 4 {
		if iv, ok := evalSmtSxRaw(arrSx.items[2], nil); ok {
			if n, okI := iv.(int64); okI && n == idx {
				if raw, okV := evalSmtSxRaw(arrSx.items[3], nil); okV {
					return convertRawSmtValToGo(raw, ty), true
				}
			}
		}
		return evalSmtArraySx(arrSx.items[1], idx, ty)
	}
	// (lambda ((x!1 Int)) body)
	if !arrSx.items[0].isLst && arrSx.items[0].atom == "lambda" && len(arrSx.items) == 3 && arrSx.items[1].isLst && len(arrSx.items[1].items) >= 1 {
		param := arrSx.items[1].items[0]
		if param.isLst && len(param.items) >= 1 && !param.items[0].isLst {
			env := map[string]any{param.items[0].atom: idx}
			if raw, ok := evalSmtSxRaw(arrSx.items[2], env); ok {
				return convertRawSmtValToGo(raw, ty), true
			}
		}
	}
	return nil, false
}

func reconstructArrayElemNS(arrPath smtPath, idx int64, ty RType, arrTrees map[string]smtSx) any {
	switch ty.Kind {
	case TyRecord:
		m := make(map[string]any, len(ty.Fields))
		for _, f := range ty.Fields {
			m[f.Name] = reconstructArrayElemNS(arrPath.childField(f.Name), idx, f.Ty, arrTrees)
		}
		return m
	case TyOpinion:
		toI := func(c string) int64 {
			if sx, ok := arrTrees[arrPath.childField(c).arrLeafSym()]; ok {
				if v, okE := evalSmtArraySx(sx, idx, RType{Kind: TyInt, Min: 0, Max: OpinionScale}); okE {
					if n, okN := v.(int64); okN {
						return n
					}
				}
			}
			return 0
		}
		b, d, u, a := toI("b"), toI("d"), toI("u"), toI("a")
		if b+d+u != OpinionScale {
			u = OpinionScale - b - d
			if u < 0 || u > OpinionScale {
				b, d, u = OpinionScale, 0, 0
			}
		}
		return map[string]any{"b": b, "d": d, "u": u, "a": a}
	case TyVec:
		n := ty.Min
		if sx, ok := arrTrees[arrPath.childVecLen().arrLeafSym()]; ok {
			if v, okE := evalSmtArraySx(sx, idx, RType{Kind: TyInt, Min: ty.Min, Max: ty.Max}); okE {
				if vn, okN := v.(int64); okN {
					n = vn
				}
			}
		}
		if n < ty.Min {
			n = ty.Min
		}
		if n > ty.Max {
			n = ty.Max
		}
		res := make([]any, n)
		if ty.Elem != nil && ty.Max <= maxVecUnroll {
			for k := int64(0); k < n; k++ {
				res[k] = reconstructArrayElemNS(arrPath.childVecElem(int(k)), idx, *ty.Elem, arrTrees)
			}
		}
		return res
	default:
		if sx, ok := arrTrees[arrPath.arrLeafSym()]; ok {
			if v, okE := evalSmtArraySx(sx, idx, ty); okE {
				return v
			}
		}
		return smtDefaultGoVal(ty)
	}
}

func reconstructFieldValNS(p smtPath, ty RType, flat map[string]any, arrTrees map[string]smtSx) any {
	switch ty.Kind {
	case TyRecord:
		m := make(map[string]any, len(ty.Fields))
		for _, f := range ty.Fields {
			m[f.Name] = reconstructFieldValNS(p.childField(f.Name), f.Ty, flat, arrTrees)
		}
		return m
	case TyOpinion:
		toI := func(c string) int64 {
			if v, ok := flat[p.childField(c).leafSym()].(int64); ok {
				return v
			}
			return 0
		}
		return map[string]any{
			"b": toI("b"),
			"d": toI("d"),
			"u": toI("u"),
			"a": toI("a"),
		}
	case TyVec:
		n := int64(0)
		if v, ok := flat[p.childVecLen().leafSym()].(int64); ok {
			n = v
		}
		if n < 0 {
			n = 0
		}
		if n > ty.Max {
			n = ty.Max
		}
		if ty.Elem != nil && ty.Max <= maxVecUnroll {
			res := make([]any, n)
			for i := int64(0); i < n; i++ {
				res[i] = reconstructFieldValNS(p.childVecElem(int(i)), *ty.Elem, flat, arrTrees)
			}
			return res
		}
		if ty.Elem != nil && ty.Max > maxVecUnroll {
			res := make([]any, n)
			arrBase := p.childVecArr()
			for i := int64(0); i < n; i++ {
				res[i] = reconstructArrayElemNS(arrBase, i, *ty.Elem, arrTrees)
			}
			return res
		}
		if n > 8 {
			n = 8
		}
		return make([]any, n)
	default:
		return flat[p.leafSym()]
	}
}

func isNamespacedLeafMap(leafTypes map[string]RType) bool {
	for k := range leafTypes {
		if strings.HasPrefix(k, "|") && strings.HasSuffix(k, "|") {
			return true
		}
	}
	return false
}

func smtGetValueTerm(sym string) string {
	if strings.HasPrefix(sym, "|a:") {
		return "(_ as-array " + sym + ")"
	}
	return sym
}

func parseGetValueStructured(block string, inputs []ResolvedField, leafTypes map[string]RType) map[string]any {
	flat := map[string]any{}
	arrTrees := map[string]smtSx{}
	idx := strings.IndexByte(block, '(')
	if idx >= 0 {
		if sx, ok := parseSmtSx(block[idx:]); ok && sx.isLst {
			for _, pair := range sx.items {
				if !pair.isLst || len(pair.items) != 2 {
					continue
				}
				var sym string
				if !pair.items[0].isLst && !pair.items[0].isStr {
					sym = pair.items[0].atom
				} else if pair.items[0].isLst && len(pair.items[0].items) == 3 &&
					!pair.items[0].items[0].isLst && pair.items[0].items[0].atom == "_" &&
					!pair.items[0].items[1].isLst && pair.items[0].items[1].atom == "as-array" &&
					!pair.items[0].items[2].isLst && !pair.items[0].items[2].isStr {
					sym = pair.items[0].items[2].atom
				} else {
					continue
				}
				ty, exists := leafTypes[sym]
				if !exists {
					continue
				}
				if strings.HasPrefix(sym, "|a:") {
					arrTrees[sym] = pair.items[1]
				} else {
					flat[sym] = smtValToGo(pair.items[1], ty)
				}
			}
		}
	}
	namespaced := isNamespacedLeafMap(leafTypes)
	out := make(map[string]any, len(inputs))
	for _, f := range inputs {
		if namespaced {
			out[f.Name] = reconstructFieldValNS(smtUserPath(f.Name), f.Ty, flat, arrTrees)
		} else {
			out[f.Name] = reconstructFieldVal(f.Name, f.Ty, flat)
		}
	}
	return out
}

var reMarker = regexp.MustCompile(`^(__[A-Za-z0-9_]+__)\s*$`)

func splitSections(stdout string) map[string]string {
	sec := map[string]string{}
	cur := ""
	var buf []string
	for _, line := range strings.Split(stdout, "\n") {
		line = strings.TrimRight(line, "\r")
		if m := reMarker.FindStringSubmatch(strings.TrimSpace(line)); m != nil {
			sec[cur] = strings.TrimSpace(strings.Join(buf, "\n"))
			cur = m[1]
			buf = nil
		} else {
			buf = append(buf, line)
		}
	}
	sec[cur] = strings.TrimSpace(strings.Join(buf, "\n"))
	return sec
}

func z3OutputHasError(stdout string) (string, bool) {
	for _, line := range strings.Split(stdout, "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "(error ") || strings.HasPrefix(trimmed, "(error\"") || trimmed == "unsupported" {
			return trimmed, true
		}
	}
	return "", false
}

// z3Ask represents a single query to Z3: whether there exists a satisfying input when all assumptions hold.
type z3Ask struct {
	id     string
	assume []string
	model  bool // Whether to also fetch a satisfying model
}

func (a z3Ask) batchLines(varList string) []string {
	return a.lines("(check-sat-assuming ("+strings.Join(a.assume, " ")+"))", varList)
}

func (a z3Ask) lines(check, varList string) []string {
	out := []string{`(echo "__Q_` + a.id + `__")`, check}
	if a.model {
		out = append(out, `(echo "__V_`+a.id+`__")`, "(get-value ("+varList+"))")
	}
	if a.id == "main" {
		out = append(out, `(echo "__C_main__")`, "(get-unsat-core)")
	}
	return out
}

// askAlone asks a single query and writes the answer into sec; remains unknown if both strategies fail.
// Direct assertions engage Z3's full strategy for multiplication/division/rounding, while assumptions use incremental solving; each handles cases the other cannot, so both are tried in order.
func (a z3Ask) askAlone(sec map[string]string, preamble, varList string) (string, error) {
	qKey := "__Q_" + a.id + "__"
	sec[qKey] = "unknown"
	asserts := ""
	for _, s := range a.assume {
		asserts += "(assert " + s + ")\n"
	}
	for _, lines := range [][]string{a.lines(asserts+"(check-sat)", varList), a.batchLines(varList)} {
		stdout, _, err := ruleZ3Query(preamble + "\n" + strings.Join(lines, "\n"))
		if err != nil {
			return "unknown", err
		}
		for k, v := range splitSections(stdout) {
			if k != "" || v != "" {
				sec[k] = v
			}
		}
		if ans := firstWord(sec[qKey]); ans != "unknown" {
			return ans, nil
		}
	}
	return "unknown", nil
}

// askUnansweredAlone re-runs each unanswered query from the batch (unknown or batch timeout) individually with the same step limit.
func askUnansweredAlone(sec map[string]string, preamble string, asks []z3Ask, varList string) {
	for _, a := range asks {
		if idx, isDom := strings.CutPrefix(a.id, "dom_"); isDom && firstWord(sec["__Q_neg_"+idx+"__"]) == "sat" {
			continue // Only dead-rule checks need dom
		}
		if ans := firstWord(sec["__Q_"+a.id+"__"]); ans != "" && ans != "unknown" {
			continue
		}
		ans, err := a.askAlone(sec, preamble, varList)
		if a.id == "main" && ans == "unsat" {
			sec["__C_main__"] = "(" + strings.Join(minimalConflict(a, preamble), " ") + ")"
			return
		}
		if err != nil { // Even an individual query timed out: stop waiting for the rest and treat them as unanswered.
			for _, rest := range asks {
				if key := "__Q_" + rest.id + "__"; sec[key] == "" {
					sec[key] = "unknown"
				}
			}
			return
		}
	}
}

// minimalConflict drops conditions one by one to retain only the minimal mutually contradictory subset.
func minimalConflict(main z3Ask, preamble string) []string {
	core := main.assume
	for _, s := range main.assume {
		without := slices.DeleteFunc(slices.Clone(core), func(x string) bool { return x == s })
		if ans, _ := (z3Ask{id: "core", assume: without}).askAlone(map[string]string{}, preamble, ""); ans == "unsat" {
			core = without
		}
	}
	return core
}

func firstWord(s string) string {
	fields := strings.Fields(s)
	if len(fields) == 0 {
		return ""
	}
	return fields[0]
}

func exprFreeVarsDefined(e *Expr, allowed map[string]bool) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case ExprVar:
		return allowed[e.Name]
	case ExprCall:
		if e.Op == "forall_vec" || e.Op == "exists_vec" || e.Op == "let" {
			if !exprFreeVarsDefined(e.Args[0], allowed) {
				return false
			}
			next := make(map[string]bool, len(allowed)+1)
			for k, v := range allowed {
				next[k] = v
			}
			next[e.Name] = true
			return exprFreeVarsDefined(e.Args[1], next)
		}
		for _, a := range e.Args {
			if !exprFreeVarsDefined(a, allowed) {
				return false
			}
		}
		return true
	default:
		return true
	}
}

type oobCheck struct {
	idx    int
	field  string
	ty     RType
	expr   *Expr
	ctx    *smtCtx
	sym    string
	kind   string // "num" | "str" | "opinion"
	guards []string
}

func smtScalarSort(k TypeKind) string {
	switch k {
	case TyBool:
		return "Bool"
	case TyStr, TyEnum:
		return "String"
	default:
		return "Int"
	}
}

func staticBoundsSubset(actual, target RType) bool {
	if actual.Kind != target.Kind {
		return false
	}
	switch target.Kind {
	case TyInt, TyDecimal, TyStr:
		return actual.Min >= target.Min && actual.Max <= target.Max
	case TyBool, TyDate, TyEnum, TyOpinion:
		return true
	case TyRecord:
		if len(actual.Fields) != len(target.Fields) {
			return false
		}
		for i := range target.Fields {
			if !staticBoundsSubset(actual.Fields[i].Ty, target.Fields[i].Ty) {
				return false
			}
		}
		return true
	case TyVec:
		if actual.Min < target.Min || actual.Max > target.Max {
			return false
		}
		if actual.Elem == nil || target.Elem == nil {
			return true
		}
		return staticBoundsSubset(*actual.Elem, *target.Elem)
	default:
		return false
	}
}

func appendRuntimeEnforced(list *[]string, seen map[string]bool, label string) {
	item := "runtime_enforced:" + label
	if !seen[item] {
		seen[item] = true
		*list = append(*list, item)
	}
}

func collectEmitRangeChecks(
	prefix string,
	expr *Expr,
	target RType,
	ctx *smtCtx,
	guards []string,
	checks *[]oobCheck,
	runtimeEnforced *[]string,
	seenRE map[string]bool,
	allowConsensus bool,
	isTopScalar bool,
) {
	if expr == nil {
		return
	}
	for expr.Kind == ExprCall && (expr.Op == "promote_quorum" || expr.Op == "promote_verified") {
		expr = expr.Args[0]
	}
	if expr.Kind == ExprCall && expr.Op == "let" && len(expr.Args) == 2 {
		collectEmitRangeChecks(prefix, expr.Args[1], target, ctx.withBoundExpr(expr.Name, expr.Args[0]), guards, checks, runtimeEnforced, seenRE, allowConsensus, isTopScalar)
		return
	}
	if expr.Kind == ExprCall && expr.Op == "if" {
		if condSmt, ok := smtClause(expr.Args[0], ctx, allowConsensus); ok {
			collectEmitRangeChecks(prefix, expr.Args[1], target, ctx, append(slices.Clone(guards), condSmt), checks, runtimeEnforced, seenRE, allowConsensus, isTopScalar)
			collectEmitRangeChecks(prefix, expr.Args[2], target, ctx, append(slices.Clone(guards), "(not "+condSmt+")"), checks, runtimeEnforced, seenRE, allowConsensus, isTopScalar)
			return
		}
		appendRuntimeEnforced(runtimeEnforced, seenRE, "emit:"+prefix)
		return
	}

	switch target.Kind {
	case TyInt, TyDecimal:
		if canSmtOpt(expr, allowConsensus) {
			if !isTopScalar && expr.Kind == ExprVar && expr.Ty != nil && staticBoundsSubset(*expr.Ty, target) {
				if _, shadowed := ctx.lookupExpr(expr.Name); !shadowed {
					return
				}
			}
			idx := len(*checks)
			*checks = append(*checks, oobCheck{
				idx:    idx,
				field:  prefix,
				ty:     target,
				expr:   expr,
				ctx:    ctx,
				sym:    smtQuoteSym(fmt.Sprintf("s:oob:%d", idx)),
				kind:   "num",
				guards: slices.Clone(guards),
			})
		} else {
			appendRuntimeEnforced(runtimeEnforced, seenRE, "emit:"+prefix)
		}
	case TyStr:
		if canSmtOpt(expr, allowConsensus) {
			if expr.Ty != nil && staticBoundsSubset(*expr.Ty, target) {
				if expr.Kind != ExprVar {
					return
				}
				if _, shadowed := ctx.lookupExpr(expr.Name); !shadowed {
					return
				}
			}
			idx := len(*checks)
			*checks = append(*checks, oobCheck{
				idx:    idx,
				field:  prefix,
				ty:     target,
				expr:   expr,
				ctx:    ctx,
				sym:    smtQuoteSym(fmt.Sprintf("s:oob:%d", idx)),
				kind:   "str",
				guards: slices.Clone(guards),
			})
		} else {
			appendRuntimeEnforced(runtimeEnforced, seenRE, "emit:"+prefix)
		}
	case TyOpinion:
		if expr.Kind == ExprCall && expr.Op == "opinion" {
			if canSmtOpt(expr, allowConsensus) {
				idx := len(*checks)
				*checks = append(*checks, oobCheck{
					idx:    idx,
					field:  prefix,
					ty:     target,
					expr:   expr,
					ctx:    ctx,
					sym:    smtQuoteSym(fmt.Sprintf("s:oob:%d", idx)),
					kind:   "opinion",
					guards: slices.Clone(guards),
				})
			} else {
				appendRuntimeEnforced(runtimeEnforced, seenRE, "emit:"+prefix)
			}
		} else if !canSmtOpt(expr, allowConsensus) {
			appendRuntimeEnforced(runtimeEnforced, seenRE, "emit:"+prefix)
		}
	case TyRecord:
		if expr.Kind == ExprCall && expr.Op == "record_lit" {
			argByField := make(map[string]*Expr, len(expr.FieldNames))
			for i, fn := range expr.FieldNames {
				if i < len(expr.Args) {
					argByField[fn] = expr.Args[i]
				}
			}
			for _, rf := range target.Fields {
				if arg, ok := argByField[rf.Name]; ok {
					collectEmitRangeChecks(prefix+"."+rf.Name, arg, rf.Ty, ctx, guards, checks, runtimeEnforced, seenRE, allowConsensus, false)
				}
			}
			return
		}
		if expr.Ty != nil && staticBoundsSubset(*expr.Ty, target) {
			return
		}
		if canSmtRecordExprOpt(expr, allowConsensus) {
			for i, rf := range target.Fields {
				var actualFieldTy *RType
				if expr.Ty != nil && expr.Ty.Kind == TyRecord && i < len(expr.Ty.Fields) {
					ft := expr.Ty.Fields[i].Ty
					actualFieldTy = &ft
					if staticBoundsSubset(ft, rf.Ty) {
						continue
					}
				}
				getExpr := &Expr{Kind: ExprCall, Op: "get", Name: rf.Name, Args: []*Expr{expr}, Ty: actualFieldTy}
				collectEmitRangeChecks(prefix+"."+rf.Name, getExpr, rf.Ty, ctx, guards, checks, runtimeEnforced, seenRE, allowConsensus, false)
			}
		} else {
			appendRuntimeEnforced(runtimeEnforced, seenRE, "emit:"+prefix)
		}
	case TyVec:
		if expr.Kind == ExprCall && expr.Op == "vec_lit" {
			if target.Elem != nil {
				for i, arg := range expr.Args {
					collectEmitRangeChecks(fmt.Sprintf("%s[%d]", prefix, i), arg, *target.Elem, ctx, guards, checks, runtimeEnforced, seenRE, allowConsensus, false)
				}
			}
			return
		}
		if expr.Ty != nil && staticBoundsSubset(*expr.Ty, target) {
			return
		}
		if canSmtVecLenOpt(expr, allowConsensus) {
			if expr.Ty == nil || expr.Ty.Min < target.Min || expr.Ty.Max > target.Max {
				idx := len(*checks)
				lenExpr := &Expr{Kind: ExprCall, Op: "len", Args: []*Expr{expr}, Ty: &RType{Kind: TyInt}}
				*checks = append(*checks, oobCheck{
					idx:    idx,
					field:  prefix + ".len",
					ty:     RType{Kind: TyInt, Min: target.Min, Max: target.Max},
					expr:   lenExpr,
					ctx:    ctx,
					sym:    smtQuoteSym(fmt.Sprintf("s:oob:%d", idx)),
					kind:   "num",
					guards: slices.Clone(guards),
				})
			}
		}
		if target.Elem != nil && (expr.Ty == nil || expr.Ty.Elem == nil || !staticBoundsSubset(*expr.Ty.Elem, *target.Elem)) {
			canVec := canSmtVecOpt(expr, allowConsensus)
			var lenSmt string
			if canVec {
				var err error
				lenSmt, err = tryEncodeSmt(func() string { return smtVecLen(expr, ctx) })
				canVec = err == nil
			}
			if canVec && target.Max <= maxVecUnroll {
				for i := int64(0); i < target.Max; i++ {
					elemGuard := fmt.Sprintf("(< %d %s)", i, lenSmt)
					var actualElemTy *RType
					if expr.Ty != nil && expr.Ty.Elem != nil {
						et := *expr.Ty.Elem
						actualElemTy = &et
					}
					atExpr := &Expr{
						Kind: ExprCall,
						Op:   "at",
						Args: []*Expr{expr, {Kind: ExprInt, Int: i, Ty: &RType{Kind: TyInt, Min: i, Max: i}}},
						Ty:   actualElemTy,
					}
					collectEmitRangeChecks(fmt.Sprintf("%s[%d]", prefix, i), atExpr, *target.Elem, ctx, append(slices.Clone(guards), elemGuard), checks, runtimeEnforced, seenRE, allowConsensus, false)
				}
			} else if canVec && target.Max > maxVecUnroll && canSmtStructType(target.Elem) && !typeHasLargeVec(target.Elem) {
				idx := len(*checks)
				*checks = append(*checks, oobCheck{
					idx:    idx,
					field:  prefix + "[]",
					ty:     target,
					expr:   expr,
					ctx:    ctx,
					sym:    smtQuoteSym(fmt.Sprintf("s:oob:%d", idx)),
					kind:   "vec_array",
					guards: slices.Clone(guards),
				})
			} else {
				appendRuntimeEnforced(runtimeEnforced, seenRE, "emit:"+prefix)
			}
		}
	default:
		if !canSmtOpt(expr, allowConsensus) {
			appendRuntimeEnforced(runtimeEnforced, seenRE, "emit:"+prefix)
		}
	}
}

func smtElemOutOfRangeCond(elemExpr *Expr, target RType, ctx *smtCtx, depth int) string {
	if elemExpr == nil {
		return smtNoExactForm()
	}
	if depth >= maxSmtDepth {
		return smtTooDeep()
	}
	switch target.Kind {
	case TyInt, TyDecimal:
		e := smtExprCtxD(elemExpr, ctx, depth+1)
		return fmt.Sprintf("(or (< %s %s) (> %s %s))", e, smtInt(target.Min), e, smtInt(target.Max))
	case TyDate:
		e := smtExprCtxD(elemExpr, ctx, depth+1)
		return fmt.Sprintf("(or (< %s %s) (> %s %s))", e, smtInt(dayMin), e, smtInt(dayMax))
	case TyStr:
		e := smtExprCtxD(elemExpr, ctx, depth+1)
		return fmt.Sprintf("(or (< (str.len %s) %d) (> (str.len %s) %d))", e, target.Min, e, target.Max)
	case TyEnum:
		if len(target.Values) == 0 {
			return "true"
		}
		e := smtExprCtxD(elemExpr, ctx, depth+1)
		parts := make([]string, len(target.Values))
		for i, v := range target.Values {
			parts[i] = "(= " + e + " " + smtStr(v) + ")"
		}
		return "(not (or " + strings.Join(parts, " ") + "))"
	case TyOpinion:
		b := smtOpinionCompCtxD(elemExpr, "b", ctx, depth+1)
		d := smtOpinionCompCtxD(elemExpr, "d", ctx, depth+1)
		uc := smtOpinionCompCtxD(elemExpr, "u", ctx, depth+1)
		a := smtOpinionCompCtxD(elemExpr, "a", ctx, depth+1)
		return fmt.Sprintf("(or (< %s 0) (> %s %d) (< %s 0) (> %s %d) (< %s 0) (> %s %d) (< %s 0) (> %s %d) (not (= (+ %s (+ %s %s)) %d)))",
			b, b, OpinionScale, d, d, OpinionScale, uc, uc, OpinionScale, a, a, OpinionScale, b, d, uc, OpinionScale)
	case TyRecord:
		var clauses []string
		for _, rf := range target.Fields {
			ft := rf.Ty
			getExpr := &Expr{Kind: ExprCall, Op: "get", Name: rf.Name, Args: []*Expr{elemExpr}, Ty: &ft}
			c := smtElemOutOfRangeCond(getExpr, rf.Ty, ctx, depth+1)
			if c != "false" {
				clauses = append(clauses, c)
			}
		}
		switch len(clauses) {
		case 0:
			return "false"
		case 1:
			return clauses[0]
		default:
			return "(or " + strings.Join(clauses, " ") + ")"
		}
	case TyVec:
		if target.Elem == nil || target.Max > maxVecUnroll {
			return smtNoExactForm()
		}
		lenSmt := smtVecLenCtx(elemExpr, ctx, depth+1)
		clauses := []string{fmt.Sprintf("(or (< %s %d) (> %s %d))", lenSmt, target.Min, lenSmt, target.Max)}
		for i := int64(0); i < target.Max; i++ {
			et := *target.Elem
			atExpr := &Expr{
				Kind: ExprCall,
				Op:   "at",
				Args: []*Expr{elemExpr, {Kind: ExprInt, Int: i, Ty: &RType{Kind: TyInt, Min: i, Max: i}}},
				Ty:   &et,
			}
			c := smtElemOutOfRangeCond(atExpr, *target.Elem, ctx, depth+1)
			if c != "false" {
				clauses = append(clauses, fmt.Sprintf("(and (< %d %s) %s)", i, lenSmt, c))
			}
		}
		if len(clauses) == 1 {
			return clauses[0]
		}
		return "(or " + strings.Join(clauses, " ") + ")"
	default:
		return "false"
	}
}

func smtLargeVecOutOfRangeCond(oobIdx int, vecExpr *Expr, target RType, ctx *smtCtx) string {
	if target.Elem == nil || vecExpr == nil {
		return smtNoExactForm()
	}
	v, vctx := resolveVecExprCtx(vecExpr, ctx, 0)
	if v == nil {
		return smtNoExactForm()
	}
	if v.Kind == ExprCall && v.Op == "if" {
		return fmt.Sprintf("(ite %s %s %s)",
			smtExprCtx(v.Args[0], vctx),
			smtLargeVecOutOfRangeCond(oobIdx, v.Args[1], target, vctx),
			smtLargeVecOutOfRangeCond(oobIdx, v.Args[2], target, vctx),
		)
	}
	lenSmt := smtVecLen(v, vctx)
	qSym := smtQuoteSym(fmt.Sprintf("q:oob:%d", oobIdx))
	var elemExpr *Expr
	var subCtx *smtCtx
	elemTy := target.Elem
	if v.Ty != nil && v.Ty.Elem != nil {
		elemTy = v.Ty.Elem
	}
	if (v.Kind == ExprVar || (v.Kind == ExprCall && v.Op == "get")) && vctx.isNamespaced() {
		if basePath, ok := smtExprPathCtx(v, vctx); ok && elemTy != nil {
			elemExpr = &Expr{Kind: ExprVar, Name: "__oob_elem", Ty: elemTy}
			subCtx = &smtCtx{
				namespaced: true,
				cons:       vctx.cons,
				arrElem:    map[string]smtArrElemRef{"__oob_elem": {basePath: basePath.childVecArr(), idxSmt: qSym, ty: *elemTy}},
			}
		}
	}
	if elemExpr == nil {
		idxName := fmt.Sprintf("__oob_idx_%d", oobIdx)
		subCtx = vctx.rebind(idxName)
		subCtx.sym[idxName] = qSym
		elemExpr = &Expr{
			Kind: ExprCall,
			Op:   "at",
			Args: []*Expr{v, {Kind: ExprVar, Name: idxName, Ty: &RType{Kind: TyInt, Min: 0, Max: target.Max}}},
			Ty:   elemTy,
		}
	}
	viol := smtElemOutOfRangeCond(elemExpr, *target.Elem, subCtx, 0)
	return fmt.Sprintf("(exists ((%s Int)) (and (>= %s 0) (< %s %s) %s))", qSym, qSym, qSym, lenSmt, viol)
}

func runUnitZ3(u verifiableUnit, diags *[]Diagnostic, tautologyCodes map[string]bool, hasContradiction bool) (string, *RuleProof) {
	if !ruleZ3Available() {
		*diags = append(*diags, makeDiag("E_Z3_UNAVAILABLE", u.unit, u.span,
			"Formal verification (--z3) is enabled, but no usable Z3 solver binary was found (fail-closed)",
			"Install z3 and add it to PATH, or set ALANG_Z3_PATH to the absolute path of the z3 binary", "error", nil))
		return "unavailable", nil
	}

	allowConsensus := u.kind != "memory"
	consTbl := newSmtConsensusTable()
	inputCtx := newNamespacedSmtCtx(consTbl)

	var leaves []smtLeafVar
	inputDeclLines := []string{"(set-option :produce-unsat-cores true)", "(set-logic ALL)"}
	inputNames := make(map[string]bool, len(u.inputs))
	for _, f := range u.inputs {
		inputNames[f.Name] = true
		decls, err := smtDeclareInput(f, &leaves)
		if err != nil {
			*diags = append(*diags, makeDiag("E_TYPE_EXPANSION_LIMIT", u.unit, u.span,
				fmt.Sprintf("Unit %s inputs cannot be flattened to SMT leaf nodes (limit %d): %v", u.unit, MaxTypeSmtLeaves, err),
				"Reduce deeply nested record/vec structures or split into smaller units; if caused by strings, use Z3-representable characters", "error",
				map[string]any{"max_leaves": MaxTypeSmtLeaves}))
			return "error", nil
		}
		inputDeclLines = append(inputDeclLines, decls...)
	}
	leafTypes := make(map[string]RType, len(leaves))
	varNames := make([]string, len(leaves))
	for i, lf := range leaves {
		leafTypes[lf.smtName] = lf.ty
		varNames[i] = smtGetValueTerm(lf.smtName)
	}
	varList := strings.Join(varNames, " ")

	var runtimeEnforced []string
	seenRE := map[string]bool{}

	type smtReq struct {
		req RequireClause
		idx int
		sym string
		smt string
	}
	var smtReqs []smtReq
	var allProps []string
	for idx, req := range u.requires {
		if reqSmt, ok := smtClause(req.Expr, inputCtx, allowConsensus); ok {
			sym := smtQuoteSym(fmt.Sprintf("s:p:%d", idx))
			smtReqs = append(smtReqs, smtReq{req: req, idx: idx, sym: sym, smt: reqSmt})
			allProps = append(allProps, sym)
		} else if u.kind == "memory" && !meCanCompare(req.Expr) {
			*diags = append(*diags, makeDiag("E_MEMORY_SMT_UNSUPPORTED", u.unit, req.Span,
				fmt.Sprintf("memory %s invariant %q contains operators unsupported by Z3 (or exceeds vec unroll limit %d / nesting depth limit %d) and cannot be formally verified for evolution", u.unit, req.Code, maxVecUnroll, maxSmtDepth),
				"Rewrite the condition using Z3-verifiable linear/boolean/bounded-vector (<=32) constraints and flatten excessive nesting", "error", nil))
		} else {
			appendRuntimeEnforced(&runtimeEnforced, seenRE, "require:"+req.Code)
		}
	}

	var outChecks []oobCheck
	var outDeclLines []string
	ensCtx := newNamespacedSmtCtx(consTbl)
	safeOutCtx := newNamespacedSmtCtx(consTbl)
	allowedIdxVars := make(map[string]bool, len(u.inputs)+len(u.outputs))
	allowedEnsVars := make(map[string]bool, len(u.inputs)+len(u.outputs))
	for k := range inputNames {
		allowedIdxVars[k] = true
		allowedEnsVars[k] = true
	}
	boundOutputs := map[string]bool{}
	for _, o := range u.outputs {
		for _, em := range u.emits {
			if em.Field != o.Name {
				continue
			}
			scalarOut := o.Ty.Kind != TyVec && o.Ty.Kind != TyRecord && o.Ty.Kind != TyOpinion
			canFull := canSmtOpt(em.Expr, allowConsensus)
			var emSmt string
			if canFull && scalarOut {
				emSmt, canFull = smtClause(em.Expr, inputCtx, allowConsensus)
			}
			canComposite := canSmtElemOpt(em.Expr, allowConsensus)
			canLenOnly := canSmtVecLenOpt(em.Expr, allowConsensus)
			if canFull || canComposite || canLenOnly {
				boundOutputs[o.Name] = true
				ensCtx.expr[o.Name] = boundExpr{e: em.Expr, ctx: inputCtx}
				if !inputNames[o.Name] {
					safeOutCtx.expr[o.Name] = boundExpr{e: em.Expr, ctx: inputCtx}
					allowedIdxVars[o.Name] = true
				}
				if canFull && scalarOut {
					outSym := smtOutputSym(o.Name)
					outDeclLines = append(outDeclLines,
						"(declare-const "+outSym+" "+smtScalarSort(o.Ty.Kind)+")",
						"(assert (= "+outSym+" "+emSmt+"))",
					)
					delete(ensCtx.expr, o.Name)
					ensCtx.sym[o.Name] = outSym
					if !inputNames[o.Name] {
						delete(safeOutCtx.expr, o.Name)
						safeOutCtx.sym[o.Name] = outSym
					}
				}
			}
			isTopScalar := o.Ty.Kind == TyInt || o.Ty.Kind == TyDecimal
			collectEmitRangeChecks(o.Name, em.Expr, o.Ty, inputCtx, nil, &outChecks, &runtimeEnforced, seenRE, allowConsensus, isTopScalar)
		}
	}
	for _, o := range u.outputs {
		if boundOutputs[o.Name] {
			allowedEnsVars[o.Name] = true
		} else {
			// If an output shadows an input by name but cannot be encoded to SMT, remove the input shadowing so ensures/at do not read the shadowed input by mistake.
			delete(allowedEnsVars, o.Name)
		}
	}

	var bodyLines []string

	type ensCheck struct {
		ens RequireClause
		idx int
		sym string
		smt string
	}
	var ensChecks []ensCheck
	for idx, ens := range u.ensures {
		var ensSmt string
		ok := exprFreeVarsDefined(ens.Expr, allowedEnsVars)
		if ok {
			ensSmt, ok = smtClause(ens.Expr, ensCtx, allowConsensus)
		}
		if ok {
			sym := smtQuoteSym(fmt.Sprintf("s:ens:%d", idx))
			ensChecks = append(ensChecks, ensCheck{ens: ens, idx: idx, sym: sym, smt: ensSmt})
		} else {
			appendRuntimeEnforced(&runtimeEnforced, seenRE, "ensures:"+ens.Code)
			*diags = append(*diags, makeDiag("W_SMT_UNSUPPORTED_OBLIGATION", u.unit, ens.Span,
				fmt.Sprintf("Postcondition ensures %q cannot be encoded as an SMT constraint; Z3 could not prove it holds (will be enforced at runtime)", ens.Code),
				"Rewrite the ensures expression into a Z3-verifiable form or add verifiable intermediate fields", "warning", nil))
		}
	}

	resolveScopeCtx := func(scope string, reqIdx int) (*smtCtx, map[string]bool, []string) {
		switch scope {
		case "ensures":
			return ensCtx, allowedEnsVars, allProps
		case "emit":
			return inputCtx, inputNames, allProps
		case "require":
			if reqIdx >= 0 {
				var base []string
				for _, r := range smtReqs {
					if r.idx < reqIdx {
						base = append(base, r.sym)
					}
				}
				return inputCtx, inputNames, base
			}
			return inputCtx, inputNames, allProps
		default:
			return safeOutCtx, allowedIdxVars, allProps
		}
	}

	type promCheck struct {
		prom PromotionObligation
		idx  int
		sym  string
	}
	var promChecks []promCheck
	for idx, p := range u.promotions {
		ctxForProm, allowedVars, _ := resolveScopeCtx(p.Scope, -1)
		if evidence := p.evidence(); evidence != nil && !exprFreeVarsDefined(evidence, allowedVars) {
			appendRuntimeEnforced(&runtimeEnforced, seenRE, "promotion:"+p.Kind)
			*diags = append(*diags, makeDiag("E_UNPROVEN_PROMOTION_GATE", u.unit, p.Span,
				fmt.Sprintf("promote_%s condition references a quantifier loop variable or an output field unknown to Z3, so it cannot be proved ahead of execution", p.Kind),
				"Restrict the condition to input fields, e.g. move the promotion outside forall_vec / exists_vec", "error", nil))
			continue
		}
		var condSmt string
		if p.Kind == "quorum" && canSmtOpt(p.OpExpr, allowConsensus) {
			// Empty string on encoding failure; falls through to the unsupported branch below.
			condSmt, _ = tryEncodeSmt(func() string {
				b := smtOpinionCompCtx(p.OpExpr, "b", ctxForProm)
				uc := smtOpinionCompCtx(p.OpExpr, "u", ctxForProm)
				return fmt.Sprintf("(and (>= %s %s) (<= %s %s))", b, smtInt(p.MinBelief), uc, smtInt(p.MaxUncertainty))
			})
		} else if p.Kind == "verified" {
			condSmt, _ = smtClause(p.GuardExpr, ctxForProm, allowConsensus)
		}
		if condSmt != "" {
			sym := smtQuoteSym(fmt.Sprintf("s:prom:%d", idx))
			bodyLines = append(bodyLines, "(declare-const "+sym+" Bool)", "(assert (= "+sym+" (not "+condSmt+")))")
			promChecks = append(promChecks, promCheck{prom: p, idx: idx, sym: sym})
		} else {
			appendRuntimeEnforced(&runtimeEnforced, seenRE, "promotion:"+p.Kind)
			*diags = append(*diags, makeDiag("W_SMT_UNSUPPORTED_OBLIGATION", u.unit, p.Span,
				fmt.Sprintf("Epistemic promotion gate promote_%s condition cannot be encoded as an SMT constraint; Z3 could not verify the threshold guard (will be enforced at runtime)", p.Kind),
				"Ensure promote_* conditions only use Z3-verifiable deterministic constraints", "warning", nil))
		}
	}

	type idxCheck struct {
		ib     IndexBoundObligation
		idx    int
		sym    string
		assump []string
	}
	var idxChecks []idxCheck
	for idx, ib := range u.indexBounds {
		ctxForIdx, allowedVars, assumpBase := resolveScopeCtx(ib.Scope, ib.RequireIdx)
		var oobCond string
		if canSmtVecLenOpt(ib.VecExpr, allowConsensus) && canSmtOpt(ib.IdxExpr, allowConsensus) &&
			exprFreeVarsDefined(ib.VecExpr, allowedVars) && exprFreeVarsDefined(ib.IdxExpr, allowedVars) {
			// Empty string on encoding failure; falls through to the unsupported branch below.
			oobCond, _ = tryEncodeSmt(func() string {
				idxSmt := smtExprCtx(ib.IdxExpr, ctxForIdx)
				lenSmt := smtVecLen(ib.VecExpr, ctxForIdx)
				return fmt.Sprintf("(or (< %s 0) (>= %s %s))", idxSmt, idxSmt, lenSmt)
			})
		}
		if oobCond != "" {
			sym := smtQuoteSym(fmt.Sprintf("s:idx:%d", idx))
			var guardExprs []string
			for _, g := range ib.PathGuards {
				if g.Expr == nil || !exprFreeVarsDefined(g.Expr, allowedVars) {
					continue
				}
				if gs, ok := smtClause(g.Expr, ctxForIdx, allowConsensus); ok {
					if g.Negated {
						gs = "(not " + gs + ")"
					}
					guardExprs = append(guardExprs, gs)
				}
			}
			condSmt := oobCond
			if len(guardExprs) > 0 {
				condSmt = "(and " + strings.Join(guardExprs, " ") + " " + oobCond + ")"
			}
			bodyLines = append(bodyLines,
				"(declare-const "+sym+" Bool)",
				fmt.Sprintf("(assert (= %s %s))", sym, condSmt),
			)
			idxChecks = append(idxChecks, idxCheck{ib: ib, idx: idx, sym: sym, assump: assumpBase})
		} else {
			appendRuntimeEnforced(&runtimeEnforced, seenRE, "index_bound")
			*diags = append(*diags, makeDiag("W_SMT_UNSUPPORTED_OBLIGATION", u.unit, ib.Span,
				"Vector index (at ...) bounds cannot be encoded as an SMT constraint; Z3 could not prove in-bounds access (will be enforced at runtime)",
				"Rewrite the index and vector length expressions into a Z3-verifiable form", "warning", nil))
		}
	}

	type ovfCheck struct {
		ob     ScaleMulOverflowObligation
		idx    int
		sym    string
		assump []string
	}
	var ovfChecks []ovfCheck
	for idx, ob := range u.scaleMulOverflows {
		ctxForOvf, allowedVars, assumpBase := resolveScopeCtx(ob.Scope, ob.RequireIdx)
		var valSmt string
		ok := exprFreeVarsDefined(ob.Expr, allowedVars)
		if ok {
			valSmt, ok = smtClause(ob.Expr, ctxForOvf, allowConsensus)
		}
		if ok {
			sym := smtQuoteSym(fmt.Sprintf("s:ovf:%d", idx))
			ovfCond := fmt.Sprintf("(or (< %s %s) (> %s %s))", valSmt, smtInt(math.MinInt64), valSmt, smtInt(math.MaxInt64))
			var guardExprs []string
			for _, g := range ob.PathGuards {
				if g.Expr == nil || !exprFreeVarsDefined(g.Expr, allowedVars) {
					continue
				}
				if gs, ok := smtClause(g.Expr, ctxForOvf, allowConsensus); ok {
					if g.Negated {
						gs = "(not " + gs + ")"
					}
					guardExprs = append(guardExprs, gs)
				}
			}
			condSmt := ovfCond
			if len(guardExprs) > 0 {
				condSmt = "(and " + strings.Join(guardExprs, " ") + " " + ovfCond + ")"
			}
			bodyLines = append(bodyLines,
				"(declare-const "+sym+" Bool)",
				fmt.Sprintf("(assert (= %s %s))", sym, condSmt),
			)
			ovfChecks = append(ovfChecks, ovfCheck{ob: ob, idx: idx, sym: sym, assump: assumpBase})
		} else {
			*diags = append(*diags, makeDiag("W_SMT_UNSUPPORTED_OBLIGATION", u.unit, ob.Span,
				"Multiplication/scaling overflow obligation cannot be encoded as an SMT constraint; Z3 could not prove absence of overflow (will be enforced at runtime)",
				"Rewrite the expression into a Z3-verifiable form or tighten input ranges", "warning", nil))
		}
	}

	for _, r := range smtReqs {
		bodyLines = append(bodyLines, "(declare-const "+r.sym+" Bool)", "(assert (= "+r.sym+" "+r.smt+"))")
	}
	encodedChecks := make([]oobCheck, 0, len(outChecks))
	for _, oob := range outChecks {
		oobCtx := inputCtx
		if oob.ctx != nil {
			oobCtx = oob.ctx
		}
		violCond, err := tryEncodeSmt(func() string {
			switch oob.kind {
			case "str":
				e := smtExprCtx(oob.expr, oobCtx)
				return fmt.Sprintf("(or (< (str.len %s) %d) (> (str.len %s) %d))", e, oob.ty.Min, e, oob.ty.Max)
			case "opinion":
				b := smtOpinionCompCtx(oob.expr, "b", oobCtx)
				d := smtOpinionCompCtx(oob.expr, "d", oobCtx)
				uc := smtOpinionCompCtx(oob.expr, "u", oobCtx)
				a := smtOpinionCompCtx(oob.expr, "a", oobCtx)
				return fmt.Sprintf("(or (< %s 0) (> %s %d) (< %s 0) (> %s %d) (< %s 0) (> %s %d) (< %s 0) (> %s %d) (not (= (+ %s (+ %s %s)) %d)))",
					b, b, OpinionScale, d, d, OpinionScale, uc, uc, OpinionScale, a, a, OpinionScale, b, d, uc, OpinionScale)
			case "vec_array":
				return smtLargeVecOutOfRangeCond(oob.idx, oob.expr, oob.ty, oobCtx)
			default:
				e := smtExprCtx(oob.expr, oobCtx)
				return fmt.Sprintf("(or (< %s %s) (> %s %s))", e, smtInt(oob.ty.Min), e, smtInt(oob.ty.Max))
			}
		})
		if err != nil {
			appendRuntimeEnforced(&runtimeEnforced, seenRE, "emit:"+oob.field)
			continue
		}
		encodedChecks = append(encodedChecks, oob)
		if len(oob.guards) > 0 {
			violCond = "(and " + strings.Join(oob.guards, " ") + " " + violCond + ")"
		}
		bodyLines = append(bodyLines, "(declare-const "+oob.sym+" Bool)", "(assert (= "+oob.sym+" "+violCond+"))")
	}
	outChecks = encodedChecks
	for _, ec := range ensChecks {
		bodyLines = append(bodyLines, "(declare-const "+ec.sym+" Bool)", "(assert (= "+ec.sym+" (not "+ec.smt+")))")
	}

	hasVars := len(varNames) > 0
	asks := []z3Ask{{id: "main", assume: allProps, model: hasVars}}
	for _, r := range smtReqs {
		others := make([]string, len(allProps))
		for i, s := range allProps {
			if s == r.sym {
				others[i] = "(not " + s + ")"
			} else {
				others[i] = s
			}
		}
		asks = append(asks,
			z3Ask{id: fmt.Sprintf("neg_%d", r.idx), assume: others, model: hasVars},
			z3Ask{id: fmt.Sprintf("dom_%d", r.idx), assume: []string{"(not " + r.sym + ")"}})
	}
	for _, oob := range outChecks {
		asks = append(asks, z3Ask{id: fmt.Sprintf("oob_%d", oob.idx), assume: append(slices.Clone(allProps), oob.sym), model: hasVars})
	}
	for _, ec := range ensChecks {
		asks = append(asks, z3Ask{id: fmt.Sprintf("ens_%d", ec.idx), assume: append(slices.Clone(allProps), ec.sym), model: hasVars})
	}
	for _, pc := range promChecks {
		asks = append(asks, z3Ask{id: fmt.Sprintf("prom_%d", pc.idx), assume: append(slices.Clone(allProps), pc.sym), model: hasVars})
	}
	for _, ic := range idxChecks {
		asks = append(asks, z3Ask{id: fmt.Sprintf("idx_%d", ic.idx), assume: append(slices.Clone(ic.assump), ic.sym), model: hasVars})
	}
	for _, oc := range ovfChecks {
		asks = append(asks, z3Ask{id: fmt.Sprintf("ovf_%d", oc.idx), assume: append(slices.Clone(oc.assump), oc.sym), model: hasVars})
	}
	var queryLines []string
	for _, a := range asks {
		queryLines = append(queryLines, a.batchLines(varList)...)
	}

	// Assemble final script: input declarations -> consensus simplex declarations -> scalar output declarations -> obligation assertions -> queries.
	lines := make([]string, 0, len(inputDeclLines)+len(consTbl.entries)*10+len(outDeclLines)+len(bodyLines)+len(queryLines))
	lines = append(lines, inputDeclLines...)
	lines = append(lines, consTbl.declLines()...)
	lines = append(lines, outDeclLines...)
	lines = append(lines, bodyLines...)
	preamble := strings.Join(lines, "\n")

	stdout, _, err := ruleZ3Query(preamble + "\n" + strings.Join(queryLines, "\n"))
	if err != nil && !errors.Is(err, errZ3Timeout) {
		if errors.Is(err, ErrZ3Unavailable) {
			*diags = append(*diags, makeDiag("E_Z3_UNAVAILABLE", u.unit, u.span,
				"Z3 solver unavailable (fail-closed): "+err.Error(),
				"Ensure the z3 binary is in PATH or ALANG_Z3_PATH points to a valid absolute path", "error", nil))
			return "unavailable", nil
		}
		*diags = append(*diags, makeDiag("E_Z3_ERROR", u.unit, u.span,
			"Z3 solver timed out or aborted due to infrastructure error (fail-closed): "+err.Error(),
			"Split large units into smaller units or simplify the constraints", "error", nil))
		return "error", nil
	}

	sec := splitSections(stdout)
	askUnansweredAlone(sec, preamble, asks, varList)
	// Fail-Closed: check the preamble section (sec[""]) and every query section (__Q_*__) for Z3 (error ...) (CORE-2);
	// exclude expected model-unavailable messages when batch queries call (get-unsat-core) after sat or (get-value) after unsat; only check __V_*__ on sat and __C_main__ on unsat.
	if errLine, hasErr := z3OutputHasError(sec[""]); hasErr {
		*diags = append(*diags, makeDiag("E_Z3_ERROR", u.unit, u.span,
			"Z3 reported a solver error (fail-closed): "+errLine,
			"Check for invalid SMT symbols or report a compiler SMT encoding defect", "error",
			map[string]any{"z3_error": errLine}))
		return "error", nil
	}
	for k, v := range sec {
		if strings.HasPrefix(k, "__Q_") {
			if errLine, hasErr := z3OutputHasError(v); hasErr {
				*diags = append(*diags, makeDiag("E_Z3_ERROR", u.unit, u.span,
					"Z3 query "+k+" reported a solver error (fail-closed): "+errLine,
					"Check for invalid SMT symbols or report a compiler SMT encoding defect", "error",
					map[string]any{"query": k, "z3_error": errLine}))
				return "error", nil
			}
		}
	}

	reportUnexpectedAns := func(label, ans string, sp Span) {
		if ans == "unknown" {
			*diags = append(*diags, makeDiag("E_Z3_UNKNOWN", u.unit, sp,
				fmt.Sprintf("Z3 query %s returned unknown (rlimit exhausted or outside decidable fragment, fail-closed)", label),
				"Simplify complex conditions, reduce nested branches, or split the unit into smaller specs", "error",
				map[string]any{"query": label, "status": ans}))
		} else {
			*diags = append(*diags, makeDiag("E_Z3_ERROR", u.unit, sp,
				fmt.Sprintf("Z3 query %s returned unexpected result %q (fail-closed)", label, ans),
				"Check Z3 runtime environment and version compatibility", "error",
				map[string]any{"query": label, "status": ans}))
		}
	}

	mainAns := firstWord(sec["__Q_main__"])
	if mainAns != "sat" && mainAns != "unsat" {
		reportUnexpectedAns("main", mainAns, u.span)
		if mainAns == "unknown" {
			return "unknown", nil
		}
		return "error", nil
	}

	if mainAns == "unsat" {
		if errLine, hasErr := z3OutputHasError(sec["__C_main__"]); hasErr {
			*diags = append(*diags, makeDiag("E_Z3_ERROR", u.unit, u.span,
				"Z3 unsat-core reported a solver error (fail-closed): "+errLine,
				"Check Z3 version and solver state", "error",
				map[string]any{"z3_error": errLine}))
			return "error", nil
		}
		parsedCore, ok := parseSmtSx(sec["__C_main__"])
		bySym := make(map[string]string, len(smtReqs))
		for _, r := range smtReqs {
			bySym[r.sym] = r.req.Code
		}
		var coreCodes []string
		if ok && parsedCore.isLst {
			for _, it := range parsedCore.items {
				if !it.isLst && !it.isStr {
					if code, exists := bySym[it.atom]; exists {
						coreCodes = append(coreCodes, code)
					}
				}
			}
		}
		if !hasContradiction {
			*diags = append(*diags, makeDiag("E_RULE_CONTRADICTION", u.unit, u.span,
				u.kind+" "+u.unit+" conditions are mutually contradictory (proved unsat by Z3): ["+strings.Join(coreCodes, ", ")+"]",
				"Remove or fix conflicting require / invariant clauses; unsat_core lists the minimal conflicting subset", "error",
				map[string]any{"source": "z3", "unsat_core": coreCodes}))
		} else {
			for i := range *diags {
				if (*diags)[i].Unit == u.unit && (*diags)[i].Code == "E_RULE_CONTRADICTION" {
					if m, ok := (*diags)[i].Counterexample.(map[string]any); ok {
						m["unsat_core"] = coreCodes
					}
				}
			}
		}
		return "ok", nil
	}

	proof := &RuleProof{
		Unit:                   u.unit,
		Kind:                   u.kind,
		RequireCounterexamples: map[string]map[string]any{},
		ProvenProperties:       []string{},
		RuntimeEnforced:        runtimeEnforced,
	}
	if len(varNames) > 0 {
		if errLine, hasErr := z3OutputHasError(sec["__V_main__"]); hasErr {
			*diags = append(*diags, makeDiag("E_Z3_ERROR", u.unit, u.span,
				"Z3 get-value reported a solver error (fail-closed): "+errLine,
				"Check for undeclared symbols or encoding errors", "error",
				map[string]any{"z3_error": errLine}))
			return "error", nil
		}
		proof.Witness = parseGetValueStructured(sec["__V_main__"], u.inputs, leafTypes)
	} else {
		proof.Witness = map[string]any{}
	}

	solverStatus := "ok"
	recordBadSubQuery := func(label, ans string, sp Span) {
		reportUnexpectedAns(label, ans, sp)
		if ans == "unknown" && solverStatus == "ok" {
			solverStatus = "unknown"
		} else {
			solverStatus = "error"
		}
	}

	hasDeadOrTaut := false
	for _, r := range smtReqs {
		negAns := firstWord(sec[fmt.Sprintf("__Q_neg_%d__", r.idx)])
		if negAns == "sat" {
			if len(varNames) > 0 {
				proof.RequireCounterexamples[r.req.Code] = parseGetValueStructured(sec[fmt.Sprintf("__V_neg_%d__", r.idx)], u.inputs, leafTypes)
			}
		} else if negAns == "unsat" {
			hasDeadOrTaut = true
			domAns := firstWord(sec[fmt.Sprintf("__Q_dom_%d__", r.idx)])
			if domAns == "unsat" && !tautologyCodes[r.req.Code] {
				*diags = append(*diags, makeDiag("W_TAUTOLOGY", u.unit, r.req.Span,
					`require "`+r.req.Code+`" is always true within the type bounds and never rejects any input`, "Remove this condition or tighten the type bounds", "warning", nil))
			} else if domAns == "sat" {
				*diags = append(*diags, makeDiag("W_DEAD_REQUIRE", u.unit, r.req.Span,
					`require "`+r.req.Code+`" is subsumed by other conditions (dead rule): whenever prior conditions hold, it can never trigger`,
					"Remove this redundant condition or adjust its bounds so it guards independently", "warning", nil))
			} else if domAns != "unsat" && domAns != "sat" {
				recordBadSubQuery("dom:"+r.req.Code, domAns, r.req.Span)
			}
		} else {
			hasDeadOrTaut = true
			recordBadSubQuery("neg:"+r.req.Code, negAns, r.req.Span)
		}
	}
	seenProven := map[string]bool{}
	appendProven := func(prop string) {
		if !seenProven[prop] {
			seenProven[prop] = true
			proof.ProvenProperties = append(proof.ProvenProperties, prop)
		}
	}

	// When some conditions are deferred to runtime checks, Z3 has not seen the full set of conditions.
	if len(smtReqs) == len(u.requires) {
		appendProven("all_requires_satisfiable")
		if !hasDeadOrTaut && len(smtReqs) > 0 {
			appendProven("no_dead_requires")
		}
	}

	// When an ancestor field has branches deferred to runtime checks, child fields are not fully checked either.
	leftToRuntime := func(field string) bool {
		for i := 1; i <= len(field); i++ {
			if (i == len(field) || field[i] == '.' || field[i] == '[') && seenRE["runtime_enforced:emit:"+field[:i]] {
				return true
			}
		}
		return false
	}
	var oobFieldOrder []string
	oobFieldAllProven := map[string]bool{}
	for _, oob := range outChecks {
		if _, exists := oobFieldAllProven[oob.field]; !exists {
			oobFieldOrder = append(oobFieldOrder, oob.field)
			oobFieldAllProven[oob.field] = !leftToRuntime(oob.field)
		}
		oobAns := firstWord(sec[fmt.Sprintf("__Q_oob_%d__", oob.idx)])
		if oobAns == "sat" {
			oobFieldAllProven[oob.field] = false
			badInput := map[string]any{}
			if len(varNames) > 0 {
				badInput = parseGetValueStructured(sec[fmt.Sprintf("__V_oob_%d__", oob.idx)], u.inputs, leafTypes)
			}
			if oob.kind == "opinion" {
				*diags = append(*diags, makeDiag("E_OUTPUT_OUT_OF_RANGE", u.unit, u.span,
					fmt.Sprintf("Dynamic (opinion ...) computation for output field %s may violate simplex axioms (0..1000000 and b+d+u=1000000) under valid inputs", oob.field),
					"Add preconditions constraining opinion component ranges and ensuring b + d + u = 1000000", "error",
					map[string]any{"field": oob.field, "input": badInput}))
				continue
			}
			var minShown, maxShown any = oob.ty.Min, oob.ty.Max
			minText, maxText := strconv.FormatInt(oob.ty.Min, 10), strconv.FormatInt(oob.ty.Max, 10)
			if oob.ty.Kind == TyDecimal {
				div := float64(pow10(oob.ty.Scale))
				mn, mx := float64(oob.ty.Min)/div, float64(oob.ty.Max)/div
				minShown, maxShown = mn, mx
				minText = strconv.FormatFloat(mn, 'f', -1, 64)
				maxText = strconv.FormatFloat(mx, 'f', -1, 64)
			}
			*diags = append(*diags, makeDiag("E_OUTPUT_OUT_OF_RANGE", u.unit, u.span,
				fmt.Sprintf("Output field %s may exceed declared bounds [%s..%s] under valid inputs", oob.field, minText, maxText),
				"Add (require ...) constraints on inputs or widen outputs "+oob.field+" bounds", "error",
				map[string]any{"field": oob.field, "allowed_range": []any{minShown, maxShown}, "input": badInput}))
		} else if oobAns == "unsat" {
			// Record output_within_bounds:<field> once after the loop only if all branches are unsat and not downgraded to runtime_enforced:emit:<field>.
		} else {
			oobFieldAllProven[oob.field] = false
			recordBadSubQuery("oob:"+oob.field, oobAns, u.span)
		}
	}
	for _, field := range oobFieldOrder {
		if oobFieldAllProven[field] {
			appendProven("output_within_bounds:" + field)
		}
	}

	var ensCodeOrder []string
	ensCodeAllProven := map[string]bool{}
	for _, ec := range ensChecks {
		if _, exists := ensCodeAllProven[ec.ens.Code]; !exists {
			ensCodeOrder = append(ensCodeOrder, ec.ens.Code)
			ensCodeAllProven[ec.ens.Code] = !seenRE["runtime_enforced:ensures:"+ec.ens.Code]
		}
		ensAns := firstWord(sec[fmt.Sprintf("__Q_ens_%d__", ec.idx)])
		if ensAns == "sat" {
			ensCodeAllProven[ec.ens.Code] = false
			badInput := map[string]any{}
			if len(varNames) > 0 {
				badInput = parseGetValueStructured(sec[fmt.Sprintf("__V_ens_%d__", ec.idx)], u.inputs, leafTypes)
			}
			*diags = append(*diags, makeDiag("E_POSTCONDITION_VIOLATED", u.unit, ec.ens.Span,
				fmt.Sprintf(`Postcondition ensures "%s" does not hold for all valid inputs (Z3 found a counterexample)`, ec.ens.Code),
				"Fix emit calculation logic or add preconditions via (require ...)", "error",
				map[string]any{"postcondition": ec.ens.Code, "input": badInput}))
		} else if ensAns == "unsat" {
			// Deduplicate and record once after the loop.
		} else {
			ensCodeAllProven[ec.ens.Code] = false
			recordBadSubQuery("ensures:"+ec.ens.Code, ensAns, ec.ens.Span)
		}
	}
	for _, code := range ensCodeOrder {
		if ensCodeAllProven[code] {
			appendProven("postcondition_proven:" + code)
		}
	}

	var promKindOrder []string
	promKindAllProven := map[string]bool{}
	for _, pc := range promChecks {
		if _, exists := promKindAllProven[pc.prom.Kind]; !exists {
			promKindOrder = append(promKindOrder, pc.prom.Kind)
			promKindAllProven[pc.prom.Kind] = !seenRE["runtime_enforced:promotion:"+pc.prom.Kind]
		}
		pAns := firstWord(sec[fmt.Sprintf("__Q_prom_%d__", pc.idx)])
		if pAns == "sat" {
			promKindAllProven[pc.prom.Kind] = false
			badInput := map[string]any{}
			if len(varNames) > 0 {
				badInput = parseGetValueStructured(sec[fmt.Sprintf("__V_prom_%d__", pc.idx)], u.inputs, leafTypes)
			}
			*diags = append(*diags, makeDiag("E_UNPROVEN_PROMOTION_GATE", u.unit, pc.prom.Span,
				fmt.Sprintf("Epistemic promotion gate promote_%s lacks precondition (require ...) guarantees (Z3 proved a counterexample promoting below threshold)", pc.prom.Kind),
				"Add a corresponding (require (and (>= (belief op) min_b) (<= (uncertainty op) max_u)) \"quorum_gate\") condition", "error",
				map[string]any{"promotion_kind": pc.prom.Kind, "input": badInput}))
		} else if pAns == "unsat" {
			// Deduplicate and record only after all branches of the same promote_* kind are proved.
		} else {
			promKindAllProven[pc.prom.Kind] = false
			recordBadSubQuery("promotion:"+pc.prom.Kind, pAns, pc.prom.Span)
		}
	}
	for _, kind := range promKindOrder {
		if promKindAllProven[kind] {
			appendProven("epistemic_promotion_proven:" + kind)
		}
	}

	allIdxProven := len(idxChecks) > 0 && !seenRE["runtime_enforced:index_bound"]
	for _, ic := range idxChecks {
		idxAns := firstWord(sec[fmt.Sprintf("__Q_idx_%d__", ic.idx)])
		if idxAns == "sat" {
			allIdxProven = false
			badInput := map[string]any{}
			if len(varNames) > 0 {
				badInput = parseGetValueStructured(sec[fmt.Sprintf("__V_idx_%d__", ic.idx)], u.inputs, leafTypes)
			}
			*diags = append(*diags, makeDiag("E_INDEX_OUT_OF_BOUNDS", u.unit, ic.ib.Span,
				"Vector index access (at ...) may go out of bounds under valid inputs (Z3 proved a counterexample with idx < 0 or idx >= len(vec))",
				"Add precondition (require (and (>= idx 0) (< idx (len vec))) \"idx_in_bounds\") to guarantee the index is in bounds", "error",
				map[string]any{"input": badInput}))
		} else if idxAns != "unsat" {
			allIdxProven = false
			recordBadSubQuery("index_bound", idxAns, ic.ib.Span)
		}
	}
	if allIdxProven {
		appendProven("index_in_bounds")
	}

	for _, oc := range ovfChecks {
		ovfAns := firstWord(sec[fmt.Sprintf("__Q_ovf_%d__", oc.idx)])
		if ovfAns == "sat" {
			badInput := map[string]any{}
			if len(varNames) > 0 {
				badInput = parseGetValueStructured(sec[fmt.Sprintf("__V_ovf_%d__", oc.idx)], u.inputs, leafTypes)
			}
			opLabel := "scale_mul"
			cur := oc.ob.Expr
			for cur != nil && cur.Kind == ExprCall && cur.Op == "let" && len(cur.Args) == 2 {
				cur = cur.Args[1]
			}
			if cur != nil && cur.Kind == ExprCall && cur.Op == "mul_bounded" {
				opLabel = "mul_bounded"
			}
			*diags = append(*diags, makeDiag("E_INT64_OVERFLOW", u.unit, oc.ob.Span,
				opLabel+" result may overflow 64-bit integer range under valid inputs (Z3 found an overflow counterexample)",
				"Add (require ...) constraints to cap inputs or reduce multipliers to avoid int64 overflow", "error",
				map[string]any{"input": badInput}))
		} else if ovfAns != "unsat" {
			recordBadSubQuery("scale_mul_overflow", ovfAns, oc.ob.Span)
		}
	}

	return solverStatus, proof
}

func VerifyRules(ast ProgramAst, useZ3 bool) ([]Diagnostic, string, []RuleProof) {
	var diags []Diagnostic
	var proofs []RuleProof
	z3 := "off"
	if useZ3 {
		z3 = "ok"
	}

	var units []verifiableUnit
	for _, r := range ast.Rules {
		units = append(units, verifiableUnit{unit: r.Name, kind: "rule", span: r.Span, sourceFile: r.SourceFile, inputs: r.Resolved, requires: r.Requires, promotions: r.Promotions, indexBounds: r.IndexBounds, scaleMulOverflows: r.ScaleMulOverflows})
	}
	for _, t := range ast.Transforms {
		units = append(units, verifiableUnit{unit: t.Name, kind: "transform", span: t.Span, sourceFile: t.SourceFile, inputs: t.ResolvedInputs, requires: t.Requires, outputs: t.ResolvedOutputs, emits: t.Emits, ensures: t.Ensures, promotions: t.Promotions, indexBounds: t.IndexBounds, scaleMulOverflows: t.ScaleMulOverflows})
	}
	for _, m := range ast.Memories {
		units = append(units, verifiableUnit{unit: m.Name, kind: "memory", span: m.Span, sourceFile: m.SourceFile, inputs: m.Resolved, requires: m.Invariants, promotions: m.Promotions, indexBounds: m.IndexBounds, scaleMulOverflows: m.ScaleMulOverflows})
	}

	// If Z3 is enabled but no z3 binary is found, report an explicit fail-closed error even for an empty unit set.
	if useZ3 && len(units) > 0 && !ruleZ3Available() {
		diags = append(diags, makeDiag("E_Z3_UNAVAILABLE", units[0].unit, units[0].span,
			"Formal verification (--z3) is enabled, but no usable Z3 solver binary was found (fail-closed)",
			"Install z3 and add it to PATH, or set ALANG_Z3_PATH to the absolute path of the z3 binary", "error", nil))
		return diags, "unavailable", proofs
	}

	for _, u := range units {
		unitDiagStart := len(diags)
		nodes, domEdges := domainGraph(u.inputs)
		type reqEdges struct {
			req   RequireClause
			edges []dEdge
		}
		perReq := make([]reqEdges, len(u.requires))
		for i, req := range u.requires {
			var es []dEdge
			extractDiffEdges(req.Expr, &es, req.Code)
			perReq[i] = reqEdges{req: req, edges: es}
		}

		hasContradiction := false
		for _, pr := range perReq {
			combined := append(slices.Clone(domEdges), pr.edges...)
			if cyc := findNegativeCycle(nodes, combined); cyc != nil {
				hasContradiction = true
				diags = append(diags, makeDiag("E_UNSAT_REQUIRE", u.unit, pr.req.Span,
					`require "`+pr.req.Code+`" can never hold within the type bounds (proved UNSAT)`, "Widen the type bounds or fix this condition", "error", cycleInfo(cyc)))
			}
		}
		if !hasContradiction {
			all := slices.Clone(domEdges)
			for _, pr := range perReq {
				all = append(all, pr.edges...)
			}
			if cyc := findNegativeCycle(nodes, all); cyc != nil {
				hasContradiction = true
				info := cycleInfo(cyc)
				codes := info["conflicting_requires"].([]string)
				diags = append(diags, makeDiag("E_RULE_CONTRADICTION", u.unit, u.span,
					u.kind+" "+u.unit+" conditions are mutually contradictory: no input can simultaneously satisfy ["+strings.Join(codes, ", ")+"] (Bellman-Ford negative cycle proof)",
					"Remove or fix conflicting require clauses; constraint_cycle above lists the contradictory chain", "error", info))
			}
		}

		tautCodes := map[string]bool{}
		for _, pr := range perReq {
			e := pr.req.Expr
			if e.Kind != ExprCall || (e.Op != "<=" && e.Op != "<" && e.Op != ">=" && e.Op != ">") {
				continue
			}
			l, r := e.Args[0], e.Args[1]
			if l.Ty == nil || r.Ty == nil {
				continue
			}
			okInt := l.Ty.Kind == TyInt && r.Ty.Kind == TyInt
			okDate := l.Ty.Kind == TyDate && r.Ty.Kind == TyDate
			okDec := l.Ty.Kind == TyDecimal && r.Ty.Kind == TyDecimal && l.Ty.Scale == r.Ty.Scale
			if !okInt && !okDate && !okDec {
				continue
			}
			a, okA := termOf(l)
			b, okB := termOf(r)
			if !okA || !okB {
				continue
			}
			var neg dEdge
			switch e.Op {
			case "<=":
				neg = dLe(b, a, -1, "neg", "")
			case "<":
				neg = dLe(b, a, 0, "neg", "")
			case ">=":
				neg = dLe(a, b, -1, "neg", "")
			case ">":
				neg = dLe(a, b, 0, "neg", "")
			}
			if findNegativeCycle(nodes, append(slices.Clone(domEdges), neg)) != nil {
				tautCodes[pr.req.Code] = true
				diags = append(diags, makeDiag("W_TAUTOLOGY", u.unit, pr.req.Span,
					`require "`+pr.req.Code+`" is always true within the type bounds and never rejects any input`, "Remove this require or tighten the type bounds so it is meaningful", "warning", nil))
			}
		}

		if useZ3 && z3 != "unavailable" {
			st, proof := runUnitZ3(u, &diags, tautCodes, hasContradiction)
			if st == "unavailable" {
				z3 = "unavailable"
			} else {
				if st != "ok" && z3 == "ok" {
					z3 = st
				}
				if proof != nil {
					proofs = append(proofs, *proof)
				}
			}
		}
		tagDiagsFile(&diags, unitDiagStart, u.sourceFile)
	}
	return diags, z3, proofs
}
