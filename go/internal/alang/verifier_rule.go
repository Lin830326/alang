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
	unit        string
	kind        string
	span        Span
	sourceFile  string
	inputs      []ResolvedField
	requires    []RequireClause
	outputs     []ResolvedField
	emits       []EmitClause
	ensures     []RequireClause
	promotions  []PromotionObligation
	indexBounds []IndexBoundObligation
}

const (
	dZero        = "ZERO"
	dayMin       = int64(0)
	dayMax       = int64(36524)
	maxVecUnroll = int64(32)
	maxSmtDepth  = 256
	epoch2000Off = int64(10957) // 2000-01-01 相對於 1970-01-01 的日數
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

// daysFromCivil 使用 Howard Hinnant 純整數演算法，計算西曆日期相對於 1970-01-01 的精確日數（無 290 年 time.Duration 溢位）。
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

// civilFromDays 為 daysFromCivil 之純整數反函式，將相對於 1970-01-01 的日數還原為 (year, month, day)。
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

// ParseIsoDateDays 嚴格驗證 YYYY-MM-DD 西曆日期（年份 0001..9999 且月日真實存在）並回傳相對於 2000-01-01 的精確整數日數。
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

// ---------- 差值約束（Bellman-Ford，全面使用 big.Int 防止 MinInt64 / 大數溢位假負環） ----------

func pow10(scale int) int64 {
	p := int64(1)
	for range scale {
		p *= 10
	}
	return p
}

func termOf(e *Expr) (dTerm, bool) {
	switch e.Kind {
	case ExprInt:
		return dTerm{node: dZero, off: big.NewInt(e.Int)}, true
	case ExprDec:
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return dTerm{node: dZero, off: big.NewInt(e.Ty.Min)}, true
		}
		return dTerm{}, false
	case ExprVar:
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
		case "date":
			if e.Args[0].Kind == ExprStr {
				return dTerm{node: dZero, off: big.NewInt(IsoToDay(e.Args[0].Str))}, true
			}
		case "len":
			a := e.Args[0]
			if a.Kind == ExprVar && a.Ty != nil && a.Ty.Kind == TyStr {
				return dTerm{node: "len:" + a.Name, off: big.NewInt(0)}, true
			}
			if a.Kind == ExprStr {
				return dTerm{node: dZero, off: big.NewInt(int64(utf8.RuneCountInString(a.Str)))}, true
			}
		case "+", "-":
			l, okL := termOf(e.Args[0])
			r, okR := termOf(e.Args[1])
			if !okL || !okR {
				return dTerm{}, false
			}
			if e.Op == "+" {
				if r.node == dZero {
					return dTerm{node: l.node, off: new(big.Int).Add(l.off, r.off)}, true
				}
				if l.node == dZero {
					return dTerm{node: r.node, off: new(big.Int).Add(l.off, r.off)}, true
				}
				return dTerm{}, false
			}
			if r.node == dZero {
				return dTerm{node: l.node, off: new(big.Int).Sub(l.off, r.off)}, true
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
				dEdge{from: dZero, to: n, w: big.NewInt(dayMax), label: "domain " + f.Name + " <= 2099-12-31"},
				dEdge{from: n, to: dZero, w: big.NewInt(-dayMin), label: "domain " + f.Name + " >= 2000-01-01"},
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

// ---------- SMT-LIB2（含 record / opinion / vec / scale_mul / decay / ensures / promotion） ----------

func canSmtElem(e *Expr) bool {
	if e == nil {
		return false
	}
	if e.Kind == ExprCall {
		if e.Op == "record_lit" {
			for _, a := range e.Args {
				if !canSmtElem(a) {
					return false
				}
			}
			return true
		}
		if e.Op == "vec_lit" {
			return canSmtVec(e)
		}
	}
	return canSmt(e)
}

func canSmtRecordExpr(e *Expr) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case ExprVar:
		return true
	case ExprCall:
		switch e.Op {
		case "get":
			return canSmtRecordExpr(e.Args[0])
		case "at":
			return canSmtVec(e.Args[0]) && canSmt(e.Args[1])
		case "record_lit":
			for _, a := range e.Args {
				if !canSmtElem(a) {
					return false
				}
			}
			return true
		case "if":
			return canSmt(e.Args[0]) && canSmtRecordExpr(e.Args[1]) && canSmtRecordExpr(e.Args[2])
		case "promote_quorum", "promote_verified":
			return canSmtRecordExpr(e.Args[0])
		}
	}
	return false
}

func canSmtVecLen(e *Expr) bool {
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
			return canSmtRecordExpr(e.Args[0])
		case "at":
			return canSmtVec(e.Args[0]) && canSmt(e.Args[1])
		case "if":
			return canSmt(e.Args[0]) && canSmtVecLen(e.Args[1]) && canSmtVecLen(e.Args[2])
		case "promote_quorum", "promote_verified":
			return canSmtVecLen(e.Args[0])
		}
	}
	return false
}

func canSmtVec(e *Expr) bool {
	if e == nil || e.Ty == nil || e.Ty.Kind != TyVec || e.Ty.Max > maxVecUnroll {
		return false
	}
	switch e.Kind {
	case ExprVar:
		return true
	case ExprCall:
		switch e.Op {
		case "vec_lit":
			if int64(len(e.Args)) > maxVecUnroll {
				return false
			}
			for _, a := range e.Args {
				if !canSmtElem(a) {
					return false
				}
			}
			return true
		case "get":
			return canSmtRecordExpr(e.Args[0])
		case "at":
			return canSmtVec(e.Args[0]) && canSmt(e.Args[1])
		case "if":
			return canSmt(e.Args[0]) && canSmtVec(e.Args[1]) && canSmtVec(e.Args[2])
		case "promote_quorum", "promote_verified":
			return canSmtVec(e.Args[0])
		}
	}
	return false
}

func canSmtStructType(ty *RType) bool {
	if ty == nil {
		return true
	}
	switch ty.Kind {
	case TyVec:
		return ty.Elem != nil && ty.Max <= maxVecUnroll && canSmtStructType(ty.Elem)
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

func canSmtComparable(e *Expr) bool {
	if e == nil {
		return false
	}
	if e.Ty != nil {
		switch e.Ty.Kind {
		case TyVec:
			return canSmtVec(e) && canSmtStructType(e.Ty)
		case TyRecord:
			return canSmtRecordExpr(e) && canSmtStructType(e.Ty)
		case TyOpinion:
			return canSmt(e)
		}
	}
	return canSmt(e)
}

func canSmt(e *Expr) bool {
	if e == nil {
		return false
	}
	if e.Kind != ExprCall {
		return true
	}
	switch e.Op {
	case "trim", "upper", "lower", "consensus", "record_lit":
		return false
	case "expected_prob":
		// expected_prob = b + floor(u*a/1e6)：僅在 a 為常數時維持線性 QF_LIA
		if e.Args[0].Kind == ExprCall && e.Args[0].Op == "opinion" && e.Args[0].Args[3].Kind == ExprInt {
			return canSmt(e.Args[0])
		}
		return false
	case "=", "!=", "in":
		for _, a := range e.Args {
			if !canSmtComparable(a) {
				return false
			}
		}
		return true
	case "len":
		if e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
			return canSmtVecLen(e.Args[0])
		}
		return canSmt(e.Args[0])
	case "get":
		return canSmtRecordExpr(e.Args[0])
	case "vec_lit":
		return canSmtVec(e)
	case "at":
		return canSmtVec(e.Args[0]) && canSmt(e.Args[1])
	case "vec_sum", "vec_map_sum":
		return canSmtVec(e.Args[0])
	case "forall_vec", "exists_vec":
		return canSmtVec(e.Args[0]) && canSmt(e.Args[1])
	}
	for _, a := range e.Args {
		if !canSmt(a) {
			return false
		}
	}
	return true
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
	var sb strings.Builder
	sb.Grow(len(s) + 2)
	sb.WriteByte('"')
	for _, r := range s {
		switch {
		case r == '"':
			sb.WriteString(`""`)
		case r == '\\':
			// SMT-LIB 2.6 將 \u{...} 視為 Unicode 跳脫，故字面反斜線必須編碼為 \u{5c}，防止 \u{61} 與 "a" 誤判相等
			sb.WriteString(`\u{5c}`)
		case r < 0x20 || r == 0x7f:
			// 包含 0x1a (Windows Ctrl-Z EOF)、換行與 NUL 皆轉義為 \u{<hex>}，防止截斷常駐 Z3 stdin 管線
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

func smtScaleMul(valExpr string, num, denom int64, mode string) string {
	prod := fmt.Sprintf("(* %s %s)", valExpr, smtInt(num))
	d := smtInt(denom)
	q := fmt.Sprintf("(div %s %s)", prod, d)
	r := fmt.Sprintf("(mod %s %s)", prod, d)
	switch mode {
	case "round_floor":
		return q
	case "round_ceil":
		return fmt.Sprintf("(let ((__q %s) (__r %s)) (ite (= __r 0) __q (+ __q 1)))", q, r)
	case "round_half_even":
		return fmt.Sprintf("(let ((__q %s) (__r %s)) (ite (< (* 2 __r) %s) __q (ite (> (* 2 __r) %s) (+ __q 1) (ite (= (mod __q 2) 0) __q (+ __q 1)))))", q, r, d, d)
	default:
		return q
	}
}

type boundExpr struct {
	e   *Expr
	ctx *smtCtx
}

type smtCtx struct {
	sym  map[string]string
	expr map[string]boundExpr
}

func newSmtCtx(subst map[string]string) *smtCtx {
	if len(subst) == 0 {
		return nil
	}
	return &smtCtx{sym: subst}
}

func (c *smtCtx) clone() *smtCtx {
	nc := &smtCtx{
		sym:  map[string]string{},
		expr: map[string]boundExpr{},
	}
	if c != nil {
		for k, v := range c.sym {
			nc.sym[k] = v
		}
		for k, v := range c.expr {
			nc.expr[k] = v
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

func resolveVecExpr(e *Expr, ctx *smtCtx) (*Expr, *smtCtx) {
	return resolveVecExprCtx(e, ctx, 0)
}

func resolveVecExprCtx(e *Expr, ctx *smtCtx, depth int) (*Expr, *smtCtx) {
	for steps := depth; e != nil && steps < maxSmtDepth; steps++ {
		if e.Kind == ExprCall && (e.Op == "promote_quorum" || e.Op == "promote_verified") {
			e = e.Args[0]
			continue
		}
		if e.Kind == ExprVar {
			if be, ok := ctx.lookupExpr(e.Name); ok {
				e = be.e
				ctx = be.ctx
				continue
			}
		}
		break
	}
	return e, ctx
}

func smtPathExprCtx(e *Expr, ctx *smtCtx) string {
	if e.Kind == ExprVar {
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
	return "unknown"
}

func smtPathExpr(e *Expr, subst map[string]string) string {
	return smtPathExprCtx(e, newSmtCtx(subst))
}

func smtBuildAtIte(idxSmt string, elems []string, fallbackTy *RType) string {
	if len(elems) == 0 {
		return smtDefaultVal(fallbackTy)
	}
	acc := smtDefaultVal(fallbackTy)
	for i := len(elems) - 1; i >= 0; i-- {
		acc = fmt.Sprintf("(ite (= __idx %d) %s %s)", i, elems[i], acc)
	}
	return fmt.Sprintf("(let ((__idx %s)) %s)", idxSmt, acc)
}

func smtVecLen(e *Expr, ctx *smtCtx) string {
	return smtVecLenCtx(e, ctx, 0)
}

func smtVecLenCtx(e *Expr, ctx *smtCtx, depth int) string {
	if depth >= maxSmtDepth {
		return "0"
	}
	v, vctx := resolveVecExprCtx(e, ctx, depth)
	if v == nil {
		return "0"
	}
	if v.Kind == ExprCall {
		switch v.Op {
		case "vec_lit":
			return smtInt(int64(len(v.Args)))
		case "if":
			return fmt.Sprintf("(ite %s %s %s)", smtExprCtxD(v.Args[0], vctx, depth+1), smtVecLenCtx(v.Args[1], vctx, depth+1), smtVecLenCtx(v.Args[2], vctx, depth+1))
		case "get":
			return smtFieldAccessCtx(v.Args[0], []string{v.Name, "len"}, &RType{Kind: TyInt}, vctx, depth+1)
		case "at":
			idxSmt := smtExprCtxD(v.Args[1], vctx, depth+1)
			return smtAtFieldAccessWithIdx(v.Args[0], idxSmt, []string{"len"}, &RType{Kind: TyInt}, vctx, depth+1)
		}
	}
	return smtPathExprCtx(v, vctx) + "__len"
}

func smtAtFieldAccess(vecExpr, idxExpr *Expr, fields []string, resTy *RType, ctx *smtCtx) string {
	idxSmt := smtExprCtxD(idxExpr, ctx, 0)
	return smtAtFieldAccessWithIdx(vecExpr, idxSmt, fields, resTy, ctx, 0)
}

func smtAtFieldAccessWithIdx(vecExpr *Expr, idxSmt string, fields []string, resTy *RType, ctx *smtCtx, depth int) string {
	if depth >= maxSmtDepth {
		return smtDefaultVal(resTy)
	}
	v, vctx := resolveVecExprCtx(vecExpr, ctx, depth)
	if v == nil {
		return smtDefaultVal(resTy)
	}
	if v.Kind == ExprCall && v.Op == "if" {
		// 關鍵：v 已於 vctx 中展開（如輸出同名遮蔽輸入），遞迴兩分支必須傳遞 vctx（而非外層 ctx）並沿用已求值的 idxSmt，徹底避免無限遞迴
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
		return smtBuildAtIte(idxSmt, elems, resTy)
	}
	if v.Ty == nil || v.Ty.Kind != TyVec || v.Ty.Max <= 0 {
		return smtDefaultVal(resTy)
	}
	maxN := int(v.Ty.Max)
	if int64(maxN) > maxVecUnroll {
		maxN = int(maxVecUnroll)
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
	return smtBuildAtIte(idxSmt, elems, resTy)
}

func smtFieldAccess(e *Expr, fields []string, resTy *RType, ctx *smtCtx) string {
	return smtFieldAccessCtx(e, fields, resTy, ctx, 0)
}

func smtFieldAccessCtx(e *Expr, fields []string, resTy *RType, ctx *smtCtx, depth int) string {
	if e == nil || depth >= maxSmtDepth {
		return smtDefaultVal(resTy)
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
			return smtDefaultVal(resTy)
		case "at":
			idxSmt := smtExprCtxD(e.Args[1], ctx, depth+1)
			return smtAtFieldAccessWithIdx(e.Args[0], idxSmt, fields, resTy, ctx, depth+1)
		case "if":
			return fmt.Sprintf("(ite %s %s %s)",
				smtExprCtxD(e.Args[0], ctx, depth+1),
				smtFieldAccessCtx(e.Args[1], fields, resTy, ctx, depth+1),
				smtFieldAccessCtx(e.Args[2], fields, resTy, ctx, depth+1),
			)
		case "promote_quorum", "promote_verified":
			return smtFieldAccessCtx(e.Args[0], fields, resTy, ctx, depth+1)
		}
	}
	return smtDefaultVal(resTy)
}

func smtVecSum(vecExpr *Expr, field string, ctx *smtCtx) string {
	return smtVecSumCtx(vecExpr, field, ctx, 0)
}

func smtVecSumCtx(vecExpr *Expr, field string, ctx *smtCtx, depth int) string {
	if depth >= maxSmtDepth {
		return "0"
	}
	v, vctx := resolveVecExprCtx(vecExpr, ctx, depth)
	if v == nil {
		return "0"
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
	if v.Ty == nil || v.Ty.Kind != TyVec || v.Ty.Max <= 0 {
		return "0"
	}
	maxN := int(v.Ty.Max)
	if int64(maxN) > maxVecUnroll {
		maxN = int(maxVecUnroll)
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
		return emptyVal
	}
	v, vctx := resolveVecExprCtx(vecExpr, vecCtx, depth)
	if v == nil {
		return emptyVal
	}
	if v.Kind == ExprCall && v.Op == "if" {
		// 關鍵：vec 分支走 vctx 避免同名遮蔽無限遞迴，同時保留 bodyCtx 供量詞主體解析其餘輸出變數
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
			sub := bodyCtx.clone()
			delete(sub.sym, varName)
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
	if v.Ty == nil || v.Ty.Kind != TyVec || v.Ty.Max <= 0 {
		return emptyVal
	}
	maxN := int(v.Ty.Max)
	if int64(maxN) > maxVecUnroll {
		maxN = int(maxVecUnroll)
	}
	base := smtPathExprCtx(v, vctx)
	lenSmt := base + "__len"
	clauses := make([]string, maxN)
	for i := 0; i < maxN; i++ {
		sub := bodyCtx.clone()
		delete(sub.expr, varName)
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

// smtOpinionCompCtx 回傳 opinion 運算式的指定分量（"b" | "d" | "u" | "a"）之 SMT-LIB2 表示。
func smtOpinionCompCtx(e *Expr, comp string, ctx *smtCtx) string {
	return smtOpinionCompCtxD(e, comp, ctx, 0)
}

func smtOpinionCompCtxD(e *Expr, comp string, ctx *smtCtx, depth int) string {
	if e == nil || depth >= maxSmtDepth {
		return "0"
	}
	if e.Kind == ExprVar {
		if be, ok := ctx.lookupExpr(e.Name); ok {
			return smtOpinionCompCtxD(be.e, comp, be.ctx, depth+1)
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
		case "decay":
			f := e.Args[1].Int
			b0 := smtOpinionCompCtxD(e.Args[0], "b", ctx, depth+1)
			d0 := smtOpinionCompCtxD(e.Args[0], "d", ctx, depth+1)
			nb := smtScaleMul(b0, f, OpinionScale, "round_floor")
			nd := smtScaleMul(d0, f, OpinionScale, "round_floor")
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
		case "promote_quorum", "promote_verified":
			return smtOpinionCompCtxD(e.Args[0], comp, ctx, depth+1)
		}
	}
	return "0"
}

// smtEqCtx 針對純量、TyVec（含 vec_lit 逐元素展開）、TyRecord（逐欄位）與 TyOpinion（四分量）產生精確的 SMT-LIB2 結構相等約束。
func smtEqCtx(l, r *Expr, lctx, rctx *smtCtx, depth int) string {
	if depth >= maxSmtDepth || l == nil || r == nil {
		return "false"
	}
	l, lctx = resolveVecExprCtx(l, lctx, depth)
	r, rctx = resolveVecExprCtx(r, rctx, depth)
	if l == nil || r == nil {
		return "false"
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
			// 兩邊皆為 vec_lit 時直接比較長度並逐元素展開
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
			lenL := smtVecLenCtx(l, lctx, depth+1)
			lenR := smtVecLenCtx(r, rctx, depth+1)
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
			elemTy := ty.Elem
			if elemTy == nil && r.Ty != nil {
				elemTy = r.Ty.Elem
			}
			vecElemAt := func(v *Expr, vctx *smtCtx, idx int) (*Expr, *smtCtx) {
				if v.Kind == ExprCall && v.Op == "vec_lit" && idx < len(v.Args) {
					return v.Args[idx], vctx
				}
				if v.Kind == ExprVar || (v.Kind == ExprCall && v.Op == "get") {
					base := smtPathExprCtx(v, vctx)
					return &Expr{Kind: ExprVar, Name: "__elem", Ty: elemTy}, &smtCtx{sym: map[string]string{"__elem": fmt.Sprintf("%s__elem_%d", base, idx)}}
				}
				return &Expr{
					Kind: ExprCall,
					Op:   "at",
					Args: []*Expr{v, {Kind: ExprInt, Int: int64(idx), Ty: &RType{Kind: TyInt, Min: int64(idx), Max: int64(idx)}}},
					Ty:   elemTy,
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

// smtOpinionComp 回傳 opinion 運算式的指定分量（"b" | "d" | "u" | "a"）之 SMT-LIB2 表示。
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
	if e == nil || depth >= maxSmtDepth {
		return smtDefaultVal(nil)
	}
	switch e.Kind {
	case ExprInt:
		return smtInt(e.Int)
	case ExprDec:
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return smtInt(e.Ty.Min)
		}
		return "0"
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
		if rep, ok := ctx.lookupSym(e.Name); ok {
			return rep
		}
		return e.Name
	case ExprCall:
		switch e.Op {
		case "date":
			return smtInt(IsoToDay(e.Args[0].Str))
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
		case "vec_lit":
			// 獨立出現時回傳其長度常數；在 =/!=/in/len/at/vec_sum/vec_map_sum/forall_vec/exists_vec 中已完整展開
			return smtInt(int64(len(e.Args)))
		case "len":
			if e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				return smtVecLenCtx(e.Args[0], ctx, depth+1)
			}
			return "(str.len " + smtExprCtxD(e.Args[0], ctx, depth+1) + ")"
		case "scale_mul":
			return smtScaleMul(smtExprCtxD(e.Args[0], ctx, depth+1), e.Args[1].Int, e.Args[2].Int, e.RoundMode)
		case "belief":
			return smtOpinionCompCtxD(e.Args[0], "b", ctx, depth+1)
		case "disbelief":
			return smtOpinionCompCtxD(e.Args[0], "d", ctx, depth+1)
		case "uncertainty":
			return smtOpinionCompCtxD(e.Args[0], "u", ctx, depth+1)
		case "expected_prob":
			b := smtOpinionCompCtxD(e.Args[0], "b", ctx, depth+1)
			u := smtOpinionCompCtxD(e.Args[0], "u", ctx, depth+1)
			aConst := e.Args[0].Args[3].Int
			return fmt.Sprintf("(+ %s %s)", b, smtScaleMul(u, aConst, OpinionScale, "round_floor"))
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
		case "<", "<=", ">", ">=", "+", "-":
			return "(" + e.Op + " " + a[0] + " " + a[1] + ")"
		case "date_diff":
			return "(- " + a[0] + " " + a[1] + ")"
		case "min":
			return "(let ((__a " + a[0] + ") (__b " + a[1] + ")) (ite (<= __a __b) __a __b))"
		case "max":
			return "(let ((__a " + a[0] + ") (__b " + a[1] + ")) (ite (>= __a __b) __a __b))"
		case "abs":
			return "(let ((__a " + a[0] + ")) (ite (< __a 0) (- __a) __a))"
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
	return "true"
}

// smtLeafVar 記錄展平後的 SMT 葉節點變數及其所屬型別，供 get-value 還原巢狀結構。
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
			fmt.Sprintf("(assert (and (>= %s %d) (<= %s %d)))", name, dayMin, name, dayMax),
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

func smtDeclare(name string, ty RType) []string {
	var dummy []smtLeafVar
	return smtDeclareLeaves(name, ty, &dummy)
}

func GenerateSmtLib2(name string, inputs []ResolvedField, requires []RequireClause) string {
	lines := []string{"; alang -> SMT-LIB2：" + sanitizeSmtComment(name), "(set-logic ALL)"}
	for _, f := range inputs {
		lines = append(lines, smtDeclare(f.Name, f.Ty)...)
	}
	for _, req := range requires {
		lines = append(lines, `; require "`+sanitizeSmtComment(req.Code)+`"`)
		if canSmt(req.Expr) {
			lines = append(lines, "(assert "+smtExpr(req.Expr)+")")
		} else {
			lines = append(lines, "; (skipped: 含非 SMT 運算子)")
		}
	}
	lines = append(lines, "(check-sat)", "(get-model)")
	return strings.Join(lines, "\n") + "\n"
}

// ---------- Z3 輸出 S-expr 與值反解 ----------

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
					// 解碼 SMT-LIB 2.6 \u{hex} 與 \uXXXX 字串跳脫序列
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
		start := i
		for i < len(text) && text[i] != ' ' && text[i] != '\t' && text[i] != '\n' && text[i] != '\r' && text[i] != '(' && text[i] != ')' && text[i] != '"' {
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

func parseGetValueStructured(block string, inputs []ResolvedField, leafTypes map[string]RType) map[string]any {
	flat := map[string]any{}
	idx := strings.IndexByte(block, '(')
	if idx >= 0 {
		if sx, ok := parseSmtSx(block[idx:]); ok && sx.isLst {
			for _, pair := range sx.items {
				if !pair.isLst || len(pair.items) != 2 || pair.items[0].isLst || pair.items[0].isStr {
					continue
				}
				ty, exists := leafTypes[pair.items[0].atom]
				if !exists {
					continue
				}
				flat[pair.items[0].atom] = smtValToGo(pair.items[1], ty)
			}
		}
	}
	out := make(map[string]any, len(inputs))
	for _, f := range inputs {
		out[f.Name] = reconstructFieldVal(f.Name, f.Ty, flat)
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
			if cur != "" {
				sec[cur] = strings.TrimSpace(strings.Join(buf, "\n"))
			}
			cur = m[1]
			buf = nil
		} else if cur != "" {
			buf = append(buf, line)
		}
	}
	if cur != "" {
		sec[cur] = strings.TrimSpace(strings.Join(buf, "\n"))
	}
	return sec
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
		if e.Op == "forall_vec" || e.Op == "exists_vec" {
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

func runUnitZ3(u verifiableUnit, diags *[]Diagnostic, tautologyCodes map[string]bool, hasContradiction bool) (string, *RuleProof) {
	if !defaultZ3Pool.Available() {
		return "unavailable", nil
	}
	var leaves []smtLeafVar
	lines := []string{"(set-option :produce-unsat-cores true)", "(set-logic ALL)"}
	inputNames := make(map[string]bool, len(u.inputs))
	for _, f := range u.inputs {
		inputNames[f.Name] = true
		lines = append(lines, smtDeclareLeaves(f.Name, f.Ty, &leaves)...)
	}
	leafTypes := make(map[string]RType, len(leaves))
	varNames := make([]string, len(leaves))
	for i, lf := range leaves {
		leafTypes[lf.smtName] = lf.ty
		varNames[i] = lf.smtName
	}
	varList := strings.Join(varNames, " ")

	type smtReq struct {
		req RequireClause
		idx int
		sym string
	}
	var smtReqs []smtReq
	var allProps []string
	for idx, req := range u.requires {
		if canSmt(req.Expr) {
			sym := fmt.Sprintf("__p%d", idx)
			smtReqs = append(smtReqs, smtReq{req: req, idx: idx, sym: sym})
			allProps = append(allProps, sym)
		} else if u.kind == "memory" {
			*diags = append(*diags, makeDiag("E_MEMORY_SMT_UNSUPPORTED", u.unit, req.Span,
				fmt.Sprintf("memory %s 的 invariant %q 含 Z3 不支援之運算子（或超過 vec 展開上限 %d），無法進行形式化演化驗證", u.unit, req.Code, maxVecUnroll),
				"將條件改寫為 Z3 可驗證之線性／布林／有界向量 (<=32) 約束", "error", nil))
		}
	}

	type oobCheck struct {
		field string
		ty    RType
		expr  *Expr
		sym   string
	}
	var intOutChecks []oobCheck
	outSubst := map[string]string{}
	ensCtx := &smtCtx{sym: map[string]string{}, expr: map[string]boundExpr{}}
	safeOutCtx := &smtCtx{sym: map[string]string{}, expr: map[string]boundExpr{}}
	allowedIdxVars := make(map[string]bool, len(u.inputs)+len(u.outputs))
	allowedEnsVars := make(map[string]bool, len(u.inputs)+len(u.outputs))
	for k := range inputNames {
		allowedIdxVars[k] = true
		allowedEnsVars[k] = true
	}
	boundOutputs := map[string]bool{}
	for _, o := range u.outputs {
		for _, em := range u.emits {
			if em.Field == o.Name && (canSmt(em.Expr) || canSmtElem(em.Expr)) {
				boundOutputs[o.Name] = true
				ensCtx.expr[o.Name] = boundExpr{e: em.Expr, ctx: nil}
				if !inputNames[o.Name] {
					safeOutCtx.expr[o.Name] = boundExpr{e: em.Expr, ctx: nil}
					allowedIdxVars[o.Name] = true
				}
				if canSmt(em.Expr) {
					if o.Ty.Kind != TyVec && o.Ty.Kind != TyRecord && o.Ty.Kind != TyOpinion {
						outSubst[o.Name] = smtExpr(em.Expr)
						ensCtx.sym[o.Name] = outSubst[o.Name]
						if !inputNames[o.Name] {
							safeOutCtx.sym[o.Name] = outSubst[o.Name]
						}
					}
					if o.Ty.Kind == TyInt || o.Ty.Kind == TyDecimal {
						intOutChecks = append(intOutChecks, oobCheck{field: o.Name, ty: o.Ty, expr: em.Expr, sym: "__oob_" + o.Name})
					}
				}
			}
		}
	}
	for _, o := range u.outputs {
		if boundOutputs[o.Name] {
			allowedEnsVars[o.Name] = true
		} else {
			// 若輸出與輸入同名但該輸出無法編碼為 SMT，必須移除輸入遮蔽，避免 ensures / at 誤讀取同名輸入
			delete(allowedEnsVars, o.Name)
		}
	}

	type ensCheck struct {
		ens RequireClause
		idx int
		sym string
	}
	var ensChecks []ensCheck
	for idx, ens := range u.ensures {
		if canSmt(ens.Expr) && exprFreeVarsDefined(ens.Expr, allowedEnsVars) {
			sym := fmt.Sprintf("__ens_viol_%d", idx)
			ensChecks = append(ensChecks, ensCheck{ens: ens, idx: idx, sym: sym})
		} else {
			*diags = append(*diags, makeDiag("W_SMT_UNSUPPORTED_OBLIGATION", u.unit, ens.Span,
				fmt.Sprintf("後置條件 ensures %q 無法編碼為 SMT 約束，Z3 未能證明其成立", ens.Code),
				"改寫 ensures 表達式為 Z3 可驗證形式，或補齊可驗證之中間欄位", "warning", nil))
		}
	}

	type promCheck struct {
		prom PromotionObligation
		idx  int
		sym  string
	}
	var promChecks []promCheck
	for idx, p := range u.promotions {
		var condSmt string
		if p.Kind == "quorum" && canSmt(p.OpExpr) {
			b := smtOpinionComp(p.OpExpr, "b", nil)
			uc := smtOpinionComp(p.OpExpr, "u", nil)
			condSmt = fmt.Sprintf("(and (>= %s %s) (<= %s %s))", b, smtInt(p.MinBelief), uc, smtInt(p.MaxUncertainty))
		} else if p.Kind == "verified" && canSmt(p.GuardExpr) {
			condSmt = smtExpr(p.GuardExpr)
		}
		if condSmt != "" {
			sym := fmt.Sprintf("__prom_viol_%d", idx)
			lines = append(lines, "(declare-const "+sym+" Bool)", "(assert (= "+sym+" (not "+condSmt+")))")
			promChecks = append(promChecks, promCheck{prom: p, idx: idx, sym: sym})
		} else {
			*diags = append(*diags, makeDiag("W_SMT_UNSUPPORTED_OBLIGATION", u.unit, p.Span,
				fmt.Sprintf("認知晉升閘門 promote_%s 條件無法編碼為 SMT 約束，Z3 未能驗證門檻守衛", p.Kind),
				"確保 promote_* 條件僅使用 Z3 可驗證之確定性約束", "warning", nil))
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
		var ctxForIdx *smtCtx
		var allowedVars map[string]bool
		var assumpBase []string
		switch ib.Scope {
		case "ensures":
			ctxForIdx = ensCtx
			allowedVars = allowedEnsVars
			assumpBase = allProps
		case "emit":
			ctxForIdx = nil
			allowedVars = inputNames
			assumpBase = allProps
		case "require":
			ctxForIdx = nil
			allowedVars = inputNames
			if ib.RequireIdx >= 0 {
				for _, r := range smtReqs {
					if r.idx < ib.RequireIdx {
						assumpBase = append(assumpBase, r.sym)
					}
				}
			} else {
				assumpBase = allProps
			}
		default:
			ctxForIdx = safeOutCtx
			allowedVars = allowedIdxVars
			assumpBase = allProps
		}

		if canSmtVecLen(ib.VecExpr) && canSmt(ib.IdxExpr) &&
			exprFreeVarsDefined(ib.VecExpr, allowedVars) && exprFreeVarsDefined(ib.IdxExpr, allowedVars) {
			sym := fmt.Sprintf("__oob_idx_%d", idx)
			idxSmt := smtExprCtx(ib.IdxExpr, ctxForIdx)
			lenSmt := smtVecLen(ib.VecExpr, ctxForIdx)
			oobCond := fmt.Sprintf("(or (< %s 0) (>= %s %s))", idxSmt, idxSmt, lenSmt)
			var guardExprs []string
			for _, g := range ib.PathGuards {
				if g.Expr != nil && canSmt(g.Expr) && exprFreeVarsDefined(g.Expr, allowedVars) {
					gs := smtExprCtx(g.Expr, ctxForIdx)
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
			lines = append(lines,
				"(declare-const "+sym+" Bool)",
				fmt.Sprintf("(assert (= %s %s))", sym, condSmt),
			)
			idxChecks = append(idxChecks, idxCheck{ib: ib, idx: idx, sym: sym, assump: assumpBase})
		} else {
			*diags = append(*diags, makeDiag("W_SMT_UNSUPPORTED_OBLIGATION", u.unit, ib.Span,
				"向量索引 (at ...) 邊界無法編碼為 SMT 約束，Z3 未能證明不越界",
				"將索引與向量長度表達式改為 Z3 可驗證形式（vec 上限 <= 32）", "warning", nil))
		}
	}

	for _, r := range smtReqs {
		lines = append(lines, "(declare-const "+r.sym+" Bool)", "(assert (= "+r.sym+" "+smtExpr(r.req.Expr)+"))")
	}
	for _, oob := range intOutChecks {
		e := smtExpr(oob.expr)
		lines = append(lines, "(declare-const "+oob.sym+" Bool)",
			fmt.Sprintf("(assert (= %s (or (< %s %s) (> %s %s))))", oob.sym, e, smtInt(oob.ty.Min), e, smtInt(oob.ty.Max)))
	}
	for _, ec := range ensChecks {
		e := smtExprCtx(ec.ens.Expr, ensCtx)
		lines = append(lines, "(declare-const "+ec.sym+" Bool)", "(assert (= "+ec.sym+" (not "+e+")))")
	}

	assumeAll := "()"
	if len(allProps) > 0 {
		assumeAll = "(" + strings.Join(allProps, " ") + ")"
	}
	lines = append(lines, `(echo "__Q_main__")`, "(check-sat-assuming "+assumeAll+")")
	if len(varNames) > 0 {
		lines = append(lines, `(echo "__V_main__")`, "(get-value ("+varList+"))")
	}
	lines = append(lines, `(echo "__C_main__")`, "(get-unsat-core)")

	for _, r := range smtReqs {
		others := make([]string, len(allProps))
		for i, s := range allProps {
			if s == r.sym {
				others[i] = "(not " + s + ")"
			} else {
				others[i] = s
			}
		}
		lines = append(lines, fmt.Sprintf(`(echo "__Q_neg_%d__")`, r.idx), "(check-sat-assuming ("+strings.Join(others, " ")+"))")
		if len(varNames) > 0 {
			lines = append(lines, fmt.Sprintf(`(echo "__V_neg_%d__")`, r.idx), "(get-value ("+varList+"))")
		}
		lines = append(lines, fmt.Sprintf(`(echo "__Q_dom_%d__")`, r.idx), "(check-sat-assuming ((not "+r.sym+")))")
	}
	for _, oob := range intOutChecks {
		assump := append(slices.Clone(allProps), oob.sym)
		lines = append(lines, `(echo "__Q_oob_`+oob.field+`__")`, "(check-sat-assuming ("+strings.Join(assump, " ")+"))")
		if len(varNames) > 0 {
			lines = append(lines, `(echo "__V_oob_`+oob.field+`__")`, "(get-value ("+varList+"))")
		}
	}
	for _, ec := range ensChecks {
		assump := append(slices.Clone(allProps), ec.sym)
		lines = append(lines, fmt.Sprintf(`(echo "__Q_ens_%d__")`, ec.idx), "(check-sat-assuming ("+strings.Join(assump, " ")+"))")
		if len(varNames) > 0 {
			lines = append(lines, fmt.Sprintf(`(echo "__V_ens_%d__")`, ec.idx), "(get-value ("+varList+"))")
		}
	}
	for _, pc := range promChecks {
		assump := append(slices.Clone(allProps), pc.sym)
		lines = append(lines, fmt.Sprintf(`(echo "__Q_prom_%d__")`, pc.idx), "(check-sat-assuming ("+strings.Join(assump, " ")+"))")
		if len(varNames) > 0 {
			lines = append(lines, fmt.Sprintf(`(echo "__V_prom_%d__")`, pc.idx), "(get-value ("+varList+"))")
		}
	}
	for _, ic := range idxChecks {
		assump := append(slices.Clone(ic.assump), ic.sym)
		lines = append(lines, fmt.Sprintf(`(echo "__Q_idx_%d__")`, ic.idx), "(check-sat-assuming ("+strings.Join(assump, " ")+"))")
		if len(varNames) > 0 {
			lines = append(lines, fmt.Sprintf(`(echo "__V_idx_%d__")`, ic.idx), "(get-value ("+varList+"))")
		}
	}

	stdout, _, err := defaultZ3Pool.Query(strings.Join(lines, "\n"))
	if err != nil {
		if errors.Is(err, ErrZ3Unavailable) {
			return "unavailable", nil
		}
		*diags = append(*diags, makeDiag("E_Z3_TIMEOUT", u.unit, u.span,
			"Z3 求解逾時或異常中止："+err.Error(),
			"請將過大的單元拆分為多個小單元，或簡化約束條件", "error", nil))
		return "timeout", nil
	}

	sec := splitSections(stdout)
	mainAns := firstWord(sec["__Q_main__"])
	if mainAns != "sat" && mainAns != "unsat" {
		return "ok", nil
	}

	if mainAns == "unsat" {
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
				u.kind+" "+u.unit+" 的條件互相矛盾（z3 證明為 unsat）：["+strings.Join(coreCodes, ", ")+"]",
				"刪除或修正衝突的 require / invariant；unsat_core 列出最小衝突子集", "error",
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
		ProvenProperties:       []string{"all_requires_satisfiable"},
	}
	if len(varNames) > 0 {
		proof.Witness = parseGetValueStructured(sec["__V_main__"], u.inputs, leafTypes)
	} else {
		proof.Witness = map[string]any{}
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
					`require "`+r.req.Code+`" 在型別範圍內永遠為真，不會擋下任何輸入`, "刪除這條條件，或收緊型別範圍", "warning", nil))
			} else if domAns == "sat" {
				*diags = append(*diags, makeDiag("W_DEAD_REQUIRE", u.unit, r.req.Span,
					`require "`+r.req.Code+`" 已被其他條件吸收（死規則）：只要前面條件成立，它就永遠不會被觸發`,
					"刪除這條冗餘的條件，或調整條件範圍讓它獨立把關", "warning", nil))
			}
		}
	}
	if !hasDeadOrTaut && len(smtReqs) > 0 {
		proof.ProvenProperties = append(proof.ProvenProperties, "no_dead_requires")
	}

	for _, oob := range intOutChecks {
		oobAns := firstWord(sec["__Q_oob_"+oob.field+"__"])
		if oobAns == "sat" {
			badInput := map[string]any{}
			if len(varNames) > 0 {
				badInput = parseGetValueStructured(sec["__V_oob_"+oob.field+"__"], u.inputs, leafTypes)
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
				fmt.Sprintf("輸出欄位 %s 在合法輸入下仍可能超出宣告範圍 [%s..%s]", oob.field, minText, maxText),
				"補上 (require ...) 限制輸入關係，或放寬 outputs "+oob.field+" 的範圍", "error",
				map[string]any{"field": oob.field, "allowed_range": []any{minShown, maxShown}, "input": badInput}))
		} else if oobAns == "unsat" {
			proof.ProvenProperties = append(proof.ProvenProperties, "output_within_bounds:"+oob.field)
		}
	}

	for _, ec := range ensChecks {
		ensAns := firstWord(sec[fmt.Sprintf("__Q_ens_%d__", ec.idx)])
		if ensAns == "sat" {
			badInput := map[string]any{}
			if len(varNames) > 0 {
				badInput = parseGetValueStructured(sec[fmt.Sprintf("__V_ens_%d__", ec.idx)], u.inputs, leafTypes)
			}
			*diags = append(*diags, makeDiag("E_POSTCONDITION_VIOLATED", u.unit, ec.ens.Span,
				fmt.Sprintf(`後置條件 ensures "%s" 無法在所有合法輸入下恆成立（Z3 找到反例）`, ec.ens.Code),
				"修正 emit 計算邏輯或補齊前置 (require ...) 限制", "error",
				map[string]any{"postcondition": ec.ens.Code, "input": badInput}))
		} else if ensAns == "unsat" {
			proof.ProvenProperties = append(proof.ProvenProperties, "postcondition_proven:"+ec.ens.Code)
		}
	}

	for _, pc := range promChecks {
		pAns := firstWord(sec[fmt.Sprintf("__Q_prom_%d__", pc.idx)])
		if pAns == "sat" {
			badInput := map[string]any{}
			if len(varNames) > 0 {
				badInput = parseGetValueStructured(sec[fmt.Sprintf("__V_prom_%d__", pc.idx)], u.inputs, leafTypes)
			}
			*diags = append(*diags, makeDiag("E_UNPROVEN_PROMOTION_GATE", u.unit, pc.prom.Span,
				fmt.Sprintf("認知晉升閘門 promote_%s 缺乏前置 (require ...) 保證（Z3 證明存在未達門檻卻晉升的反例）", pc.prom.Kind),
				"補上對應的 (require (and (>= (belief op) min_b) (<= (uncertainty op) max_u)) \"quorum_gate\") 條件", "error",
				map[string]any{"promotion_kind": pc.prom.Kind, "input": badInput}))
		} else if pAns == "unsat" {
			proof.ProvenProperties = append(proof.ProvenProperties, "epistemic_promotion_proven:"+pc.prom.Kind)
		}
	}

	allIdxProven := len(idxChecks) > 0
	for _, ic := range idxChecks {
		idxAns := firstWord(sec[fmt.Sprintf("__Q_idx_%d__", ic.idx)])
		if idxAns == "sat" {
			allIdxProven = false
			badInput := map[string]any{}
			if len(varNames) > 0 {
				badInput = parseGetValueStructured(sec[fmt.Sprintf("__V_idx_%d__", ic.idx)], u.inputs, leafTypes)
			}
			*diags = append(*diags, makeDiag("E_INDEX_OUT_OF_BOUNDS", u.unit, ic.ib.Span,
				"向量索引存取 (at ...) 在合法輸入下可能越界（Z3 證明存在 idx < 0 或 idx >= len(vec) 的反例）",
				"補上前置條件 (require (and (>= idx 0) (< idx (len vec))) \"idx_in_bounds\") 確保索引在合法範圍內", "error",
				map[string]any{"input": badInput}))
		} else if idxAns != "unsat" {
			allIdxProven = false
		}
	}
	if allIdxProven {
		proof.ProvenProperties = append(proof.ProvenProperties, "index_in_bounds")
	}

	return "ok", proof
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
		units = append(units, verifiableUnit{unit: r.Name, kind: "rule", span: r.Span, sourceFile: r.SourceFile, inputs: r.Resolved, requires: r.Requires, promotions: r.Promotions, indexBounds: r.IndexBounds})
	}
	for _, t := range ast.Transforms {
		units = append(units, verifiableUnit{unit: t.Name, kind: "transform", span: t.Span, sourceFile: t.SourceFile, inputs: t.ResolvedInputs, requires: t.Requires, outputs: t.ResolvedOutputs, emits: t.Emits, ensures: t.Ensures, promotions: t.Promotions, indexBounds: t.IndexBounds})
	}
	for _, m := range ast.Memories {
		units = append(units, verifiableUnit{unit: m.Name, kind: "memory", span: m.Span, sourceFile: m.SourceFile, inputs: m.Resolved, requires: m.Invariants, promotions: m.Promotions, indexBounds: m.IndexBounds})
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
					`require "`+pr.req.Code+`" 在型別範圍內永遠不可能成立（證明為 UNSAT）`, "放寬型別範圍，或修正這條條件", "error", cycleInfo(cyc)))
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
					u.kind+" "+u.unit+" 的條件互相矛盾：不存在任何輸入能同時滿足 ["+strings.Join(codes, ", ")+"]（Bellman-Ford 負環證明）",
					"刪除或修正衝突的 require；上面的 constraint_cycle 列出矛盾的約束鏈", "error", info))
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
					`require "`+pr.req.Code+`" 在型別範圍內永遠為真，不會擋下任何輸入`, "刪除這條 require，或收緊型別範圍讓它有意義", "warning", nil))
			}
		}

		if useZ3 && z3 != "unavailable" {
			st, proof := runUnitZ3(u, &diags, tautCodes, hasContradiction)
			if st == "unavailable" {
				z3 = "unavailable"
			} else if proof != nil {
				proofs = append(proofs, *proof)
			}
		}
		tagDiagsFile(&diags, unitDiagStart, u.sourceFile)
	}
	return diags, z3, proofs
}
