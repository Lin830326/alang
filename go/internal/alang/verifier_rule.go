package alang

import (
	"errors"
	"fmt"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode/utf8"
)

type dEdge struct {
	from  string
	to    string
	w     int64
	label string
	code  string
}

type dTerm struct {
	node string
	off  int64
}

type verifiableUnit struct {
	unit        string
	kind        string
	span        Span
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
)

var dayEpoch = time.Date(2000, 1, 1, 0, 0, 0, 0, time.UTC)

func IsoToDay(iso string) int64 {
	t, err := time.Parse("2006-01-02", iso)
	if err != nil {
		return 0
	}
	return int64(t.Sub(dayEpoch) / (24 * time.Hour))
}

func DayToIso(day int64) string {
	if day < dayMin {
		day = dayMin
	} else if day > dayMax {
		day = dayMax
	}
	return dayEpoch.Add(time.Duration(day) * 24 * time.Hour).Format("2006-01-02")
}

// ---------- 差值約束（Bellman-Ford） ----------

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
		return dTerm{node: dZero, off: e.Int}, true
	case ExprDec:
		if e.Ty != nil && e.Ty.Kind == TyDecimal {
			return dTerm{node: dZero, off: e.Ty.Min}, true
		}
		return dTerm{}, false
	case ExprVar:
		if e.Ty == nil {
			return dTerm{}, false
		}
		if e.Ty.Kind == TyInt {
			return dTerm{node: "v:" + e.Name}, true
		}
		if e.Ty.Kind == TyDecimal {
			return dTerm{node: "dcm:" + e.Name}, true
		}
		if e.Ty.Kind == TyDate {
			return dTerm{node: "d:" + e.Name}, true
		}
		return dTerm{}, false
	case ExprCall:
		switch e.Op {
		case "date":
			if e.Args[0].Kind == ExprStr {
				return dTerm{node: dZero, off: IsoToDay(e.Args[0].Str)}, true
			}
		case "len":
			a := e.Args[0]
			if a.Kind == ExprVar && a.Ty != nil && a.Ty.Kind == TyStr {
				return dTerm{node: "len:" + a.Name}, true
			}
			if a.Kind == ExprStr {
				return dTerm{node: dZero, off: int64(utf8.RuneCountInString(a.Str))}, true
			}
		case "+", "-":
			l, okL := termOf(e.Args[0])
			r, okR := termOf(e.Args[1])
			if !okL || !okR {
				return dTerm{}, false
			}
			if e.Op == "+" {
				if r.node == dZero {
					return dTerm{node: l.node, off: l.off + r.off}, true
				}
				if l.node == dZero {
					return dTerm{node: r.node, off: l.off + r.off}, true
				}
				return dTerm{}, false
			}
			if r.node == dZero {
				return dTerm{node: l.node, off: l.off - r.off}, true
			}
		}
	}
	return dTerm{}, false
}

func dLe(a, b dTerm, k int64, label, code string) dEdge {
	return dEdge{from: b.node, to: a.node, w: b.off - a.off + k, label: label, code: code}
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
				dEdge{from: dZero, to: n, w: f.Ty.Max, label: fmt.Sprintf("domain %s <= %d", f.Name, f.Ty.Max)},
				dEdge{from: n, to: dZero, w: -f.Ty.Min, label: fmt.Sprintf("domain %s >= %d", f.Name, f.Ty.Min)},
			)
		case TyDecimal:
			n := "dcm:" + f.Name
			div := float64(pow10(f.Ty.Scale))
			nodes = append(nodes, n)
			edges = append(edges,
				dEdge{from: dZero, to: n, w: f.Ty.Max, label: "domain " + f.Name + " <= " + strconv.FormatFloat(float64(f.Ty.Max)/div, 'f', -1, 64)},
				dEdge{from: n, to: dZero, w: -f.Ty.Min, label: "domain " + f.Name + " >= " + strconv.FormatFloat(float64(f.Ty.Min)/div, 'f', -1, 64)},
			)
		case TyStr:
			n := "len:" + f.Name
			nodes = append(nodes, n)
			edges = append(edges,
				dEdge{from: dZero, to: n, w: f.Ty.Max, label: fmt.Sprintf("domain len(%s) <= %d", f.Name, f.Ty.Max)},
				dEdge{from: n, to: dZero, w: -f.Ty.Min, label: fmt.Sprintf("domain len(%s) >= %d", f.Name, f.Ty.Min)},
			)
		case TyDate:
			n := "d:" + f.Name
			nodes = append(nodes, n)
			edges = append(edges,
				dEdge{from: dZero, to: n, w: dayMax, label: "domain " + f.Name + " <= 2099-12-31"},
				dEdge{from: n, to: dZero, w: -dayMin, label: "domain " + f.Name + " >= 2000-01-01"},
			)
		}
	}
	return nodes, edges
}

func findNegativeCycle(nodes []string, edges []dEdge) []dEdge {
	dist := make(map[string]int64, len(nodes))
	for _, n := range nodes {
		dist[n] = 0
	}
	pred := make(map[string]dEdge, len(nodes))
	var last string
	for range len(nodes) {
		last = ""
		for _, e := range edges {
			if d := dist[e.from] + e.w; d < dist[e.to] {
				dist[e.to] = d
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
	var total int64
	for _, e := range cycle {
		if e.code != "" && !seen[e.code] {
			seen[e.code] = true
			codes = append(codes, e.code)
		}
		desc = append(desc, fmt.Sprintf("%s  [%s -> %s, w=%d]", e.label, e.from, e.to, e.w))
		total += e.w
	}
	return map[string]any{
		"conflicting_requires": codes,
		"constraint_cycle":     desc,
		"total_weight":         total,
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

func smtStr(s string) string {
	return `"` + strings.ReplaceAll(s, `"`, `""`) + `"`
}

func smtInt(n int64) string {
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
	for e != nil {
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
	if len(elems) == 1 {
		return elems[0]
	}
	acc := elems[len(elems)-1]
	for i := len(elems) - 2; i >= 0; i-- {
		acc = fmt.Sprintf("(ite (= __idx %d) %s %s)", i, elems[i], acc)
	}
	return fmt.Sprintf("(let ((__idx %s)) %s)", idxSmt, acc)
}

func smtVecLen(e *Expr, ctx *smtCtx) string {
	v, vctx := resolveVecExpr(e, ctx)
	if v == nil {
		return "0"
	}
	if v.Kind == ExprCall {
		switch v.Op {
		case "vec_lit":
			return smtInt(int64(len(v.Args)))
		case "if":
			return fmt.Sprintf("(ite %s %s %s)", smtExprCtx(v.Args[0], vctx), smtVecLen(v.Args[1], vctx), smtVecLen(v.Args[2], vctx))
		case "at":
			return smtAtFieldAccess(v.Args[0], v.Args[1], []string{"len"}, &RType{Kind: TyInt}, vctx)
		}
	}
	return smtPathExprCtx(v, vctx) + "__len"
}

func smtAtFieldAccess(vecExpr, idxExpr *Expr, fields []string, resTy *RType, ctx *smtCtx) string {
	v, vctx := resolveVecExpr(vecExpr, ctx)
	idxSmt := smtExprCtx(idxExpr, ctx)
	if v == nil {
		return smtDefaultVal(resTy)
	}
	if v.Kind == ExprCall && v.Op == "if" {
		return fmt.Sprintf("(ite %s %s %s)",
			smtExprCtx(v.Args[0], vctx),
			smtAtFieldAccess(v.Args[1], idxExpr, fields, resTy, ctx),
			smtAtFieldAccess(v.Args[2], idxExpr, fields, resTy, ctx),
		)
	}
	if v.Kind == ExprCall && v.Op == "vec_lit" {
		elems := make([]string, len(v.Args))
		for i, arg := range v.Args {
			if len(fields) == 0 {
				elems[i] = smtExprCtx(arg, vctx)
			} else if len(fields) == 1 && fields[0] == "len" && arg.Ty != nil && arg.Ty.Kind == TyVec {
				elems[i] = smtVecLen(arg, vctx)
			} else {
				elems[i] = smtFieldAccess(arg, fields, resTy, vctx)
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
	if e == nil {
		return smtDefaultVal(resTy)
	}
	if len(fields) == 0 {
		return smtExprCtx(e, ctx)
	}
	switch e.Kind {
	case ExprVar:
		if be, ok := ctx.lookupExpr(e.Name); ok {
			return smtFieldAccess(be.e, fields, resTy, be.ctx)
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
			return smtFieldAccess(e.Args[0], next, resTy, ctx)
		case "record_lit":
			for i, fn := range e.FieldNames {
				if fn == fields[0] {
					if len(fields) == 1 {
						return smtExprCtx(e.Args[i], ctx)
					}
					return smtFieldAccess(e.Args[i], fields[1:], resTy, ctx)
				}
			}
			return smtDefaultVal(resTy)
		case "at":
			return smtAtFieldAccess(e.Args[0], e.Args[1], fields, resTy, ctx)
		case "if":
			return fmt.Sprintf("(ite %s %s %s)",
				smtExprCtx(e.Args[0], ctx),
				smtFieldAccess(e.Args[1], fields, resTy, ctx),
				smtFieldAccess(e.Args[2], fields, resTy, ctx),
			)
		case "promote_quorum", "promote_verified":
			return smtFieldAccess(e.Args[0], fields, resTy, ctx)
		}
	}
	return smtDefaultVal(resTy)
}

func smtVecSum(vecExpr *Expr, field string, ctx *smtCtx) string {
	v, vctx := resolveVecExpr(vecExpr, ctx)
	if v == nil {
		return "0"
	}
	if v.Kind == ExprCall && v.Op == "if" {
		return fmt.Sprintf("(ite %s %s %s)",
			smtExprCtx(v.Args[0], vctx),
			smtVecSum(v.Args[1], field, vctx),
			smtVecSum(v.Args[2], field, vctx),
		)
	}
	if v.Kind == ExprCall && v.Op == "vec_lit" {
		if len(v.Args) == 0 {
			return "0"
		}
		terms := make([]string, len(v.Args))
		for i, arg := range v.Args {
			if field == "" {
				terms[i] = smtExprCtx(arg, vctx)
			} else {
				terms[i] = smtFieldAccess(arg, []string{field}, &RType{Kind: TyInt}, vctx)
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
	v, vctx := resolveVecExpr(vecExpr, ctx)
	emptyVal := "false"
	if isForall {
		emptyVal = "true"
	}
	if v == nil {
		return emptyVal
	}
	if v.Kind == ExprCall && v.Op == "if" {
		return fmt.Sprintf("(ite %s %s %s)",
			smtExprCtx(v.Args[0], vctx),
			smtVecQuant(isForall, varName, v.Args[1], bodyExpr, ctx),
			smtVecQuant(isForall, varName, v.Args[2], bodyExpr, ctx),
		)
	}
	if v.Kind == ExprCall && v.Op == "vec_lit" {
		if len(v.Args) == 0 {
			return emptyVal
		}
		clauses := make([]string, len(v.Args))
		for i, arg := range v.Args {
			sub := ctx.clone()
			delete(sub.sym, varName)
			sub.expr[varName] = boundExpr{e: arg, ctx: vctx}
			clauses[i] = smtExprCtx(bodyExpr, sub)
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
		sub := ctx.clone()
		delete(sub.expr, varName)
		sub.sym[varName] = fmt.Sprintf("%s__elem_%d", base, i)
		p := smtExprCtx(bodyExpr, sub)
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
	if e.Kind == ExprVar {
		if be, ok := ctx.lookupExpr(e.Name); ok {
			return smtOpinionCompCtx(be.e, comp, be.ctx)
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
			return smtFieldAccess(e, []string{comp}, &RType{Kind: TyInt}, ctx)
		case "at":
			return smtAtFieldAccess(e.Args[0], e.Args[1], []string{comp}, &RType{Kind: TyInt}, ctx)
		case "opinion":
			switch comp {
			case "b":
				return smtExprCtx(e.Args[0], ctx)
			case "d":
				return smtExprCtx(e.Args[1], ctx)
			case "u":
				return smtExprCtx(e.Args[2], ctx)
			case "a":
				return smtExprCtx(e.Args[3], ctx)
			}
		case "decay":
			f := e.Args[1].Int
			b0 := smtOpinionCompCtx(e.Args[0], "b", ctx)
			d0 := smtOpinionCompCtx(e.Args[0], "d", ctx)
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
				return smtOpinionCompCtx(e.Args[0], "a", ctx)
			}
		case "if":
			c := smtExprCtx(e.Args[0], ctx)
			t := smtOpinionCompCtx(e.Args[1], comp, ctx)
			el := smtOpinionCompCtx(e.Args[2], comp, ctx)
			return fmt.Sprintf("(ite %s %s %s)", c, t, el)
		case "promote_quorum", "promote_verified":
			return smtOpinionCompCtx(e.Args[0], comp, ctx)
		}
	}
	return "0"
}

// smtOpinionComp 回傳 opinion 運算式的指定分量（"b" | "d" | "u" | "a"）之 SMT-LIB2 表示。
func smtOpinionComp(e *Expr, comp string, subst map[string]string) string {
	return smtOpinionCompCtx(e, comp, newSmtCtx(subst))
}

func smtExpr(e *Expr) string {
	return smtExprCtx(e, nil)
}

func smtExprSubst(e *Expr, subst map[string]string) string {
	return smtExprCtx(e, newSmtCtx(subst))
}

func smtExprCtx(e *Expr, ctx *smtCtx) string {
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
			return smtExprCtx(be.e, be.ctx)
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
			return smtFieldAccess(e.Args[0], []string{e.Name}, e.Ty, ctx)
		case "at":
			return smtAtFieldAccess(e.Args[0], e.Args[1], nil, e.Ty, ctx)
		case "vec_sum":
			return smtVecSum(e.Args[0], "", ctx)
		case "vec_map_sum":
			return smtVecSum(e.Args[0], e.Name, ctx)
		case "forall_vec":
			return smtVecQuant(true, e.Name, e.Args[0], e.Args[1], ctx)
		case "exists_vec":
			return smtVecQuant(false, e.Name, e.Args[0], e.Args[1], ctx)
		case "vec_lit":
			// 獨立出現時回傳其長度常數；在 len/at/vec_sum/vec_map_sum/forall_vec/exists_vec 中已完整展開
			return smtInt(int64(len(e.Args)))
		case "len":
			if e.Args[0].Ty != nil && e.Args[0].Ty.Kind == TyVec {
				return smtVecLen(e.Args[0], ctx)
			}
			return "(str.len " + smtExprCtx(e.Args[0], ctx) + ")"
		case "scale_mul":
			return smtScaleMul(smtExprCtx(e.Args[0], ctx), e.Args[1].Int, e.Args[2].Int, e.RoundMode)
		case "belief":
			return smtOpinionCompCtx(e.Args[0], "b", ctx)
		case "disbelief":
			return smtOpinionCompCtx(e.Args[0], "d", ctx)
		case "uncertainty":
			return smtOpinionCompCtx(e.Args[0], "u", ctx)
		case "expected_prob":
			b := smtOpinionCompCtx(e.Args[0], "b", ctx)
			u := smtOpinionCompCtx(e.Args[0], "u", ctx)
			aConst := e.Args[0].Args[3].Int
			return fmt.Sprintf("(+ %s %s)", b, smtScaleMul(u, aConst, OpinionScale, "round_floor"))
		case "promote_quorum", "promote_verified":
			return smtExprCtx(e.Args[0], ctx)
		}

		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = smtExprCtx(arg, ctx)
		}
		switch e.Op {
		case "=":
			return "(= " + a[0] + " " + a[1] + ")"
		case "!=":
			return "(not (= " + a[0] + " " + a[1] + "))"
		case "<", "<=", ">", ">=", "+", "-":
			return "(" + e.Op + " " + a[0] + " " + a[1] + ")"
		case "date_diff":
			return "(- " + a[0] + " " + a[1] + ")"
		case "in":
			if len(a) == 2 {
				return "(= " + a[0] + " " + a[1] + ")"
			}
			eqs := make([]string, len(a)-1)
			for i := 1; i < len(a); i++ {
				eqs[i-1] = "(= " + a[0] + " " + a[i] + ")"
			}
			return "(or " + strings.Join(eqs, " ") + ")"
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
	lines := []string{"; alang -> SMT-LIB2：" + name, "(set-logic ALL)"}
	for _, f := range inputs {
		lines = append(lines, smtDeclare(f.Name, f.Ty)...)
	}
	for _, req := range requires {
		lines = append(lines, `; require "`+req.Code+`"`)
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
		n, _ := strconv.ParseInt(sx.items[1].atom, 10, 64)
		raw = -n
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
	for k := range inputNames {
		allowedIdxVars[k] = true
	}
	for _, o := range u.outputs {
		for _, em := range u.emits {
			if em.Field == o.Name && (canSmt(em.Expr) || canSmtElem(em.Expr)) {
				ensCtx.expr[o.Name] = boundExpr{e: em.Expr, ctx: nil}
				if !inputNames[o.Name] {
					safeOutCtx.expr[o.Name] = boundExpr{e: em.Expr, ctx: nil}
					allowedIdxVars[o.Name] = true
				}
				if canSmt(em.Expr) {
					outSubst[o.Name] = smtExpr(em.Expr)
					ensCtx.sym[o.Name] = outSubst[o.Name]
					if !inputNames[o.Name] {
						safeOutCtx.sym[o.Name] = outSubst[o.Name]
					}
					if o.Ty.Kind == TyInt || o.Ty.Kind == TyDecimal {
						intOutChecks = append(intOutChecks, oobCheck{field: o.Name, ty: o.Ty, expr: em.Expr, sym: "__oob_" + o.Name})
					}
				}
			}
		}
	}

	type ensCheck struct {
		ens RequireClause
		idx int
		sym string
	}
	var ensChecks []ensCheck
	for idx, ens := range u.ensures {
		if canSmt(ens.Expr) {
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
		ib  IndexBoundObligation
		idx int
		sym string
	}
	var idxChecks []idxCheck
	for idx, ib := range u.indexBounds {
		if canSmtVecLen(ib.VecExpr) && canSmt(ib.IdxExpr) &&
			exprFreeVarsDefined(ib.VecExpr, allowedIdxVars) && exprFreeVarsDefined(ib.IdxExpr, allowedIdxVars) {
			sym := fmt.Sprintf("__oob_idx_%d", idx)
			idxSmt := smtExprCtx(ib.IdxExpr, safeOutCtx)
			lenSmt := smtVecLen(ib.VecExpr, safeOutCtx)
			lines = append(lines,
				"(declare-const "+sym+" Bool)",
				fmt.Sprintf("(assert (= %s (or (< %s 0) (>= %s %s))))", sym, idxSmt, idxSmt, lenSmt),
			)
			idxChecks = append(idxChecks, idxCheck{ib: ib, idx: idx, sym: sym})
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
		assump := append(slices.Clone(allProps), ic.sym)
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
		units = append(units, verifiableUnit{unit: r.Name, kind: "rule", span: r.Span, inputs: r.Resolved, requires: r.Requires, promotions: r.Promotions, indexBounds: r.IndexBounds})
	}
	for _, t := range ast.Transforms {
		units = append(units, verifiableUnit{unit: t.Name, kind: "transform", span: t.Span, inputs: t.ResolvedInputs, requires: t.Requires, outputs: t.ResolvedOutputs, emits: t.Emits, ensures: t.Ensures, promotions: t.Promotions, indexBounds: t.IndexBounds})
	}
	for _, m := range ast.Memories {
		units = append(units, verifiableUnit{unit: m.Name, kind: "memory", span: m.Span, inputs: m.Resolved, requires: m.Invariants, promotions: m.Promotions, indexBounds: m.IndexBounds})
	}

	for _, u := range units {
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
	}
	return diags, z3, proofs
}
