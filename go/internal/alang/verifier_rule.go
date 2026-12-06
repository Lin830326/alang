package alang

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os/exec"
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
	unit     string
	kind     string
	span     Span
	inputs   []ResolvedField
	requires []RequireClause
	outputs  []ResolvedField
	emits    []EmitClause
}

const (
	dZero  = "ZERO"
	dayMin = int64(0)
	dayMax = int64(36524)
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

// ---------- SMT-LIB2 ----------

func canSmt(e *Expr) bool {
	if e.Kind != ExprCall {
		return true
	}
	if e.Op == "trim" || e.Op == "upper" || e.Op == "lower" {
		return false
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

func smtExpr(e *Expr) string {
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
		return e.Name
	case ExprCall:
		if e.Op == "date" {
			return smtInt(IsoToDay(e.Args[0].Str))
		}
		a := make([]string, len(e.Args))
		for i, arg := range e.Args {
			a[i] = smtExpr(arg)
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
		case "len":
			return "(str.len " + a[0] + ")"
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

func smtDeclare(name string, ty RType) []string {
	switch ty.Kind {
	case TyInt, TyDecimal:
		return []string{
			"(declare-const " + name + " Int)",
			fmt.Sprintf("(assert (and (>= %s %s) (<= %s %s)))", name, smtInt(ty.Min), name, smtInt(ty.Max)),
		}
	case TyStr:
		return []string{
			"(declare-const " + name + " String)",
			fmt.Sprintf("(assert (and (>= (str.len %s) %d) (<= (str.len %s) %d)))", name, ty.Min, name, ty.Max),
		}
	case TyBool:
		return []string{"(declare-const " + name + " Bool)"}
	case TyDate:
		return []string{
			"(declare-const " + name + " Int)",
			fmt.Sprintf("(assert (and (>= %s %d) (<= %s %d)))", name, dayMin, name, dayMax),
		}
	case TyEnum:
		parts := make([]string, len(ty.Values))
		for i, v := range ty.Values {
			parts[i] = "(= " + name + " " + smtStr(v) + ")"
		}
		return []string{
			"(declare-const " + name + " String)",
			"(assert (or " + strings.Join(parts, " ") + "))",
		}
	}
	return nil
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
			lines = append(lines, "; (skipped: 含字串轉換函式 trim/upper/lower)")
		}
	}
	lines = append(lines, "(check-sat)", "(get-model)")
	return strings.Join(lines, "\n") + "\n"
}

// ---------- Z3 單次進程 + 值解析 ----------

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

func parseGetValue(block string, typeByName map[string]RType) map[string]any {
	out := map[string]any{}
	idx := strings.IndexByte(block, '(')
	if idx < 0 {
		return out
	}
	sx, ok := parseSmtSx(block[idx:])
	if !ok || !sx.isLst {
		return out
	}
	for _, pair := range sx.items {
		if !pair.isLst || len(pair.items) != 2 || pair.items[0].isLst || pair.items[0].isStr {
			continue
		}
		ty, exists := typeByName[pair.items[0].atom]
		if !exists {
			continue
		}
		out[pair.items[0].atom] = smtValToGo(pair.items[1], ty)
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

func runUnitZ3(u verifiableUnit, diags *[]Diagnostic, tautologyCodes map[string]bool, hasContradiction bool) (string, *RuleProof) {
	if _, err := exec.LookPath("z3"); err != nil {
		return "unavailable", nil
	}
	typeByName := make(map[string]RType, len(u.inputs))
	varNames := make([]string, len(u.inputs))
	for i, f := range u.inputs {
		typeByName[f.Name] = f.Ty
		varNames[i] = f.Name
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
		}
	}

	type oobCheck struct {
		field string
		ty    RType
		expr  *Expr
		sym   string
	}
	var intOutChecks []oobCheck
	for _, o := range u.outputs {
		if o.Ty.Kind != TyInt && o.Ty.Kind != TyDecimal {
			continue
		}
		for _, em := range u.emits {
			if em.Field == o.Name && canSmt(em.Expr) {
				intOutChecks = append(intOutChecks, oobCheck{field: o.Name, ty: o.Ty, expr: em.Expr, sym: "__oob_" + o.Name})
			}
		}
	}

	lines := []string{"(set-option :produce-unsat-cores true)", "(set-logic ALL)"}
	for _, f := range u.inputs {
		lines = append(lines, smtDeclare(f.Name, f.Ty)...)
	}
	for _, r := range smtReqs {
		lines = append(lines, "(declare-const "+r.sym+" Bool)", "(assert (= "+r.sym+" "+smtExpr(r.req.Expr)+"))")
	}
	for _, oob := range intOutChecks {
		e := smtExpr(oob.expr)
		lines = append(lines, "(declare-const "+oob.sym+" Bool)",
			fmt.Sprintf("(assert (= %s (or (< %s %s) (> %s %s))))", oob.sym, e, smtInt(oob.ty.Min), e, smtInt(oob.ty.Max)))
	}

	assumeAll := "()"
	if len(allProps) > 0 {
		assumeAll = "(" + strings.Join(allProps, " ") + ")"
	}
	lines = append(lines, `(echo "__Q_main__")`, "(check-sat-assuming "+assumeAll+")")
	if len(u.inputs) > 0 {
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
		if len(u.inputs) > 0 {
			lines = append(lines, fmt.Sprintf(`(echo "__V_neg_%d__")`, r.idx), "(get-value ("+varList+"))")
		}
		lines = append(lines, fmt.Sprintf(`(echo "__Q_dom_%d__")`, r.idx), "(check-sat-assuming ((not "+r.sym+")))")
	}
	for _, oob := range intOutChecks {
		assump := append(slices.Clone(allProps), oob.sym)
		lines = append(lines, `(echo "__Q_oob_`+oob.field+`__")`, "(check-sat-assuming ("+strings.Join(assump, " ")+"))")
		if len(u.inputs) > 0 {
			lines = append(lines, `(echo "__V_oob_`+oob.field+`__")`, "(get-value ("+varList+"))")
		}
	}

	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, "z3", "-in")
	cmd.Stdin = strings.NewReader(strings.Join(lines, "\n") + "\n")
	var stdout bytes.Buffer
	cmd.Stdout = &stdout
	if err := cmd.Run(); err != nil {
		// z3 在 unsat 時呼叫 get-value 會回傳 exit code 1；僅在找不到執行檔時視為 unavailable
		if errors.Is(err, exec.ErrNotFound) {
			return "unavailable", nil
		}
	}

	sec := splitSections(stdout.String())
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
				"刪除或修正衝突的 require；unsat_core 列出最小衝突子集", "error",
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
	if len(u.inputs) > 0 {
		proof.Witness = parseGetValue(sec["__V_main__"], typeByName)
	} else {
		proof.Witness = map[string]any{}
	}

	hasDeadOrTaut := false
	for _, r := range smtReqs {
		negAns := firstWord(sec[fmt.Sprintf("__Q_neg_%d__", r.idx)])
		if negAns == "sat" {
			if len(u.inputs) > 0 {
				proof.RequireCounterexamples[r.req.Code] = parseGetValue(sec[fmt.Sprintf("__V_neg_%d__", r.idx)], typeByName)
			}
		} else if negAns == "unsat" {
			hasDeadOrTaut = true
			domAns := firstWord(sec[fmt.Sprintf("__Q_dom_%d__", r.idx)])
			if domAns == "unsat" && !tautologyCodes[r.req.Code] {
				*diags = append(*diags, makeDiag("W_TAUTOLOGY", u.unit, r.req.Span,
					`require "`+r.req.Code+`" 在型別範圍內永遠為真，不會擋下任何輸入`, "刪除這條 require，或收緊型別範圍", "warning", nil))
			} else if domAns == "sat" {
				*diags = append(*diags, makeDiag("W_DEAD_REQUIRE", u.unit, r.req.Span,
					`require "`+r.req.Code+`" 已被其他條件吸收（死規則）：只要前面條件成立，它就永遠不會被觸發`,
					"刪除這條冗餘的 require，或調整條件範圍讓它獨立把關", "warning", nil))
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
			if len(u.inputs) > 0 {
				badInput = parseGetValue(sec["__V_oob_"+oob.field+"__"], typeByName)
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
		units = append(units, verifiableUnit{unit: r.Name, kind: "rule", span: r.Span, inputs: r.Resolved, requires: r.Requires})
	}
	for _, t := range ast.Transforms {
		units = append(units, verifiableUnit{unit: t.Name, kind: "transform", span: t.Span, inputs: t.ResolvedInputs, requires: t.Requires, outputs: t.ResolvedOutputs, emits: t.Emits})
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
