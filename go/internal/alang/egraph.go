package alang

import (
	"fmt"
	"math"
	"slices"
	"sort"
	"strconv"
	"strings"
)

const (
	// EGraphMaxNodes caps nodes in bounded E-Graph saturation to guarantee polynomial time and memory safety.
	EGraphMaxNodes = 50000
	egraphMaxIters = 12
)

// SynthesizedPrimitive represents a high-frequency reusable primitive mined via cross-unit Anti-Unification and sub-DAG MDL compression.
type SynthesizedPrimitive struct {
	Name         string `json:"name"`
	PatternSExpr string `json:"pattern_sexpr"`
	Occurrences  int    `json:"occurrences"`
	SavedTokens  int    `json:"saved_tokens"`
}

// SynthesisReport is the E-Graph equality saturation and MDL primitive synthesis report returned by CompressAndSynthesize.
type SynthesisReport struct {
	EClasses         int                    `json:"eclasses"`
	ENodes           int                    `json:"enodes"`
	RewritesApplied  int                    `json:"rewrites_applied"`
	TotalSavedTokens int                    `json:"total_saved_tokens"`
	Primitives       []SynthesizedPrimitive `json:"primitives"`
}

// ---------- Bounded E-Graph (Union-Find + Hashcons + Congruence Closure) ----------

type egNode struct {
	op         string // "int"|"dec"|"str"|"bool"|"var"|call op
	extra      string // Constant value, variable name, field name, or record_lit type name
	roundMode  string // scale_mul rounding mode
	fieldNames []string
	vecElemRef *TypeRef // Element type reference for vec_lit
	args       []int    // Child e-class canonical IDs
}

func egCloneTypeRef(ref *TypeRef) *TypeRef {
	if ref == nil {
		return nil
	}
	cp := *ref
	if len(ref.Spec.Values) > 0 {
		cp.Spec.Values = slices.Clone(ref.Spec.Values)
	}
	if len(ref.Spec.Fields) > 0 {
		cp.Spec.Fields = make([]RecordFieldSpec, len(ref.Spec.Fields))
		for i, f := range ref.Spec.Fields {
			fc := f
			if cloned := egCloneTypeRef(&f.Type); cloned != nil {
				fc.Type = *cloned
			}
			cp.Spec.Fields[i] = fc
		}
	}
	if ref.Spec.Elem != nil {
		cp.Spec.Elem = egCloneTypeRef(ref.Spec.Elem)
	}
	return &cp
}

func egTypeRefKey(ref *TypeRef) string {
	if ref == nil {
		return ""
	}
	return formatTypeRefSExpr(*ref)
}

func egIsCommutative(op string) bool {
	switch op {
	case "=", "!=", "+", "min", "max", "consensus":
		return true
	}
	return false
}

func (n egNode) key() string {
	var sb strings.Builder
	sb.WriteString(n.op)
	sb.WriteByte('|')
	sb.WriteString(n.extra)
	if n.roundMode != "" {
		sb.WriteByte('|')
		sb.WriteString(n.roundMode)
	}
	if len(n.fieldNames) > 0 {
		sb.WriteByte('|')
		sb.WriteString(strings.Join(n.fieldNames, ","))
	}
	if n.vecElemRef != nil {
		sb.WriteString("|vec:")
		sb.WriteString(formatTypeRefSExpr(*n.vecElemRef))
	}
	sb.WriteByte('(')
	for i, a := range n.args {
		if i > 0 {
			sb.WriteByte(',')
		}
		sb.WriteString(strconv.Itoa(a))
	}
	sb.WriteByte(')')
	return sb.String()
}

type egParent struct {
	node    egNode
	classID int
}

type egClass struct {
	id      int
	nodes   []egNode
	parents []egParent
}

type eGraph struct {
	uf         []int
	classes    map[int]*egClass
	hashcons   map[string]int
	worklist   []int
	totalNodes int
	maxNodes   int
	rewrites   int
	capped     bool
}

func newEGraph(maxNodes int) *eGraph {
	if maxNodes <= 0 {
		maxNodes = EGraphMaxNodes
	}
	return &eGraph{
		classes:  map[int]*egClass{},
		hashcons: map[string]int{},
		maxNodes: maxNodes,
	}
}

func (g *eGraph) find(id int) int {
	if id < 0 || id >= len(g.uf) {
		return -1
	}
	for g.uf[id] != id {
		g.uf[id] = g.uf[g.uf[id]]
		id = g.uf[id]
	}
	return id
}

func (g *eGraph) canonicalize(n egNode) egNode {
	if len(n.args) == 0 {
		return n
	}
	args := make([]int, len(n.args))
	for i, a := range n.args {
		args[i] = g.find(a)
	}
	if egIsCommutative(n.op) && len(args) >= 2 {
		slices.Sort(args)
	}
	n.args = args
	return n
}

func (g *eGraph) add(n egNode) int {
	n = g.canonicalize(n)
	k := n.key()
	if id, ok := g.hashcons[k]; ok {
		return g.find(id)
	}
	if g.totalNodes >= g.maxNodes {
		// Strictly enforce maxNodes cap: never grow g.uf or g.classes, mark capped, and return a safe existing node
		g.capped = true
		if len(g.uf) > 0 {
			return g.find(0)
		}
		return -1
	}
	id := len(g.uf)
	g.uf = append(g.uf, id)
	cls := &egClass{id: id, nodes: []egNode{n}}
	g.classes[id] = cls
	g.hashcons[k] = id
	g.totalNodes++

	// Register parent edges for Congruence Closure propagation
	seenChild := map[int]bool{}
	for _, c := range n.args {
		rc := g.find(c)
		if rc < 0 {
			continue
		}
		if !seenChild[rc] {
			seenChild[rc] = true
			if childCls, ok := g.classes[rc]; ok {
				childCls.parents = append(childCls.parents, egParent{node: n, classID: id})
			}
		}
	}
	return id
}

func (g *eGraph) union(a, b int) int {
	ra, rb := g.find(a), g.find(b)
	if ra < 0 || rb < 0 {
		return -1
	}
	if ra == rb {
		return ra
	}
	ca, okA := g.classes[ra]
	cb, okB := g.classes[rb]
	if !okA || !okB {
		g.uf[rb] = ra
		return ra
	}
	// Union smaller set into larger set
	if len(ca.parents) < len(cb.parents) {
		ra, rb = rb, ra
		ca, cb = cb, ca
	}
	g.uf[rb] = ra
	ca.nodes = append(ca.nodes, cb.nodes...)
	ca.parents = append(ca.parents, cb.parents...)
	delete(g.classes, rb)
	g.worklist = append(g.worklist, ra)
	return ra
}

// Rebuild runs Congruence Closure repair: updates hashcons and merges parent nodes whose child e-classes became identical.
func (g *eGraph) Rebuild() {
	for len(g.worklist) > 0 {
		todo := g.worklist
		g.worklist = nil
		seen := map[int]bool{}
		for _, id := range todo {
			rid := g.find(id)
			if seen[rid] {
				continue
			}
			seen[rid] = true
			g.repair(rid)
		}
	}
	// Final pass to canonicalize and deduplicate node lists in every surviving e-class
	for _, cls := range g.classes {
		uniq := make([]egNode, 0, len(cls.nodes))
		seenKey := make(map[string]bool, len(cls.nodes))
		for _, n := range cls.nodes {
			cn := g.canonicalize(n)
			k := cn.key()
			if !seenKey[k] {
				seenKey[k] = true
				uniq = append(uniq, cn)
				g.hashcons[k] = cls.id
			}
		}
		cls.nodes = uniq
	}
}

func (g *eGraph) repair(id int) {
	cls, ok := g.classes[id]
	if !ok {
		return
	}
	for _, p := range cls.parents {
		delete(g.hashcons, p.node.key())
		cn := g.canonicalize(p.node)
		g.hashcons[cn.key()] = g.find(p.classID)
	}
	newParents := make(map[string]egParent, len(cls.parents))
	for _, p := range cls.parents {
		cn := g.canonicalize(p.node)
		ck := cn.key()
		target := g.find(p.classID)
		if existing, exists := newParents[ck]; exists {
			g.union(existing.classID, target)
		}
		newParents[ck] = egParent{node: cn, classID: g.find(target)}
	}
	// If merges occurred during repair, write deduplicated parent edges back to the latest canonical e-class
	curID := g.find(id)
	if curCls, exists := g.classes[curID]; exists {
		out := make([]egParent, 0, len(newParents))
		for _, p := range newParents {
			out = append(out, p)
		}
		curCls.parents = out
	}
}

func (g *eGraph) addExpr(e *Expr) int {
	if g.capped {
		if len(g.uf) > 0 {
			return g.find(0)
		}
		return -1
	}
	if e == nil {
		return g.add(egNode{op: "bool", extra: "false"})
	}
	switch e.Kind {
	case ExprInt:
		return g.add(egNode{op: "int", extra: strconv.FormatInt(e.Int, 10)})
	case ExprDec:
		return g.add(egNode{op: "dec", extra: e.Str})
	case ExprStr:
		return g.add(egNode{op: "str", extra: e.Str})
	case ExprBool:
		if e.Bool {
			return g.add(egNode{op: "bool", extra: "true"})
		}
		return g.add(egNode{op: "bool", extra: "false"})
	case ExprVar:
		return g.add(egNode{op: "var", extra: e.Name})
	case ExprCall:
		args := make([]int, len(e.Args))
		for i, a := range e.Args {
			args[i] = g.addExpr(a)
			if g.capped {
				if len(g.uf) > 0 {
					return g.find(0)
				}
				return -1
			}
		}
		return g.add(egNode{
			op:         e.Op,
			extra:      e.Name,
			roundMode:  e.RoundMode,
			fieldNames: slices.Clone(e.FieldNames),
			vecElemRef: egCloneTypeRef(e.VecElemRef),
			args:       args,
		})
	}
	return g.add(egNode{op: "bool", extra: "false"})
}

func (g *eGraph) classContainsZero(id int) bool {
	cls, ok := g.classes[g.find(id)]
	if !ok {
		return false
	}
	for _, n := range cls.nodes {
		if n.op == "int" && n.extra == "0" {
			return true
		}
		if n.op == "dec" && egIsZeroDec(n.extra) {
			return true
		}
	}
	return false
}

func egIsZeroDec(raw string) bool {
	if raw == "" {
		return false
	}
	hasDigit := false
	for i := 0; i < len(raw); i++ {
		c := raw[i]
		if c == '-' || c == '.' {
			continue
		}
		if c == '0' {
			hasDigit = true
			continue
		}
		return false
	}
	return hasDigit
}

func (g *eGraph) classContainsBool(id int, want bool) bool {
	cls, ok := g.classes[g.find(id)]
	if !ok {
		return false
	}
	target := "false"
	if want {
		target = "true"
	}
	for _, n := range cls.nodes {
		if n.op == "bool" && n.extra == target {
			return true
		}
	}
	return false
}

// saturate applies sound algebraic rewrite rules until a fixed point or iteration/node limit is reached.
func (g *eGraph) saturate() {
	type unionPair struct {
		a int
		b int
	}
	for iter := 0; iter < egraphMaxIters && g.totalNodes < g.maxNodes; iter++ {
		var matches []unionPair
		classIDs := make([]int, 0, len(g.classes))
		for id := range g.classes {
			classIDs = append(classIDs, id)
		}
		slices.Sort(classIDs)

		for _, cid := range classIDs {
			cls := g.classes[cid]
			if cls == nil {
				continue
			}
			for _, n := range cls.nodes {
				switch n.op {
				case "+":
					// (+ x 0) -> x and (+ 0 x) -> x
					if len(n.args) == 2 {
						a0, a1 := g.find(n.args[0]), g.find(n.args[1])
						if g.classContainsZero(a1) && g.find(cid) != a0 {
							matches = append(matches, unionPair{cid, a0})
						}
						if g.classContainsZero(a0) && g.find(cid) != a1 {
							matches = append(matches, unionPair{cid, a1})
						}
					}
				case "-":
					// (- x 0) -> x
					if len(n.args) == 2 {
						a0, a1 := g.find(n.args[0]), g.find(n.args[1])
						if g.classContainsZero(a1) && g.find(cid) != a0 {
							matches = append(matches, unionPair{cid, a0})
						}
					}
				case "min", "max":
					// (min x x) -> x, (max x x) -> x
					if len(n.args) == 2 {
						a0, a1 := g.find(n.args[0]), g.find(n.args[1])
						if a0 == a1 && g.find(cid) != a0 {
							matches = append(matches, unionPair{cid, a0})
						}
					}
				case "not":
					// (not (not x)) -> x
					if len(n.args) == 1 {
						innerID := g.find(n.args[0])
						if innerCls, ok := g.classes[innerID]; ok {
							for _, inNode := range innerCls.nodes {
								if inNode.op == "not" && len(inNode.args) == 1 {
									x := g.find(inNode.args[0])
									if g.find(cid) != x {
										matches = append(matches, unionPair{cid, x})
									}
								}
							}
						}
					}
				case "if":
					// (if true a b) -> a, (if false a b) -> b, (if c a a) -> a
					if len(n.args) == 3 {
						cond, th, el := g.find(n.args[0]), g.find(n.args[1]), g.find(n.args[2])
						if g.classContainsBool(cond, true) && g.find(cid) != th {
							matches = append(matches, unionPair{cid, th})
						}
						if g.classContainsBool(cond, false) && g.find(cid) != el {
							matches = append(matches, unionPair{cid, el})
						}
						if th == el && g.find(cid) != th {
							matches = append(matches, unionPair{cid, th})
						}
					}
				case "implies":
					// (implies true x) -> x
					if len(n.args) == 2 {
						p, q := g.find(n.args[0]), g.find(n.args[1])
						if g.classContainsBool(p, true) && g.find(cid) != q {
							matches = append(matches, unionPair{cid, q})
						}
					}
				}
			}
		}

		applied := 0
		for _, m := range matches {
			if g.find(m.a) != g.find(m.b) {
				g.union(m.a, m.b)
				g.rewrites++
				applied++
			}
		}
		if applied == 0 {
			break
		}
		g.Rebuild()
	}
}

// extractBestMap selects the lowest-token-cost acyclic representative node for each e-class via bottom-up fixed-point cost analysis.
func (g *eGraph) extractBestMap() map[int]egNode {
	bestCost := make(map[int]int, len(g.classes))
	bestNode := make(map[int]egNode, len(g.classes))
	for id := range g.classes {
		bestCost[id] = math.MaxInt / 4
	}

	nodeBaseCost := func(n egNode) int {
		switch n.op {
		case "int", "dec", "str", "bool", "var":
			return 1
		case "get":
			return 4
		case "scale_mul":
			return 4
		case "record_lit":
			return 3 + len(n.fieldNames)*3
		default:
			return 3 // "(", op, ")"
		}
	}

	changed := true
	for pass := 0; changed && pass < len(g.classes)+4; pass++ {
		changed = false
		for id, cls := range g.classes {
			for _, n := range cls.nodes {
				c := nodeBaseCost(n)
				valid := true
				for _, a := range n.args {
					ac := bestCost[g.find(a)]
					if ac >= math.MaxInt/8 {
						valid = false
						break
					}
					c += ac
				}
				if !valid {
					continue
				}
				if c < bestCost[id] {
					bestCost[id] = c
					bestNode[id] = n
					changed = true
				}
			}
		}
	}
	return bestNode
}

func (g *eGraph) extractExpr(id int, bestNode map[int]egNode, visiting map[int]bool) *Expr {
	rid := g.find(id)
	if rid < 0 || visiting[rid] {
		return &Expr{Kind: ExprBool, Bool: false}
	}
	n, ok := bestNode[rid]
	if !ok {
		cls := g.classes[rid]
		if cls == nil || len(cls.nodes) == 0 {
			return &Expr{Kind: ExprBool, Bool: false}
		}
		n = cls.nodes[0]
	}
	visiting[rid] = true
	defer delete(visiting, rid)

	switch n.op {
	case "int":
		v, _ := strconv.ParseInt(n.extra, 10, 64)
		return &Expr{Kind: ExprInt, Int: v}
	case "dec":
		return &Expr{Kind: ExprDec, Str: n.extra}
	case "str":
		return &Expr{Kind: ExprStr, Str: n.extra}
	case "bool":
		return &Expr{Kind: ExprBool, Bool: n.extra == "true"}
	case "var":
		return &Expr{Kind: ExprVar, Name: n.extra}
	default:
		args := make([]*Expr, len(n.args))
		for i, a := range n.args {
			args[i] = g.extractExpr(a, bestNode, visiting)
		}
		return &Expr{
			Kind:       ExprCall,
			Op:         n.op,
			Name:       n.extra,
			RoundMode:  n.roundMode,
			FieldNames: slices.Clone(n.fieldNames),
			VecElemRef: egCloneTypeRef(n.vecElemRef),
			Args:       args,
		}
	}
}

// ---------- Cross-Unit Anti-Unification / Sub-DAG MDL Primitive Mining ----------

func egExprTokenSize(e *Expr) int {
	if e == nil {
		return 1
	}
	switch e.Kind {
	case ExprInt, ExprDec, ExprStr, ExprBool, ExprVar:
		return 1
	case ExprCall:
		switch e.Op {
		case "get":
			// ( get <rec> <field> )
			return 4 + egExprTokenSize(e.Args[0])
		case "scale_mul":
			// ( scale_mul a b c mode )
			return 4 + egExprTokenSize(e.Args[0]) + egExprTokenSize(e.Args[1]) + egExprTokenSize(e.Args[2])
		case "record_lit":
			// ( record_lit T ( f v ) ... )
			s := 3
			for _, a := range e.Args {
				s += 3 + egExprTokenSize(a)
			}
			return s
		default:
			// ( op a1 ... ak )
			s := 3
			for _, a := range e.Args {
				s += egExprTokenSize(a)
			}
			return s
		}
	}
	return 1
}

func egCloneExpr(e *Expr) *Expr {
	if e == nil {
		return nil
	}
	cp := *e
	if len(e.Args) > 0 {
		cp.Args = make([]*Expr, len(e.Args))
		for i, a := range e.Args {
			cp.Args[i] = egCloneExpr(a)
		}
	}
	if len(e.FieldNames) > 0 {
		cp.FieldNames = slices.Clone(e.FieldNames)
	}
	if e.VecElemRef != nil {
		cp.VecElemRef = egCloneTypeRef(e.VecElemRef)
	}
	return &cp
}

func egIsHole(e *Expr) bool {
	return e != nil && e.Kind == ExprVar && strings.HasPrefix(e.Name, "?")
}

func egPatternStats(e *Expr) (opCount int, holeSet map[string]bool) {
	holeSet = map[string]bool{}
	var walk func(x *Expr)
	walk = func(x *Expr) {
		if x == nil {
			return
		}
		if egIsHole(x) {
			holeSet[x.Name] = true
			return
		}
		if x.Kind == ExprCall {
			opCount++
			for _, a := range x.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return opCount, holeSet
}

// egAntiUnify computes the least general generalization (Plotkin Anti-Unification) of two expression trees, sharing the same hole ?k for identical differing pairs.
func egAntiUnify(a, b *Expr) *Expr {
	pairToHole := map[string]string{}
	nextHole := 0
	var unify func(x, y *Expr) *Expr
	unify = func(x, y *Expr) *Expr {
		sx := FormatExprSExpr(x)
		sy := FormatExprSExpr(y)
		if sx == sy {
			return egCloneExpr(x)
		}
		if x.Kind == ExprCall && y.Kind == ExprCall &&
			x.Op == y.Op && len(x.Args) == len(y.Args) &&
			x.Name == y.Name && x.RoundMode == y.RoundMode &&
			slices.Equal(x.FieldNames, y.FieldNames) &&
			egTypeRefKey(x.VecElemRef) == egTypeRefKey(y.VecElemRef) {
			args := make([]*Expr, len(x.Args))
			for i := range x.Args {
				args[i] = unify(x.Args[i], y.Args[i])
			}
			return &Expr{
				Kind:       ExprCall,
				Op:         x.Op,
				Name:       x.Name,
				RoundMode:  x.RoundMode,
				FieldNames: slices.Clone(x.FieldNames),
				VecElemRef: egCloneTypeRef(x.VecElemRef),
				Args:       args,
			}
		}
		pk := sx + "\x00" + sy
		if hole, ok := pairToHole[pk]; ok {
			return &Expr{Kind: ExprVar, Name: hole}
		}
		hole := fmt.Sprintf("?%d", nextHole)
		nextHole++
		pairToHole[pk] = hole
		return &Expr{Kind: ExprVar, Name: hole}
	}
	return unify(a, b)
}

func egMatchPattern(pat, target *Expr, bindings map[string]string) bool {
	if pat == nil || target == nil {
		return pat == target
	}
	if egIsHole(pat) {
		ts := FormatExprSExpr(target)
		if prev, exists := bindings[pat.Name]; exists {
			return prev == ts
		}
		bindings[pat.Name] = ts
		return true
	}
	if pat.Kind != target.Kind {
		return false
	}
	switch pat.Kind {
	case ExprInt:
		return pat.Int == target.Int
	case ExprDec, ExprStr:
		return pat.Str == target.Str
	case ExprBool:
		return pat.Bool == target.Bool
	case ExprVar:
		return pat.Name == target.Name
	case ExprCall:
		if pat.Op != target.Op || len(pat.Args) != len(target.Args) ||
			pat.Name != target.Name || pat.RoundMode != target.RoundMode ||
			!slices.Equal(pat.FieldNames, target.FieldNames) ||
			egTypeRefKey(pat.VecElemRef) != egTypeRefKey(target.VecElemRef) {
			return false
		}
		for i := range pat.Args {
			if !egMatchPattern(pat.Args[i], target.Args[i], bindings) {
				return false
			}
		}
		return true
	}
	return false
}

// CompressAndSynthesize runs bounded E-Graph equality saturation across all Rules, Transforms, and Memories in ProgramAst,
// followed by cross-unit Anti-Unification and Sub-DAG MDL compression mining, returning synthesized primitives sorted by SavedTokens descending.
func CompressAndSynthesize(ast ProgramAst) (SynthesisReport, error) {
	g := newEGraph(EGraphMaxNodes)
	type rootRef struct {
		id     int
		orig   *Expr
		capped bool
	}
	var roots []rootRef

	addRoot := func(expr *Expr) {
		if expr == nil {
			return
		}
		wasCapped := g.capped
		id := g.addExpr(expr)
		roots = append(roots, rootRef{id: id, orig: expr, capped: wasCapped || g.capped})
	}
	addClauseList := func(list []RequireClause) {
		for _, c := range list {
			addRoot(c.Expr)
		}
	}
	for _, r := range ast.Rules {
		addClauseList(r.Requires)
	}
	for _, tr := range ast.Transforms {
		addClauseList(tr.Requires)
		for _, em := range tr.Emits {
			addRoot(em.Expr)
		}
		addClauseList(tr.Ensures)
	}
	for _, m := range ast.Memories {
		addClauseList(m.Invariants)
	}

	g.Rebuild()
	g.saturate()

	// Count final surviving e-classes and e-nodes
	totalENodes := 0
	for _, cls := range g.classes {
		totalENodes += len(cls.nodes)
	}

	// Extract the most compact expression trees after saturation (roots that hit the node cap safely retain their original tree instead of a truncated node)
	bestNode := g.extractBestMap()
	simplifiedRoots := make([]*Expr, len(roots))
	for i, rr := range roots {
		if rr.capped || rr.id < 0 {
			simplifiedRoots[i] = rr.orig
		} else {
			simplifiedRoots[i] = g.extractExpr(rr.id, bestNode, map[int]bool{})
		}
	}

	// Collect all composite subexpressions
	type subEntry struct {
		expr    *Expr
		sexpr   string
		tokSize int
	}
	var allSubs []subEntry
	exactOcc := map[string]int{}
	exactTok := map[string]int{}

	var collect func(e *Expr)
	collect = func(e *Expr) {
		if e == nil || e.Kind != ExprCall {
			return
		}
		s := FormatExprSExpr(e)
		ts := egExprTokenSize(e)
		exactOcc[s]++
		exactTok[s] = ts
		allSubs = append(allSubs, subEntry{expr: e, sexpr: s, tokSize: ts})
		for _, a := range e.Args {
			collect(a)
		}
	}
	for _, root := range simplifiedRoots {
		collect(root)
	}

	type candPrim struct {
		pattern string
		occ     int
		saved   int
	}
	candByPattern := map[string]candPrim{}

	// 1. Exact duplicate sub-DAGs (occurrences >= 2, token size >= 4)
	for sexpr, occ := range exactOcc {
		ts := exactTok[sexpr]
		if occ >= 2 && ts >= 4 {
			saved := (occ - 1) * (ts - 1)
			candByPattern[sexpr] = candPrim{pattern: sexpr, occ: occ, saved: saved}
		}
	}

	// 2. Cross-expression Anti-Unification mining for parameterized templates
	byShape := map[string][]subEntry{}
	seenUnique := map[string]bool{}
	for _, se := range allSubs {
		if seenUnique[se.sexpr] {
			continue
		}
		seenUnique[se.sexpr] = true
		shapeKey := fmt.Sprintf("%s/%d/%s/%s/%s", se.expr.Op, len(se.expr.Args), se.expr.Name, se.expr.RoundMode, egTypeRefKey(se.expr.VecElemRef))
		byShape[shapeKey] = append(byShape[shapeKey], se)
	}

	auPatterns := map[string]*Expr{}
	for _, group := range byShape {
		if len(group) < 2 {
			continue
		}
		limit := len(group)
		if limit > 24 {
			limit = 24
		}
		for i := 0; i < limit; i++ {
			for j := i + 1; j < limit; j++ {
				pat := egAntiUnify(group[i].expr, group[j].expr)
				if pat == nil || pat.Kind != ExprCall {
					continue
				}
				opCnt, holes := egPatternStats(pat)
				// Must contain at least 1 parameter hole and be a multi-operator composite structure (avoid treating built-in single operators like (>= ?0 ?1) as primitives)
				if len(holes) == 0 || opCnt < 2 {
					continue
				}
				ts := egExprTokenSize(pat)
				if ts < 4 {
					continue
				}
				ps := FormatExprSExpr(pat)
				if _, exists := auPatterns[ps]; !exists {
					auPatterns[ps] = pat
				}
			}
		}
	}

	for ps, pat := range auPatterns {
		if _, exists := candByPattern[ps]; exists {
			continue
		}
		occ := 0
		for _, se := range allSubs {
			if se.expr.Op != pat.Op || len(se.expr.Args) != len(pat.Args) {
				continue
			}
			if egMatchPattern(pat, se.expr, map[string]string{}) {
				occ++
			}
		}
		ts := egExprTokenSize(pat)
		if occ >= 2 && ts >= 4 {
			saved := (occ - 1) * (ts - 1)
			candByPattern[ps] = candPrim{pattern: ps, occ: occ, saved: saved}
		}
	}

	cands := make([]candPrim, 0, len(candByPattern))
	for _, c := range candByPattern {
		cands = append(cands, c)
	}
	sort.Slice(cands, func(i, j int) bool {
		if cands[i].saved != cands[j].saved {
			return cands[i].saved > cands[j].saved
		}
		if cands[i].occ != cands[j].occ {
			return cands[i].occ > cands[j].occ
		}
		return cands[i].pattern < cands[j].pattern
	})

	if len(cands) > 32 {
		cands = cands[:32]
	}

	primitives := make([]SynthesizedPrimitive, len(cands))
	totalSaved := 0
	for i, c := range cands {
		primitives[i] = SynthesizedPrimitive{
			Name:         fmt.Sprintf("prim_%d", i+1),
			PatternSExpr: c.pattern,
			Occurrences:  c.occ,
			SavedTokens:  c.saved,
		}
		totalSaved += c.saved
	}

	return SynthesisReport{
		EClasses:         len(g.classes),
		ENodes:           totalENodes,
		RewritesApplied:  g.rewrites,
		TotalSavedTokens: totalSaved,
		Primitives:       primitives,
	}, nil
}
