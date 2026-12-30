package alang

import (
	"encoding/binary"
	"fmt"
	"slices"
	"strings"
)

const (
	// MaxFlowProductStates caps reachable states in the product automaton to prevent state-space explosion from maliciously coupled gates (CORE-5).
	MaxFlowProductStates = 250_000
)

// flowBitset is a dynamically sized bitset ([]uint64) supporting > 64 gates and rules without silently dropping high bits.
type flowBitset []uint64

func newFlowBitset(nBits int) flowBitset {
	if nBits <= 0 {
		return nil
	}
	return make(flowBitset, (nBits+63)/64)
}

func (b flowBitset) set(idx int) {
	if idx < 0 {
		return
	}
	w := idx / 64
	if w < len(b) {
		b[w] |= uint64(1) << uint(idx%64)
	}
}

func (b flowBitset) has(idx int) bool {
	if idx < 0 {
		return false
	}
	w := idx / 64
	if w >= len(b) {
		return false
	}
	return (b[w] & (uint64(1) << uint(idx%64))) != 0
}

func (b flowBitset) applyTransition(clearMask, passMask flowBitset, words int) flowBitset {
	if words == 0 {
		return nil
	}
	next := make(flowBitset, words)
	for i := 0; i < words; i++ {
		var cur, clr, pas uint64
		if i < len(b) {
			cur = b[i]
		}
		if i < len(clearMask) {
			clr = clearMask[i]
		}
		if i < len(passMask) {
			pas = passMask[i]
		}
		next[i] = (cur &^ clr) | pas
	}
	return next
}

func (b flowBitset) missingFrom(req flowBitset) []int {
	var missing []int
	for w, rw := range req {
		var cur uint64
		if w < len(b) {
			cur = b[w]
		}
		diff := rw &^ cur
		if diff == 0 {
			continue
		}
		base := w * 64
		for bit := 0; bit < 64; bit++ {
			if (diff & (uint64(1) << uint(bit))) != 0 {
				missing = append(missing, base+bit)
			}
		}
	}
	return missing
}

func encodeFlowProdKey(stateIdx int, gBits, rBits flowBitset, gWords, rWords int) string {
	buf := make([]byte, 8*(1+gWords+rWords))
	binary.LittleEndian.PutUint64(buf[0:8], uint64(stateIdx))
	off := 8
	for i := 0; i < gWords; i++ {
		var v uint64
		if i < len(gBits) {
			v = gBits[i]
		}
		binary.LittleEndian.PutUint64(buf[off:off+8], v)
		off += 8
	}
	for i := 0; i < rWords; i++ {
		var v uint64
		if i < len(rBits) {
			v = rBits[i]
		}
		binary.LittleEndian.PutUint64(buf[off:off+8], v)
		off += 8
	}
	return string(buf)
}

// VerifyFlows performs formal graph and dynamic-bitset product automaton verification for state machines:
// 1. Reachability (E_UNREACHABLE_STATE)
// 2. No dead ends (E_DEAD_END_STATE)
// 3. No unbounded loops (E_UNBOUNDED_LOOP)
// 4. O(|S|+|E|) fast exact bypass proof for independent monotonic gates/rules + dynamic bitset ([]uint64, >64 gates) coupled product automaton (cap 250,000 states -> E_FLOW_STATE_LIMIT)
func VerifyFlows(ast ProgramAst) []Diagnostic {
	var diags []Diagnostic
	for _, flow := range ast.Flows {
		start := len(diags)
		verifyOneFlow(flow, &diags)
		tagDiagsFile(&diags, start, flow.SourceFile)
	}
	return diags
}

func verifyOneFlow(flow FlowDecl, diags *[]Diagnostic) {
	unit := flow.Name
	out := make(map[string][]EdgeDecl, len(flow.States))
	stateIdx := make(map[string]int, len(flow.States))
	for i, s := range flow.States {
		out[s] = nil
		stateIdx[s] = i
	}
	for _, e := range flow.Edges {
		out[e.From] = append(out[e.From], e)
	}

	// 1. Reachability
	reach := map[string]bool{flow.Start: true}
	queue := []string{flow.Start}
	for len(queue) > 0 {
		s := queue[0]
		queue = queue[1:]
		for _, e := range out[s] {
			if !reach[e.To] {
				reach[e.To] = true
				queue = append(queue, e.To)
			}
		}
	}
	for _, s := range flow.States {
		if !reach[s] {
			sp, ok := flow.StateSpans[s]
			if !ok {
				sp = flow.Span
			}
			*diags = append(*diags, makeDiag("E_UNREACHABLE_STATE", unit, sp,
				"state "+s+" is unreachable from start ("+flow.Start+")", "add an edge leading to it, or remove this orphan state", "error", map[string]any{"state": s}))
		}
	}

	// 2. No dead ends
	canEnd := map[string]bool{}
	for _, s := range flow.Ends {
		canEnd[s] = true
	}
	changed := true
	for changed {
		changed = false
		for _, e := range flow.Edges {
			if canEnd[e.To] && !canEnd[e.From] {
				canEnd[e.From] = true
				changed = true
			}
		}
	}
	for _, s := range flow.States {
		if reach[s] && !canEnd[s] {
			sp, ok := flow.StateSpans[s]
			if !ok {
				sp = flow.Span
			}
			*diags = append(*diags, makeDiag("E_DEAD_END_STATE", unit, sp,
				"state "+s+" is reachable but can never reach any end state", "add an edge leading to an end state, or add it to (ends ...)", "error", map[string]any{"state": s}))
		}
	}

	// 3. Unbounded loops (three-color DFS checking cycles not bounded by max_loops / uses_budget)
	color := make(map[string]int, len(flow.States))
	var stack []string
	seenCycles := map[string]bool{}
	var dfs func(string)
	dfs = func(s string) {
		color[s] = 1
		stack = append(stack, s)
		for _, e := range out[s] {
			if e.MaxLoops != nil || len(e.UsesBudgets) > 0 {
				continue
			}
			c := color[e.To]
			if c == 1 {
				at := slices.Index(stack, e.To)
				cyc := append(slices.Clone(stack[at:]), e.To)
				sorted := slices.Clone(cyc[:len(cyc)-1])
				slices.Sort(sorted)
				key := strings.Join(sorted, "|")
				if !seenCycles[key] {
					seenCycles[key] = true
					*diags = append(*diags, makeDiag("E_UNBOUNDED_LOOP", unit, e.Span,
						"unbounded cycle detected: "+strings.Join(cyc, " -> "), "add (max_loops N) or (uses_budget name) to at least one edge in the cycle", "error", map[string]any{"cycle": cyc}))
				}
			} else if c == 0 {
				dfs(e.To)
			}
		}
		stack = stack[:len(stack)-1]
		color[s] = 2
	}
	for _, s := range flow.States {
		if color[s] == 0 {
			dfs(s)
		}
	}

	// 4. Gate and rule/memory non-bypassability verification
	startIdx, okStart := stateIdx[flow.Start]
	if !okStart || (len(flow.RequireGates) == 0 && len(flow.RequireRules) == 0) {
		return
	}

	// Precompile directed graph edges (shared by fast path and product automaton)
	type baseEdge struct {
		decl  EdgeDecl
		toIdx int
	}
	baseAdj := make([][]baseEdge, len(flow.States))
	clearedGateSet := map[string]bool{}
	clearedRuleSet := map[string]bool{}
	for _, e := range flow.Edges {
		for _, g := range e.ClearsGates {
			clearedGateSet[g] = true
		}
		for _, r := range e.ClearsRules {
			clearedRuleSet[r] = true
		}
		fi, okF := stateIdx[e.From]
		ti, okT := stateIdx[e.To]
		if !okF || !okT {
			continue
		}
		baseAdj[fi] = append(baseAdj[fi], baseEdge{decl: e, toIdx: ti})
	}

	// Separate independent monotonic gates/rules (never cleared) from clear-coupled gates/rules
	var indepGates []string
	indepGateReqEffs := map[string]map[string]bool{}
	coupledGateIdx := map[string]int{}
	var coupledGates []string
	seenAllGates := map[string]bool{}
	for _, rg := range flow.RequireGates {
		if !clearedGateSet[rg.Gate] {
			if !seenAllGates[rg.Gate] {
				seenAllGates[rg.Gate] = true
				indepGates = append(indepGates, rg.Gate)
			}
			if indepGateReqEffs[rg.Gate] == nil {
				indepGateReqEffs[rg.Gate] = map[string]bool{}
			}
			indepGateReqEffs[rg.Gate][rg.Effect] = true
		} else {
			if _, ok := coupledGateIdx[rg.Gate]; !ok {
				coupledGateIdx[rg.Gate] = len(coupledGates)
				coupledGates = append(coupledGates, rg.Gate)
			}
		}
	}

	var indepRules []string
	indepRuleReqEffs := map[string]map[string]bool{}
	coupledRuleIdx := map[string]int{}
	var coupledRules []string
	seenAllRules := map[string]bool{}
	for _, rr := range flow.RequireRules {
		if !clearedRuleSet[rr.Rule] {
			if !seenAllRules[rr.Rule] {
				seenAllRules[rr.Rule] = true
				indepRules = append(indepRules, rr.Rule)
			}
			if indepRuleReqEffs[rr.Rule] == nil {
				indepRuleReqEffs[rr.Rule] = map[string]bool{}
			}
			indepRuleReqEffs[rr.Rule][rr.Effect] = true
		} else {
			if _, ok := coupledRuleIdx[rr.Rule]; !ok {
				coupledRuleIdx[rr.Rule] = len(coupledRules)
				coupledRules = append(coupledRules, rr.Rule)
			}
		}
	}

	reportedGate := map[string]bool{}
	reportedRule := map[string]bool{}

	// 4A. O(|S| + |E|) fast exact path: verify all independent (never cleared) gates and rules individually, supporting arbitrary counts (e.g. 70+ gates) without exponential blowup
	checkIndependentItem := func(name string, isGate bool, reqEffs map[string]bool) {
		visited := make([]bool, len(flow.States))
		parent := make([]int, len(flow.States))
		for i := range parent {
			parent[i] = -1
		}
		bfsQ := []int{startIdx}
		visited[startIdx] = true

		reconstructSimplePath := func(u int, lastState string) []string {
			var path []string
			for cur := u; cur >= 0; cur = parent[cur] {
				path = append(path, flow.States[cur])
			}
			slices.Reverse(path)
			path = append(path, lastState)
			return path
		}

		for head := 0; head < len(bfsQ); head++ {
			u := bfsQ[head]
			for _, be := range baseAdj[u] {
				satisfied := false
				if isGate {
					satisfied = slices.Contains(be.decl.Passes, name)
				} else {
					satisfied = slices.Contains(be.decl.RequiresRules, name)
				}
				if satisfied {
					// After passing this edge, the independent monotonic credential holds permanently and cannot be bypassed again
					continue
				}
				for _, eff := range be.decl.Effects {
					if !reqEffs[eff] {
						continue
					}
					rk := eff + "\x00" + name
					if isGate {
						if !reportedGate[rk] {
							reportedGate[rk] = true
							path := reconstructSimplePath(u, be.decl.To)
							*diags = append(*diags, makeDiag("E_GATE_BYPASS", unit, be.decl.Span,
								"effect "+eff+" can be triggered without passing (or re-passing after clear) gate "+name+": "+strings.Join(path, " -> "),
								"ensure all reachable product paths to this effect pass an edge with (passes "+name+")", "error",
								map[string]any{"effect": eff, "missing_gate": name, "bypass_path": path, "via_action": be.decl.Action}))
						}
					} else {
						if !reportedRule[rk] {
							reportedRule[rk] = true
							path := reconstructSimplePath(u, be.decl.To)
							*diags = append(*diags, makeDiag("E_RULE_BYPASS", unit, be.decl.Span,
								"effect "+eff+" can be triggered without passing (or re-passing after clear) rule/memory "+name+": "+strings.Join(path, " -> "),
								"ensure all reachable product paths to this effect pass an edge with (requires_rule "+name+") or (requires_memory "+name+")", "error",
								map[string]any{"effect": eff, "missing_rule": name, "bypass_path": path, "via_action": be.decl.Action}))
						}
					}
				}
				if !visited[be.toIdx] {
					visited[be.toIdx] = true
					parent[be.toIdx] = u
					bfsQ = append(bfsQ, be.toIdx)
				}
			}
		}
	}

	for _, gName := range indepGates {
		checkIndependentItem(gName, true, indepGateReqEffs[gName])
	}
	for _, rName := range indepRules {
		checkIndependentItem(rName, false, indepRuleReqEffs[rName])
	}

	// 4B. Dynamic bitset product automaton ([]uint64, no 64-gate limit): verify all coupled gates and rules with clears_gates / clears_rules
	if len(coupledGates) == 0 && len(coupledRules) == 0 {
		return
	}

	gWords := (len(coupledGates) + 63) / 64
	rWords := (len(coupledRules) + 63) / 64

	effReqG := map[string]flowBitset{}
	effReqR := map[string]flowBitset{}
	for _, rg := range flow.RequireGates {
		if idx, ok := coupledGateIdx[rg.Gate]; ok {
			bs := effReqG[rg.Effect]
			if bs == nil {
				bs = newFlowBitset(len(coupledGates))
				effReqG[rg.Effect] = bs
			}
			bs.set(idx)
		}
	}
	for _, rr := range flow.RequireRules {
		if idx, ok := coupledRuleIdx[rr.Rule]; ok {
			bs := effReqR[rr.Effect]
			if bs == nil {
				bs = newFlowBitset(len(coupledRules))
				effReqR[rr.Effect] = bs
			}
			bs.set(idx)
		}
	}

	type compiledEdge struct {
		decl   EdgeDecl
		toIdx  int
		passG  flowBitset
		clearG flowBitset
		passR  flowBitset
		clearR flowBitset
	}
	adj := make([][]compiledEdge, len(flow.States))
	for fi, edges := range baseAdj {
		for _, be := range edges {
			ce := compiledEdge{
				decl:   be.decl,
				toIdx:  be.toIdx,
				passG:  newFlowBitset(len(coupledGates)),
				clearG: newFlowBitset(len(coupledGates)),
				passR:  newFlowBitset(len(coupledRules)),
				clearR: newFlowBitset(len(coupledRules)),
			}
			for _, g := range be.decl.Passes {
				if idx, ok := coupledGateIdx[g]; ok {
					ce.passG.set(idx)
				}
			}
			for _, g := range be.decl.ClearsGates {
				if idx, ok := coupledGateIdx[g]; ok {
					ce.clearG.set(idx)
				}
			}
			for _, r := range be.decl.RequiresRules {
				if idx, ok := coupledRuleIdx[r]; ok {
					ce.passR.set(idx)
				}
			}
			for _, r := range be.decl.ClearsRules {
				if idx, ok := coupledRuleIdx[r]; ok {
					ce.clearR.set(idx)
				}
			}
			adj[fi] = append(adj[fi], ce)
		}
	}

	type bfsNode struct {
		s      int
		g      flowBitset
		r      flowBitset
		parent int
		action string
	}

	initG := newFlowBitset(len(coupledGates))
	initR := newFlowBitset(len(coupledRules))
	initKey := encodeFlowProdKey(startIdx, initG, initR, gWords, rWords)
	nodes := []bfsNode{{s: startIdx, g: initG, r: initR, parent: -1}}
	visited := map[string]bool{initKey: true}

	reconstructPath := func(idx int, lastState string) []string {
		var path []string
		for cur := idx; cur >= 0; cur = nodes[cur].parent {
			path = append(path, flow.States[nodes[cur].s])
		}
		slices.Reverse(path)
		path = append(path, lastState)
		return path
	}

	for head := 0; head < len(nodes); head++ {
		cur := nodes[head]
		for _, ce := range adj[cur.s] {
			// Strict transition semantics: clear old credentials first -> record newly passed credentials on this edge -> check effects last
			nextG := cur.g.applyTransition(ce.clearG, ce.passG, gWords)
			nextR := cur.r.applyTransition(ce.clearR, ce.passR, rWords)

			for _, eff := range ce.decl.Effects {
				if reqG := effReqG[eff]; len(reqG) > 0 {
					for _, idx := range nextG.missingFrom(reqG) {
						gName := coupledGates[idx]
						rk := eff + "\x00" + gName
						if !reportedGate[rk] {
							reportedGate[rk] = true
							path := reconstructPath(head, ce.decl.To)
							*diags = append(*diags, makeDiag("E_GATE_BYPASS", unit, ce.decl.Span,
								"effect "+eff+" can be triggered without passing (or re-passing after clear) gate "+gName+": "+strings.Join(path, " -> "),
								"ensure all reachable product paths to this effect pass an edge with (passes "+gName+")", "error",
								map[string]any{"effect": eff, "missing_gate": gName, "bypass_path": path, "via_action": ce.decl.Action}))
						}
					}
				}
				if reqR := effReqR[eff]; len(reqR) > 0 {
					for _, idx := range nextR.missingFrom(reqR) {
						rName := coupledRules[idx]
						rk := eff + "\x00" + rName
						if !reportedRule[rk] {
							reportedRule[rk] = true
							path := reconstructPath(head, ce.decl.To)
							*diags = append(*diags, makeDiag("E_RULE_BYPASS", unit, ce.decl.Span,
								"effect "+eff+" can be triggered without passing (or re-passing after clear) rule/memory "+rName+": "+strings.Join(path, " -> "),
								"ensure all reachable product paths to this effect pass an edge with (requires_rule "+rName+") or (requires_memory "+rName+")", "error",
								map[string]any{"effect": eff, "missing_rule": rName, "bypass_path": path, "via_action": ce.decl.Action}))
						}
					}
				}
			}

			nk := encodeFlowProdKey(ce.toIdx, nextG, nextR, gWords, rWords)
			if !visited[nk] {
				if len(nodes) >= MaxFlowProductStates {
					*diags = append(*diags, makeDiag("E_FLOW_STATE_LIMIT", unit, flow.Span,
						fmt.Sprintf("flow %s product automaton reachable states exceeded safety limit %d (coupled gates: %d, coupled rules: %d)",
							unit, MaxFlowProductStates, len(coupledGates), len(coupledRules)),
						"reduce the number of independently togglable, mutually clearing coupled gates, or split the flow into staged substates", "error",
						map[string]any{
							"max_states":    MaxFlowProductStates,
							"states":        len(flow.States),
							"coupled_gates": len(coupledGates),
							"coupled_rules": len(coupledRules),
						}))
					return
				}
				visited[nk] = true
				nodes = append(nodes, bfsNode{s: ce.toIdx, g: nextG, r: nextR, parent: head, action: ce.decl.Action})
			}
		}
	}
}
