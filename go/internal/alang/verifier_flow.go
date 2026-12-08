package alang

import (
	"slices"
	"strings"
)

// VerifyFlows 執行狀態機形式化圖論與位元向量乘積自動機（Product Automaton）驗證：
// 1. 可達性（E_UNREACHABLE_STATE）
// 2. 無死胡同（E_DEAD_END_STATE）
// 3. 無無界循環（E_UNBOUNDED_LOOP）
// 4. 符號乘積自動機 S × 2^|G| × 2^|R| 精確閘門與規則／記憶繞過證明（E_GATE_BYPASS / E_RULE_BYPASS）
func VerifyFlows(ast ProgramAst) []Diagnostic {
	var diags []Diagnostic
	for _, flow := range ast.Flows {
		verifyOneFlow(flow, &diags)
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

	// 1. 可達性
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
				"狀態 "+s+" 從 start ("+flow.Start+") 永遠走不到", "補上通往它的 edge，或刪除這個孤兒狀態", "error", map[string]any{"state": s}))
		}
	}

	// 2. 無死胡同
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
				"狀態 "+s+" 可以走到，但之後永遠無法抵達任何 ends 狀態", "補上通往 ends 的 edge，或把它加進 (ends ...)", "error", map[string]any{"state": s}))
		}
	}

	// 3. 無窮迴圈（DFS 三色檢驗未受 max_loops / uses_budget 約束之循環）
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
						"存在沒有上限的循環："+strings.Join(cyc, " -> "), "在循環中至少一條邊加上 (max_loops N) 或 (uses_budget 名稱)", "error", map[string]any{"cycle": cyc}))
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

	// 4. 位元向量乘積自動機（Product Automaton: S × 2^|G| × 2^|R|）精確驗證閘門與規則／記憶不可繞過
	// 精確捕獲多閘門交錯 passes / clears_gates 組合路徑漏洞。
	startIdx, okStart := stateIdx[flow.Start]
	if !okStart || (len(flow.RequireGates) == 0 && len(flow.RequireRules) == 0) {
		return
	}

	// 僅對實際被 require_gate / require_rule 綁定的閘門與規則建立位元索引，避免無關位元膨脹狀態空間
	gateBit := map[string]uint64{}
	var trackedGates []string
	for _, rg := range flow.RequireGates {
		if _, ok := gateBit[rg.Gate]; !ok {
			if len(trackedGates) < 64 {
				gateBit[rg.Gate] = uint64(1) << uint(len(trackedGates))
				trackedGates = append(trackedGates, rg.Gate)
			}
		}
	}
	ruleBit := map[string]uint64{}
	var trackedRules []string
	for _, rr := range flow.RequireRules {
		if _, ok := ruleBit[rr.Rule]; !ok {
			if len(trackedRules) < 64 {
				ruleBit[rr.Rule] = uint64(1) << uint(len(trackedRules))
				trackedRules = append(trackedRules, rr.Rule)
			}
		}
	}

	// 預編譯每個 effect 所需的閘門遮罩與規則遮罩
	effReqG := map[string]uint64{}
	effReqR := map[string]uint64{}
	for _, rg := range flow.RequireGates {
		effReqG[rg.Effect] |= gateBit[rg.Gate]
	}
	for _, rr := range flow.RequireRules {
		effReqR[rr.Effect] |= ruleBit[rr.Rule]
	}

	type compiledEdge struct {
		decl   EdgeDecl
		toIdx  int
		passG  uint64
		clearG uint64
		passR  uint64
		clearR uint64
	}
	adj := make([][]compiledEdge, len(flow.States))
	for _, e := range flow.Edges {
		fi, okF := stateIdx[e.From]
		ti, okT := stateIdx[e.To]
		if !okF || !okT {
			continue
		}
		ce := compiledEdge{decl: e, toIdx: ti}
		for _, g := range e.Passes {
			ce.passG |= gateBit[g]
		}
		for _, g := range e.ClearsGates {
			ce.clearG |= gateBit[g]
		}
		for _, r := range e.RequiresRules {
			ce.passR |= ruleBit[r]
		}
		for _, r := range e.ClearsRules {
			ce.clearR |= ruleBit[r]
		}
		adj[fi] = append(adj[fi], ce)
	}

	type prodKey struct {
		s int
		g uint64
		r uint64
	}
	type bfsNode struct {
		key    prodKey
		parent int
		action string
	}

	initKey := prodKey{s: startIdx, g: 0, r: 0}
	nodes := []bfsNode{{key: initKey, parent: -1}}
	visited := map[prodKey]bool{initKey: true}

	reconstructPath := func(idx int, lastState string) []string {
		var path []string
		for cur := idx; cur >= 0; cur = nodes[cur].parent {
			path = append(path, flow.States[nodes[cur].key.s])
		}
		slices.Reverse(path)
		path = append(path, lastState)
		return path
	}

	reportedGate := map[string]bool{}
	reportedRule := map[string]bool{}

	for head := 0; head < len(nodes); head++ {
		cur := nodes[head]
		for _, ce := range adj[cur.key.s] {
			// 嚴格轉移語意：先清除舊憑證 -> 再記錄本邊新通過憑證 -> 最後檢核副作用
			nextG := (cur.key.g &^ ce.clearG) | ce.passG
			nextR := (cur.key.r &^ ce.clearR) | ce.passR

			for _, eff := range ce.decl.Effects {
				if reqG := effReqG[eff]; (nextG & reqG) != reqG {
					missing := reqG &^ nextG
					for i, gName := range trackedGates {
						if (missing & (uint64(1) << uint(i))) != 0 {
							rk := eff + "\x00" + gName
							if !reportedGate[rk] {
								reportedGate[rk] = true
								path := reconstructPath(head, ce.decl.To)
								*diags = append(*diags, makeDiag("E_GATE_BYPASS", unit, ce.decl.Span,
									"副作用 "+eff+" 可以不經過（或清除後未重過）閘門 "+gName+" 就被觸發："+strings.Join(path, " -> "),
									"讓通往這個副作用的所有可達乘積路徑都經過帶有 (passes "+gName+") 的 edge", "error",
									map[string]any{"effect": eff, "missing_gate": gName, "bypass_path": path, "via_action": ce.decl.Action}))
							}
						}
					}
				}
				if reqR := effReqR[eff]; (nextR & reqR) != reqR {
					missing := reqR &^ nextR
					for i, rName := range trackedRules {
						if (missing & (uint64(1) << uint(i))) != 0 {
							rk := eff + "\x00" + rName
							if !reportedRule[rk] {
								reportedRule[rk] = true
								path := reconstructPath(head, ce.decl.To)
								*diags = append(*diags, makeDiag("E_RULE_BYPASS", unit, ce.decl.Span,
									"副作用 "+eff+" 可以不經過（或清除後未重過）規則／記憶 "+rName+" 檢核就被觸發："+strings.Join(path, " -> "),
									"讓通往這個副作用的所有可達乘積路徑都經過帶有 (requires_rule "+rName+") 或 (requires_memory "+rName+") 的 edge", "error",
									map[string]any{"effect": eff, "missing_rule": rName, "bypass_path": path, "via_action": ce.decl.Action}))
							}
						}
					}
				}
			}

			nk := prodKey{s: ce.toIdx, g: nextG, r: nextR}
			if !visited[nk] {
				visited[nk] = true
				nodes = append(nodes, bfsNode{key: nk, parent: head, action: ce.decl.Action})
			}
		}
	}
}
