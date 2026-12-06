package alang

import (
	"slices"
	"strings"
)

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
	for _, s := range flow.States {
		out[s] = nil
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

	// 3. 無窮迴圈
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

	// 4. 閘門與規則繞過（含清除後路徑）
	findBypassFrom := func(startState, effect string, satisfied func(EdgeDecl) bool) ([]string, *EdgeDecl) {
		parent := map[string]string{startState: ""}
		visited := map[string]bool{startState: true}
		q := []string{startState}
		pathTo := func(s string) []string {
			var p []string
			for cur := s; cur != ""; cur = parent[cur] {
				p = append(p, cur)
			}
			slices.Reverse(p)
			return p
		}
		for len(q) > 0 {
			s := q[0]
			q = q[1:]
			for i := range out[s] {
				e := out[s][i]
				if satisfied(e) {
					continue
				}
				if slices.Contains(e.Effects, effect) {
					return append(pathTo(s), e.To), &e
				}
				if !visited[e.To] {
					visited[e.To] = true
					parent[e.To] = s
					q = append(q, e.To)
				}
			}
		}
		return nil, nil
	}

	for _, rg := range flow.RequireGates {
		path, edge := findBypassFrom(flow.Start, rg.Effect, func(e EdgeDecl) bool { return slices.Contains(e.Passes, rg.Gate) })
		if edge == nil {
			for i := range flow.Edges {
				ce := flow.Edges[i]
				if !reach[ce.From] || !slices.Contains(ce.ClearsGates, rg.Gate) {
					continue
				}
				if slices.Contains(ce.Effects, rg.Effect) && !slices.Contains(ce.Passes, rg.Gate) {
					path = []string{ce.From, ce.To}
					edge = &ce
					break
				}
				if subPath, subEdge := findBypassFrom(ce.To, rg.Effect, func(e EdgeDecl) bool { return slices.Contains(e.Passes, rg.Gate) }); subEdge != nil {
					path = append([]string{ce.From}, subPath...)
					edge = subEdge
					break
				}
			}
		}
		if edge != nil {
			*diags = append(*diags, makeDiag("E_GATE_BYPASS", unit, edge.Span,
				"副作用 "+rg.Effect+" 可以不經過閘門 "+rg.Gate+" 就被觸發："+strings.Join(path, " -> "),
				"讓通往這個副作用的所有路徑都經過帶有 (passes "+rg.Gate+") 的 edge", "error",
				map[string]any{"effect": rg.Effect, "missing_gate": rg.Gate, "bypass_path": path, "via_action": edge.Action}))
		}
	}
	for _, rr := range flow.RequireRules {
		path, edge := findBypassFrom(flow.Start, rr.Effect, func(e EdgeDecl) bool { return slices.Contains(e.RequiresRules, rr.Rule) })
		if edge == nil {
			for i := range flow.Edges {
				ce := flow.Edges[i]
				if !reach[ce.From] || !slices.Contains(ce.ClearsRules, rr.Rule) {
					continue
				}
				if slices.Contains(ce.Effects, rr.Effect) && !slices.Contains(ce.RequiresRules, rr.Rule) {
					path = []string{ce.From, ce.To}
					edge = &ce
					break
				}
				if subPath, subEdge := findBypassFrom(ce.To, rr.Effect, func(e EdgeDecl) bool { return slices.Contains(e.RequiresRules, rr.Rule) }); subEdge != nil {
					path = append([]string{ce.From}, subPath...)
					edge = subEdge
					break
				}
			}
		}
		if edge != nil {
			*diags = append(*diags, makeDiag("E_RULE_BYPASS", unit, edge.Span,
				"副作用 "+rr.Effect+" 可以不經過規則 "+rr.Rule+" 檢核就被觸發："+strings.Join(path, " -> "),
				"讓通往這個副作用的所有路徑都經過帶有 (requires_rule "+rr.Rule+") 的 edge", "error",
				map[string]any{"effect": rr.Effect, "missing_rule": rr.Rule, "bypass_path": path, "via_action": edge.Action}))
		}
	}
}
