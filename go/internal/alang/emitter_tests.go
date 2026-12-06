package alang

import (
	"slices"
	"sort"
	"strings"
)

func shortestPathToEnd(flow FlowDecl) []EdgeDecl {
	endSet := map[string]bool{}
	for _, s := range flow.Ends {
		endSet[s] = true
	}
	if endSet[flow.Start] {
		return nil
	}
	out := make(map[string][]EdgeDecl, len(flow.States))
	for _, e := range flow.Edges {
		out[e.From] = append(out[e.From], e)
	}
	visited := map[string]bool{flow.Start: true}
	type prevInfo struct {
		state string
		edge  EdgeDecl
	}
	prev := map[string]prevInfo{}
	q := []string{flow.Start}
	foundEnd := ""
	for len(q) > 0 && foundEnd == "" {
		s := q[0]
		q = q[1:]
		for _, e := range out[s] {
			if visited[e.To] {
				continue
			}
			visited[e.To] = true
			prev[e.To] = prevInfo{state: s, edge: e}
			if endSet[e.To] {
				foundEnd = e.To
				break
			}
			q = append(q, e.To)
		}
	}
	if foundEnd == "" {
		return nil
	}
	var path []EdgeDecl
	for cur := foundEnd; cur != flow.Start; {
		p := prev[cur]
		path = append(path, p.edge)
		cur = p.state
	}
	slices.Reverse(path)
	return path
}

func EmitTests(ast ProgramAst, proofs []RuleProof, targetImportPath string) string {
	proofByUnit := make(map[string]RuleProof, len(proofs))
	for _, p := range proofs {
		proofByUnit[p.Unit] = p
	}
	type unitInfo struct {
		name        string
		fn          string
		isTransform bool
		inputs      []ResolvedField
	}
	var units []unitInfo
	for _, r := range ast.Rules {
		units = append(units, unitInfo{name: r.Name, fn: "check_" + r.Name, isTransform: false, inputs: r.Resolved})
	}
	for _, t := range ast.Transforms {
		units = append(units, unitInfo{name: t.Name, fn: "transform_" + t.Name, isTransform: true, inputs: t.ResolvedInputs})
	}

	out := []string{
		"// 由 alang --emit-tests 自動產生，請勿手動修改。",
		"import assert from 'node:assert/strict';",
		"import { test } from 'node:test';",
		"import * as mod from " + jsonQ(targetImportPath) + ";",
	}

	for _, u := range units {
		proof, ok := proofByUnit[u.name]
		if !ok {
			continue
		}
		out = append(out, "", "// ---------- "+u.name+" ----------")
		if proof.Witness != nil {
			out = append(out,
				"test("+jsonQ(u.name+"：Z3 見證輸入通過驗證")+", () => {",
				"  const res = mod."+u.fn+"("+jsonQ(proof.Witness)+");",
				"  assert.equal(res.ok, true, JSON.stringify(res));",
			)
			if u.isTransform {
				out = append(out, "  assert.equal(typeof res.value, 'object');")
			}
			out = append(out, "});")
		}
		codes := make([]string, 0, len(proof.RequireCounterexamples))
		for c := range proof.RequireCounterexamples {
			codes = append(codes, c)
		}
		sort.Strings(codes)
		for _, code := range codes {
			bad := proof.RequireCounterexamples[code]
			out = append(out, "",
				"test("+jsonQ(u.name+"：Z3 反例觸發錯誤碼 "+code)+", () => {",
				"  const res = mod."+u.fn+"("+jsonQ(bad)+");",
				"  assert.equal(res.ok, false);",
				"  assert.ok(res.errors.includes("+jsonQ(code)+"), JSON.stringify(res));",
				"});")
		}
		if proof.Witness != nil {
			for _, f := range u.inputs {
				if f.Ty.Kind != TyInt && f.Ty.Kind != TyDecimal && f.Ty.Kind != TyDate {
					continue
				}
				var badVal any = "2026-02-30"
				errSuffix := "bad_date"
				if f.Ty.Kind == TyInt {
					badVal = f.Ty.Max + 1
					errSuffix = "out_of_range"
				} else if f.Ty.Kind == TyDecimal {
					badVal = float64(f.Ty.Max+1) / float64(pow10(f.Ty.Scale))
					errSuffix = "out_of_range"
				}
				expected := f.Name + ":" + errSuffix
				out = append(out, "",
					"test("+jsonQ(u.name+"：型別邊界攔截 "+expected)+", () => {",
					"  const bad = { ..."+jsonQ(proof.Witness)+", "+f.Name+": "+jsonQ(badVal)+" };",
					"  const res = mod."+u.fn+"(bad);",
					"  assert.equal(res.ok, false);",
					"  assert.ok(res.errors.includes("+jsonQ(expected)+"), JSON.stringify(res));",
					"});")
			}
		}
	}

	ruleInputsFor := func(rules []string) (map[string]any, bool) {
		obj := map[string]any{}
		for _, rn := range rules {
			p, ok := proofByUnit[rn]
			if !ok || p.Witness == nil {
				return nil, false
			}
			obj[rn] = p.Witness
		}
		return obj, true
	}

	for _, flow := range ast.Flows {
		out = append(out, "", "// ---------- flow "+flow.Name+" ----------")
		path := shortestPathToEnd(flow)
		allHaveWitness := len(path) > 0
		for _, e := range path {
			if _, ok := ruleInputsFor(e.RequiresRules); !ok {
				allHaveWitness = false
				break
			}
		}
		if allHaveWitness {
			out = append(out,
				"test("+jsonQ(flow.Name+"：合法路徑從 "+flow.Start+" 走到終點")+", () => {",
				"  let ctx = mod.create_"+flow.Name+"();",
			)
			for _, e := range path {
				riArg := ""
				if len(e.RequiresRules) > 0 {
					ri, _ := ruleInputsFor(e.RequiresRules)
					riArg = ", " + jsonQ(ri)
				}
				out = append(out,
					"  {",
					"    const r = mod.step_"+flow.Name+"(ctx, "+jsonQ(e.Action)+riArg+");",
					"    assert.equal(r.ok, true, JSON.stringify(r));",
					"    ctx = r.ctx;",
					"  }",
				)
			}
			out = append(out, "  assert.equal(ctx.state, "+jsonQ(path[len(path)-1].To)+");", "});")
		}

		out = append(out, "",
			"test("+jsonQ(flow.Name+"：非法動作被拒")+", () => {",
			"  const ctx = mod.create_"+flow.Name+"();",
			"  const r = mod.step_"+flow.Name+"(ctx, '__illegal_action__');",
			"  assert.deepEqual(r, { ok: false, error: 'illegal_transition' });",
			"});")

		for _, rg := range flow.RequireGates {
			var target *EdgeDecl
			for i := range flow.Edges {
				e := &flow.Edges[i]
				if slices.Contains(e.Effects, rg.Effect) && !slices.Contains(e.Passes, rg.Gate) {
					target = e
					break
				}
			}
			if target == nil {
				continue
			}
			riArg := ""
			if len(target.RequiresRules) > 0 {
				ri, ok := ruleInputsFor(target.RequiresRules)
				if !ok {
					continue
				}
				riArg = ", " + jsonQ(ri)
			}
			var otherGates []string
			for _, x := range flow.RequireGates {
				if x.Effect == rg.Effect && x.Gate != rg.Gate && !slices.Contains(otherGates, x.Gate) {
					otherGates = append(otherGates, x.Gate)
				}
			}
			if otherGates == nil {
				otherGates = []string{}
			}
			out = append(out, "",
				"test("+jsonQ(flow.Name+"：未過閘門 "+rg.Gate+" 不得觸發 "+rg.Effect)+", () => {",
				"  const forged = { ...mod.create_"+flow.Name+"(), state: "+jsonQ(target.From)+", passedGates: "+jsonQ(otherGates)+" };",
				"  const r = mod.step_"+flow.Name+"(forged, "+jsonQ(target.Action)+riArg+");",
				"  assert.equal(r.ok, false);",
				"  assert.equal(r.error, "+jsonQ("gate_missing:"+rg.Gate)+");",
				"});")
		}

		for _, rr := range flow.RequireRules {
			var target *EdgeDecl
			for i := range flow.Edges {
				e := &flow.Edges[i]
				if slices.Contains(e.Effects, rr.Effect) && !slices.Contains(e.RequiresRules, rr.Rule) {
					target = e
					break
				}
			}
			if target == nil {
				continue
			}
			riArg := ""
			if len(target.RequiresRules) > 0 {
				ri, ok := ruleInputsFor(target.RequiresRules)
				if !ok {
					continue
				}
				riArg = ", " + jsonQ(ri)
			}
			var allGates, otherRules []string
			for _, x := range flow.RequireGates {
				if x.Effect == rr.Effect && !slices.Contains(allGates, x.Gate) {
					allGates = append(allGates, x.Gate)
				}
			}
			for _, x := range flow.RequireRules {
				if x.Effect == rr.Effect && x.Rule != rr.Rule && !slices.Contains(otherRules, x.Rule) {
					otherRules = append(otherRules, x.Rule)
				}
			}
			if allGates == nil {
				allGates = []string{}
			}
			if otherRules == nil {
				otherRules = []string{}
			}
			out = append(out, "",
				"test("+jsonQ(flow.Name+"：未過規則 "+rr.Rule+" 不得觸發 "+rr.Effect)+", () => {",
				"  const forged = { ...mod.create_"+flow.Name+"(), state: "+jsonQ(target.From)+", passedGates: "+jsonQ(allGates)+", passedRules: "+jsonQ(otherRules)+" };",
				"  const r = mod.step_"+flow.Name+"(forged, "+jsonQ(target.Action)+riArg+");",
				"  assert.equal(r.ok, false);",
				"  assert.equal(r.error, "+jsonQ("rule_missing:"+rr.Rule)+");",
				"});")
		}
	}

	out = append(out, "")
	return strings.Join(out, "\n")
}
