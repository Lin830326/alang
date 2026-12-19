package alang

import (
	"maps"
	"math/big"
	"slices"
	"sort"
	"strings"
)

func evalUnitWitnessVM(ast ProgramAst, kind, name string, witness map[string]any) (bool, []string) {
	switch kind {
	case "rule":
		r := EvalRuleVM(ast, name, witness)
		return r.Ok, r.Errors
	case "memory":
		r := EvalMemoryVM(ast, name, witness)
		return r.Ok, r.Errors
	case "transform":
		r := EvalTransformVM(ast, name, witness)
		return r.Ok, r.Errors
	default:
		return false, nil
	}
}

func cloneWitnessMap(m map[string]any) map[string]any {
	if m == nil {
		return nil
	}
	cp := make(map[string]any, len(m))
	maps.Copy(cp, m)
	return cp
}

// resolveVerifiedWitness 以原生 VM 覆核 Z3 產出之見證輸入；
// 當單元含有非 SMT 子句（如 expected_prob / trim / consensus）導致原始 Z3 見證未通過 VM 時，
// 嘗試確定性候選修復（如調整 opinion 單純形與字串空白）；若仍未通過則回傳 (nil, false)，避免產出出廠即敗的測試。
func resolveVerifiedWitness(ast ProgramAst, kind, name string, fields []ResolvedField, rawWitness map[string]any) (map[string]any, bool) {
	if rawWitness == nil {
		return nil, false
	}
	// 若 AST 尚未經過 CheckProgram 解析欄位型別，維持既有相容行為
	if len(fields) == 0 {
		switch kind {
		case "rule":
			for _, r := range ast.Rules {
				if r.Name == name && len(r.Inputs) > 0 {
					return rawWitness, true
				}
			}
		case "memory":
			for _, m := range ast.Memories {
				if m.Name == name && len(m.Inputs) > 0 {
					return rawWitness, true
				}
			}
		case "transform":
			for _, tr := range ast.Transforms {
				if tr.Name == name && len(tr.Inputs) > 0 {
					return rawWitness, true
				}
			}
		}
	}

	if ok, _ := evalUnitWitnessVM(ast, kind, name, rawWitness); ok {
		return rawWitness, true
	}

	// 針對含 opinion 或 str 欄位的規則嘗試確定性候選見證修復
	var opFields []string
	var strFields []ResolvedField
	for _, f := range fields {
		if f.Ty.Kind == TyOpinion {
			opFields = append(opFields, f.Name)
		} else if f.Ty.Kind == TyStr {
			strFields = append(strFields, f)
		}
	}

	opinionPresets := [][4]int64{
		{900000, 50000, 50000, 900000},
		{1000000, 0, 0, 1000000},
		{700000, 100000, 200000, 800000},
		{500000, 200000, 300000, 500000},
		{100000, 850000, 50000, 100000},
		{0, 1000000, 0, 0},
	}

	makeTrimmedStr := func(f ResolvedField) string {
		n := int(f.Ty.Min)
		if n < 1 {
			n = 1
		}
		if f.Ty.Max > 0 && int64(n) > f.Ty.Max {
			n = int(f.Ty.Max)
		}
		if n > 64 {
			n = 64
		}
		return strings.Repeat("a", n)
	}

	if len(opFields) > 0 {
		for _, preset := range opinionPresets {
			cand := cloneWitnessMap(rawWitness)
			for idx, fn := range opFields {
				opMap := map[string]any{
					"b": preset[0], "d": preset[1], "u": preset[2], "a": preset[3],
				}
				if len(opFields) > 1 {
					opMap["ancestry"] = uint64(1) << uint(idx%64)
				}
				cand[fn] = opMap
			}
			if ok, _ := evalUnitWitnessVM(ast, kind, name, cand); ok {
				return cand, true
			}
			if len(strFields) > 0 {
				candStr := cloneWitnessMap(cand)
				for _, sf := range strFields {
					candStr[sf.Name] = makeTrimmedStr(sf)
				}
				if ok, _ := evalUnitWitnessVM(ast, kind, name, candStr); ok {
					return candStr, true
				}
			}
		}
	}

	if len(strFields) > 0 {
		cand := cloneWitnessMap(rawWitness)
		for _, sf := range strFields {
			cand[sf.Name] = makeTrimmedStr(sf)
		}
		if ok, _ := evalUnitWitnessVM(ast, kind, name, cand); ok {
			return cand, true
		}
	}

	return nil, false
}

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
		kind        string
		fn          string
		isTransform bool
		inputs      []ResolvedField
	}
	var units []unitInfo
	for _, r := range ast.Rules {
		units = append(units, unitInfo{name: r.Name, kind: "rule", fn: "check_" + sanitizeCodeIdent(r.Name), isTransform: false, inputs: r.Resolved})
	}
	for _, t := range ast.Transforms {
		units = append(units, unitInfo{name: t.Name, kind: "transform", fn: "transform_" + sanitizeCodeIdent(t.Name), isTransform: true, inputs: t.ResolvedInputs})
	}

	// 預先以原生 VM 覆核所有單元的 Z3 見證（含 memory，供 flow 參照使用）
	verifiedWitness := make(map[string]map[string]any, len(proofs))
	for _, u := range units {
		if p, ok := proofByUnit[u.name]; ok && p.Witness != nil {
			if w, vOk := resolveVerifiedWitness(ast, u.kind, u.name, u.inputs, p.Witness); vOk {
				verifiedWitness[u.name] = w
			}
		}
	}
	for _, m := range ast.Memories {
		if p, ok := proofByUnit[m.Name]; ok && p.Witness != nil {
			if w, vOk := resolveVerifiedWitness(ast, "memory", m.Name, m.Resolved, p.Witness); vOk {
				verifiedWitness[m.Name] = w
			}
		}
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
		vWit, hasVerified := verifiedWitness[u.name]
		if hasVerified {
			out = append(out,
				"test("+jsonQ(u.name+"：Z3 見證輸入通過驗證")+", () => {",
				"  const res = mod."+u.fn+"("+jsonQ(vWit)+");",
				"  assert.equal(res.ok, true, JSON.stringify(res));",
			)
			if u.isTransform {
				out = append(out, "  assert.equal(typeof res.value, 'object');")
			}
			out = append(out, "});")
		} else if proof.Witness != nil {
			out = append(out,
				"// 注意：此單元含非 SMT 子句（如 expected_prob / trim / consensus），Z3 見證未通過 VM 覆核，略過正向見證斷言。",
				"test.skip("+jsonQ(u.name+"：Z3 見證輸入通過驗證（含非 SMT 子句，請補手工正例）")+", () => {",
				"  const res = mod."+u.fn+"("+jsonQ(proof.Witness)+");",
				"  assert.equal(res.ok, true, JSON.stringify(res));",
				"});",
			)
		}
		codes := make([]string, 0, len(proof.RequireCounterexamples))
		for c := range proof.RequireCounterexamples {
			codes = append(codes, c)
		}
		sort.Strings(codes)
		for _, code := range codes {
			bad := proof.RequireCounterexamples[code]
			ceOk := true
			if len(u.inputs) > 0 {
				vmOk, vmErrs := evalUnitWitnessVM(ast, u.kind, u.name, bad)
				ceOk = !vmOk && slices.Contains(vmErrs, code)
			}
			if !ceOk {
				out = append(out, "",
					"test.skip("+jsonQ(u.name+"：Z3 反例觸發錯誤碼 "+code+"（未通過 VM 覆核）")+", () => {",
					"  const res = mod."+u.fn+"("+jsonQ(bad)+");",
					"  assert.equal(res.ok, false);",
					"  assert.ok(res.errors.includes("+jsonQ(code)+"), JSON.stringify(res));",
					"});")
				continue
			}
			out = append(out, "",
				"test("+jsonQ(u.name+"：Z3 反例觸發錯誤碼 "+code)+", () => {",
				"  const res = mod."+u.fn+"("+jsonQ(bad)+");",
				"  assert.equal(res.ok, false);",
				"  assert.ok(res.errors.includes("+jsonQ(code)+"), JSON.stringify(res));",
				"});")
		}
		baseWitness := vWit
		if baseWitness == nil {
			baseWitness = proof.Witness
		}
		if baseWitness != nil {
			for _, f := range u.inputs {
				if f.Ty.Kind != TyInt && f.Ty.Kind != TyDecimal && f.Ty.Kind != TyDate {
					continue
				}
				var badVal any = "2026-02-30"
				errSuffix := "bad_date"
				if f.Ty.Kind == TyInt {
					if tsIntNeedsBigInt(f.Ty) {
						badVal = new(big.Int).Add(big.NewInt(f.Ty.Max), big.NewInt(1)).String()
					} else {
						badVal = f.Ty.Max + 1
					}
					errSuffix = "out_of_range"
				} else if f.Ty.Kind == TyDecimal {
					badVal = float64(f.Ty.Max+1) / float64(pow10(f.Ty.Scale))
					errSuffix = "out_of_range"
				}
				expected := f.Name + ":" + errSuffix
				out = append(out, "",
					"test("+jsonQ(u.name+"：型別邊界攔截 "+expected)+", () => {",
					"  const bad = { ..."+jsonQ(baseWitness)+", "+f.Name+": "+jsonQ(badVal)+" };",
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
			w, ok := verifiedWitness[rn]
			if !ok || w == nil {
				return nil, false
			}
			obj[rn] = w
		}
		return obj, true
	}

	edgeNeedsPrincipalAuth := func(fl FlowDecl, e EdgeDecl) (string, string, bool) {
		for _, g := range e.Passes {
			if p := strings.ToLower(strings.TrimSpace(fl.GatePrincipals[g])); p == "human" || p == "verifier" {
				return g, p, true
			}
		}
		return "", "", false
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
				_, _, needsAuth := edgeNeedsPrincipalAuth(flow, e)
				if len(e.RequiresRules) > 0 {
					ri, _ := ruleInputsFor(e.RequiresRules)
					riArg = ", " + jsonQ(ri)
				} else if needsAuth {
					riArg = ", undefined"
				}
				authArg := ""
				if needsAuth {
					authArg = ", { authorizeGate: () => true }"
				}
				out = append(out,
					"  {",
					"    const r = mod.step_"+flow.Name+"(ctx, "+jsonQ(e.Action)+riArg+authArg+");",
					"    assert.equal(r.ok, true, JSON.stringify(r));",
					"    ctx = r.ctx;",
					"  }",
				)
			}
			out = append(out, "  assert.equal(ctx.state, "+jsonQ(path[len(path)-1].To)+");", "});")
		}

		// 若流程含 human/verifier 主體綁定閘門，產生未授權預設呼叫必拒之負向測試（R14）
		for _, e := range flow.Edges {
			if g, p, needsAuth := edgeNeedsPrincipalAuth(flow, e); needsAuth {
				out = append(out, "",
					"test("+jsonQ(flow.Name+"：未授權主體不得通過閘門 "+g+" ("+p+")")+", () => {",
					"  const ctx = { ...mod.create_"+flow.Name+"(), state: "+jsonQ(e.From)+" };",
					"  const r = mod.step_"+flow.Name+"(ctx, "+jsonQ(e.Action)+");",
					"  assert.equal(r.ok, false);",
					"  assert.equal(r.error, "+jsonQ("principal_forbidden:"+g+":requires_"+p)+");",
					"});")
				break
			}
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
			_, _, needsAuth := edgeNeedsPrincipalAuth(flow, *target)
			riArg := ""
			if len(target.RequiresRules) > 0 {
				ri, ok := ruleInputsFor(target.RequiresRules)
				if !ok {
					continue
				}
				riArg = ", " + jsonQ(ri)
			} else if needsAuth {
				riArg = ", undefined"
			}
			authArg := ""
			if needsAuth {
				authArg = ", { authorizeGate: () => true }"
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
				"  const r = mod.step_"+flow.Name+"(forged, "+jsonQ(target.Action)+riArg+authArg+");",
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
			_, _, needsAuth := edgeNeedsPrincipalAuth(flow, *target)
			riArg := ""
			if len(target.RequiresRules) > 0 {
				ri, ok := ruleInputsFor(target.RequiresRules)
				if !ok {
					continue
				}
				riArg = ", " + jsonQ(ri)
			} else if needsAuth {
				riArg = ", undefined"
			}
			authArg := ""
			if needsAuth {
				authArg = ", { authorizeGate: () => true }"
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
				"  const r = mod.step_"+flow.Name+"(forged, "+jsonQ(target.Action)+riArg+authArg+");",
				"  assert.equal(r.ok, false);",
				"  assert.equal(r.error, "+jsonQ("rule_missing:"+rr.Rule)+");",
				"});")
		}
	}

	out = append(out, "")
	return strings.Join(out, "\n")
}
