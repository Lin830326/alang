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

// resolveVerifiedWitness double-checks Z3-generated witness inputs with the native VM;
// when a unit contains non-SMT clauses (such as expected_prob / trim / consensus) causing the raw Z3 witness to fail VM validation,
// it attempts deterministic candidate repairs (e.g. adjusting opinion simplex and string whitespace); if still failing, it returns (nil, false) to avoid emitting broken tests.
func resolveVerifiedWitness(ast ProgramAst, kind, name string, fields []ResolvedField, rawWitness map[string]any) (map[string]any, bool) {
	if rawWitness == nil {
		return nil, false
	}
	// Preserve existing behavior if AST has not had field types resolved by CheckProgram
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

	// Attempt deterministic candidate witness repairs for rules with opinion or str fields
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

	// Pre-verify all units' Z3 witnesses with the native VM (including memory, for flow reference)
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
		"// Auto-generated by alang --emit-tests; do not edit manually.",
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
				"test("+jsonQ(u.name+": Z3 witness input passes validation")+", () => {",
				"  const res = mod."+u.fn+"("+jsonQ(vWit)+");",
				"  assert.equal(res.ok, true, JSON.stringify(res));",
			)
			if u.isTransform {
				out = append(out, "  assert.equal(typeof res.value, 'object');")
			}
			out = append(out, "});")
		} else if proof.Witness != nil {
			out = append(out,
				"// Note: this unit contains non-SMT clauses (e.g. expected_prob / trim / consensus) and the Z3 witness did not pass VM verification; skipping positive witness assertion.",
				"test.skip("+jsonQ(u.name+": Z3 witness input passes validation (contains non-SMT clauses; add manual positive case)")+", () => {",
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
					"test.skip("+jsonQ(u.name+": Z3 counterexample triggers error code "+code+" (failed VM verification)")+", () => {",
					"  const res = mod."+u.fn+"("+jsonQ(bad)+");",
					"  assert.equal(res.ok, false);",
					"  assert.ok(res.errors.includes("+jsonQ(code)+"), JSON.stringify(res));",
					"});")
				continue
			}
			out = append(out, "",
				"test("+jsonQ(u.name+": Z3 counterexample triggers error code "+code)+", () => {",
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
					"test("+jsonQ(u.name+": type bound rejects "+expected)+", () => {",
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
				"test("+jsonQ(flow.Name+": valid path reaches end state from "+flow.Start)+", () => {",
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

		// If the flow has human/verifier principal-bound gates, generate negative tests ensuring unauthorized default calls are rejected (R14)
		for _, e := range flow.Edges {
			if g, p, needsAuth := edgeNeedsPrincipalAuth(flow, e); needsAuth {
				out = append(out, "",
					"test("+jsonQ(flow.Name+": unauthorized principal cannot pass gate "+g+" ("+p+")")+", () => {",
					"  const ctx = { ...mod.create_"+flow.Name+"(), state: "+jsonQ(e.From)+" };",
					"  const r = mod.step_"+flow.Name+"(ctx, "+jsonQ(e.Action)+");",
					"  assert.equal(r.ok, false);",
					"  assert.equal(r.error, "+jsonQ("principal_forbidden:"+g+":requires_"+p)+");",
					"});")
				break
			}
		}

		out = append(out, "",
			"test("+jsonQ(flow.Name+": invalid action is rejected")+", () => {",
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
				"test("+jsonQ(flow.Name+": cannot trigger "+rg.Effect+" without passing gate "+rg.Gate)+", () => {",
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
				"test("+jsonQ(flow.Name+": cannot trigger "+rr.Effect+" without passing rule "+rr.Rule)+", () => {",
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
