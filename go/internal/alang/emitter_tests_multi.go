package alang

import (
	"encoding/json"
	"fmt"
	"math"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"
)

type multiTestUnit struct {
	name        string
	safeName    string
	kind        string
	isTransform bool
	inputs      []ResolvedField
}

func collectMultiTestContext(ast ProgramAst, proofs []RuleProof) ([]multiTestUnit, map[string]RuleProof, map[string]map[string]any) {
	proofByUnit := make(map[string]RuleProof, len(proofs))
	for _, p := range proofs {
		proofByUnit[p.Unit] = p
	}
	var units []multiTestUnit
	for _, r := range ast.Rules {
		units = append(units, multiTestUnit{name: r.Name, safeName: sanitizeCodeIdent(r.Name), kind: "rule", isTransform: false, inputs: r.Resolved})
	}
	for _, m := range ast.Memories {
		units = append(units, multiTestUnit{name: m.Name, safeName: sanitizeCodeIdent(m.Name), kind: "memory", isTransform: false, inputs: m.Resolved})
	}
	for _, t := range ast.Transforms {
		units = append(units, multiTestUnit{name: t.Name, safeName: sanitizeCodeIdent(t.Name), kind: "transform", isTransform: true, inputs: t.ResolvedInputs})
	}

	verifiedWitness := make(map[string]map[string]any, len(proofs))
	for _, u := range units {
		if p, ok := proofByUnit[u.name]; ok && p.Witness != nil {
			if w, vOk := resolveVerifiedWitness(ast, u.kind, u.name, u.inputs, p.Witness); vOk {
				verifiedWitness[u.name] = w
			}
		}
	}
	return units, proofByUnit, verifiedWitness
}

func multiEdgeNeedsPrincipalAuth(fl FlowDecl, e EdgeDecl) (string, string, bool) {
	for _, g := range e.Passes {
		if p := strings.ToLower(strings.TrimSpace(fl.GatePrincipals[g])); p == "human" || p == "verifier" {
			return g, p, true
		}
	}
	return "", "", false
}

func multiUnitFnName(u multiTestUnit) string {
	if u.isTransform {
		return "transform_" + u.safeName
	}
	return "check_" + u.safeName
}

func multiBoundaryValue(f ResolvedField) (badVal any, errSuffix string, ok bool) {
	switch f.Ty.Kind {
	case TyInt:
		if f.Ty.Max < math.MaxInt64 {
			return f.Ty.Max + 1, "out_of_range", true
		}
		if f.Ty.Min > math.MinInt64 {
			return f.Ty.Min - 1, "out_of_range", true
		}
		return nil, "", false
	case TyDecimal:
		if f.Ty.Max < math.MaxInt64 {
			return float64(f.Ty.Max+1) / float64(pow10(f.Ty.Scale)), "out_of_range", true
		}
		return nil, "", false
	case TyDate:
		return "2026-02-30", "bad_date", true
	default:
		return nil, "", false
	}
}

func pySafeTestIdent(s string) string {
	var sb strings.Builder
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			sb.WriteRune(r)
		} else {
			sb.WriteByte('_')
		}
	}
	res := strings.Trim(sb.String(), "_")
	if res == "" {
		return "item"
	}
	if res[0] >= '0' && res[0] <= '9' {
		return "n_" + res
	}
	return res
}

// EmitPythonTests 產出零外部依賴的 Python unittest 自動化測試（相容 python3 -m unittest 與 pytest）。
func EmitPythonTests(ast ProgramAst, proofs []RuleProof, targetModulePath string) string {
	units, proofByUnit, verifiedWitness := collectMultiTestContext(ast, proofs)
	modFile := strings.TrimSpace(targetModulePath)
	if modFile == "" {
		modFile = "./out.py"
	}
	modFile = filepath.ToSlash(modFile)

	out := []string{
		"# 由 alang --emit-tests 自動產生，請勿手動修改。",
		"from __future__ import annotations",
		"import importlib.util",
		"import json",
		"import pathlib",
		"import sys",
		"import unittest",
		"",
		"_MOD_PATH = (pathlib.Path(__file__).resolve().parent / " + jsonQ(modFile) + ").resolve()",
		"_SPEC = importlib.util.spec_from_file_location('alang_target_mod', _MOD_PATH)",
		"assert _SPEC is not None and _SPEC.loader is not None, f'cannot load {_MOD_PATH}'",
		"mod = importlib.util.module_from_spec(_SPEC)",
		"sys.modules[_SPEC.name] = mod",
		"_SPEC.loader.exec_module(mod)",
		"",
		"class AlangGeneratedTests(unittest.TestCase):",
	}

	testIdx := 0
	nextMethod := func(prefix string) string {
		testIdx++
		return fmt.Sprintf("test_%03d_%s", testIdx, pySafeTestIdent(prefix))
	}

	for _, u := range units {
		proof, ok := proofByUnit[u.name]
		if !ok {
			continue
		}
		fn := multiUnitFnName(u)
		vWit, hasVerified := verifiedWitness[u.name]
		if hasVerified {
			raw, _ := json.Marshal(vWit)
			out = append(out,
				"    def "+nextMethod(u.safeName+"_witness")+"(self) -> None:",
				"        res = mod."+fn+"(json.loads("+jsonQ(string(raw))+"))",
				"        self.assertTrue(res['ok'], res)",
			)
			if u.isTransform {
				out = append(out, "        self.assertIsInstance(res.get('value'), dict)")
			}
			out = append(out, "")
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
				continue
			}
			raw, _ := json.Marshal(bad)
			out = append(out,
				"    def "+nextMethod(u.safeName+"_ce_"+code)+"(self) -> None:",
				"        res = mod."+fn+"(json.loads("+jsonQ(string(raw))+"))",
				"        self.assertFalse(res['ok'], res)",
				"        self.assertIn("+jsonQ(code)+", res['errors'])",
				"",
			)
		}

		baseWit := vWit
		if baseWit == nil {
			baseWit = proof.Witness
		}
		if baseWit != nil {
			for _, f := range u.inputs {
				badVal, errSuffix, okBound := multiBoundaryValue(f)
				if !okBound {
					continue
				}
				expected := f.Name + ":" + errSuffix
				mut := cloneWitnessMap(baseWit)
				mut[f.Name] = badVal
				raw, _ := json.Marshal(mut)
				out = append(out,
					"    def "+nextMethod(u.safeName+"_bound_"+f.Name)+"(self) -> None:",
					"        res = mod."+fn+"(json.loads("+jsonQ(string(raw))+"))",
					"        self.assertFalse(res['ok'], res)",
					"        self.assertIn("+jsonQ(expected)+", res['errors'])",
					"",
				)
			}
		}
	}

	for _, flow := range ast.Flows {
		safeFlow := sanitizeCodeIdent(flow.Name)
		path := shortestPathToEnd(flow)
		if len(path) > 0 {
			canRun := true
			stepPayloads := make([]string, len(path))
			for i, e := range path {
				obj := map[string]any{}
				for _, rn := range e.RequiresRules {
					w, ok := verifiedWitness[rn]
					if !ok || w == nil {
						canRun = false
						break
					}
					obj[rn] = w
				}
				if !canRun {
					break
				}
				raw, _ := json.Marshal(obj)
				stepPayloads[i] = string(raw)
			}
			if canRun {
				out = append(out,
					"    def "+nextMethod("flow_"+safeFlow+"_shortest_path")+"(self) -> None:",
					"        ctx = mod.create_"+safeFlow+"()",
				)
				for i, e := range path {
					if _, principal, needAuth := multiEdgeNeedsPrincipalAuth(flow, e); needAuth {
						out = append(out,
							"        r = mod.step_"+safeFlow+"(ctx, "+jsonQ(e.Action)+", json.loads("+jsonQ(stepPayloads[i])+"), principal="+jsonQ(principal)+", authorize_gate=lambda _g, _p: True)",
						)
					} else {
						out = append(out,
							"        r = mod.step_"+safeFlow+"(ctx, "+jsonQ(e.Action)+", json.loads("+jsonQ(stepPayloads[i])+"))",
						)
					}
					out = append(out,
						"        self.assertTrue(r['ok'], r)",
						"        ctx = r['ctx']",
					)
				}
				endRaw, _ := json.Marshal(flow.Ends)
				out = append(out,
					"        self.assertIn(ctx.state, json.loads("+jsonQ(string(endRaw))+"))",
					"",
				)
			}
		}
		out = append(out,
			"    def "+nextMethod("flow_"+safeFlow+"_illegal_action")+"(self) -> None:",
			"        ctx = mod.create_"+safeFlow+"()",
			"        r = mod.step_"+safeFlow+"(ctx, '__illegal_action__')",
			"        self.assertFalse(r['ok'])",
			"        self.assertEqual(r.get('error'), 'illegal_transition')",
			"",
		)
	}

	if testIdx == 0 {
		out = append(out,
			"    def test_000_module_loaded(self) -> None:",
			"        self.assertIsNotNone(mod)",
			"",
		)
	}
	out = append(out,
		"if __name__ == '__main__':",
		"    unittest.main()",
		"",
	)
	return strings.Join(out, "\n")
}

// EmitGoTests 產出標準 Go testing 自動化測試（與主 .go 檔同套件，並直接行使強型別 Flow Step<P>Typed）。
func EmitGoTests(ast ProgramAst, proofs []RuleProof, goPkg string) string {
	pkg := sanitizeGoPkgName(goPkg)
	units, proofByUnit, verifiedWitness := collectMultiTestContext(ast, proofs)

	var body []string
	needJSON := false
	needSlices := false

	for _, u := range units {
		proof, ok := proofByUnit[u.name]
		if !ok {
			continue
		}
		P := pascal(u.name)
		callName := "Check" + P
		if u.isTransform {
			callName = "Transform" + P
		}
		vWit, hasVerified := verifiedWitness[u.name]
		if hasVerified {
			needJSON = true
			raw, _ := json.Marshal(vWit)
			body = append(body,
				"func TestAlang_"+P+"_Witness(t *testing.T) {",
				"\tin := alangMustDecodeJSON["+P+"Input](t, "+jsonQ(string(raw))+")",
				"\tres := "+callName+"(in)",
				"\tif !res.Ok {",
				"\t\tt.Fatalf(\"expected ok=true, got errors=%v\", res.Errors)",
				"\t}",
			)
			if u.isTransform {
				body = append(body, "	_ = res.Value")
			}
			body = append(body, "}", "")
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
				continue
			}
			needJSON = true
			needSlices = true
			raw, _ := json.Marshal(bad)
			body = append(body,
				"func TestAlang_"+P+"_Counterexample_"+pascal(code)+"(t *testing.T) {",
				"\tin := alangMustDecodeJSON["+P+"Input](t, "+jsonQ(string(raw))+")",
				"\tres := "+callName+"(in)",
				"\tif res.Ok {",
				"\t\tt.Fatalf(\"expected ok=false for %s\", "+jsonQ(code)+")",
				"\t}",
				"\tif !slices.Contains(res.Errors, "+jsonQ(code)+") {",
				"\t\tt.Fatalf(\"expected error %s, got %v\", "+jsonQ(code)+", res.Errors)",
				"\t}",
				"}", "",
			)
		}

		baseWit := vWit
		if baseWit == nil {
			baseWit = proof.Witness
		}
		if baseWit != nil {
			for _, f := range u.inputs {
				badVal, errSuffix, okBound := multiBoundaryValue(f)
				if !okBound {
					continue
				}
				needJSON = true
				needSlices = true
				expected := f.Name + ":" + errSuffix
				mut := cloneWitnessMap(baseWit)
				mut[f.Name] = badVal
				raw, _ := json.Marshal(mut)
				body = append(body,
					"func TestAlang_"+P+"_Boundary_"+pascal(f.Name)+"(t *testing.T) {",
					"\tin := alangMustDecodeJSON["+P+"Input](t, "+jsonQ(string(raw))+")",
					"\tres := "+callName+"(in)",
					"\tif res.Ok {",
					"\t\tt.Fatalf(\"expected boundary failure %s\", "+jsonQ(expected)+")",
					"\t}",
					"\tif !slices.Contains(res.Errors, "+jsonQ(expected)+") {",
					"\t\tt.Fatalf(\"expected error %s, got %v\", "+jsonQ(expected)+", res.Errors)",
					"\t}",
					"}", "",
				)
			}
		}
	}

	for _, flow := range ast.Flows {
		FP := pascal(flow.Name)
		path := shortestPathToEnd(flow)
		if len(path) > 0 {
			canRun := true
			for _, e := range path {
				for _, rn := range e.RequiresRules {
					if w, ok := verifiedWitness[rn]; !ok || w == nil {
						canRun = false
						break
					}
				}
				if !canRun {
					break
				}
			}
			if canRun {
				needSlices = true
				body = append(body,
					"func TestAlang_Flow_"+FP+"_ShortestPathTyped(t *testing.T) {",
					"\tctx := Create"+FP+"()",
				)
				for i, e := range path {
					riVar := fmt.Sprintf("ri%d", i)
					body = append(body, "\t"+riVar+" := "+FP+"RuleInputs{}")
					for _, rn := range e.RequiresRules {
						needJSON = true
						RP := pascal(rn)
						raw, _ := json.Marshal(verifiedWitness[rn])
						body = append(body,
							"\tv_"+strconv.Itoa(i)+"_"+RP+" := alangMustDecodeJSON["+RP+"Input](t, "+jsonQ(string(raw))+")",
							"\t"+riVar+"."+RP+" = &v_"+strconv.Itoa(i)+"_"+RP,
						)
					}
					if _, principal, needAuth := multiEdgeNeedsPrincipalAuth(flow, e); needAuth {
						body = append(body,
							"\tr"+strconv.Itoa(i)+" := Step"+FP+"TypedWithPrincipal(ctx, "+jsonQ(e.Action)+", "+riVar+", "+jsonQ(principal)+", func(_, _ string) bool { return true })",
						)
					} else {
						body = append(body,
							"\tr"+strconv.Itoa(i)+" := Step"+FP+"Typed(ctx, "+jsonQ(e.Action)+", "+riVar+")",
						)
					}
					body = append(body,
						"	if !r"+strconv.Itoa(i)+".Ok {",
						"		t.Fatalf(\"step %s failed: error=%s ruleErrors=%v\", "+jsonQ(e.Action)+", r"+strconv.Itoa(i)+".Error, r"+strconv.Itoa(i)+".RuleErrors)",
						"	}",
						"	ctx = r"+strconv.Itoa(i)+".Ctx",
					)
				}
				endsLit := make([]string, len(flow.Ends))
				for i, s := range flow.Ends {
					endsLit[i] = jsonQ(s)
				}
				body = append(body,
					"\tif !slices.Contains([]string{"+strings.Join(endsLit, ", ")+"}, ctx.State) {",
					"\t\tt.Fatalf(\"expected terminal state, got %s\", ctx.State)",
					"\t}",
					"}", "",
				)
			}
		}
		body = append(body,
			"func TestAlang_Flow_"+FP+"_IllegalTransition(t *testing.T) {",
			"\tctx := Create"+FP+"()",
			"\tr := Step"+FP+"Typed(ctx, \"__illegal_action__\", "+FP+"RuleInputs{})",
			"\tif r.Ok || r.Error != \"illegal_transition\" {",
			"\t\tt.Fatalf(\"expected illegal_transition, got ok=%v err=%q\", r.Ok, r.Error)",
			"\t}",
			"}", "",
		)
	}

	out := []string{
		"// 由 alang --emit-tests 自動產生，請勿手動修改。",
		"package " + pkg,
		"",
		"import (",
	}
	if needJSON {
		out = append(out, "\t\"encoding/json\"")
	}
	if needSlices {
		out = append(out, "\t\"slices\"")
	}
	out = append(out, "\t\"testing\"", ")", "")

	if needJSON {
		out = append(out,
			"func alangMustDecodeJSON[T any](t *testing.T, raw string) T {",
			"\tt.Helper()",
			"\tvar v T",
			"\tif err := json.Unmarshal([]byte(raw), &v); err != nil {",
			"\t\tt.Fatalf(\"unmarshal %T failed: %v\", v, err)",
			"\t}",
			"\treturn v",
			"}", "",
		)
	}
	if len(body) == 0 {
		body = append(body, "func TestAlang_Smoke(t *testing.T) {}", "")
	}
	out = append(out, body...)
	return strings.Join(out, "\n")
}

func rustAnyToInt64(v any) int64 {
	switch x := v.(type) {
	case int:
		return int64(x)
	case int64:
		return x
	case float64:
		return int64(x)
	case json.Number:
		if i, err := x.Int64(); err == nil {
			return i
		}
		if f, err := x.Float64(); err == nil {
			return int64(f)
		}
	case string:
		if i, err := strconv.ParseInt(strings.TrimSpace(x), 10, 64); err == nil {
			return i
		}
	}
	return 0
}

func rustAnyToFloat64(v any) float64 {
	switch x := v.(type) {
	case float64:
		return x
	case int:
		return float64(x)
	case int64:
		return float64(x)
	case json.Number:
		if f, err := x.Float64(); err == nil {
			return f
		}
	case string:
		if f, err := strconv.ParseFloat(strings.TrimSpace(x), 64); err == nil {
			return f
		}
	}
	return 0
}

func rustFloatLit(f float64) string {
	s := strconv.FormatFloat(f, 'f', -1, 64)
	if !strings.Contains(s, ".") && !strings.ContainsAny(s, "eE") {
		s += ".0"
	}
	return s + "_f64"
}

func rustValueLiteral(val any, ty RType, reg *rustAnonRegistry) string {
	switch ty.Kind {
	case TyInt:
		return fmt.Sprintf("%d_i64", rustAnyToInt64(val))
	case TyDecimal, TyDecLit:
		return rustFloatLit(rustAnyToFloat64(val))
	case TyBool:
		if b, ok := val.(bool); ok && b {
			return "true"
		}
		return "false"
	case TyStr, TyDate, TyEnum:
		s := ""
		if str, ok := val.(string); ok {
			s = str
		}
		return "::std::string::String::from(" + rustStrLit(s) + ")"
	case TyOpinion:
		m, _ := val.(map[string]any)
		b := rustAnyToInt64(m["b"])
		d := rustAnyToInt64(m["d"])
		u := rustAnyToInt64(m["u"])
		a := rustAnyToInt64(m["a"])
		anc := rustAnyToInt64(m["ancestry"])
		if anc < 0 {
			anc = 0
		}
		return fmt.Sprintf("AlangOpinion { b: %d_i64, d: %d_i64, u: %d_i64, a: %d_i64, ancestry: %d_u64 }", b, d, u, a, anc)
	case TyVec:
		arr, ok := val.([]any)
		if !ok {
			if arrMap, ok2 := val.([]map[string]any); ok2 {
				arr = make([]any, len(arrMap))
				for i, item := range arrMap {
					arr[i] = item
				}
			}
		}
		if len(arr) == 0 {
			return "::std::vec::Vec::new()"
		}
		parts := make([]string, len(arr))
		for i, item := range arr {
			parts[i] = rustValueLiteral(item, *ty.Elem, reg)
		}
		return "::std::vec![" + strings.Join(parts, ", ") + "]"
	case TyRecord:
		m, _ := val.(map[string]any)
		structName := reg.rustType(ty)
		var fm map[string]string
		if ty.Name != "" {
			fm = reg.recordFields[ty.Name]
		} else {
			fm = reg.anonFields[structName]
		}
		if fm == nil {
			fm = rustFieldIdentMap(ty.Fields)
		}
		parts := make([]string, len(ty.Fields))
		for i, f := range ty.Fields {
			parts[i] = fmt.Sprintf("%s: %s", fm[f.Name], rustValueLiteral(m[f.Name], f.Ty, reg))
		}
		return structName + " { " + strings.Join(parts, ", ") + " }"
	default:
		return "0_i64"
	}
}

func buildRustTestRegistry(ast ProgramAst) (*rustAnonRegistry, map[string]string) {
	needOpinion := usesOpinionAst(ast)
	reg := newRustAnonRegistry()
	if needOpinion {
		reg.usedTypes["AlangOpinion"] = true
	}
	if len(ast.Rules) > 0 || len(ast.Memories) > 0 {
		reg.usedTypes["RuleResult"] = true
	}
	unitPrefix := map[string]string{}
	allocUnitPrefix := func(name string, suffixes []string) string {
		base := rustTypeIdent(name)
		cand := base
		conflict := func(p string) bool {
			for _, sf := range suffixes {
				if reg.usedTypes[p+sf] {
					return true
				}
			}
			return false
		}
		if conflict(cand) {
			for i := 2; ; i++ {
				cand = fmt.Sprintf("%s_%d", base, i)
				if !conflict(cand) {
					break
				}
			}
		}
		for _, sf := range suffixes {
			reg.usedTypes[cand+sf] = true
		}
		unitPrefix[name] = cand
		return cand
	}
	for _, r := range ast.Rules {
		allocUnitPrefix(r.Name, []string{"Input"})
	}
	for _, m := range ast.Memories {
		allocUnitPrefix(m.Name, []string{"Input"})
	}
	for _, tr := range ast.Transforms {
		allocUnitPrefix(tr.Name, []string{"Input", "Output", "Result"})
	}
	for _, fl := range ast.Flows {
		allocUnitPrefix(fl.Name, []string{"HistoryItem", "Context", "StepResult", "RuleInput", "Edge"})
	}
	namedRecs := resolveAstRecordTypes(ast)
	for _, rec := range namedRecs {
		reg.registerNamedRecord(rec)
	}
	for _, rec := range namedRecs {
		for _, f := range rec.Fields {
			reg.collectType(f.Ty)
		}
	}
	for _, r := range ast.Rules {
		for _, f := range r.Resolved {
			reg.collectType(f.Ty)
		}
	}
	for _, m := range ast.Memories {
		for _, f := range m.Resolved {
			reg.collectType(f.Ty)
		}
	}
	for _, tr := range ast.Transforms {
		for _, f := range tr.ResolvedInputs {
			reg.collectType(f.Ty)
		}
		for _, f := range tr.ResolvedOutputs {
			reg.collectType(f.Ty)
		}
	}
	return reg, unitPrefix
}

func rustInputStructLit(structName string, fields []ResolvedField, data map[string]any, reg *rustAnonRegistry) string {
	fm := rustFieldIdentMap(fields)
	parts := make([]string, len(fields))
	for i, f := range fields {
		parts[i] = fmt.Sprintf("%s: %s", fm[f.Name], rustValueLiteral(data[f.Name], f.Ty, reg))
	}
	return structName + " { " + strings.Join(parts, ", ") + " }"
}

// EmitRustTests 產出零外部依賴的 Rust 2021 測試檔（可直接 rustc --test 執行，並驗證 .into_result() 介面）。
func EmitRustTests(ast ProgramAst, proofs []RuleProof, targetModPath string) string {
	units, proofByUnit, verifiedWitness := collectMultiTestContext(ast, proofs)
	reg, unitPrefix := buildRustTestRegistry(ast)
	unitByName := make(map[string]multiTestUnit, len(units))
	for _, u := range units {
		unitByName[u.name] = u
	}

	out := []string{
		"// 由 alang --emit-tests 自動產生，請勿手動修改。",
		"#![allow(unused_imports, dead_code, non_snake_case)]",
		"",
	}
	if strings.TrimSpace(targetModPath) != "" {
		out = append(out,
			"#[path = "+rustStrLit(filepath.ToSlash(strings.TrimSpace(targetModPath)))+"]",
			"mod alang_mod;",
			"use alang_mod::*;",
			"",
		)
	}

	testIdx := 0
	nextFn := func(prefix string) string {
		testIdx++
		return fmt.Sprintf("alang_test_%03d_%s", testIdx, pySafeTestIdent(prefix))
	}

	for _, u := range units {
		proof, ok := proofByUnit[u.name]
		if !ok {
			continue
		}
		P := unitPrefix[u.name]
		fn := multiUnitFnName(u)
		vWit, hasVerified := verifiedWitness[u.name]
		if hasVerified {
			lit := rustInputStructLit(P+"Input", u.inputs, vWit, reg)
			out = append(out,
				"#[test]",
				"fn "+nextFn(u.safeName+"_witness")+"() {",
				"    let inp = "+lit+";",
				"    let res = "+fn+"(&inp).into_result();",
				"    assert!(res.is_ok(), \"expected Ok, got {:?}\", res);",
				"}", "",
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
				continue
			}
			lit := rustInputStructLit(P+"Input", u.inputs, bad, reg)
			out = append(out,
				"#[test]",
				"fn "+nextFn(u.safeName+"_ce_"+code)+"() {",
				"    let inp = "+lit+";",
				"    let errs = "+fn+"(&inp).into_result().expect_err(\"expected Err\");",
				"    assert!(errs.iter().any(|e| e == "+rustStrLit(code)+"), \"expected {}, got {:?}\", "+rustStrLit(code)+", errs);",
				"}", "",
			)
		}

		baseWit := vWit
		if baseWit == nil {
			baseWit = proof.Witness
		}
		if baseWit != nil {
			for _, f := range u.inputs {
				badVal, errSuffix, okBound := multiBoundaryValue(f)
				if !okBound {
					continue
				}
				expected := f.Name + ":" + errSuffix
				mut := cloneWitnessMap(baseWit)
				mut[f.Name] = badVal
				lit := rustInputStructLit(P+"Input", u.inputs, mut, reg)
				out = append(out,
					"#[test]",
					"fn "+nextFn(u.safeName+"_bound_"+f.Name)+"() {",
					"    let inp = "+lit+";",
					"    let errs = "+fn+"(&inp).into_result().expect_err(\"expected boundary Err\");",
					"    assert!(errs.iter().any(|e| e == "+rustStrLit(expected)+"), \"expected {}, got {:?}\", "+rustStrLit(expected)+", errs);",
					"}", "",
				)
			}
		}
	}

	for _, flow := range ast.Flows {
		FP := unitPrefix[flow.Name]
		safeFlow := sanitizeCodeIdent(flow.Name)
		path := shortestPathToEnd(flow)
		if len(path) > 0 {
			canRun := true
			for _, e := range path {
				for _, rn := range e.RequiresRules {
					if w, ok := verifiedWitness[rn]; !ok || w == nil {
						canRun = false
						break
					}
					if _, hasUnit := unitByName[rn]; !hasUnit {
						canRun = false
						break
					}
				}
				if !canRun {
					break
				}
			}
			if canRun {
				out = append(out,
					"#[test]",
					"fn "+nextFn("flow_"+safeFlow+"_shortest_path")+"() {",
					"    let mut ctx = create_"+safeFlow+"();",
				)
				for i, e := range path {
					riVar := fmt.Sprintf("ri_%d", i)
					mutKw := ""
					if len(e.RequiresRules) > 0 {
						mutKw = "mut "
					}
					out = append(out, "    let "+mutKw+riVar+": ::std::collections::BTreeMap<::std::string::String, "+FP+"RuleInput> = ::std::collections::BTreeMap::new();")
					for _, rn := range e.RequiresRules {
						ru := unitByName[rn]
						RP := unitPrefix[rn]
						lit := rustInputStructLit(RP+"Input", ru.inputs, verifiedWitness[rn], reg)
						out = append(out,
							"    "+riVar+".insert(::std::string::String::from("+rustStrLit(rn)+"), "+FP+"RuleInput::"+RP+"("+lit+"));",
						)
					}
					if _, principal, needAuth := multiEdgeNeedsPrincipalAuth(flow, e); needAuth {
						out = append(out,
							"    let auth = |_g: &str, _p: &str| true;",
							"    let (next_ctx, _) = step_"+safeFlow+"_with_principal(&ctx, "+rustStrLit(e.Action)+", &"+riVar+", "+rustStrLit(principal)+", ::std::option::Option::Some(&auth)).into_result().expect(\"step should succeed\");",
						)
					} else {
						out = append(out,
							"    let (next_ctx, _) = step_"+safeFlow+"(&ctx, "+rustStrLit(e.Action)+", &"+riVar+").into_result().expect(\"step should succeed\");",
						)
					}
					out = append(out, "    ctx = next_ctx;")
				}
				out = append(out,
					"    assert!("+rustStaticStrSlice(flow.Ends)+".contains(&ctx.state.as_str()), \"unexpected end state {}\", ctx.state);",
					"}", "",
				)
			}
		}
		out = append(out,
			"#[test]",
			"fn "+nextFn("flow_"+safeFlow+"_illegal_transition")+"() {",
			"    let ctx = create_"+safeFlow+"();",
			"    let empty: ::std::collections::BTreeMap<::std::string::String, "+FP+"RuleInput> = ::std::collections::BTreeMap::new();",
			"    let (err, _) = step_"+safeFlow+"(&ctx, \"__illegal_action__\", &empty).into_result().expect_err(\"expected illegal_transition\");",
			"    assert_eq!(err, \"illegal_transition\");",
			"}", "",
		)
	}

	if testIdx == 0 {
		out = append(out,
			"#[test]",
			"fn alang_test_000_smoke() {}",
			"",
		)
	}
	return strings.Join(out, "\n")
}
