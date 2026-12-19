package alang

import (
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"unicode"
)

// SkillBundle 為 Dual-Brain Skill Compiler 產出的完整技能包（SKILL.md + Tri-Modal 記憶 + 零依賴 guard.mjs）。
type SkillBundle struct {
	SkillName   string `json:"skill_name"`
	SkillMD     string `json:"skill_md"`
	MemoryAlang string `json:"memory_alang"`
	MemoryAlir  string `json:"memory_alir"`
	MemoryAlbc  []byte `json:"-"`
	AlbcHashHex string `json:"albc_hash"`
	GuardMJS    string `json:"guard_mjs"`
}

func toKebabCase(raw string) string {
	raw = strings.TrimSpace(raw)
	if raw == "" {
		return "alang-skill"
	}
	var sb strings.Builder
	prevDash := false
	var prevRune rune
	for i, r := range raw {
		if unicode.IsLetter(r) || unicode.IsDigit(r) {
			if unicode.IsUpper(r) && i > 0 && !prevDash && unicode.IsLower(prevRune) {
				sb.WriteByte('-')
			}
			sb.WriteRune(unicode.ToLower(r))
			prevDash = false
		} else {
			if !prevDash && sb.Len() > 0 {
				sb.WriteByte('-')
				prevDash = true
			}
		}
		prevRune = r
	}
	res := strings.Trim(sb.String(), "-")
	if res == "" {
		return "alang-skill"
	}
	return res
}

func deriveSkillName(ast ProgramAst) string {
	if ast.Skill != nil && strings.TrimSpace(ast.Skill.Name) != "" {
		return toKebabCase(ast.Skill.Name)
	}
	if strings.TrimSpace(ast.Module) != "" {
		return toKebabCase(ast.Module)
	}
	return "alang-skill"
}

func emitGuardMJS(ast ProgramAst, sourceName string) string {
	baseJS := emitTSOrJS(ast, sourceName, false)

	var out []string
	out = append(out,
		"import path from 'node:path';",
		"import { fileURLToPath } from 'node:url';",
		"",
		strings.TrimRight(baseJS, "\n"),
		"",
		"// ---------- Dual-Brain CLI Dispatch ----------",
		"const __ALANG_CHECKS = {",
	)
	for _, r := range ast.Rules {
		out = append(out, "  "+jsonQ(r.Name)+": check_"+r.Name+",")
	}
	for _, m := range ast.Memories {
		out = append(out, "  "+jsonQ(m.Name)+": check_"+m.Name+",")
	}
	out = append(out, "};", "", "const __ALANG_TRANSFORMS = {")
	for _, tr := range ast.Transforms {
		out = append(out, "  "+jsonQ(tr.Name)+": transform_"+tr.Name+",")
	}
	out = append(out, "};", "", "const __ALANG_FLOWS = {")
	for _, fl := range ast.Flows {
		out = append(out, "  "+jsonQ(fl.Name)+": { create: create_"+fl.Name+", step: step_"+fl.Name+" },")
	}
	out = append(out, "};", "",
		"function __runGuardCLI(argv) {",
		"  const fail = (error, extra = {}) => {",
		"    console.log(JSON.stringify({ ok: false, error, ...extra }));",
		"    process.exit(1);",
		"  };",
		"  const [cmd, unit, arg2, arg3, arg4] = argv;",
		"  if (!cmd || !unit) {",
		"    fail('usage: node scripts/guard.mjs <check|transform|step> <unit> ...');",
		"  }",
		"  if (cmd === 'check') {",
		"    const fn = __ALANG_CHECKS[unit];",
		"    if (!fn) fail('unknown_check_unit:' + unit);",
		"    let data;",
		"    try { data = JSON.parse(arg2 ?? '{}'); } catch (e) { fail('invalid_json:' + (e instanceof Error ? e.message : String(e))); }",
		"    const res = fn(data);",
		"    console.log(JSON.stringify(res));",
		"    process.exit(res.ok ? 0 : 1);",
		"  }",
		"  if (cmd === 'transform') {",
		"    const fn = __ALANG_TRANSFORMS[unit];",
		"    if (!fn) fail('unknown_transform_unit:' + unit);",
		"    let data;",
		"    try { data = JSON.parse(arg2 ?? '{}'); } catch (e) { fail('invalid_json:' + (e instanceof Error ? e.message : String(e))); }",
		"    const res = fn(data);",
		"    console.log(JSON.stringify(res));",
		"    process.exit(res.ok ? 0 : 1);",
		"  }",
		"  if (cmd === 'step') {",
		"    const fl = __ALANG_FLOWS[unit];",
		"    if (!fl) fail('unknown_flow:' + unit);",
		"    if (!arg3) fail('missing_action');",
		"    let ctx;",
		"    if (!arg2 || arg2 === 'init') {",
		"      ctx = fl.create();",
		"    } else {",
		"      try { ctx = JSON.parse(arg2); } catch (e) { fail('invalid_ctx_json:' + (e instanceof Error ? e.message : String(e))); }",
		"    }",
		"    let ruleInputs;",
		"    if (arg4 !== undefined && arg4 !== '') {",
		"      try { ruleInputs = JSON.parse(arg4); } catch (e) { fail('invalid_rule_inputs_json:' + (e instanceof Error ? e.message : String(e))); }",
		"    }",
		"    const res = fl.step(ctx, arg3, ruleInputs);",
		"    console.log(JSON.stringify(res));",
		"    process.exit(res.ok ? 0 : 1);",
		"  }",
		"  fail('unknown_command:' + cmd);",
		"}",
		"",
		"const __isMain = (() => {",
		"  if (!process.argv[1]) return false;",
		"  try {",
		"    const a = path.resolve(process.argv[1]);",
		"    const b = path.resolve(fileURLToPath(import.meta.url));",
		"    return process.platform === 'win32' ? a.toLowerCase() === b.toLowerCase() : a === b;",
		"  } catch {",
		"    return false;",
		"  }",
		"})();",
		"",
		"if (__isMain) {",
		"  __runGuardCLI(process.argv.slice(2));",
		"}",
		"",
	)
	return strings.Join(out, "\n")
}

// EmitSkillBundle 將通過編譯驗證的 A-Lang Ω 規格編譯為 Dual-Brain Agent Skill Bundle。
func EmitSkillBundle(res CompileResult, rawSource string) (SkillBundle, error) {
	if !res.Ok {
		return SkillBundle{}, errors.New("cannot emit skill bundle from failed CompileResult")
	}
	ast := res.Ast
	skillName := deriveSkillName(ast)

	alirProg, err := CompileToALIR(ast)
	if err != nil {
		return SkillBundle{}, fmt.Errorf("compile ALIR failed: %w", err)
	}
	memoryAlir := FormatALIR(alirProg)
	memoryAlbc, sum, err := EncodeALBC(alirProg)
	if err != nil {
		return SkillBundle{}, fmt.Errorf("encode ALBC failed: %w", err)
	}
	albcHashHex := hex.EncodeToString(sum[:])

	memoryAlang := ProjectToAlang(alirProg)
	if strings.TrimSpace(memoryAlang) == "" && strings.TrimSpace(rawSource) != "" {
		memoryAlang = rawSource
	}

	sourceName := skillName + ".alang"
	if ast.Module != "" {
		sourceName = sanitizeCommentText(ast.Module) + ".alang"
	}
	guardMJS := emitGuardMJS(ast, sourceName)

	desc := fmt.Sprintf("A-Lang Ω 形式化驗證雙腦技能包（%d 規則、%d 轉換、%d 結晶記憶、%d 流程、%d 協定）。",
		len(ast.Rules), len(ast.Transforms), len(ast.Memories), len(ast.Flows), len(ast.Protocols))
	if ast.Skill != nil && strings.TrimSpace(ast.Skill.When) != "" {
		desc = strings.TrimSpace(ast.Skill.When)
	}

	proofByUnit := make(map[string]RuleProof, len(res.Proofs))
	for _, p := range res.Proofs {
		proofByUnit[p.Unit] = p
	}
	sampleJSON := func(unit string) string {
		if p, ok := proofByUnit[unit]; ok && p.Witness != nil {
			b, err := json.Marshal(p.Witness)
			if err == nil {
				return string(b)
			}
		}
		return "{}"
	}

	var humanGates []string
	var verifierGates []string
	for _, fl := range ast.Flows {
		for _, g := range fl.Gates {
			switch fl.GatePrincipals[g] {
			case "human":
				humanGates = append(humanGates, fmt.Sprintf("`%s.%s`", fl.Name, g))
			case "verifier":
				verifierGates = append(verifierGates, fmt.Sprintf("`%s.%s`", fl.Name, g))
			}
		}
	}

	var md []string
	md = append(md,
		"---",
		"name: "+skillName,
		"description: "+jsonQ(desc),
		"---",
		"",
		"# "+skillName+"（A-Lang Ω Dual-Brain Skill）",
		"",
		"> 此技能包由 A-Lang Ω 自動編譯產生，結合「右腦 LLM 語意推理（System 1）」與「左腦 Z3 證明 + 確定性守護腳本（System 2）」。",
		"",
		"## 雙腦操作鐵律（Dual-Brain Operational Rules）",
		"",
		"1. **不可心算代替驗證**：執行任何規則檢核、結晶記憶校驗、計價／資料轉換或狀態機推進前，**必須**透過下方 `node scripts/guard.mjs` 執行確定性檢核，並以回傳的 JSON（`ok: true/false`）為唯一事實依據。",
		"2. **嚴禁 AI 自行簽章放行 `human` 閘門**：凡標註為 `human` 主體的閘門，代表必須取得真實人類授權（或已簽章的 `human` Capability Token），**AI Agent 絕對不可自行偽造、繞過或自填通過**。",
		"3. **嚴禁跳過 `verifier` 閘門**：標註為 `verifier` 的閘門僅能由確定性檢核器／驗證工具簽發，不可憑語意臆測宣稱已驗證。",
		"4. **不可篡改結晶記憶產物**：`memory.albc` 具 SHA-256 內容定址完整性保護（`"+albcHashHex+"`），任何規則演進皆應回到 `.alang` / `.alir` 經 Z3 重新驗證編譯，切勿手動修改 `scripts/guard.mjs`。",
	)
	if len(humanGates) > 0 {
		md = append(md, "", "**本技能包受人類主體強制把關之 `human` 閘門**："+strings.Join(humanGates, "、"))
	}
	if len(verifierGates) > 0 {
		md = append(md, "", "**本技能包受驗證器把關之 `verifier` 閘門**："+strings.Join(verifierGates, "、"))
	}

	md = append(md,
		"",
		"## 確定性檢核指令（`scripts/guard.mjs`）",
		"",
		"此腳本為零外部依賴純 JavaScript ESM，支援 Node 20+ / Node 24 原生執行（無需 TypeScript 編譯器或額外 flags）；通過時退出碼為 `0`，失敗時退出碼為 `1`。",
		"",
		"```bash",
	)
	for _, r := range ast.Rules {
		md = append(md, fmt.Sprintf("node scripts/guard.mjs check %s '%s'", r.Name, sampleJSON(r.Name)))
	}
	for _, m := range ast.Memories {
		md = append(md, fmt.Sprintf("node scripts/guard.mjs check %s '%s'", m.Name, sampleJSON(m.Name)))
	}
	for _, tr := range ast.Transforms {
		md = append(md, fmt.Sprintf("node scripts/guard.mjs transform %s '%s'", tr.Name, sampleJSON(tr.Name)))
	}
	for _, fl := range ast.Flows {
		action := "start"
		var reqRules []string
		for _, e := range fl.Edges {
			if e.From == fl.Start {
				action = e.Action
				reqRules = e.RequiresRules
				break
			}
		}
		if len(reqRules) > 0 {
			ri := map[string]any{}
			for _, rn := range reqRules {
				if p, ok := proofByUnit[rn]; ok && p.Witness != nil {
					ri[rn] = p.Witness
				} else {
					ri[rn] = map[string]any{}
				}
			}
			riJSON, _ := json.Marshal(ri)
			md = append(md, fmt.Sprintf("node scripts/guard.mjs step %s init %s '%s'", fl.Name, action, string(riJSON)))
		} else {
			md = append(md, fmt.Sprintf("node scripts/guard.mjs step %s init %s", fl.Name, action))
		}
	}
	md = append(md,
		"```",
		"",
		"## 三態同構記憶產物（Tri-Modal Artifacts）",
		"",
		"| 檔案 | 用途 | 完整性／說明 |",
		"| --- | --- | --- |",
		"| `memory.alang` | 人類審閱態 S-Expression 規格 | 雙向無損投影 |",
		"| `memory.alir` | AI 零括號線性 SSA 中間表示 | AC-Canonical Hash-Consed DAG |",
		"| `memory.albc` | 二進位記憶快照 | SHA-256: `"+albcHashHex+"` |",
		"| `scripts/guard.mjs` | 零依賴純 JS ESM 確定性執行器 | 與 Z3 證明位元對齊 |",
		"",
		"---",
		"",
		strings.TrimSpace(EmitExplain(res, sourceName)),
		"",
	)

	return SkillBundle{
		SkillName:   skillName,
		SkillMD:     strings.Join(md, "\n"),
		MemoryAlang: memoryAlang,
		MemoryAlir:  memoryAlir,
		MemoryAlbc:  memoryAlbc,
		AlbcHashHex: albcHashHex,
		GuardMJS:    guardMJS,
	}, nil
}

// WriteSkillBundle 將 SkillBundle 寫入 <outRootDir>/<bundle.SkillName>/ 目錄並回傳技能目錄路徑。
func WriteSkillBundle(bundle SkillBundle, outRootDir string) (string, error) {
	name := toKebabCase(bundle.SkillName)
	skillDir := filepath.Join(outRootDir, name)
	scriptsDir := filepath.Join(skillDir, "scripts")
	if err := os.MkdirAll(scriptsDir, 0o755); err != nil {
		return "", fmt.Errorf("create skill directory failed: %w", err)
	}

	files := []struct {
		path string
		data []byte
	}{
		{filepath.Join(skillDir, "SKILL.md"), []byte(bundle.SkillMD)},
		{filepath.Join(skillDir, "memory.alang"), []byte(bundle.MemoryAlang)},
		{filepath.Join(skillDir, "memory.alir"), []byte(bundle.MemoryAlir)},
		{filepath.Join(skillDir, "memory.albc"), bundle.MemoryAlbc},
		{filepath.Join(scriptsDir, "guard.mjs"), []byte(bundle.GuardMJS)},
	}
	for _, f := range files {
		if err := os.WriteFile(f.path, f.data, 0o644); err != nil {
			return "", fmt.Errorf("write %s failed: %w", f.path, err)
		}
	}
	return skillDir, nil
}
