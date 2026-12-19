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

// sanitizeSkillJSON 跳脫 JSON 字串中的連續反引號與控制字元，確保無法跳出 Markdown 程式碼圍欄（且 JSON.parse 語意完全等價）。
func sanitizeSkillJSON(raw string) string {
	s := sanitizeCommentText(raw)
	return strings.ReplaceAll(s, "`", `\u0060`)
}

// sanitizeSkillAction 淨化 flow edge.Action 供 SKILL.md 說明與指令範例使用，杜絕換行／反引號圍欄逃逸與殼層注入。
func sanitizeSkillAction(action string) string {
	clean := strings.TrimSpace(sanitizeCommentText(action))
	clean = strings.ReplaceAll(clean, "`", "")
	if clean == "" {
		return "action"
	}
	simple := true
	for i := 0; i < len(clean); i++ {
		c := clean[i]
		if !((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c == '-' || c == '.' || c == ':') {
			simple = false
			break
		}
	}
	if simple {
		return clean
	}
	return sanitizeSkillJSON(jsonQ(clean))
}

// skillCodeFence 計算大於內容中所有連續反引號數量的安全 Markdown 圍欄（至少 3 個反引號），保證無法閉合逃逸。
func skillCodeFence(lines []string) string {
	maxRun := 2
	for _, l := range lines {
		run := 0
		for i := 0; i < len(l); i++ {
			if l[i] == '`' {
				run++
				if run > maxRun {
					maxRun = run
				}
			} else {
				run = 0
			}
		}
	}
	return strings.Repeat("`", maxRun+1)
}

func emitGuardMJS(ast ProgramAst, sourceName string) string {
	baseJS := emitTSOrJS(ast, sourceName, false)

	var out []string
	out = append(out,
		"import crypto from 'node:crypto';",
		"import fs from 'node:fs';",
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
		"function __parseJsonStrict(raw, errPrefix, fail) {",
		"  const clean = String(raw ?? '').replace(/^\\uFEFF/, '');",
		"  try {",
		"    return JSON.parse(clean);",
		"  } catch (e) {",
		"    fail(errPrefix + ':' + (e instanceof Error ? e.message : String(e)));",
		"  }",
		"}",
		"",
		"function __readUtf8File(filePath, fail) {",
		"  try {",
		"    return fs.readFileSync(filePath, 'utf8');",
		"  } catch (e) {",
		"    fail('input_file_read_failed:' + (e instanceof Error ? e.message : String(e)));",
		"  }",
		"}",
		"",
		"function __readUtf8Stdin(fail) {",
		"  try {",
		"    return fs.readFileSync(0, 'utf8');",
		"  } catch (e) {",
		"    fail('stdin_read_failed:' + (e instanceof Error ? e.message : String(e)));",
		"  }",
		"}",
		"",
		"function __stringifyJson(v) {",
		"  return JSON.stringify(v, (_k, val) => (typeof val === 'bigint' ? val.toString() : val));",
		"}",
		"",
		"const __ED25519_SPKI_PREFIX = Buffer.from('302a300506032b6570032100', 'hex');",
		"",
		"function __verifyCapToken(rawTok, gate, requiredPrincipal, trustPubHex) {",
		"  const tok = (rawTok && typeof rawTok === 'object' && rawTok.token && typeof rawTok.token === 'object') ? rawTok.token : rawTok;",
		"  if (!tok || typeof tok !== 'object') return false;",
		"  if (typeof tok.pub_key !== 'string' || !/^[0-9a-fA-F]{64}$/.test(tok.pub_key.trim())) return false;",
		"  if (typeof tok.sig !== 'string' || !/^[0-9a-fA-F]{128}$/.test(tok.sig.trim())) return false;",
		"  const pubHex = tok.pub_key.trim();",
		"  if (trustPubHex && pubHex.toLowerCase() !== trustPubHex.trim().toLowerCase()) return false;",
		"  const allowedGates = Array.isArray(tok.allowed_gates) ? tok.allowed_gates : [];",
		"  const body = {",
		"    version: Number(tok.version ?? 0),",
		"    principal_kind: String(tok.principal_kind ?? ''),",
		"    principal_id: String(tok.principal_id ?? ''),",
		"    allowed_gates: allowedGates,",
		"    spec_hash: String(tok.spec_hash ?? ''),",
		"    fencing_token: Number(tok.fencing_token ?? 0),",
		"  };",
		"  if (tok.ancestry_mask) body.ancestry_mask = Number(tok.ancestry_mask);",
		"  body.expires_unix_micro = Number(tok.expires_unix_micro ?? 0);",
		"  body.pub_key = pubHex;",
		"  if (!Number.isFinite(body.expires_unix_micro) || body.expires_unix_micro < 0) return false;",
		"  if (body.expires_unix_micro > 0 && BigInt(Date.now()) * 1000n > BigInt(Math.trunc(body.expires_unix_micro))) return false;",
		"  try {",
		"    const spki = Buffer.concat([__ED25519_SPKI_PREFIX, Buffer.from(pubHex, 'hex')]);",
		"    const pubKey = crypto.createPublicKey({ key: spki, format: 'der', type: 'spki' });",
		"    const payload = Buffer.from('alang-cap-v1:' + JSON.stringify(body), 'utf8');",
		"    const sig = Buffer.from(tok.sig.trim(), 'hex');",
		"    if (!crypto.verify(null, payload, pubKey, sig)) return false;",
		"  } catch {",
		"    return false;",
		"  }",
		"  if (requiredPrincipal && requiredPrincipal !== 'any' && body.principal_kind.trim().toLowerCase() !== requiredPrincipal) return false;",
		"  if (gate && !allowedGates.includes(gate)) return false;",
		"  return true;",
		"}",
		"",
		"function __runGuardCLI(argv) {",
		"  const fail = (error, extra = {}) => {",
		"    console.log(__stringifyJson({ ok: false, error, ...extra }));",
		"    process.exit(1);",
		"  };",
		"  const pos = [];",
		"  let useStdin = false;",
		"  let inputFile = null;",
		"  let sessionFile = null;",
		"  let ruleInputsFile = null;",
		"  let tokenFile = null;",
		"  let tokenRaw = null;",
		"  let trustPub = process.env.ALANG_TRUST_PUB || null;",
		"  for (let i = 0; i < argv.length; i++) {",
		"    const a = argv[i];",
		"    if (a === '--stdin') {",
		"      useStdin = true;",
		"    } else if (a === '--input-file') {",
		"      if (i + 1 >= argv.length) fail('missing_flag_value:--input-file');",
		"      inputFile = argv[++i];",
		"    } else if (a.startsWith('--input-file=')) {",
		"      inputFile = a.slice('--input-file='.length);",
		"    } else if (a === '--session-file') {",
		"      if (i + 1 >= argv.length) fail('missing_flag_value:--session-file');",
		"      sessionFile = argv[++i];",
		"    } else if (a.startsWith('--session-file=')) {",
		"      sessionFile = a.slice('--session-file='.length);",
		"    } else if (a === '--rule-inputs-file') {",
		"      if (i + 1 >= argv.length) fail('missing_flag_value:--rule-inputs-file');",
		"      ruleInputsFile = argv[++i];",
		"    } else if (a.startsWith('--rule-inputs-file=')) {",
		"      ruleInputsFile = a.slice('--rule-inputs-file='.length);",
		"    } else if (a === '--token-file') {",
		"      if (i + 1 >= argv.length) fail('missing_flag_value:--token-file');",
		"      tokenFile = argv[++i];",
		"    } else if (a.startsWith('--token-file=')) {",
		"      tokenFile = a.slice('--token-file='.length);",
		"    } else if (a === '--token') {",
		"      if (i + 1 >= argv.length) fail('missing_flag_value:--token');",
		"      tokenRaw = argv[++i];",
		"    } else if (a.startsWith('--token=')) {",
		"      tokenRaw = a.slice('--token='.length);",
		"    } else if (a === '--trust-pub') {",
		"      if (i + 1 >= argv.length) fail('missing_flag_value:--trust-pub');",
		"      trustPub = argv[++i];",
		"    } else if (a.startsWith('--trust-pub=')) {",
		"      trustPub = a.slice('--trust-pub='.length);",
		"    } else {",
		"      pos.push(a);",
		"    }",
		"  }",
		"  const [cmd, unit, arg2, arg3, arg4] = pos;",
		"  if (!cmd || !unit) {",
		"    fail('usage: node scripts/guard.mjs <check|transform|step> <unit> [--input-file <path> | --stdin] [--session-file <path>] [--token-file <path>] ...');",
		"  }",
		"  if (cmd === 'check') {",
		"    const fn = __ALANG_CHECKS[unit];",
		"    if (!fn) fail('unknown_check_unit:' + unit);",
		"    const raw = inputFile !== null ? __readUtf8File(inputFile, fail) : useStdin ? __readUtf8Stdin(fail) : (arg2 ?? '{}');",
		"    const data = __parseJsonStrict(raw.trim() === '' ? '{}' : raw, 'invalid_json', fail);",
		"    const res = fn(data);",
		"    console.log(__stringifyJson(res));",
		"    process.exit(res.ok ? 0 : 1);",
		"  }",
		"  if (cmd === 'transform') {",
		"    const fn = __ALANG_TRANSFORMS[unit];",
		"    if (!fn) fail('unknown_transform_unit:' + unit);",
		"    const raw = inputFile !== null ? __readUtf8File(inputFile, fail) : useStdin ? __readUtf8Stdin(fail) : (arg2 ?? '{}');",
		"    const data = __parseJsonStrict(raw.trim() === '' ? '{}' : raw, 'invalid_json', fail);",
		"    const res = fn(data);",
		"    console.log(__stringifyJson(res));",
		"    process.exit(res.ok ? 0 : 1);",
		"  }",
		"  if (cmd === 'step') {",
		"    const fl = __ALANG_FLOWS[unit];",
		"    if (!fl) fail('unknown_flow:' + unit);",
		"    let ctx;",
		"    let action;",
		"    let inlineRuleInputs;",
		"    if (sessionFile !== null && pos.length === 3) {",
		"      action = arg2;",
		"      if (fs.existsSync(sessionFile)) {",
		"        ctx = __parseJsonStrict(__readUtf8File(sessionFile, fail), 'invalid_ctx_json', fail);",
		"      } else {",
		"        ctx = fl.create();",
		"      }",
		"    } else {",
		"      action = arg3;",
		"      inlineRuleInputs = arg4;",
		"      if (!action) fail('missing_action');",
		"      if (!arg2 || arg2 === 'init') {",
		"        ctx = fl.create();",
		"      } else {",
		"        ctx = __parseJsonStrict(arg2, 'invalid_ctx_json', fail);",
		"      }",
		"    }",
		"    if (!action) fail('missing_action');",
		"    let ruleInputs;",
		"    if (ruleInputsFile !== null) {",
		"      ruleInputs = __parseJsonStrict(__readUtf8File(ruleInputsFile, fail), 'invalid_rule_inputs_json', fail);",
		"    } else if (inputFile !== null) {",
		"      ruleInputs = __parseJsonStrict(__readUtf8File(inputFile, fail), 'invalid_rule_inputs_json', fail);",
		"    } else if (useStdin) {",
		"      const sRaw = __readUtf8Stdin(fail).trim();",
		"      if (sRaw !== '') ruleInputs = __parseJsonStrict(sRaw, 'invalid_rule_inputs_json', fail);",
		"    } else if (inlineRuleInputs !== undefined && inlineRuleInputs !== '') {",
		"      ruleInputs = __parseJsonStrict(inlineRuleInputs, 'invalid_rule_inputs_json', fail);",
		"    }",
		"    let stepOpts;",
		"    if (tokenFile !== null || tokenRaw !== null) {",
		"      const tokJson = tokenFile !== null ? __readUtf8File(tokenFile, fail) : tokenRaw;",
		"      const parsedTok = __parseJsonStrict(tokJson, 'invalid_token_json', fail);",
		"      stepOpts = {",
		"        authorizeGate: (gate, reqP) => __verifyCapToken(parsedTok, gate, reqP, trustPub),",
		"      };",
		"    }",
		"    const res = fl.step(ctx, action, ruleInputs, stepOpts);",
		"    if (res.ok && sessionFile !== null) {",
		"      try {",
		"        fs.writeFileSync(sessionFile, __stringifyJson(res.ctx) + '\\n', 'utf8');",
		"      } catch (e) {",
		"        fail('session_file_write_failed:' + (e instanceof Error ? e.message : String(e)));",
		"      }",
		"    }",
		"    console.log(__stringifyJson(res));",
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
	verifiedSample := map[string]map[string]any{}
	for _, r := range ast.Rules {
		if p, ok := proofByUnit[r.Name]; ok && p.Witness != nil {
			if w, vOk := resolveVerifiedWitness(ast, "rule", r.Name, r.Resolved, p.Witness); vOk {
				verifiedSample[r.Name] = w
			}
		}
	}
	for _, m := range ast.Memories {
		if p, ok := proofByUnit[m.Name]; ok && p.Witness != nil {
			if w, vOk := resolveVerifiedWitness(ast, "memory", m.Name, m.Resolved, p.Witness); vOk {
				verifiedSample[m.Name] = w
			}
		}
	}
	for _, tr := range ast.Transforms {
		if p, ok := proofByUnit[tr.Name]; ok && p.Witness != nil {
			if w, vOk := resolveVerifiedWitness(ast, "transform", tr.Name, tr.ResolvedInputs, p.Witness); vOk {
				verifiedSample[tr.Name] = w
			}
		}
	}
	sampleJSON := func(unit string) string {
		if w, ok := verifiedSample[unit]; ok {
			if b, err := json.Marshal(w); err == nil {
				return sanitizeSkillJSON(string(b))
			}
		}
		if p, ok := proofByUnit[unit]; ok && p.Witness != nil {
			if b, err := json.Marshal(p.Witness); err == nil {
				return sanitizeSkillJSON(string(b))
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
		"跨平台輸入旗標（同時相容 Windows PowerShell、cmd、macOS 與 Linux，避免單引號 JSON 跳脫錯誤）：",
		"- `--input-file <path>`：從 UTF-8 JSON 檔讀取輸入（自動去 BOM）。",
		"- `--stdin`：從標準輸入管道讀取 JSON。",
		"- `--session-file <path>`：於 `step` 指令自動讀寫 Flow Session 狀態檔（免手動複製 `ctx` JSON）。",
		"",
	)
	var cliLines []string
	for _, r := range ast.Rules {
		cliLines = append(cliLines,
			fmt.Sprintf("# rule %s — 範例 JSON 存入 input.json：%s", r.Name, sampleJSON(r.Name)),
			fmt.Sprintf("node scripts/guard.mjs check %s --input-file input.json", r.Name),
		)
	}
	for _, m := range ast.Memories {
		cliLines = append(cliLines,
			fmt.Sprintf("# memory %s — 範例 JSON 存入 input.json：%s", m.Name, sampleJSON(m.Name)),
			fmt.Sprintf("node scripts/guard.mjs check %s --input-file input.json", m.Name),
		)
	}
	for _, tr := range ast.Transforms {
		cliLines = append(cliLines,
			fmt.Sprintf("# transform %s — 範例 JSON 存入 input.json：%s", tr.Name, sampleJSON(tr.Name)),
			fmt.Sprintf("node scripts/guard.mjs transform %s --input-file input.json", tr.Name),
		)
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
		safeAction := sanitizeSkillAction(action)
		if len(reqRules) > 0 {
			ri := map[string]any{}
			for _, rn := range reqRules {
				if w, ok := verifiedSample[rn]; ok {
					ri[rn] = w
				} else if p, ok := proofByUnit[rn]; ok && p.Witness != nil {
					ri[rn] = p.Witness
				} else {
					ri[rn] = map[string]any{}
				}
			}
			riJSON, _ := json.Marshal(ri)
			cliLines = append(cliLines,
				fmt.Sprintf("# flow %s — 規則輸入存入 rule_inputs.json：%s", fl.Name, sanitizeSkillJSON(string(riJSON))),
				fmt.Sprintf("node scripts/guard.mjs step %s %s --session-file session.json --input-file rule_inputs.json", fl.Name, safeAction),
			)
		} else {
			cliLines = append(cliLines,
				fmt.Sprintf("node scripts/guard.mjs step %s %s --session-file session.json", fl.Name, safeAction),
			)
		}
	}
	fence := skillCodeFence(cliLines)
	md = append(md, fence+"sh")
	md = append(md, cliLines...)
	md = append(md, fence)

	// 針對交給 EmitExplain 渲染進 SKILL.md 的副本淨化 edge.Action（避免惡意反引號或換行逃逸 Markdown 表格／Mermaid 圍欄）
	explainRes := res
	if len(res.Ast.Flows) > 0 {
		flowsCopy := make([]FlowDecl, len(res.Ast.Flows))
		for i, fl := range res.Ast.Flows {
			flCopy := fl
			if len(fl.Edges) > 0 {
				edgesCopy := make([]EdgeDecl, len(fl.Edges))
				for j, ed := range fl.Edges {
					ed.Action = strings.ReplaceAll(sanitizeCommentText(ed.Action), "`", "'")
					edgesCopy[j] = ed
				}
				flCopy.Edges = edgesCopy
			}
			flowsCopy[i] = flCopy
		}
		explainRes.Ast.Flows = flowsCopy
	}
	explainBody := strings.TrimSpace(EmitExplain(explainRes, sourceName))
	md = append(md,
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
		explainBody,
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
