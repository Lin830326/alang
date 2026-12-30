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

// SkillBundle is the complete skill bundle emitted by the Dual-Brain Skill Compiler (SKILL.md + Tri-Modal memory + zero-dependency guard.mjs).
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

// sanitizeSkillJSON escapes consecutive backticks and control characters in JSON strings so they cannot break out of Markdown code fences (while keeping JSON.parse semantics identical).
func sanitizeSkillJSON(raw string) string {
	s := sanitizeCommentText(raw)
	return strings.ReplaceAll(s, "`", `\u0060`)
}

// sanitizeSkillAction sanitizes flow edge.Action for SKILL.md docs and CLI examples, preventing newline/backtick fence escapes and shell injection.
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

// skillCodeFence computes a safe Markdown fence longer than any consecutive backtick run in content (at least 3 backticks), preventing fence breakout.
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

// EmitSkillBundle compiles a verified A-Lang Omega spec into a Dual-Brain Agent Skill Bundle.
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

	desc := fmt.Sprintf("Formally verified A-Lang Omega Dual-Brain Skill Bundle (%d rules, %d transforms, %d memories, %d flows, %d protocols).",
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
		"# "+skillName+" (A-Lang Omega Dual-Brain Skill)",
		"",
		"> Auto-compiled by A-Lang Omega, combining Right-Brain LLM semantic reasoning (System 1) with Left-Brain Z3 proofs + deterministic guard scripts (System 2).",
		"",
		"## Dual-Brain Operational Rules",
		"",
		"1. **Never substitute mental math for verification**: before executing any rule check, memory check, pricing/data transform, or flow step, you **must** run `node scripts/guard.mjs` below and treat the returned JSON (`ok: true/false`) as the sole source of truth.",
		"2. **Never self-sign `human` gates**: any gate marked with the `human` principal requires real human authorization (or a signed `human` Capability Token); **AI agents must never forge, bypass, or self-approve it**.",
		"3. **Never skip `verifier` gates**: gates marked `verifier` may only be signed by deterministic verifiers/checkers, never claimed via semantic guesswork.",
		"4. **Never tamper with crystallized memory artifacts**: `memory.albc` is protected by SHA-256 content-addressed integrity (`"+albcHashHex+"`). Any rule evolution must go back to `.alang` / `.alir` and be re-verified with Z3; never edit `scripts/guard.mjs` by hand.",
	)
	if len(humanGates) > 0 {
		md = append(md, "", "**`human` gates enforced by human principal**: "+strings.Join(humanGates, ", "))
	}
	if len(verifierGates) > 0 {
		md = append(md, "", "**`verifier` gates enforced by verifier principal**: "+strings.Join(verifierGates, ", "))
	}

	md = append(md,
		"",
		"## Deterministic Guard CLI (`scripts/guard.mjs`)",
		"",
		"Zero-dependency pure JavaScript ESM supporting native Node 20+ / Node 24 execution (no TypeScript compiler or extra flags); exits `0` on pass and `1` on failure.",
		"",
		"Cross-platform input flags (compatible with Windows PowerShell, cmd, macOS, and Linux, avoiding single-quote JSON escaping issues):",
		"- `--input-file <path>`: read input from a UTF-8 JSON file (strips BOM automatically).",
		"- `--stdin`: read JSON from standard input.",
		"- `--session-file <path>`: automatically load/save Flow Session state during `step` (no manual `ctx` JSON copying).",
		"",
	)
	var cliLines []string
	for _, r := range ast.Rules {
		cliLines = append(cliLines,
			fmt.Sprintf("# rule %s - save sample JSON to input.json: %s", r.Name, sampleJSON(r.Name)),
			fmt.Sprintf("node scripts/guard.mjs check %s --input-file input.json", r.Name),
		)
	}
	for _, m := range ast.Memories {
		cliLines = append(cliLines,
			fmt.Sprintf("# memory %s - save sample JSON to input.json: %s", m.Name, sampleJSON(m.Name)),
			fmt.Sprintf("node scripts/guard.mjs check %s --input-file input.json", m.Name),
		)
	}
	for _, tr := range ast.Transforms {
		cliLines = append(cliLines,
			fmt.Sprintf("# transform %s - save sample JSON to input.json: %s", tr.Name, sampleJSON(tr.Name)),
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
				fmt.Sprintf("# flow %s - save rule inputs to rule_inputs.json: %s", fl.Name, sanitizeSkillJSON(string(riJSON))),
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

	// Sanitize edge.Action on the copy passed to EmitExplain for SKILL.md (prevents malicious backticks or newlines from breaking Markdown tables / Mermaid fences)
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
		"## Tri-Modal Artifacts",
		"",
		"| File | Purpose | Integrity / Notes |",
		"| --- | --- | --- |",
		"| `memory.alang` | Human-reviewable S-Expression spec | Lossless bidirectional projection |",
		"| `memory.alir` | AI bracket-free linear SSA IR | AC-Canonical Hash-Consed DAG |",
		"| `memory.albc` | Binary memory snapshot | SHA-256: `"+albcHashHex+"` |",
		"| `scripts/guard.mjs` | Zero-dependency pure JS ESM deterministic runner | Bit-aligned with Z3 proofs |",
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

// WriteSkillBundle writes SkillBundle into <outRootDir>/<bundle.SkillName>/ and returns the skill directory path.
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
