/**
 * TypeScript 轉譯器：把已通過驗證的程式編成零依賴、強型別的純 TypeScript。
 * 輸出也遵守 Node 原生 type stripping 規範（不用 enum / namespace / 參數屬性）。
 */

import { CASE_TABLE_NOTE, LOWER_TABLE, UPPER_TABLE, WHITE_SPACE_ESC, usesOp } from './case_table.ts';
import type { EdgeDecl, Expr, FlowDecl, ProgramAst, RType, RuleDecl, TransformDecl } from './types.ts';

const pascal = (name: string): string =>
  name
    .split('_')
    .filter(Boolean)
    .map((p) => p.charAt(0).toUpperCase() + p.slice(1))
    .join('');

const q = (s: string): string => JSON.stringify(s);

/** 淨化單行註解文字，移除控制字元與 Unicode 行分隔符（EMIT-2 縱深防禦）。 */
function sanitizeCommentText(s: string): string {
  return s.replace(/[\x00-\x1f\x7f\u2028\u2029]/g, ' ');
}

/** 運算式 → JS。變數一律從 input 取，無隱式轉換。 */
function js(e: Expr): string {
  switch (e.kind) {
    case 'int':
      return e.value < 0 ? '(' + e.value + ')' : String(e.value);
    case 'dec': {
      const v = e.ty?.kind === 'decimal' ? e.ty.min : 0;
      return v < 0 ? '(' + v + ')' : String(v);
    }
    case 'str':
      return q(e.value);
    case 'bool':
      return String(e.value);
    case 'var':
      return e.ty?.kind === 'decimal' ? '_dec_' + e.name : 'input.' + e.name;
    case 'call': {
      const a = e.args.map(js);
      switch (e.op) {
        case '=':
          return '(' + a[0] + ' === ' + a[1] + ')';
        case '!=':
          return '(' + a[0] + ' !== ' + a[1] + ')';
        case '<':
        case '<=':
        case '>':
        case '>=':
        case '+':
        case '-':
          return '(' + a[0] + ' ' + e.op + ' ' + a[1] + ')';
        case 'len':
          return 'codePoints(' + a[0] + ')';
        case 'trim':
          return 'alangTrim(' + a[0] + ')';
        case 'upper':
          return 'alangMapCase(' + a[0] + ', _UPPER)';
        case 'lower':
          return 'alangMapCase(' + a[0] + ', _LOWER)';
        case 'if':
          return '(' + a[0] + ' ? ' + a[1] + ' : ' + a[2] + ')';
        case 'and':
          return '(' + a.join(' && ') + ')';
        case 'or':
          return '(' + a.join(' || ') + ')';
        case 'not':
          return '(!' + a[0] + ')';
        case 'implies':
          return '(!' + a[0] + ' || ' + a[1] + ')';
        case 'date':
          return a[0] as string;
        case 'date_diff':
          return 'dateDiff(' + a[0] + ', ' + a[1] + ')';
        case 'in': {
          const target = a[0] as string;
          const checks = a.slice(1).map((v) => '(' + target + ' === ' + v + ')');
          return checks.length === 1 ? (checks[0] as string) : '(' + checks.join(' || ') + ')';
        }
        case 'min':
          return 'Math.min(' + a[0] + ', ' + a[1] + ')';
        case 'max':
          return 'Math.max(' + a[0] + ', ' + a[1] + ')';
        case 'abs':
          return 'Math.abs(' + a[0] + ')';
      }
    }
  }
  throw new Error('unreachable');
}

function tsType(ty: RType): string {
  switch (ty.kind) {
    case 'int':
    case 'decimal':
      return 'number';
    case 'str':
    case 'date':
    case 'strlit':
      return 'string';
    case 'bool':
      return 'boolean';
    case 'enum':
      return ty.values.map(q).join(' | ');
    case 'declit':
      return 'number';
  }
}

/** 單一欄位的型別檢查（範圍 / 長度 / 日期 / enum），錯誤碼格式：<欄位>:<原因> 或 output:<欄位>:<原因>。 */
function typeChecks(prefix: string, name: string, ty: RType, errPrefix = '', captureDec = false): string[] {
  const v = prefix + name;
  const push = (reason: string): string => 'errors.push(' + q(errPrefix + name + ':' + reason) + ');';
  switch (ty.kind) {
    case 'int':
      return [
        'if (typeof ' + v + " !== 'number' || !Number.isInteger(" + v + ')) ' + push('not_integer'),
        'else if (' + v + ' < ' + ty.min + ' || ' + v + ' > ' + ty.max + ') ' + push('out_of_range'),
      ];
    case 'decimal': {
      const resVar = (errPrefix ? '_out_' : '_r_') + name;
      const lines = [
        'const ' + resVar + ' = toDecimal(' + v + ', ' + ty.scale + ');',
        'if (!' + resVar + '.ok) errors.push(' + q(errPrefix + name + ':') + ' + ' + resVar + '.reason);',
        'else if (' + resVar + '.scaled < ' + ty.min + ' || ' + resVar + '.scaled > ' + ty.max + ') ' + push('out_of_range'),
      ];
      if (captureDec) lines.push('else _dec_' + name + ' = ' + resVar + '.scaled;');
      return lines;
    }
    case 'str':
      return [
        'if (typeof ' + v + " !== 'string') " + push('not_string'),
        'else if (codePoints(' + v + ') < ' + ty.min + ' || codePoints(' + v + ') > ' + ty.max + ') ' + push('bad_length'),
      ];
    case 'bool':
      return ['if (typeof ' + v + " !== 'boolean') " + push('not_boolean')];
    case 'date':
      return ['if (!isIsoDate(' + v + ')) ' + push('bad_date')];
    case 'enum':
      return ['if (![' + ty.values.map(q).join(', ') + '].includes(' + v + ' as string)) ' + push('not_in_enum')];
    case 'strlit':
    case 'declit':
      return [];
  }
}

function emitRule(rule: RuleDecl, out: string[]): void {
  const P = pascal(rule.name);
  out.push('');
  out.push('// ---------- rule ' + sanitizeCommentText(rule.name) + ' ----------');
  out.push('// 已證明：條件在型別範圍內可滿足、彼此不矛盾（見 alang verify）。');
  out.push('export interface ' + P + 'Input {');
  for (const { name, ty } of rule.resolved ?? []) out.push('  ' + name + ': ' + tsType(ty) + ';');
  out.push('}');
  out.push('');
  out.push('export function check_' + rule.name + '(input: ' + P + 'Input): RuleResult {');
  out.push('  const errors: string[] = [];');
  for (const { name, ty } of rule.resolved ?? []) {
    if (ty.kind === 'decimal') out.push('  let _dec_' + name + ' = 0;');
  }
  out.push('  // 1) 輸入型別檢查（不通過就不再往下判斷，避免對壞資料做運算）');
  for (const { name, ty } of rule.resolved ?? []) for (const line of typeChecks('input.', name, ty, '', true)) out.push('  ' + line);
  out.push('  if (errors.length > 0) return { ok: false, errors };');
  out.push('  // 2) 業務規則（每條 require 對應一個錯誤碼）');
  for (const req of rule.requires) out.push('  if (!' + js(req.expr) + ') errors.push(' + q(req.code) + ');');
  out.push('  return errors.length === 0 ? { ok: true } : { ok: false, errors };');
  out.push('}');
}

function emitTransform(tr: TransformDecl, out: string[]): void {
  const P = pascal(tr.name);
  out.push('');
  out.push('// ---------- transform ' + sanitizeCommentText(tr.name) + ' ----------');
  out.push('// 已證明：輸入驗證通過後才會計算輸出，且同時檢查輸出契約。');
  out.push('export interface ' + P + 'Input {');
  for (const { name, ty } of tr.resolvedInputs ?? []) out.push('  ' + name + ': ' + tsType(ty) + ';');
  out.push('}');
  out.push('');
  out.push('export interface ' + P + 'Output {');
  for (const { name, ty } of tr.resolvedOutputs ?? []) out.push('  ' + name + ': ' + tsType(ty) + ';');
  out.push('}');
  out.push('');
  out.push('export type ' + P + 'Result = { ok: true; value: ' + P + 'Output } | { ok: false; errors: string[] };');
  out.push('');
  out.push('export function transform_' + tr.name + '(input: ' + P + 'Input): ' + P + 'Result {');
  out.push('  const errors: string[] = [];');
  for (const { name, ty } of tr.resolvedInputs ?? []) {
    if (ty.kind === 'decimal') out.push('  let _dec_' + name + ' = 0;');
  }
  out.push('  // 1) 輸入型別檢查');
  for (const { name, ty } of tr.resolvedInputs ?? []) for (const line of typeChecks('input.', name, ty, '', true)) out.push('  ' + line);
  out.push('  if (errors.length > 0) return { ok: false, errors };');
  out.push('  // 2) 前置條件檢查');
  for (const req of tr.requires) out.push('  if (!' + js(req.expr) + ') errors.push(' + q(req.code) + ');');
  out.push('  if (errors.length > 0) return { ok: false, errors };');
  out.push('  // 3) 顯式轉換計算');
  const outTypes = new Map((tr.resolvedOutputs ?? []).map((o) => [o.name, o.ty]));
  out.push('  const value: ' + P + 'Output = {');
  for (const em of tr.emits) {
    const oTy = outTypes.get(em.field);
    const body = oTy?.kind === 'decimal' ? 'fromDecimal(' + js(em.expr) + ', ' + oTy.scale + ')' : js(em.expr);
    out.push('    ' + em.field + ': ' + body + ',');
  }
  out.push('  };');
  out.push('  // 4) 輸出契約雙重檢查');
  for (const { name, ty } of tr.resolvedOutputs ?? []) for (const line of typeChecks('value.', name, ty, 'output:')) out.push('  ' + line);
  out.push('  return errors.length === 0 ? { ok: true, value } : { ok: false, errors };');
  out.push('}');
}

function emitFlow(flow: FlowDecl, ast: ProgramAst, out: string[]): void {
  const P = pascal(flow.name);
  const U = flow.name.toUpperCase();
  const fnByRule = new Map<string, string>();
  for (const r of ast.rules) fnByRule.set(r.name, 'check_' + r.name);
  for (const t of ast.transforms) fnByRule.set(t.name, 'transform_' + t.name);
  const usedRules = [...new Set([...flow.edges.flatMap((e) => e.requiresRules), ...flow.requireRules.map((rr) => rr.rule)])];

  out.push('');
  out.push('// ---------- flow ' + sanitizeCommentText(flow.name) + ' ----------');
  out.push('// 已證明：無死循環（循環皆有 max_loops）、無孤兒/死胡同狀態、受控副作用必經閘門與規則。');
  out.push('export type ' + P + 'State = ' + flow.states.map(q).join(' | ') + ';');
  out.push('');
  out.push('export interface ' + P + 'Context {');
  out.push('  state: ' + P + 'State;');
  out.push('  passedGates: string[];');
  out.push('  passedRules: string[];');
  out.push('  loopCounts: Record<string, number>;');
  out.push('  history: { from: ' + P + 'State; to: ' + P + 'State; action: string; effects: string[] }[];');
  out.push('}');
  out.push('');
  out.push('interface ' + P + 'Edge {');
  out.push('  from: ' + P + 'State;');
  out.push('  to: ' + P + 'State;');
  out.push('  action: string;');
  out.push('  passes: string[];');
  out.push('  clearsGates: string[];');
  out.push('  clearsRules: string[];');
  out.push('  effects: string[];');
  out.push('  requiresRules: string[];');
  out.push('  usesBudgets: string[];');
  out.push('  maxLoops: number | null;');
  out.push('}');
  out.push('');
  out.push('const ' + U + '_EDGES: ' + P + 'Edge[] = [');
  for (const e of flow.edges as EdgeDecl[]) {
    out.push(
      '  ' +
        JSON.stringify({
          from: e.from,
          to: e.to,
          action: e.action,
          passes: e.passes,
          clearsGates: e.clearsGates,
          clearsRules: e.clearsRules,
          effects: e.effects,
          requiresRules: e.requiresRules,
          usesBudgets: e.usesBudgets,
          maxLoops: e.maxLoops,
        }) +
        ',',
    );
  }
  out.push('];');
  out.push('');
  const budgetLimits: Record<string, number> = {};
  for (const b of flow.budgets) budgetLimits[b.name] = b.limit;
  out.push('const ' + U + '_BUDGETS: Record<string, number> = ' + JSON.stringify(budgetLimits) + ';');
  const gatesByEffect: Record<string, string[]> = {};
  for (const rg of flow.requireGates) (gatesByEffect[rg.effect] ??= []).push(rg.gate);
  out.push('/** 副作用 → 必須先通過的閘門（執行期再擋一次，雙保險）。 */');
  out.push('const ' + U + '_EFFECT_GATES: Record<string, string[]> = ' + JSON.stringify(gatesByEffect) + ';');
  const rulesByEffect: Record<string, string[]> = {};
  for (const rr of flow.requireRules) (rulesByEffect[rr.effect] ??= []).push(rr.rule);
  out.push('const ' + U + '_EFFECT_RULES: Record<string, string[]> = ' + JSON.stringify(rulesByEffect) + ';');
  out.push('const ' + U + '_RULE_CHECKERS: Record<string, (input: never) => { ok: boolean; errors?: string[] }> = {');
  for (const rn of usedRules) {
    const fn = fnByRule.get(rn);
    if (fn) out.push('  ' + q(rn) + ': ' + fn + ' as (input: never) => { ok: boolean; errors?: string[] },');
  }
  out.push('};');
  out.push('');
  out.push('export type ' + P + 'Step = { ok: true; ctx: ' + P + 'Context; effects: string[] } | { ok: false; error: string; ruleErrors?: string[] };');
  out.push('');
  out.push('export function create_' + flow.name + '(): ' + P + 'Context {');
  out.push('  return { state: ' + q(flow.start) + ', passedGates: [], passedRules: [], loopCounts: {}, history: [] };');
  out.push('}');
  out.push('');
  out.push('/** 純函式：不修改傳入的 ctx，回傳新的 ctx 或錯誤碼。 */');
  out.push('export function step_' + flow.name + '(ctx: ' + P + 'Context, action: string, ruleInputs?: Record<string, unknown>): ' + P + 'Step {');
  out.push('  const edge = ' + U + '_EDGES.find((e) => e.from === ctx.state && e.action === action);');
  out.push("  if (!edge) return { ok: false, error: 'illegal_transition' };");
  out.push("  const key = edge.from + '->' + edge.to + ':' + edge.action;");
  out.push('  const used = ctx.loopCounts[key] ?? 0;');
  out.push("  if (edge.maxLoops !== null && used >= edge.maxLoops) return { ok: false, error: 'loop_limit_exceeded' };");
  out.push('  for (const b of edge.usesBudgets) {');
  out.push("    if ((ctx.loopCounts['budget:' + b] ?? 0) >= (" + U + "_BUDGETS[b] ?? 0)) return { ok: false, error: 'loop_limit_exceeded' };");
  out.push('  }');
  out.push('  for (const rn of edge.requiresRules) {');
  out.push('    const fn = ' + U + '_RULE_CHECKERS[rn];');
  out.push('    const raw = ruleInputs?.[rn];');
  out.push("    if (!fn || raw === null || typeof raw !== 'object') return { ok: false, error: 'rule_failed:' + rn, ruleErrors: ['missing_rule_input'] };");
  out.push('    const res = fn(raw as never);');
  out.push("    if (!res.ok) return { ok: false, error: 'rule_failed:' + rn, ruleErrors: res.errors ?? [] };");
  out.push('  }');
  out.push('  const clearedGates = new Set(edge.clearsGates);');
  out.push('  const clearedRules = new Set(edge.clearsRules);');
  out.push('  const gates = Array.from(new Set([...ctx.passedGates.filter((g) => !clearedGates.has(g)), ...edge.passes]));');
  out.push('  const rules = Array.from(new Set([...ctx.passedRules.filter((r) => !clearedRules.has(r)), ...edge.requiresRules]));');
  out.push('  for (const effect of edge.effects) {');
  out.push('    for (const gate of ' + U + '_EFFECT_GATES[effect] ?? []) {');
  out.push("      if (!gates.includes(gate)) return { ok: false, error: 'gate_missing:' + gate };");
  out.push('    }');
  out.push('    for (const rn of ' + U + '_EFFECT_RULES[effect] ?? []) {');
  out.push("      if (!rules.includes(rn)) return { ok: false, error: 'rule_missing:' + rn };");
  out.push('    }');
  out.push('  }');
  out.push('  const nextLoops: Record<string, number> = { ...ctx.loopCounts, [key]: used + 1 };');
  out.push("  for (const b of edge.usesBudgets) nextLoops['budget:' + b] = (ctx.loopCounts['budget:' + b] ?? 0) + 1;");
  out.push('  return {');
  out.push('    ok: true,');
  out.push('    ctx: {');
  out.push('      state: edge.to,');
  out.push('      passedGates: gates,');
  out.push('      passedRules: rules,');
  out.push('      loopCounts: nextLoops,');
  out.push('      history: [...ctx.history, { from: edge.from, to: edge.to, action: edge.action, effects: edge.effects }],');
  out.push('    },');
  out.push('    effects: edge.effects,');
  out.push('  };');
  out.push('}');
}

function usesDecimalAst(ast: ProgramAst): boolean {
  const hasDecType = (fields: { ty: RType }[] | undefined): boolean => (fields ?? []).some((f) => f.ty.kind === 'decimal');
  return (
    ast.rules.some((r) => hasDecType(r.resolved)) ||
    ast.transforms.some((t) => hasDecType(t.resolvedInputs) || hasDecType(t.resolvedOutputs))
  );
}

function emitTextHelpers(ast: ProgramAst, out: string[]): void {
  if (usesOp(ast, 'trim')) {
    out.push('');
    out.push('function alangTrim(s: string): string {');
    out.push("  const ws = '" + WHITE_SPACE_ESC + "';");
    out.push('  let i = 0, j = s.length;');
    out.push('  while (i < j && ws.includes(s.charAt(i))) i++;');
    out.push('  while (j > i && ws.includes(s.charAt(j - 1))) j--;');
    out.push('  return s.slice(i, j);');
    out.push('}');
  }
  const upper = usesOp(ast, 'upper');
  const lower = usesOp(ast, 'lower');
  if (upper || lower) {
    out.push('');
    out.push('// ' + CASE_TABLE_NOTE);
    out.push('function alangCaseMap(table: string): Map<string, string> {');
    out.push('  const map = new Map<string, string>();');
    out.push('  let c = 0;');
    out.push("  for (const run of table.split(' ')) {");
    out.push("    const [gap, count, delta] = run.split('.').map((x) => parseInt(x, 36)) as [number, number, number];");
    out.push('    c += gap;');
    out.push('    for (let i = 0; i < count; i++) {');
    out.push('      map.set(String.fromCodePoint(c), String.fromCodePoint(c + delta));');
    out.push('      c += Math.abs(delta) === 1 ? 2 : 1;');
    out.push('    }');
    out.push('  }');
    out.push('  return map;');
    out.push('}');
    out.push("const alangMapCase = (s: string, map: Map<string, string>): string => Array.from(s, (ch) => map.get(ch) ?? ch).join('');");
  }
  if (upper) out.push("const _UPPER = alangCaseMap('" + UPPER_TABLE + "');");
  if (lower) out.push("const _LOWER = alangCaseMap('" + LOWER_TABLE + "');");
}

export function emitTypeScript(ast: ProgramAst, sourceName: string): string {
  const out: string[] = [];
  out.push('// 由 alang 自動產生，請勿手動修改。');
  out.push('// 來源：' + sanitizeCommentText(sourceName) + (ast.module ? '（module ' + sanitizeCommentText(ast.module) + '）' : ''));
  out.push('// 此檔已通過 alang 靜態檢查與形式化驗證；零外部依賴。');
  out.push('');
  out.push('const codePoints = (s: string): number => Array.from(s).length;');
  out.push('');
  out.push('function isIsoDate(value: unknown): value is string {');
  out.push("  if (typeof value !== 'string' || !/^\\d{4}-\\d{2}-\\d{2}$/.test(value)) return false;");
  out.push("  const d = new Date(value + 'T00:00:00Z');");
  out.push('  return !Number.isNaN(d.getTime()) && d.toISOString().slice(0, 10) === value;');
  out.push('}');
  out.push('');
  out.push('function dateDiff(a: string, b: string): number {');
  out.push("  return Math.round((Date.parse(a + 'T00:00:00Z') - Date.parse(b + 'T00:00:00Z')) / 86_400_000);");
  out.push('}');
  if (usesDecimalAst(ast)) {
    out.push('');
    out.push("function toDecimal(value: unknown, scale: number): { ok: true; scaled: number } | { ok: false; reason: 'not_number' | 'bad_precision' } {");
    out.push("  if (typeof value !== 'number' || !Number.isFinite(value)) return { ok: false, reason: 'not_number' };");
    out.push('  const raw = value * 10 ** scale;');
    out.push('  const rounded = Math.round(raw);');
    out.push("  if (!Number.isFinite(raw) || Math.abs(raw - rounded) > 1e-4) return { ok: false, reason: 'bad_precision' };");
    out.push('  return { ok: true, scaled: rounded };');
    out.push('}');
    out.push('');
    out.push('const fromDecimal = (scaled: number, scale: number): number => Math.round(scaled) / 10 ** scale;');
  }
  emitTextHelpers(ast, out);
  out.push('');
  out.push('export type RuleResult = { ok: true } | { ok: false; errors: string[] };');
  for (const rule of ast.rules) emitRule(rule, out);
  for (const tr of ast.transforms) emitTransform(tr, out);
  for (const flow of ast.flows) emitFlow(flow, ast, out);
  out.push('');
  return out.join('\n');
}

/** flow → Mermaid stateDiagram-v2（給人偶爾看一眼用）。 */
export function emitMermaid(ast: ProgramAst): string {
  const out: string[] = [];
  for (const flow of ast.flows) {
    out.push('%% flow ' + sanitizeCommentText(flow.name));
    out.push('stateDiagram-v2');
    out.push('  [*] --> ' + sanitizeCommentText(flow.start));
    for (const e of flow.edges) {
      const tags: string[] = [e.action];
      if (e.passes.length > 0) tags.push('passes ' + e.passes.join('+'));
      if (e.clearsGates.length > 0) tags.push('clears_gates ' + e.clearsGates.join('+'));
      if (e.clearsRules.length > 0) tags.push('clears_rules ' + e.clearsRules.join('+'));
      if (e.requiresRules.length > 0) tags.push('rule ' + e.requiresRules.join('+'));
      if (e.effects.length > 0) tags.push('effect ' + e.effects.join('+'));
      if (e.usesBudgets.length > 0) tags.push('budget ' + e.usesBudgets.join('+'));
      if (e.maxLoops !== null) tags.push('max ' + e.maxLoops);
      out.push('  ' + sanitizeCommentText(e.from) + ' --> ' + sanitizeCommentText(e.to) + ': ' + sanitizeCommentText(tags.join(' / ')));
    }
    for (const s of flow.ends) out.push('  ' + sanitizeCommentText(s) + ' --> [*]');
    out.push('');
  }
  return out.join('\n');
}
