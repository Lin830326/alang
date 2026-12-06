/**
 * 自動測試生成器：根據 AST 與 Z3 證據（witness + require_counterexamples）產生獨立的 node:test 檔。
 */

import type { EdgeDecl, FlowDecl, ProgramAst, RType, RuleProof } from './types.ts';

const q = (v: unknown): string => JSON.stringify(v);

function shortestPathToEnd(flow: FlowDecl): EdgeDecl[] | null {
  const endSet = new Set(flow.ends);
  if (endSet.has(flow.start)) return [];
  const out = new Map<string, EdgeDecl[]>();
  for (const s of flow.states) out.set(s, []);
  for (const e of flow.edges) (out.get(e.from) as EdgeDecl[]).push(e);

  const visited = new Set<string>([flow.start]);
  const prev = new Map<string, { state: string; edge: EdgeDecl }>();
  const qStates = [flow.start];
  let foundEnd: string | null = null;
  search: while (qStates.length > 0) {
    const s = qStates.shift() as string;
    for (const e of out.get(s) as EdgeDecl[]) {
      if (visited.has(e.to)) continue;
      visited.add(e.to);
      prev.set(e.to, { state: s, edge: e });
      if (endSet.has(e.to)) {
        foundEnd = e.to;
        break search;
      }
      qStates.push(e.to);
    }
  }
  if (!foundEnd) return null;
  const path: EdgeDecl[] = [];
  let cur = foundEnd;
  while (cur !== flow.start) {
    const p = prev.get(cur) as { state: string; edge: EdgeDecl };
    path.push(p.edge);
    cur = p.state;
  }
  return path.reverse();
}

export function emitTests(ast: ProgramAst, proofs: RuleProof[], targetImportPath: string): string {
  const proofByUnit = new Map(proofs.map((p) => [p.unit, p]));
  const units: { name: string; fn: string; isTransform: boolean; inputs: { name: string; ty: RType }[] }[] = [
    ...ast.rules.map((r) => ({ name: r.name, fn: 'check_' + r.name, isTransform: false, inputs: r.resolved ?? [] })),
    ...ast.transforms.map((t) => ({ name: t.name, fn: 'transform_' + t.name, isTransform: true, inputs: t.resolvedInputs ?? [] })),
  ];

  const out: string[] = [];
  out.push('// 由 alang --emit-tests 自動產生，請勿手動修改。');
  out.push("import assert from 'node:assert/strict';");
  out.push("import { test } from 'node:test';");
  out.push('import * as mod from ' + q(targetImportPath) + ';');

  for (const u of units) {
    const proof = proofByUnit.get(u.name);
    if (!proof) continue;
    out.push('');
    out.push('// ---------- ' + u.name + ' ----------');
    if (proof.witness) {
      out.push('test(' + q(u.name + '：Z3 見證輸入通過驗證') + ', () => {');
      out.push('  const res = mod.' + u.fn + '(' + q(proof.witness) + ');');
      out.push('  assert.equal(res.ok, true, JSON.stringify(res));');
      if (u.isTransform) out.push("  assert.equal(typeof res.value, 'object');");
      out.push('});');
    }

    for (const [code, badInput] of Object.entries(proof.require_counterexamples)) {
      out.push('');
      out.push('test(' + q(u.name + '：Z3 反例觸發錯誤碼 ' + code) + ', () => {');
      out.push('  const res = mod.' + u.fn + '(' + q(badInput) + ');');
      out.push('  assert.equal(res.ok, false);');
      out.push('  assert.ok(res.errors.includes(' + q(code) + '), JSON.stringify(res));');
      out.push('});');
    }

    if (proof.witness) {
      for (const { name, ty } of u.inputs) {
        if (ty.kind !== 'int' && ty.kind !== 'date' && ty.kind !== 'decimal') continue;
        const badVal = ty.kind === 'int' ? ty.max + 1 : ty.kind === 'decimal' ? (ty.max + 1) / 10 ** ty.scale : '2026-02-30';
        const expectedErr = name + ':' + (ty.kind === 'date' ? 'bad_date' : 'out_of_range');
        out.push('');
        out.push('test(' + q(u.name + '：型別邊界攔截 ' + expectedErr) + ', () => {');
        out.push('  const bad = { ...' + q(proof.witness) + ', ' + name + ': ' + q(badVal) + ' };');
        out.push('  const res = mod.' + u.fn + '(bad);');
        out.push('  assert.equal(res.ok, false);');
        out.push('  assert.ok(res.errors.includes(' + q(expectedErr) + '), JSON.stringify(res));');
        out.push('});');
      }
    }
  }

  const ruleInputsFor = (rules: string[]): Record<string, unknown> | null => {
    const obj: Record<string, unknown> = {};
    for (const rn of rules) {
      const w = proofByUnit.get(rn)?.witness;
      if (!w) return null;
      obj[rn] = w;
    }
    return obj;
  };

  for (const flow of ast.flows) {
    out.push('');
    out.push('// ---------- flow ' + flow.name + ' ----------');
    const path = shortestPathToEnd(flow);
    if (path && path.length > 0 && path.every((e) => ruleInputsFor(e.requiresRules) !== null)) {
      out.push('test(' + q(flow.name + '：合法路徑從 ' + flow.start + ' 走到終點') + ', () => {');
      out.push('  let ctx = mod.create_' + flow.name + '();');
      for (const e of path) {
        const ri = e.requiresRules.length > 0 ? ', ' + q(ruleInputsFor(e.requiresRules)) : '';
        out.push('  {');
        out.push('    const r = mod.step_' + flow.name + '(ctx, ' + q(e.action) + ri + ');');
        out.push('    assert.equal(r.ok, true, JSON.stringify(r));');
        out.push('    ctx = r.ctx;');
        out.push('  }');
      }
      const lastState = (path[path.length - 1] as EdgeDecl).to;
      out.push('  assert.equal(ctx.state, ' + q(lastState) + ');');
      out.push('});');
    }

    out.push('');
    out.push('test(' + q(flow.name + '：非法動作被拒') + ', () => {');
    out.push('  const ctx = mod.create_' + flow.name + '();');
    out.push("  const r = mod.step_" + flow.name + "(ctx, '__illegal_action__');");
    out.push("  assert.deepEqual(r, { ok: false, error: 'illegal_transition' });");
    out.push('});');

    for (const rg of flow.requireGates) {
      const targetEdge = flow.edges.find((e) => e.effects.includes(rg.effect) && !e.passes.includes(rg.gate));
      if (!targetEdge) continue;
      const riObj = targetEdge.requiresRules.length > 0 ? ruleInputsFor(targetEdge.requiresRules) : {};
      if (riObj === null) continue;
      const riArg = targetEdge.requiresRules.length > 0 ? ', ' + q(riObj) : '';
      const otherGates = [...new Set(flow.requireGates.filter((x) => x.effect === rg.effect && x.gate !== rg.gate).map((x) => x.gate))];
      out.push('');
      out.push('test(' + q(flow.name + '：未過閘門 ' + rg.gate + ' 不得觸發 ' + rg.effect) + ', () => {');
      out.push('  const forged = { ...mod.create_' + flow.name + '(), state: ' + q(targetEdge.from) + ', passedGates: ' + q(otherGates) + ' };');
      out.push('  const r = mod.step_' + flow.name + '(forged, ' + q(targetEdge.action) + riArg + ');');
      out.push('  assert.equal(r.ok, false);');
      out.push('  assert.equal(r.error, ' + q('gate_missing:' + rg.gate) + ');');
      out.push('});');
    }

    for (const rr of flow.requireRules) {
      const targetEdge = flow.edges.find((e) => e.effects.includes(rr.effect) && !e.requiresRules.includes(rr.rule));
      if (!targetEdge) continue;
      const riObj = targetEdge.requiresRules.length > 0 ? ruleInputsFor(targetEdge.requiresRules) : {};
      if (riObj === null) continue;
      const riArg = targetEdge.requiresRules.length > 0 ? ', ' + q(riObj) : '';
      const allGates = [...new Set(flow.requireGates.filter((x) => x.effect === rr.effect).map((x) => x.gate))];
      const otherRules = [...new Set(flow.requireRules.filter((x) => x.effect === rr.effect && x.rule !== rr.rule).map((x) => x.rule))];
      out.push('');
      out.push('test(' + q(flow.name + '：未過規則 ' + rr.rule + ' 不得觸發 ' + rr.effect) + ', () => {');
      out.push(
        '  const forged = { ...mod.create_' +
          flow.name +
          '(), state: ' +
          q(targetEdge.from) +
          ', passedGates: ' +
          q(allGates) +
          ', passedRules: ' +
          q(otherRules) +
          ' };',
      );
      out.push('  const r = mod.step_' + flow.name + '(forged, ' + q(targetEdge.action) + riArg + ');');
      out.push('  assert.equal(r.ok, false);');
      out.push('  assert.equal(r.error, ' + q('rule_missing:' + rr.rule) + ');');
      out.push('});');
    }
  }

  out.push('');
  return out.join('\n');
}
