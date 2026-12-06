/**
 * 狀態機驗證器（圖論 / 模型檢查，毫秒級）：
 *  - 可達性：任何從 start 到不了的狀態 → E_UNREACHABLE_STATE
 *  - 無死胡同：可達但永遠走不到 ends 的狀態 → E_DEAD_END_STATE
 *  - 無窮迴圈：拿掉有 max_loops 的邊後仍有環 → E_UNBOUNDED_LOOP（附循環路徑）
 *  - 閘門安全性：require_gate 的副作用若有一條不經閘門的路徑可觸發 → E_GATE_BYPASS（附繞過路徑）
 */

import { diag } from './diag.ts';
import type { Diagnostic, EdgeDecl, FlowDecl, ProgramAst } from './types.ts';

export function verifyFlows(ast: ProgramAst): Diagnostic[] {
  const diags: Diagnostic[] = [];
  for (const flow of ast.flows) verifyFlow(flow, diags);
  return diags;
}

function verifyFlow(flow: FlowDecl, diags: Diagnostic[]): void {
  const unit = flow.name;
  const out = new Map<string, EdgeDecl[]>();
  for (const s of flow.states) out.set(s, []);
  for (const e of flow.edges) (out.get(e.from) as EdgeDecl[]).push(e);

  // 1. 可達性
  const reach = new Set<string>([flow.start]);
  const queue = [flow.start];
  while (queue.length > 0) {
    const s = queue.shift() as string;
    for (const e of out.get(s) as EdgeDecl[]) {
      if (!reach.has(e.to)) {
        reach.add(e.to);
        queue.push(e.to);
      }
    }
  }
  for (const s of flow.states) {
    if (!reach.has(s)) {
      diags.push(
        diag(
          'E_UNREACHABLE_STATE',
          unit,
          flow.stateSpans[s] ?? flow.span,
          '狀態 ' + s + ' 從 start (' + flow.start + ') 永遠走不到',
          '補上通往它的 edge，或刪除這個孤兒狀態',
          'error',
          { state: s },
        ),
      );
    }
  }

  // 2. 無死胡同：反向傳播「能走到 ends」
  const canEnd = new Set<string>(flow.ends);
  let changed = true;
  while (changed) {
    changed = false;
    for (const e of flow.edges) {
      if (canEnd.has(e.to) && !canEnd.has(e.from)) {
        canEnd.add(e.from);
        changed = true;
      }
    }
  }
  for (const s of flow.states) {
    if (reach.has(s) && !canEnd.has(s)) {
      diags.push(
        diag(
          'E_DEAD_END_STATE',
          unit,
          flow.stateSpans[s] ?? flow.span,
          '狀態 ' + s + ' 可以走到，但之後永遠無法抵達任何 ends 狀態',
          '補上通往 ends 的 edge，或把它加進 (ends ...)',
          'error',
          { state: s },
        ),
      );
    }
  }

  // 3. 無窮迴圈：只看沒有 max_loops 的邊
  const color = new Map<string, number>(flow.states.map((s) => [s, 0]));
  const stack: string[] = [];
  const seenCycles = new Set<string>();
  const dfs = (s: string): void => {
    color.set(s, 1);
    stack.push(s);
    for (const e of out.get(s) as EdgeDecl[]) {
      if (e.maxLoops !== null || e.usesBudgets.length > 0) continue;
      const c = color.get(e.to);
      if (c === 1) {
        const at = stack.indexOf(e.to);
        const cycle = [...stack.slice(at), e.to];
        const key = [...cycle.slice(0, -1)].sort().join('|');
        if (!seenCycles.has(key)) {
          seenCycles.add(key);
          diags.push(
            diag(
              'E_UNBOUNDED_LOOP',
              unit,
              e.span,
              '存在沒有上限的循環：' + cycle.join(' -> '),
              '在循環中至少一條邊加上 (max_loops N) 或 (uses_budget 名稱)',
              'error',
              { cycle },
            ),
          );
        }
      } else if (c === 0) {
        dfs(e.to);
      }
    }
    stack.pop();
    color.set(s, 2);
  };
  for (const s of flow.states) if (color.get(s) === 0) dfs(s);

  // 4. 閘門與規則安全性：從 start（以及所有清除該閘門/規則的邊之後）禁走任何滿足條件的邊，看能不能觸發副作用
  const findBypassFrom = (startState: string, effect: string, satisfied: (e: EdgeDecl) => boolean): { path: string[]; edge: EdgeDecl } | null => {
    const parent = new Map<string, string | null>([[startState, null]]);
    const q = [startState];
    const pathTo = (s: string): string[] => {
      const path: string[] = [];
      let cur: string | null = s;
      while (cur !== null) {
        path.push(cur);
        cur = parent.get(cur) ?? null;
      }
      return path.reverse();
    };
    while (q.length > 0) {
      const s = q.shift() as string;
      for (const e of out.get(s) as EdgeDecl[]) {
        if (satisfied(e)) continue;
        if (e.effects.includes(effect)) return { path: [...pathTo(s), e.to], edge: e };
        if (!parent.has(e.to)) {
          parent.set(e.to, s);
          q.push(e.to);
        }
      }
    }
    return null;
  };

  for (const rg of flow.requireGates) {
    let found = findBypassFrom(flow.start, rg.effect, (e) => e.passes.includes(rg.gate));
    if (!found) {
      for (const ce of flow.edges) {
        if (!reach.has(ce.from) || !ce.clearsGates.includes(rg.gate)) continue;
        if (ce.effects.includes(rg.effect) && !ce.passes.includes(rg.gate)) {
          found = { path: [ce.from, ce.to], edge: ce };
          break;
        }
        const sub = findBypassFrom(ce.to, rg.effect, (e) => e.passes.includes(rg.gate));
        if (sub) {
          found = { path: [ce.from, ...sub.path], edge: sub.edge };
          break;
        }
      }
    }
    if (found) {
      diags.push(
        diag(
          'E_GATE_BYPASS',
          unit,
          found.edge.span,
          '副作用 ' + rg.effect + ' 可以不經過閘門 ' + rg.gate + ' 就被觸發：' + found.path.join(' -> '),
          '讓通往這個副作用的所有路徑都經過帶有 (passes ' + rg.gate + ') 的 edge',
          'error',
          { effect: rg.effect, missing_gate: rg.gate, bypass_path: found.path, via_action: found.edge.action },
        ),
      );
    }
  }

  for (const rr of flow.requireRules) {
    let found = findBypassFrom(flow.start, rr.effect, (e) => e.requiresRules.includes(rr.rule));
    if (!found) {
      for (const ce of flow.edges) {
        if (!reach.has(ce.from) || !ce.clearsRules.includes(rr.rule)) continue;
        if (ce.effects.includes(rr.effect) && !ce.requiresRules.includes(rr.rule)) {
          found = { path: [ce.from, ce.to], edge: ce };
          break;
        }
        const sub = findBypassFrom(ce.to, rr.effect, (e) => e.requiresRules.includes(rr.rule));
        if (sub) {
          found = { path: [ce.from, ...sub.path], edge: sub.edge };
          break;
        }
      }
    }
    if (found) {
      diags.push(
        diag(
          'E_RULE_BYPASS',
          unit,
          found.edge.span,
          '副作用 ' + rr.effect + ' 可以不經過規則 ' + rr.rule + ' 檢核就被觸發：' + found.path.join(' -> '),
          '讓通往這個副作用的所有路徑都經過帶有 (requires_rule ' + rr.rule + ') 的 edge',
          'error',
          { effect: rr.effect, missing_rule: rr.rule, bypass_path: found.path, via_action: found.edge.action },
        ),
      );
    }
  }
}
