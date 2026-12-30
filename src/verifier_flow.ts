/**
 * State-machine verifier (graph theory / model checking, millisecond-scale):
 *  - Reachability: any state unreachable from start -> E_UNREACHABLE_STATE
 *  - No dead ends: reachable state that can never reach ends -> E_DEAD_END_STATE
 *  - No unbounded loops: cycle remaining after removing edges with max_loops -> E_UNBOUNDED_LOOP (with cycle path)
 *  - Gate safety: effect protected by require_gate triggered along a path bypassing the gate -> E_GATE_BYPASS (with bypass path)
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

  // 1. Reachability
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
          'State ' + s + ' is unreachable from start (' + flow.start + ')',
          'Add an edge leading to it, or remove this orphan state',
          'error',
          { state: s },
        ),
      );
    }
  }

  // 2. No dead ends: reverse-propagate states that can reach ends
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
          'State ' + s + ' is reachable, but can never reach any end state in ends',
          'Add an edge leading toward ends, or include it in (ends ...)',
          'error',
          { state: s },
        ),
      );
    }
  }

  // 3. Unbounded loops: consider only edges without max_loops or uses_budget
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
              'Unbounded cycle detected: ' + cycle.join(' -> '),
              'Add (max_loops N) or (uses_budget name) to at least one edge in the cycle',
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

  // 4. Gate and rule safety: starting from start (and after any edge that clears the gate/rule), avoid satisfying edges and check whether the effect can still be triggered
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
          'Effect ' + rg.effect + ' can be triggered without passing gate ' + rg.gate + ': ' + found.path.join(' -> '),
          'Ensure every path to this effect passes through an edge with (passes ' + rg.gate + ')',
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
          'Effect ' + rr.effect + ' can be triggered without passing rule ' + rr.rule + ': ' + found.path.join(' -> '),
          'Ensure every path to this effect passes through an edge with (requires_rule ' + rr.rule + ')',
          'error',
          { effect: rr.effect, missing_rule: rr.rule, bypass_path: found.path, via_action: found.edge.action },
        ),
      );
    }
  }
}
