/**
 * Human-readable acceptance spec generator (zero-LLM, deterministic AST + Z3 proof translation).
 * Lets non-engineers and reviewers verify business rules, boundary cases, and flow safety invariants without reading S-expressions.
 */

import { emitMermaid } from './emitter_ts.ts';
import type { CompileResult } from './pipeline.ts';
import type { Expr, FlowDecl, ProgramAst, RType, RequireClause, RuleDecl, RuleProof, TransformDecl } from './types.ts';

function escCell(s: string): string {
  return s.replaceAll('|', '\\|').replaceAll('\n', ' ');
}

function formatRType(ty: RType): string {
  switch (ty.kind) {
    case 'int':
      if (ty.min <= Number.MIN_SAFE_INTEGER / 2 && ty.max >= Number.MAX_SAFE_INTEGER / 2) return 'int';
      return 'int (' + ty.min + ' .. ' + ty.max + ')';
    case 'decimal':
      return 'decimal (' + ty.min / 10 ** ty.scale + ' .. ' + ty.max / 10 ** ty.scale + ', scale ' + ty.scale + ')';
    case 'str':
      return 'str (length ' + ty.min + ' .. ' + ty.max + ')';
    case 'bool':
      return 'bool (true / false)';
    case 'date':
      return 'date (YYYY-MM-DD)';
    case 'enum':
      return (ty.name ? ty.name + ': ' : '') + 'enum (' + ty.values.join(' / ') + ')';
    case 'strlit':
      return 'string ' + JSON.stringify(ty.value);
    case 'declit':
      return 'decimal ' + ty.raw;
  }
}

function formatExpr(e: Expr, wrapComplex = false): string {
  const wrap = (s: string): string => (wrapComplex ? '(' + s + ')' : s);
  switch (e.kind) {
    case 'int':
      return String(e.value);
    case 'dec':
      return e.raw;
    case 'str':
      return JSON.stringify(e.value);
    case 'bool':
      return e.value ? 'true' : 'false';
    case 'var':
      return e.name;
    case 'call': {
      switch (e.op) {
        case '=':
          return wrap(formatExpr(e.args[0] as Expr) + ' = ' + formatExpr(e.args[1] as Expr));
        case '!=':
          return wrap(formatExpr(e.args[0] as Expr) + ' ≠ ' + formatExpr(e.args[1] as Expr));
        case '<':
          return wrap(formatExpr(e.args[0] as Expr) + ' < ' + formatExpr(e.args[1] as Expr));
        case '<=':
          return wrap(formatExpr(e.args[0] as Expr) + ' ≤ ' + formatExpr(e.args[1] as Expr));
        case '>':
          return wrap(formatExpr(e.args[0] as Expr) + ' > ' + formatExpr(e.args[1] as Expr));
        case '>=':
          return wrap(formatExpr(e.args[0] as Expr) + ' ≥ ' + formatExpr(e.args[1] as Expr));
        case '+':
        case '-':
          return wrap(formatExpr(e.args[0] as Expr, true) + ' ' + e.op + ' ' + formatExpr(e.args[1] as Expr, true));
        case 'and':
          return wrap(e.args.map((a) => formatExpr(a, true)).join(' AND '));
        case 'or':
          return wrap(e.args.map((a) => formatExpr(a, true)).join(' OR '));
        case 'not':
          return 'NOT ' + formatExpr(e.args[0] as Expr, true);
        case 'implies':
          return wrap('if ' + formatExpr(e.args[0] as Expr, true) + ' then ' + formatExpr(e.args[1] as Expr, true));
        case 'if':
          return wrap(
            'if ' +
              formatExpr(e.args[0] as Expr) +
              ' then ' +
              formatExpr(e.args[1] as Expr) +
              ' else ' +
              formatExpr(e.args[2] as Expr),
          );
        case 'len':
          return 'len(' + formatExpr(e.args[0] as Expr) + ')';
        case 'trim':
          return 'trim(' + formatExpr(e.args[0] as Expr) + ')';
        case 'upper':
          return 'upper(' + formatExpr(e.args[0] as Expr) + ')';
        case 'lower':
          return 'lower(' + formatExpr(e.args[0] as Expr) + ')';
        case 'date': {
          const arg = e.args[0] as Expr;
          return arg.kind === 'str' ? arg.value : 'date(' + formatExpr(arg) + ')';
        }
        case 'date_diff':
          return 'date_diff(' + formatExpr(e.args[0] as Expr) + ', ' + formatExpr(e.args[1] as Expr) + ')';
        case 'in':
          return wrap(formatExpr(e.args[0] as Expr) + ' in {' + e.args.slice(1).map((x) => formatExpr(x)).join(', ') + '}');
        case 'min':
          return 'min(' + formatExpr(e.args[0] as Expr) + ', ' + formatExpr(e.args[1] as Expr) + ')';
        case 'max':
          return 'max(' + formatExpr(e.args[0] as Expr) + ', ' + formatExpr(e.args[1] as Expr) + ')';
        case 'abs':
          return 'abs(' + formatExpr(e.args[0] as Expr) + ')';
      }
    }
  }
  return '';
}

function formatInputs(vals: Record<string, unknown> | undefined): string {
  if (!vals) return '(none)';
  const keys = Object.keys(vals).sort((a, b) => a.localeCompare(b));
  if (keys.length === 0) return '(no inputs)';
  return keys.map((k) => '`' + escCell(k + '=' + JSON.stringify(vals[k])) + '`').join(', ');
}

function formatProperty(p: string): string {
  if (p === 'all_requires_satisfiable') return 'All require conditions are jointly satisfiable (no contradiction)';
  if (p === 'no_dead_requires') return 'No dead or redundant requires (each clause independently guards an invalid case)';
  if (p.startsWith('output_within_bounds:')) {
    const field = p.slice('output_within_bounds:'.length);
    return 'Output field `' + field + '` is mathematically proven to stay within its declared bounds';
  }
  return p;
}

function emitUnitSection(
  name: string,
  kindLabel: string,
  inputs: { name: string; ty: RType }[],
  requires: RequireClause[],
  outputs: { name: string; ty: RType }[],
  emits: { field: string; expr: Expr }[],
  proof: RuleProof | undefined,
  out: string[],
): void {
  out.push('### ' + kindLabel + ' `' + name + '`');
  out.push('');
  out.push('**Input Fields**');
  out.push('');
  if (inputs.length === 0) {
    out.push('- (no input fields)');
  } else {
    out.push('| Field | Type & Valid Range |');
    out.push('| --- | --- |');
    for (const f of inputs) {
      out.push('| `' + escCell(f.name) + '` | ' + escCell(formatRType(f.ty)) + ' |');
    }
  }
  out.push('');

  out.push('**Required Business Rules**');
  out.push('');
  if (requires.length === 0) {
    out.push('- (no additional preconditions)');
  } else {
    for (const req of requires) {
      out.push('- ' + formatExpr(req.expr) + ' (on violation: `' + req.code + '`)');
    }
  }
  out.push('');

  if (outputs.length > 0) {
    const emitByField = new Map(emits.map((e) => [e.field, e.expr]));
    out.push('**Output Fields & Computation**');
    out.push('');
    out.push('| Output Field | Type & Valid Range | Formula / Logic |');
    out.push('| --- | --- | --- |');
    for (const f of outputs) {
      const emExpr = emitByField.get(f.name);
      const formula = emExpr ? formatExpr(emExpr) : '--';
      out.push('| `' + escCell(f.name) + '` | ' + escCell(formatRType(f.ty)) + ' | ' + escCell(formula) + ' |');
    }
    out.push('');
  }

  if (proof) {
    if (proof.proven_properties.length > 0) {
      out.push('**Formal Proof Results (Z3)**');
      out.push('');
      for (const prop of proof.proven_properties) {
        out.push('- ✅ ' + formatProperty(prop));
      }
      out.push('');
    }
    const hasRows = proof.witness !== undefined || requires.some((r) => proof.require_counterexamples[r.code] !== undefined);
    if (hasRows) {
      out.push('**Z3 Example Acceptance Table**');
      out.push('');
      out.push('| Scenario | Expected Result | Concrete Input Example |');
      out.push('| --- | --- | --- |');
      if (proof.witness !== undefined) {
        out.push('| Valid case (satisfies all rules) | ✅ Pass | ' + formatInputs(proof.witness) + ' |');
      }
      for (const req of requires) {
        const cex = proof.require_counterexamples[req.code];
        if (cex !== undefined) {
          out.push('| Violates `' + escCell(req.code) + '` | ❌ Reject (`' + escCell(req.code) + '`) | ' + formatInputs(cex) + ' |');
        }
      }
      out.push('');
    }
  }
}

function emitFlowSection(flow: FlowDecl, out: string[]): void {
  out.push('### Flow `' + flow.name + '`');
  out.push('');
  out.push('- **Start state**: `' + flow.start + '`');
  out.push('- **End states**: ' + flow.ends.map((s) => '`' + s + '`').join(', '));
  out.push('- **Declared effects**: ' + (flow.effects.length > 0 ? flow.effects.map((e) => '`' + e + '`').join(', ') : '(none)'));
  out.push('- **Human / safety gates**: ' + (flow.gates.length > 0 ? flow.gates.map((g) => '`' + g + '`').join(', ') : '(none)'));
  if (flow.budgets.length > 0) {
    out.push('- **Shared loop budgets**: ' + flow.budgets.map((b) => '`' + b.name + '` (max ' + b.limit + ')').join(', '));
  }
  out.push('');

  out.push('**Safety Invariants (Static Graph Proof)**');
  out.push('');
  out.push('- ✅ All states are reachable from start with no dead-end or orphan states, and every cycle is bounded.');
  const gatesByEffect = new Map<string, string[]>();
  for (const rg of flow.requireGates) {
    const arr = gatesByEffect.get(rg.effect) ?? [];
    arr.push(rg.gate);
    gatesByEffect.set(rg.effect, arr);
  }
  const rulesByEffect = new Map<string, string[]>();
  for (const rr of flow.requireRules) {
    const arr = rulesByEffect.get(rr.effect) ?? [];
    arr.push(rr.rule);
    rulesByEffect.set(rr.effect, arr);
  }
  const guardedEffects = [...new Set([...gatesByEffect.keys(), ...rulesByEffect.keys()])];
  for (const eff of guardedEffects) {
    const parts: string[] = [];
    const gs = gatesByEffect.get(eff);
    const rs = rulesByEffect.get(eff);
    if (gs && gs.length > 0) parts.push('gates ' + gs.map((g) => '`' + g + '`').join(', '));
    if (rs && rs.length > 0) parts.push('rules ' + rs.map((r) => '`' + r + '`').join(', '));
    out.push('- 🛡️ Every execution path triggering effect `' + eff + '` must pass: ' + parts.join(' and ') + '.');
  }
  out.push('');

  out.push('**State Transitions**');
  out.push('');
  out.push('| From | Action | To | Rules | Passes Gates | Effects | Loop / Clear |');
  out.push('| --- | --- | --- | --- | --- | --- | --- |');
  for (const e of flow.edges) {
    const rules = e.requiresRules.length > 0 ? e.requiresRules.map((r) => '`' + escCell(r) + '`').join(', ') : '--';
    const passes = e.passes.length > 0 ? e.passes.map((g) => '`' + escCell(g) + '`').join(', ') : '--';
    const effects = e.effects.length > 0 ? e.effects.map((x) => '`' + escCell(x) + '`').join(', ') : '--';
    const maxParts: string[] = [];
    if (e.maxLoops !== null) maxParts.push('max ' + String(e.maxLoops));
    if (e.usesBudgets.length > 0) maxParts.push('budget ' + e.usesBudgets.map((b) => '`' + escCell(b) + '`').join(', '));
    if (e.clearsGates.length > 0) maxParts.push('clears gates ' + e.clearsGates.map((g) => '`' + escCell(g) + '`').join(', '));
    if (e.clearsRules.length > 0) maxParts.push('clears rules ' + e.clearsRules.map((r) => '`' + escCell(r) + '`').join(', '));
    const maxL = maxParts.length > 0 ? maxParts.join('; ') : '--';
    out.push(
      '| `' +
        escCell(e.from) +
        '` | `' +
        escCell(e.action) +
        '` | `' +
        escCell(e.to) +
        '` | ' +
        rules +
        ' | ' +
        passes +
        ' | ' +
        effects +
        ' | ' +
        maxL +
        ' |',
    );
  }
  out.push('');

  const singleAst: ProgramAst = { module: null, types: [], rules: [], transforms: [], flows: [flow] };
  const mmd = emitMermaid(singleAst).trim();
  if (mmd) {
    out.push('```mermaid');
    out.push(mmd);
    out.push('```');
    out.push('');
  }
}

export function emitExplain(res: CompileResult, sourceName: string): string {
  const ast = res.ast;
  const title = ast.module ? ast.module : sourceName;
  const out: string[] = [];
  const proofMap = new Map<string, RuleProof>(res.proofs.map((p) => [p.unit, p]));

  out.push('# Acceptance Specification: ' + title);
  out.push('');
  const z3Badge = res.summary.z3 === 'ok' ? '✅ Verified with Z3 (including auto-generated example table)' : '⚪ Static and graph checks passed (pass `--z3` to generate example acceptance table)';
  out.push('- **Source**: `' + sourceName + '`' + (ast.module ? ' (module `' + ast.module + '`)' : ''));
  out.push(
    '- **Units**: ' +
      ast.rules.length +
      ' rule(s), ' +
      ast.transforms.length +
      ' transform(s), ' +
      ast.flows.length +
      ' flow(s)',
  );
  out.push('- **Verification status**: ' + z3Badge);
  out.push('');

  if (ast.types.length > 0) {
    out.push('## 1. Shared Types & Domains');
    out.push('');
    out.push('| Type | Definition & Valid Range |');
    out.push('| --- | --- |');
    for (const t of ast.types) {
      let desc = '';
      if (t.ref.kind === 'named') {
        desc = 'alias -> `' + t.ref.name + '`';
      } else {
        const s = t.ref.spec;
        switch (s.kind) {
          case 'int':
            desc = formatRType({ kind: 'int', min: s.min, max: s.max });
            break;
          case 'decimal':
            desc = 'decimal (' + s.minRaw + ' .. ' + s.maxRaw + ', scale ' + s.scale + ')';
            break;
          case 'str':
            desc = formatRType({ kind: 'str', min: s.min, max: s.max });
            break;
          case 'bool':
            desc = formatRType({ kind: 'bool' });
            break;
          case 'date':
            desc = formatRType({ kind: 'date' });
            break;
          case 'enum':
            desc = 'enum (' + s.values.join(' / ') + ')';
            break;
        }
      }
      out.push('| `' + escCell(t.name) + '` | ' + escCell(desc) + ' |');
    }
    out.push('');
  }

  let secIdx = ast.types.length > 0 ? 2 : 1;
  if (ast.rules.length > 0 || ast.transforms.length > 0) {
    out.push('## ' + secIdx + '. Business Rules & Transforms');
    out.push('');
    secIdx++;
    for (const r of ast.rules as RuleDecl[]) {
      emitUnitSection(r.name, 'Rule', r.resolved ?? [], r.requires, [], [], proofMap.get(r.name), out);
    }
    for (const tr of ast.transforms as TransformDecl[]) {
      emitUnitSection(
        tr.name,
        'Transform',
        tr.resolvedInputs ?? [],
        tr.requires,
        tr.resolvedOutputs ?? [],
        tr.emits,
        proofMap.get(tr.name),
        out,
      );
    }
  }

  if (ast.flows.length > 0) {
    out.push('## ' + secIdx + '. State Flows & Safety Guarantees');
    out.push('');
    for (const f of ast.flows) {
      emitFlowSection(f, out);
    }
  }

  return out.join('\n').trimEnd() + '\n';
}
