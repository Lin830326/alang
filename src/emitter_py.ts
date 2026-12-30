/**
 * Python 3.12 emitter: compiles verified programs into zero-dependency pure Python.
 * Strictly forbids implicit casts: checks int using `type(v) is int` (prevents bool from being treated as 0/1).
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

/** Sanitize single-line comment text by replacing control chars and Unicode line separators (EMIT-2 defense-in-depth). */
function sanitizeCommentText(s: string): string {
  return s.replace(/[\x00-\x1f\x7f\u2028\u2029]/g, ' ');
}

function pyExpr(e: Expr): string {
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
      return e.value ? 'True' : 'False';
    case 'var':
      return e.ty?.kind === 'decimal' ? '_dec_' + e.name : '_in_' + e.name;
    case 'call': {
      const a = e.args.map(pyExpr);
      switch (e.op) {
        case '=':
          return '(' + a[0] + ' == ' + a[1] + ')';
        case '!=':
          return '(' + a[0] + ' != ' + a[1] + ')';
        case '<':
        case '<=':
        case '>':
        case '>=':
        case '+':
        case '-':
          return '(' + a[0] + ' ' + e.op + ' ' + a[1] + ')';
        case 'len':
          return 'len(' + a[0] + ')';
        case 'trim':
          return '(' + a[0] + '.strip(_WHITE_SPACE))';
        case 'upper':
          return '(' + a[0] + '.translate(_UPPER))';
        case 'lower':
          return '(' + a[0] + '.translate(_LOWER))';
        case 'if':
          return '(' + a[1] + ' if ' + a[0] + ' else ' + a[2] + ')';
        case 'and':
          return '(' + a.join(' and ') + ')';
        case 'or':
          return '(' + a.join(' or ') + ')';
        case 'not':
          return '(not ' + a[0] + ')';
        case 'implies':
          return '((not ' + a[0] + ') or ' + a[1] + ')';
        case 'date':
          return a[0] as string;
        case 'date_diff':
          return '_date_diff(' + a[0] + ', ' + a[1] + ')';
        case 'in': {
          const target = a[0] as string;
          const checks = a.slice(1).map((v) => '(' + target + ' == ' + v + ')');
          return checks.length === 1 ? (checks[0] as string) : '(' + checks.join(' or ') + ')';
        }
        case 'min':
          return 'min(' + a[0] + ', ' + a[1] + ')';
        case 'max':
          return 'max(' + a[0] + ', ' + a[1] + ')';
        case 'abs':
          return 'abs(' + a[0] + ')';
      }
    }
  }
  throw new Error('unreachable');
}

function pyType(ty: RType): string {
  switch (ty.kind) {
    case 'int':
      return 'int';
    case 'decimal':
    case 'declit':
      return 'float';
    case 'str':
    case 'date':
    case 'enum':
    case 'strlit':
      return 'str';
    case 'bool':
      return 'bool';
  }
}

function pyTypeChecks(varExpr: string, name: string, ty: RType, errPrefix = '', captureDec = false): string[] {
  const push = (reason: string): string => 'errors.append(' + q(errPrefix + name + ':' + reason) + ')';
  switch (ty.kind) {
    case 'int':
      return [
        'if type(' + varExpr + ') is not int:',
        '    ' + push('not_integer'),
        'elif ' + varExpr + ' < ' + ty.min + ' or ' + varExpr + ' > ' + ty.max + ':',
        '    ' + push('out_of_range'),
      ];
    case 'decimal': {
      const okVar = (errPrefix ? '_out_ok_' : '_ok_') + name;
      const valVar = (errPrefix ? '_out_val_' : '_val_') + name;
      const lines = [
        okVar + ', ' + valVar + ' = _to_decimal(' + varExpr + ', ' + ty.scale + ')',
        'if not ' + okVar + ':',
        '    errors.append(' + q(errPrefix + name + ':') + ' + str(' + valVar + '))',
        'elif int(' + valVar + ') < ' + ty.min + ' or int(' + valVar + ') > ' + ty.max + ':',
        '    ' + push('out_of_range'),
      ];
      if (captureDec) {
        lines.push('else:');
        lines.push('    _dec_' + name + ' = int(' + valVar + ')');
      }
      return lines;
    }
    case 'str':
      return [
        'if type(' + varExpr + ') is not str:',
        '    ' + push('not_string'),
        'elif len(' + varExpr + ') < ' + ty.min + ' or len(' + varExpr + ') > ' + ty.max + ':',
        '    ' + push('bad_length'),
      ];
    case 'bool':
      return ['if type(' + varExpr + ') is not bool:', '    ' + push('not_boolean')];
    case 'date':
      return ['if not _is_iso_date(' + varExpr + '):', '    ' + push('bad_date')];
    case 'enum': {
      const tuple = '(' + ty.values.map(q).join(', ') + (ty.values.length === 1 ? ',' : '') + ')';
      return ['if type(' + varExpr + ') is not str or ' + varExpr + ' not in ' + tuple + ':', '    ' + push('not_in_enum')];
    }
    case 'strlit':
    case 'declit':
      return [];
  }
}

function emitPyDataclass(className: string, fields: { name: string; ty: RType }[], out: string[]): void {
  out.push('@dataclass(frozen=True)');
  out.push('class ' + className + ':');
  if (fields.length === 0) {
    out.push('    pass');
  } else {
    for (const { name, ty } of fields) out.push('    ' + name + ': ' + pyType(ty));
  }
  out.push('');
}

function emitPyRule(rule: RuleDecl, out: string[]): void {
  const P = pascal(rule.name);
  const inputs = rule.resolved ?? [];
  out.push('');
  out.push('# ---------- rule ' + sanitizeCommentText(rule.name) + ' ----------');
  emitPyDataclass(P + 'Input', inputs, out);
  out.push('def check_' + rule.name + '(data: ' + P + 'Input | dict[str, Any]) -> dict[str, Any]:');
  out.push('    errors: list[str] = []');
  for (const { name } of inputs) out.push('    _in_' + name + ' = _get(data, ' + q(name) + ')');
  for (const { name, ty } of inputs) {
    if (ty.kind === 'decimal') out.push('    _dec_' + name + ' = 0');
  }
  for (const { name, ty } of inputs) for (const line of pyTypeChecks('_in_' + name, name, ty, '', true)) out.push('    ' + line);
  out.push('    if errors:');
  out.push('        return {"ok": False, "errors": errors}');
  for (const req of rule.requires) {
    out.push('    if not ' + pyExpr(req.expr) + ':');
    out.push('        errors.append(' + q(req.code) + ')');
  }
  out.push('    return {"ok": True} if not errors else {"ok": False, "errors": errors}');
}

function emitPyTransform(tr: TransformDecl, out: string[]): void {
  const P = pascal(tr.name);
  const inputs = tr.resolvedInputs ?? [];
  const outputs = tr.resolvedOutputs ?? [];
  out.push('');
  out.push('# ---------- transform ' + sanitizeCommentText(tr.name) + ' ----------');
  emitPyDataclass(P + 'Input', inputs, out);
  emitPyDataclass(P + 'Output', outputs, out);
  out.push('def transform_' + tr.name + '(data: ' + P + 'Input | dict[str, Any]) -> dict[str, Any]:');
  out.push('    errors: list[str] = []');
  for (const { name } of inputs) out.push('    _in_' + name + ' = _get(data, ' + q(name) + ')');
  for (const { name, ty } of inputs) {
    if (ty.kind === 'decimal') out.push('    _dec_' + name + ' = 0');
  }
  for (const { name, ty } of inputs) for (const line of pyTypeChecks('_in_' + name, name, ty, '', true)) out.push('    ' + line);
  out.push('    if errors:');
  out.push('        return {"ok": False, "errors": errors}');
  for (const req of tr.requires) {
    out.push('    if not ' + pyExpr(req.expr) + ':');
    out.push('        errors.append(' + q(req.code) + ')');
  }
  out.push('    if errors:');
  out.push('        return {"ok": False, "errors": errors}');
  const outTypes = new Map(outputs.map((o) => [o.name, o.ty]));
  out.push('    value: dict[str, Any] = {');
  for (const em of tr.emits) {
    const oTy = outTypes.get(em.field);
    const body = oTy?.kind === 'decimal' ? '_from_decimal(' + pyExpr(em.expr) + ', ' + oTy.scale + ')' : pyExpr(em.expr);
    out.push('        ' + q(em.field) + ': ' + body + ',');
  }
  out.push('    }');
  for (const { name, ty } of outputs) {
    for (const line of pyTypeChecks('value[' + q(name) + ']', name, ty, 'output:')) out.push('    ' + line);
  }
  out.push('    return {"ok": True, "value": value} if not errors else {"ok": False, "errors": errors}');
}

function emitPyFlow(flow: FlowDecl, ast: ProgramAst, out: string[]): void {
  const P = pascal(flow.name);
  const U = flow.name.toUpperCase();
  const fnByRule = new Map<string, string>();
  for (const r of ast.rules) fnByRule.set(r.name, 'check_' + r.name);
  for (const t of ast.transforms) fnByRule.set(t.name, 'transform_' + t.name);
  const usedRules = [...new Set([...flow.edges.flatMap((e) => e.requiresRules), ...flow.requireRules.map((rr) => rr.rule)])];

  out.push('');
  out.push('# ---------- flow ' + sanitizeCommentText(flow.name) + ' ----------');
  out.push('@dataclass(frozen=True)');
  out.push('class ' + P + 'Context:');
  out.push('    state: str');
  out.push('    passed_gates: list[str] = field(default_factory=list)');
  out.push('    passed_rules: list[str] = field(default_factory=list)');
  out.push('    loop_counts: dict[str, int] = field(default_factory=dict)');
  out.push('    history: list[dict[str, Any]] = field(default_factory=list)');
  out.push('');

  out.push('_' + U + '_EDGES: list[dict[str, Any]] = [');
  for (const e of flow.edges as EdgeDecl[]) {
    const head = JSON.stringify({
      from: e.from,
      to: e.to,
      action: e.action,
      passes: e.passes,
      clears_gates: e.clearsGates,
      clears_rules: e.clearsRules,
      effects: e.effects,
      requires_rules: e.requiresRules,
      uses_budgets: e.usesBudgets,
    }).slice(0, -1);
    out.push('    ' + head + ', "max_loops": ' + (e.maxLoops === null ? 'None' : e.maxLoops) + '},');
  }
  out.push(']');

  const budgetLimits: Record<string, number> = {};
  for (const b of flow.budgets) budgetLimits[b.name] = b.limit;
  out.push('_' + U + '_BUDGETS: dict[str, int] = ' + JSON.stringify(budgetLimits));

  const gatesByEffect: Record<string, string[]> = {};
  for (const rg of flow.requireGates) (gatesByEffect[rg.effect] ??= []).push(rg.gate);
  out.push('_' + U + '_EFFECT_GATES: dict[str, list[str]] = ' + JSON.stringify(gatesByEffect));

  const rulesByEffect: Record<string, string[]> = {};
  for (const rr of flow.requireRules) (rulesByEffect[rr.effect] ??= []).push(rr.rule);
  out.push('_' + U + '_EFFECT_RULES: dict[str, list[str]] = ' + JSON.stringify(rulesByEffect));

  out.push('_' + U + '_RULE_CHECKERS: dict[str, Any] = {');
  for (const rn of usedRules) {
    const fn = fnByRule.get(rn);
    if (fn) out.push('    ' + q(rn) + ': ' + fn + ',');
  }
  out.push('}');
  out.push('');
  out.push('def create_' + flow.name + '() -> ' + P + 'Context:');
  out.push('    return ' + P + 'Context(state=' + q(flow.start) + ')');
  out.push('');
  out.push('def step_' + flow.name + '(ctx: ' + P + 'Context, action: str, rule_inputs: dict[str, Any] | None = None) -> dict[str, Any]:');
  out.push('    edge = next((e for e in _' + U + '_EDGES if e["from"] == ctx.state and e["action"] == action), None)');
  out.push('    if edge is None:');
  out.push('        return {"ok": False, "error": "illegal_transition"}');
  out.push('    key = f\'{edge["from"]}->{edge["to"]}:{edge["action"]}\'');
  out.push('    used = ctx.loop_counts.get(key, 0)');
  out.push('    if edge["max_loops"] is not None and used >= edge["max_loops"]:');
  out.push('        return {"ok": False, "error": "loop_limit_exceeded"}');
  out.push('    for b in edge["uses_budgets"]:');
  out.push('        if ctx.loop_counts.get(f"budget:{b}", 0) >= _' + U + '_BUDGETS.get(b, 0):');
  out.push('            return {"ok": False, "error": "loop_limit_exceeded"}');
  out.push('    for rn in edge["requires_rules"]:');
  out.push('        fn = _' + U + '_RULE_CHECKERS.get(rn)');
  out.push('        raw = rule_inputs.get(rn) if isinstance(rule_inputs, dict) else None');
  out.push('        if fn is None or raw is None:');
  out.push('            return {"ok": False, "error": f"rule_failed:{rn}", "rule_errors": ["missing_rule_input"]}');
  out.push('        res = fn(raw)');
  out.push('        if not res.get("ok"):');
  out.push('            return {"ok": False, "error": f"rule_failed:{rn}", "rule_errors": res.get("errors", [])}');
  out.push('    cleared_gates = set(edge["clears_gates"])');
  out.push('    cleared_rules = set(edge["clears_rules"])');
  out.push('    gates = list(dict.fromkeys([*[g for g in ctx.passed_gates if g not in cleared_gates], *edge["passes"]]))');
  out.push('    rules = list(dict.fromkeys([*[r for r in ctx.passed_rules if r not in cleared_rules], *edge["requires_rules"]]))');
  out.push('    for effect in edge["effects"]:');
  out.push('        for gate in _' + U + '_EFFECT_GATES.get(effect, []):');
  out.push('            if gate not in gates:');
  out.push('                return {"ok": False, "error": f"gate_missing:{gate}"}');
  out.push('        for rn in _' + U + '_EFFECT_RULES.get(effect, []):');
  out.push('            if rn not in rules:');
  out.push('                return {"ok": False, "error": f"rule_missing:{rn}"}');
  out.push('    next_loops = {**ctx.loop_counts, key: used + 1}');
  out.push('    for b in edge["uses_budgets"]:');
  out.push('        next_loops[f"budget:{b}"] = ctx.loop_counts.get(f"budget:{b}", 0) + 1');
  out.push('    new_ctx = ' + P + 'Context(');
  out.push('        state=edge["to"],');
  out.push('        passed_gates=gates,');
  out.push('        passed_rules=rules,');
  out.push('        loop_counts=next_loops,');
  out.push('        history=[*ctx.history, {"from": edge["from"], "to": edge["to"], "action": edge["action"], "effects": list(edge["effects"])}],');
  out.push('    )');
  out.push('    return {"ok": True, "ctx": new_ctx, "effects": list(edge["effects"])}');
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
    out.push('_WHITE_SPACE = "' + WHITE_SPACE_ESC + '"');
  }
  const upper = usesOp(ast, 'upper');
  const lower = usesOp(ast, 'lower');
  if (upper || lower) {
    out.push('');
    out.push('# ' + CASE_TABLE_NOTE);
    out.push('def _case_map(table: str) -> dict[int, int]:');
    out.push('    m: dict[int, int] = {}');
    out.push('    c = 0');
    out.push('    for run in table.split(" "):');
    out.push('        gap, count, delta = (int(x, 36) for x in run.split("."))');
    out.push('        c += gap');
    out.push('        for _ in range(count):');
    out.push('            m[c] = c + delta');
    out.push('            c += 2 if abs(delta) == 1 else 1');
    out.push('    return m');
    out.push('');
  }
  if (upper) out.push('_UPPER = _case_map("' + UPPER_TABLE + '")');
  if (lower) out.push('_LOWER = _case_map("' + LOWER_TABLE + '")');
}

export function emitPython(ast: ProgramAst, sourceName: string): string {
  const out: string[] = [];
  out.push('# Auto-generated by alang; do not edit manually.');
  out.push('# Source: ' + sanitizeCommentText(sourceName) + (ast.module ? ' (module ' + sanitizeCommentText(ast.module) + ')' : ''));
  out.push('# Statically checked and formally verified by alang; zero external dependencies.');
  out.push('from __future__ import annotations');
  out.push('');
  out.push('import datetime');
  out.push('import math');
  out.push('import re');
  out.push('from dataclasses import dataclass, field');
  out.push('from typing import Any');
  out.push('');
  out.push('_ISO_DATE_RE = re.compile(r"^\\d{4}-\\d{2}-\\d{2}$")');
  out.push('');
  out.push('def _is_iso_date(value: Any) -> bool:');
  out.push('    if type(value) is not str or _ISO_DATE_RE.fullmatch(value) is None:');
  out.push('        return False');
  out.push('    try:');
  out.push('        datetime.date.fromisoformat(value)');
  out.push('        return True');
  out.push('    except ValueError:');
  out.push('        return False');
  out.push('');
  out.push('def _date_diff(a: str, b: str) -> int:');
  out.push('    return (datetime.date.fromisoformat(a) - datetime.date.fromisoformat(b)).days');
  if (usesDecimalAst(ast)) {
    out.push('');
    out.push('def _to_decimal(value: Any, scale: int) -> tuple[bool, int | str]:');
    out.push('    if type(value) is bool or type(value) not in (int, float) or not math.isfinite(value):');
    out.push('        return (False, "not_number")');
    out.push('    raw = value * (10 ** scale)');
    out.push('    rounded = round(raw)');
    out.push('    if not math.isfinite(raw) or abs(raw - rounded) > 1e-4:');
    out.push('        return (False, "bad_precision")');
    out.push('    return (True, int(rounded))');
    out.push('');
    out.push('def _from_decimal(scaled: int, scale: int) -> float:');
    out.push('    return round(scaled) / (10 ** scale)');
  }
  emitTextHelpers(ast, out);
  out.push('');
  out.push('def _get(data: Any, name: str) -> Any:');
  out.push('    return data.get(name) if isinstance(data, dict) else getattr(data, name, None)');

  for (const rule of ast.rules) emitPyRule(rule, out);
  for (const tr of ast.transforms) emitPyTransform(tr, out);
  for (const flow of ast.flows) emitPyFlow(flow, ast, out);
  out.push('');
  return out.join('\n');
}
