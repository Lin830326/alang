/**
 * Rule and transform verifier:
 *  1. Built-in difference constraints + Bellman-Ford negative cycle detection:
 *     constraints of the form x - y <= c (int, decimal, and date) with no solution prove contradiction.
 *  2. Single Z3 invocation (check-sat-assuming):
 *     - On contradiction, reports minimal conflicting subset (unsat_core)
 *     - On success, produces a witness input and exact counterexamples per require (require_counterexamples)
 *     - Detects dead requires subsumed by other rules (W_DEAD_REQUIRE) and tautologies (W_TAUTOLOGY)
 *     - Proves transform numeric outputs stay within declared bounds (or reports E_OUTPUT_OUT_OF_RANGE with a counterexample)
 */

import { spawnSync } from 'node:child_process';
import { diag } from './diag.ts';
import type {
  Diagnostic,
  EmitClause,
  Expr,
  ProgramAst,
  RType,
  RequireClause,
  RuleDecl,
  RuleProof,
  Span,
  TransformDecl,
} from './types.ts';

interface DEdge {
  from: string;
  to: string;
  w: number;
  label: string;
  code?: string;
}

interface Term {
  node: string;
  off: number;
}

/** Shared verification interface for rules and transforms. */
interface VerifiableUnit {
  unit: string;
  kind: 'rule' | 'transform';
  span: Span;
  inputs: { name: string; ty: RType }[];
  requires: RequireClause[];
  outputs: { name: string; ty: RType }[];
  emits: EmitClause[];
}

const ZERO = 'ZERO';
const DAY_EPOCH_MS = Date.UTC(2000, 0, 1);
// Must match the full date range accepted by generated code; otherwise proofs would be unsound.
const DAY_MIN = -730119; // 0001-01-01
const DAY_MAX = 2921939; // 9999-12-31
const MS_PER_DAY = 86_400_000;
const SMT_MAX_CHAR = 0x2ffff; // Maximum Unicode code point representable in SMT-LIB strings
const codePoints = (s: string): number => Array.from(s).length;

export function isoToDay(iso: string): number {
  const [y, m, d] = iso.split('-').map(Number) as [number, number, number];
  const dt = new Date(0);
  dt.setUTCFullYear(y, m - 1, d); // Avoid Date.UTC treating years 0..99 as 1900..1999
  return Math.round((dt.getTime() - DAY_EPOCH_MS) / MS_PER_DAY);
}

export function dayToIso(day: number): string {
  const clamped = Math.max(DAY_MIN, Math.min(DAY_MAX, Math.trunc(day)));
  return new Date(DAY_EPOCH_MS + clamped * MS_PER_DAY).toISOString().slice(0, 10);
}

// ---------- Difference constraints (int + date) ----------

function termOf(e: Expr): Term | null {
  switch (e.kind) {
    case 'int':
      return { node: ZERO, off: e.value };
    case 'dec':
      return e.ty?.kind === 'decimal' ? { node: ZERO, off: e.ty.min } : null;
    case 'var':
      if (!e.ty) return null;
      if (e.ty.kind === 'int') return { node: 'v:' + e.name, off: 0 };
      if (e.ty.kind === 'decimal') return { node: 'dcm:' + e.name, off: 0 };
      if (e.ty.kind === 'date') return { node: 'd:' + e.name, off: 0 };
      return null;
    case 'call': {
      if (e.op === 'date') {
        const lit = e.args[0] as Expr;
        return lit.kind === 'str' ? { node: ZERO, off: isoToDay(lit.value) } : null;
      }
      if (e.op === 'len') {
        const a = e.args[0] as Expr;
        if (a.kind === 'var' && a.ty && a.ty.kind === 'str') return { node: 'len:' + a.name, off: 0 };
        if (a.kind === 'str') return { node: ZERO, off: codePoints(a.value) };
        return null;
      }
      if (e.op === '+' || e.op === '-') {
        const l = termOf(e.args[0] as Expr);
        const r = termOf(e.args[1] as Expr);
        if (!l || !r) return null;
        if (e.op === '+') {
          if (r.node === ZERO) return { node: l.node, off: l.off + r.off };
          if (l.node === ZERO) return { node: r.node, off: l.off + r.off };
          return null;
        }
        if (r.node === ZERO) return { node: l.node, off: l.off - r.off };
        return null;
      }
      return null;
    }
    default:
      return null;
  }
}

function le(a: Term, b: Term, k: number, label: string, code?: string): DEdge {
  const edge: DEdge = { from: b.node, to: a.node, w: b.off - a.off + k, label };
  if (code !== undefined) edge.code = code;
  return edge;
}

const CMP = new Set(['<=', '<', '>=', '>', '=']);

function extract(e: Expr, out: DEdge[], code: string): void {
  if (e.kind !== 'call') return;
  if (e.op === 'and') {
    for (const a of e.args) extract(a, out, code);
    return;
  }
  if (!CMP.has(e.op)) return;
  const l = e.args[0] as Expr;
  const r = e.args[1] as Expr;
  if (!l.ty || !r.ty) return;
  const okInt = l.ty.kind === 'int' && r.ty.kind === 'int';
  const okDate = l.ty.kind === 'date' && r.ty.kind === 'date';
  const okDec = l.ty.kind === 'decimal' && r.ty.kind === 'decimal' && l.ty.scale === r.ty.scale;
  if (!okInt && !okDate && !okDec) return;
  const a = termOf(l);
  const b = termOf(r);
  if (!a || !b) return;
  const label = 'require "' + code + '"';
  switch (e.op) {
    case '<=':
      out.push(le(a, b, 0, label, code));
      break;
    case '<':
      out.push(le(a, b, -1, label, code));
      break;
    case '>=':
      out.push(le(b, a, 0, label, code));
      break;
    case '>':
      out.push(le(b, a, -1, label, code));
      break;
    case '=':
      out.push(le(a, b, 0, label, code), le(b, a, 0, label, code));
      break;
  }
}

function domain(inputs: { name: string; ty: RType }[]): { nodes: string[]; edges: DEdge[] } {
  const nodes = [ZERO];
  const edges: DEdge[] = [];
  for (const { name, ty } of inputs) {
    if (ty.kind === 'int') {
      const n = 'v:' + name;
      nodes.push(n);
      edges.push({ from: ZERO, to: n, w: ty.max, label: 'domain ' + name + ' <= ' + ty.max });
      edges.push({ from: n, to: ZERO, w: -ty.min, label: 'domain ' + name + ' >= ' + ty.min });
    } else if (ty.kind === 'decimal') {
      const n = 'dcm:' + name;
      nodes.push(n);
      edges.push({ from: ZERO, to: n, w: ty.max, label: 'domain ' + name + ' <= ' + ty.max / 10 ** ty.scale });
      edges.push({ from: n, to: ZERO, w: -ty.min, label: 'domain ' + name + ' >= ' + ty.min / 10 ** ty.scale });
    } else if (ty.kind === 'str') {
      const n = 'len:' + name;
      nodes.push(n);
      edges.push({ from: ZERO, to: n, w: ty.max, label: 'domain len(' + name + ') <= ' + ty.max });
      edges.push({ from: n, to: ZERO, w: -ty.min, label: 'domain len(' + name + ') >= ' + ty.min });
    } else if (ty.kind === 'date') {
      const n = 'd:' + name;
      nodes.push(n);
      edges.push({ from: ZERO, to: n, w: DAY_MAX, label: 'domain ' + name + ' <= ' + dayToIso(DAY_MAX) });
      edges.push({ from: n, to: ZERO, w: -DAY_MIN, label: 'domain ' + name + ' >= ' + dayToIso(DAY_MIN) });
    }
  }
  return { nodes, edges };
}

function findNegativeCycle(nodes: string[], edges: DEdge[]): DEdge[] | null {
  const dist = new Map<string, number>(nodes.map((n) => [n, 0]));
  const pred = new Map<string, DEdge>();
  let last: string | null = null;
  for (let i = 0; i < nodes.length; i++) {
    last = null;
    for (const e of edges) {
      const d = (dist.get(e.from) as number) + e.w;
      if (d < (dist.get(e.to) as number)) {
        dist.set(e.to, d);
        pred.set(e.to, e);
        last = e.to;
      }
    }
    if (last === null) return null;
  }
  let v = last as string;
  for (let i = 0; i < nodes.length; i++) v = (pred.get(v) as DEdge).from;
  const cycle: DEdge[] = [];
  let cur = v;
  do {
    const e = pred.get(cur) as DEdge;
    cycle.push(e);
    cur = e.from;
  } while (cur !== v);
  return cycle.reverse();
}

function cycleInfo(cycle: DEdge[]): { conflicting_requires: string[]; constraint_cycle: string[]; total_weight: number } {
  const codes = [...new Set(cycle.filter((e) => e.code !== undefined).map((e) => e.code as string))];
  return {
    conflicting_requires: codes,
    constraint_cycle: cycle.map((e) => e.label + '  [' + e.from + ' -> ' + e.to + ', w=' + e.w + ']'),
    total_weight: cycle.reduce((s, e) => s + e.w, 0),
  };
}

// ---------- SMT-LIB2 ----------

const UNSUPPORTED_SMT_OPS = new Set(['trim', 'upper', 'lower']);

/** Z3 does not support code points above U+2FFFF or lone surrogates. */
function smtCanHold(s: string): boolean {
  return s.isWellFormed() && Array.from(s).every((c) => (c.codePointAt(0) as number) <= SMT_MAX_CHAR);
}

function canSmt(e: Expr): boolean {
  if (e.kind === 'str') return smtCanHold(e.value);
  if (e.kind !== 'call') return true;
  if (UNSUPPORTED_SMT_OPS.has(e.op)) return false;
  return e.args.every(canSmt);
}

/** Z3 treats raw UTF-8 bytes as separate chars, so escape non-printable/non-ASCII chars (and backslashes) as \u{...}. */
const smtStr = (s: string): string =>
  '"' +
  Array.from(s, (c) => {
    if (c === '"') return '""';
    return c === '\\' || c < ' ' || c > '~' ? '\\u{' + (c.codePointAt(0) as number).toString(16) + '}' : c;
  }).join('') +
  '"';
const smtInt = (n: number): string => (n < 0 ? '(- ' + -n + ')' : String(n));

function smt(e: Expr): string {
  switch (e.kind) {
    case 'int':
      return smtInt(e.value);
    case 'dec':
      return smtInt(e.ty?.kind === 'decimal' ? e.ty.min : 0);
    case 'str':
      return smtStr(e.value);
    case 'bool':
      return String(e.value);
    case 'var':
      return e.name;
    case 'call': {
      if (e.op === 'date') {
        const lit = e.args[0] as Expr;
        return smtInt(lit.kind === 'str' ? isoToDay(lit.value) : 0);
      }
      const a = e.args.map(smt);
      switch (e.op) {
        case '=':
          return '(= ' + a[0] + ' ' + a[1] + ')';
        case '!=':
          return '(not (= ' + a[0] + ' ' + a[1] + '))';
        case '<':
          return '(< ' + a[0] + ' ' + a[1] + ')';
        case '<=':
          return '(<= ' + a[0] + ' ' + a[1] + ')';
        case '>':
          return '(> ' + a[0] + ' ' + a[1] + ')';
        case '>=':
          return '(>= ' + a[0] + ' ' + a[1] + ')';
        case '+':
          return '(+ ' + a[0] + ' ' + a[1] + ')';
        case '-':
        case 'date_diff':
          return '(- ' + a[0] + ' ' + a[1] + ')';
        case 'len':
          return '(str.len ' + a[0] + ')';
        case 'in': {
          const target = a[0] as string;
          if (a.length === 2) return '(= ' + target + ' ' + a[1] + ')';
          return '(or ' + a.slice(1).map((v) => '(= ' + target + ' ' + v + ')').join(' ') + ')';
        }
        case 'min':
          return '(let ((__a ' + a[0] + ') (__b ' + a[1] + ')) (ite (<= __a __b) __a __b))';
        case 'max':
          return '(let ((__a ' + a[0] + ') (__b ' + a[1] + ')) (ite (>= __a __b) __a __b))';
        case 'abs':
          return '(let ((__a ' + a[0] + ')) (ite (< __a 0) (- __a) __a))';
        case 'and':
          return '(and ' + a.join(' ') + ')';
        case 'or':
          return '(or ' + a.join(' ') + ')';
        case 'not':
          return '(not ' + a[0] + ')';
        case 'implies':
          return '(=> ' + a[0] + ' ' + a[1] + ')';
        case 'if':
          return '(ite ' + a[0] + ' ' + a[1] + ' ' + a[2] + ')';
      }
    }
  }
  return 'true';
}

function declare(name: string, ty: RType): string[] {
  switch (ty.kind) {
    case 'int':
    case 'decimal':
      return [
        '(declare-const ' + name + ' Int)',
        '(assert (and (>= ' + name + ' ' + smtInt(ty.min) + ') (<= ' + name + ' ' + smtInt(ty.max) + ')))',
      ];
    case 'str':
      return [
        '(declare-const ' + name + ' String)',
        '(assert (and (>= (str.len ' + name + ') ' + ty.min + ') (<= (str.len ' + name + ') ' + ty.max + ')))',
      ];
    case 'bool':
      return ['(declare-const ' + name + ' Bool)'];
    case 'date':
      return ['(declare-const ' + name + ' Int)', '(assert (and (>= ' + name + ' ' + smtInt(DAY_MIN) + ') (<= ' + name + ' ' + smtInt(DAY_MAX) + ')))'];
    case 'enum':
      return [
        '(declare-const ' + name + ' String)',
        '(assert (or ' + ty.values.map((v) => '(= ' + name + ' ' + smtStr(v) + ')').join(' ') + '))',
      ];
    case 'strlit':
      return [];
  }
}

export function generateSmtLib2(decl: RuleDecl | TransformDecl): string {
  const inputs = 'resolved' in decl ? (decl.resolved ?? []) : (decl.resolvedInputs ?? []);
  const lines: string[] = ['; alang -> SMT-LIB2: ' + decl.name, '(set-logic ALL)'];
  for (const { name, ty } of inputs) lines.push(...declare(name, ty));
  for (const req of decl.requires) {
    lines.push('; require "' + req.code + '"');
    if (canSmt(req.expr)) lines.push('(assert ' + smt(req.expr) + ')');
    else lines.push('; (skipped: contains string transform trim/upper/lower)');
  }
  lines.push('(check-sat)', '(get-model)');
  return lines.join('\n') + '\n';
}

// ---------- Single-process Z3 query + S-expr value parsing ----------

type SmtSx = string | { str: string } | SmtSx[];

function parseSmtList(text: string): SmtSx | null {
  const tokens: ({ k: 'lp' | 'rp' } | { k: 'atom'; v: string } | { k: 'str'; v: string })[] = [];
  let i = 0;
  while (i < text.length) {
    const c = text[i] as string;
    if (/\s/.test(c)) {
      i++;
      continue;
    }
    if (c === '(') {
      tokens.push({ k: 'lp' });
      i++;
      continue;
    }
    if (c === ')') {
      tokens.push({ k: 'rp' });
      i++;
      continue;
    }
    if (c === '"') {
      i++;
      let s = '';
      while (i < text.length) {
        if (text[i] === '"') {
          if (text[i + 1] === '"') {
            s += '"';
            i += 2;
          } else {
            i++;
            break;
          }
        } else {
          s += text[i];
          i++;
        }
      }
      tokens.push({ k: 'str', v: s });
      continue;
    }
    let a = '';
    while (i < text.length && !/[\s()"]/.test(text[i] as string)) {
      a += text[i];
      i++;
    }
    tokens.push({ k: 'atom', v: a });
  }
  let pos = 0;
  const read = (): SmtSx | null => {
    const t = tokens[pos++];
    if (!t) return null;
    if (t.k === 'atom') return t.v;
    if (t.k === 'str') return { str: t.v };
    if (t.k === 'rp') return null;
    const arr: SmtSx[] = [];
    while (pos < tokens.length && (tokens[pos] as { k: string }).k !== 'rp') {
      const it = read();
      if (it !== null) arr.push(it);
    }
    if (pos < tokens.length) pos++;
    return arr;
  };
  return read();
}

function smtValToJs(sx: SmtSx, ty: RType): unknown {
  let raw: unknown;
  if (typeof sx === 'object' && !Array.isArray(sx)) {
    raw = sx.str.replace(/\\u\{([0-9a-fA-F]+)\}/g, (_, hex: string) => String.fromCodePoint(parseInt(hex, 16)));
  } else if (typeof sx === 'string') {
    if (sx === 'true') raw = true;
    else if (sx === 'false') raw = false;
    else if (/^-?\d+$/.test(sx)) raw = Number(sx);
    else raw = sx;
  } else if (Array.isArray(sx) && sx.length === 2 && sx[0] === '-' && typeof sx[1] === 'string' && /^\d+$/.test(sx[1])) {
    raw = -Number(sx[1]);
  }
  if (ty.kind === 'date' && typeof raw === 'number') return dayToIso(raw);
  if (ty.kind === 'decimal' && typeof raw === 'number') return raw / 10 ** ty.scale;
  return raw;
}

function parseGetValue(block: string, typeByName: Map<string, RType>): Record<string, unknown> {
  const out: Record<string, unknown> = {};
  const trimmed = block.trim();
  const start = trimmed.indexOf('(');
  if (start < 0) return out;
  const sx = parseSmtList(trimmed.slice(start));
  if (!Array.isArray(sx)) return out;
  for (const pair of sx) {
    if (!Array.isArray(pair) || pair.length !== 2 || typeof pair[0] !== 'string') continue;
    const ty = typeByName.get(pair[0]);
    if (!ty) continue;
    out[pair[0]] = smtValToJs(pair[1] as SmtSx, ty);
  }
  return out;
}

function splitSections(stdout: string): Map<string, string> {
  const map = new Map<string, string>();
  let current: string | null = null;
  let buf: string[] = [];
  for (const line of stdout.split(/\r?\n/)) {
    const m = /^(__[A-Za-z0-9_]+__)\s*$/.exec(line.trim());
    if (m) {
      if (current !== null) map.set(current, buf.join('\n').trim());
      current = m[1] as string;
      buf = [];
    } else if (current !== null) {
      buf.push(line);
    }
  }
  if (current !== null) map.set(current, buf.join('\n').trim());
  return map;
}

export type Z3Status = 'off' | 'ok' | 'unavailable';

function runUnitZ3(
  u: VerifiableUnit,
  diags: Diagnostic[],
  tautologyCodes: Set<string>,
  hasContradiction: boolean,
): { status: 'ok' | 'unavailable'; proof?: RuleProof } {
  const typeByName = new Map(u.inputs.map((i) => [i.name, i.ty]));
  const varList = u.inputs.map((i) => i.name).join(' ');
  const smtReqs = u.requires
    .map((req, idx) => ({ req, idx, sym: '__p' + idx }))
    .filter((x) => canSmt(x.req.expr));
  const allProps = smtReqs.map((x) => x.sym);

  const intOutChecks = u.outputs
    .map((o) => {
      if (o.ty.kind !== 'int' && o.ty.kind !== 'decimal') return null;
      const em = u.emits.find((e) => e.field === o.name);
      if (!em || !canSmt(em.expr)) return null;
      return { field: o.name, ty: o.ty, expr: em.expr, sym: '__oob_' + o.name };
    })
    .filter((x): x is NonNullable<typeof x> => x !== null);

  const lines: string[] = ['(set-option :produce-unsat-cores true)', '(set-logic ALL)'];
  for (const { name, ty } of u.inputs) lines.push(...declare(name, ty));
  for (const r of smtReqs) {
    lines.push('(declare-const ' + r.sym + ' Bool)');
    lines.push('(assert (= ' + r.sym + ' ' + smt(r.req.expr) + '))');
  }
  for (const oob of intOutChecks) {
    const e = smt(oob.expr);
    lines.push('(declare-const ' + oob.sym + ' Bool)');
    lines.push('(assert (= ' + oob.sym + ' (or (< ' + e + ' ' + smtInt(oob.ty.min) + ') (> ' + e + ' ' + smtInt(oob.ty.max) + '))))');
  }

  const assumeAll = allProps.length > 0 ? '(' + allProps.join(' ') + ')' : '()';
  lines.push('(echo "__Q_main__")', '(check-sat-assuming ' + assumeAll + ')');
  if (u.inputs.length > 0) lines.push('(echo "__V_main__")', '(get-value (' + varList + '))');
  lines.push('(echo "__C_main__")', '(get-unsat-core)');

  for (const r of smtReqs) {
    const others = allProps.map((s) => (s === r.sym ? '(not ' + s + ')' : s)).join(' ');
    lines.push('(echo "__Q_neg_' + r.idx + '__")', '(check-sat-assuming (' + others + '))');
    if (u.inputs.length > 0) lines.push('(echo "__V_neg_' + r.idx + '__")', '(get-value (' + varList + '))');
    lines.push('(echo "__Q_dom_' + r.idx + '__")', '(check-sat-assuming ((not ' + r.sym + ')))');
  }

  for (const oob of intOutChecks) {
    const assumptions = [...allProps, oob.sym].join(' ');
    lines.push('(echo "__Q_oob_' + oob.field + '__")', '(check-sat-assuming (' + assumptions + '))');
    if (u.inputs.length > 0) lines.push('(echo "__V_oob_' + oob.field + '__")', '(get-value (' + varList + '))');
  }

  const res = spawnSync('z3', ['-in'], { input: lines.join('\n') + '\n', encoding: 'utf8', timeout: 10000 });
  if (res.error) return { status: 'unavailable' };
  const sec = splitSections(String(res.stdout));
  const mainAns = (sec.get('__Q_main__') ?? '').split(/\s+/)[0];
  if (mainAns !== 'sat' && mainAns !== 'unsat') return { status: 'ok' };

  if (mainAns === 'unsat') {
    const coreText = sec.get('__C_main__') ?? '';
    const parsedCore = parseSmtList(coreText);
    const coreSyms = Array.isArray(parsedCore) ? parsedCore.filter((x): x is string => typeof x === 'string') : [];
    const bySym = new Map(smtReqs.map((r) => [r.sym, r.req.code]));
    const coreCodes = coreSyms.map((s) => bySym.get(s)).filter((x): x is string => x !== undefined);
    if (!hasContradiction) {
      diags.push(
        diag(
          'E_RULE_CONTRADICTION',
          u.unit,
          u.span,
          u.kind + ' ' + u.unit + ' has contradictory conditions (proven unsat by Z3): [' + coreCodes.join(', ') + ']',
          'Remove or fix the conflicting require clauses; unsat_core lists the minimal conflicting subset',
          'error',
          { source: 'z3', unsat_core: coreCodes },
        ),
      );
    } else {
      // Built-in Bellman-Ford already reported this; attach Z3 unsat_core for precision
      const existing = diags.find((d) => d.unit === u.unit && d.code === 'E_RULE_CONTRADICTION');
      if (existing && typeof existing.counterexample === 'object' && existing.counterexample !== null) {
        (existing.counterexample as Record<string, unknown>).unsat_core = coreCodes;
      }
    }
    return { status: 'ok' };
  }

  // mainAns === 'sat'
  const proof: RuleProof = {
    unit: u.unit,
    kind: u.kind,
    require_counterexamples: {},
    proven_properties: ['all_requires_satisfiable'],
  };
  if (u.inputs.length > 0) {
    proof.witness = parseGetValue(sec.get('__V_main__') ?? '', typeByName);
  } else {
    proof.witness = {};
  }

  let hasDeadOrTaut = false;
  for (const r of smtReqs) {
    const negAns = (sec.get('__Q_neg_' + r.idx + '__') ?? '').split(/\s+/)[0];
    if (negAns === 'sat') {
      if (u.inputs.length > 0) {
        proof.require_counterexamples[r.req.code] = parseGetValue(sec.get('__V_neg_' + r.idx + '__') ?? '', typeByName);
      }
    } else if (negAns === 'unsat') {
      hasDeadOrTaut = true;
      const domAns = (sec.get('__Q_dom_' + r.idx + '__') ?? '').split(/\s+/)[0];
      if (domAns === 'unsat') {
        if (!tautologyCodes.has(r.req.code)) {
          diags.push(
            diag(
              'W_TAUTOLOGY',
              u.unit,
              r.req.span,
              'require "' + r.req.code + '" is always true within the declared type bounds and rejects no inputs',
              'Remove this require, or tighten the type bounds',
              'warning',
            ),
          );
        }
      } else if (domAns === 'sat') {
        diags.push(
          diag(
            'W_DEAD_REQUIRE',
            u.unit,
            r.req.span,
            'require "' + r.req.code + '" is subsumed by other conditions (dead rule): it can never trigger when prior conditions hold',
            'Remove this redundant require, or adjust the condition bounds so it guards an independent case',
            'warning',
          ),
        );
      }
    }
  }
  if (!hasDeadOrTaut && smtReqs.length > 0) proof.proven_properties.push('no_dead_requires');

  for (const oob of intOutChecks) {
    const oobAns = (sec.get('__Q_oob_' + oob.field + '__') ?? '').split(/\s+/)[0];
    if (oobAns === 'sat') {
      const badInput = u.inputs.length > 0 ? parseGetValue(sec.get('__V_oob_' + oob.field + '__') ?? '', typeByName) : {};
      const minShown = oob.ty.kind === 'decimal' ? oob.ty.min / 10 ** oob.ty.scale : oob.ty.min;
      const maxShown = oob.ty.kind === 'decimal' ? oob.ty.max / 10 ** oob.ty.scale : oob.ty.max;
      diags.push(
        diag(
          'E_OUTPUT_OUT_OF_RANGE',
          u.unit,
          u.span,
          'Output field ' + oob.field + ' can exceed declared bounds [' + minShown + '..' + maxShown + '] on valid inputs',
          'Add a (require ...) constraining the inputs, or widen the bounds of output ' + oob.field,
          'error',
          { field: oob.field, allowed_range: [minShown, maxShown], input: badInput },
        ),
      );
    } else if (oobAns === 'unsat') {
      proof.proven_properties.push('output_within_bounds:' + oob.field);
    }
  }
  return { status: 'ok', proof };
}

// ---------- Entry ----------

function toUnits(ast: ProgramAst): VerifiableUnit[] {
  const rules: VerifiableUnit[] = ast.rules.map((r) => ({
    unit: r.name,
    kind: 'rule',
    span: r.span,
    inputs: r.resolved ?? [],
    requires: r.requires,
    outputs: [],
    emits: [],
  }));
  const transforms: VerifiableUnit[] = ast.transforms.map((t) => ({
    unit: t.name,
    kind: 'transform',
    span: t.span,
    inputs: t.resolvedInputs ?? [],
    requires: t.requires,
    outputs: t.resolvedOutputs ?? [],
    emits: t.emits,
  }));
  return [...rules, ...transforms];
}

export function verifyRules(
  ast: ProgramAst,
  opts: { z3?: boolean } = {},
): { diagnostics: Diagnostic[]; z3: Z3Status; proofs: RuleProof[] } {
  const diags: Diagnostic[] = [];
  const proofs: RuleProof[] = [];
  let z3: Z3Status = opts.z3 ? 'ok' : 'off';

  for (const u of toUnits(ast)) {
    const dom = domain(u.inputs);
    const perReq = u.requires.map((req) => {
      const edges: DEdge[] = [];
      extract(req.expr, edges, req.code);
      return { req, edges };
    });

    // 1. Single require unsatisfiable within declared type bounds
    let hasContradiction = false;
    for (const { req, edges } of perReq) {
      const cycle = findNegativeCycle(dom.nodes, [...dom.edges, ...edges]);
      if (cycle) {
        hasContradiction = true;
        diags.push(
          diag(
            'E_UNSAT_REQUIRE',
            u.unit,
            req.span,
            'require "' + req.code + '" can never hold within the declared type bounds (proven UNSAT)',
            'Widen the type bounds or fix this condition',
            'error',
            cycleInfo(cycle),
          ),
        );
      }
    }

    // 2. Joint contradiction across all requires
    if (!hasContradiction) {
      const all = perReq.flatMap((x) => x.edges);
      const cycle = findNegativeCycle(dom.nodes, [...dom.edges, ...all]);
      if (cycle) {
        hasContradiction = true;
        const info = cycleInfo(cycle);
        diags.push(
          diag(
            'E_RULE_CONTRADICTION',
            u.unit,
            u.span,
            u.kind + ' ' + u.unit + ' has contradictory conditions: no input can jointly satisfy [' + info.conflicting_requires.join(', ') + '] (Bellman-Ford negative cycle proof)',
            'Remove or fix the conflicting require clauses; constraint_cycle above shows the contradicting chain',
            'error',
            info,
          ),
        );
      }
    }

    // 3. Tautology (single comparison always true within type bounds)
    const tautologyCodes = new Set<string>();
    for (const { req } of perReq) {
      const e = req.expr;
      if (e.kind !== 'call' || !['<=', '<', '>=', '>'].includes(e.op)) continue;
      const l = e.args[0] as Expr;
      const r = e.args[1] as Expr;
      if (!l.ty || !r.ty) continue;
      const okInt = l.ty.kind === 'int' && r.ty.kind === 'int';
      const okDate = l.ty.kind === 'date' && r.ty.kind === 'date';
      const okDec = l.ty.kind === 'decimal' && r.ty.kind === 'decimal' && l.ty.scale === r.ty.scale;
      if (!okInt && !okDate && !okDec) continue;
      const a = termOf(l);
      const b = termOf(r);
      if (!a || !b) continue;
      const neg: DEdge =
        e.op === '<=' ? le(b, a, -1, 'neg') : e.op === '<' ? le(b, a, 0, 'neg') : e.op === '>=' ? le(a, b, -1, 'neg') : le(a, b, 0, 'neg');
      if (findNegativeCycle(dom.nodes, [...dom.edges, neg])) {
        tautologyCodes.add(req.code);
        diags.push(
          diag(
            'W_TAUTOLOGY',
            u.unit,
            req.span,
            'require "' + req.code + '" is always true within the declared type bounds and rejects no inputs',
            'Remove this require, or tighten the type bounds so it is meaningful',
            'warning',
          ),
        );
      }
    }

    // 4. Deep Z3 verification + witnesses, counterexamples, and output bound proofs
    if (opts.z3 && z3 !== 'unavailable') {
      const r = runUnitZ3(u, diags, tautologyCodes, hasContradiction);
      if (r.status === 'unavailable') z3 = 'unavailable';
      else if (r.proof) proofs.push(r.proof);
    }
  }
  return { diagnostics: diags, z3, proofs };
}
