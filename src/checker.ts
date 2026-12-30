/**
 * Static checker: types, forbidden implicit casts, and strict local isolation.
 * Each rule can only reference variables declared in its own (inputs ...);
 * flow states, gates, and effects must be declared within the same flow block.
 */

import { diag } from './diag.ts';
import type {
  Diagnostic,
  Expr,
  FlowDecl,
  InputDecl,
  ProgramAst,
  RType,
  RequireClause,
  RuleDecl,
  Span,
  TransformDecl,
  TypeDecl,
  TypeRef,
  TypeSpec,
} from './types.ts';

const IDENT = /^[a-z][a-z0-9_]*$/;
const TYPE_NAME = /^[A-Za-z][A-Za-z0-9_]*$/;
const RESERVED_TYPES = new Set(['int', 'decimal', 'str', 'bool', 'date', 'enum']);
/** Cannot be used as variable names: conflicts with language or SMT-LIB2 keywords. */
const RESERVED_WORDS = new Set([
  'true',
  'false',
  'and',
  'or',
  'not',
  'implies',
  'len',
  'date',
  'date_diff',
  'in',
  'min',
  'max',
  'abs',
  'trim',
  'upper',
  'lower',
  'if',
  'int',
  'str',
  'bool',
  'enum',
  'let',
  'ite',
  'distinct',
  'assert',
]);

interface TypeCtx {
  decls: Map<string, TypeDecl>;
  cache: Map<string, RType | null>;
  visiting: Set<string>;
  diags: Diagnostic[];
}

interface Env {
  types: Map<string, RType>;
  /** Inputs whose own type declaration failed: avoid cascading errors on references. */
  bad: Set<string>;
}

export function typeLabel(t: RType): string {
  switch (t.kind) {
    case 'int':
      return 'int';
    case 'decimal':
      return 'decimal(scale=' + t.scale + ')';
    case 'str':
      return 'str';
    case 'bool':
      return 'bool';
    case 'date':
      return 'date';
    case 'enum':
      return t.name ? 'enum ' + t.name : 'enum';
    case 'strlit':
      return 'string literal "' + t.value + '"';
    case 'declit':
      return 'decimal literal ' + t.raw;
  }
}

const MAX_DECIMAL_SCALED = 10_000_000_000n;

function fracLength(raw: string): number {
  const dot = raw.indexOf('.');
  return dot < 0 ? 0 : raw.length - dot - 1;
}

export function scaleDecimalRaw(raw: string, scale: number): { ok: true; value: number } | { ok: false; reason: 'precision' | 'range' } {
  const neg = raw.startsWith('-');
  const body = neg ? raw.slice(1) : raw;
  const parts = body.split('.');
  const intPart = parts[0] ?? '0';
  const fracPart = parts[1] ?? '';
  if (fracPart.length > scale) return { ok: false, reason: 'precision' };
  const digits = (neg ? '-' : '') + intPart + fracPart.padEnd(scale, '0');
  const big = BigInt(digits);
  if (big < -MAX_DECIMAL_SCALED || big > MAX_DECIMAL_SCALED) return { ok: false, reason: 'range' };
  return { ok: true, value: Number(big) };
}

// ---------- Type resolution ----------

function resolveSpec(spec: TypeSpec, name: string, span: Span, unit: string, diags: Diagnostic[]): RType | null {
  switch (spec.kind) {
    case 'int':
      if (spec.min > spec.max) {
        diags.push(diag('E_TYPE_RANGE', unit, span, '(int ' + spec.min + ' ' + spec.max + ') min is greater than max'));
        return null;
      }
      return { kind: 'int', min: spec.min, max: spec.max };
    case 'decimal': {
      if (!Number.isInteger(spec.scale) || spec.scale < 1 || spec.scale > 6) {
        diags.push(diag('E_TYPE_RANGE', unit, span, '(decimal ...) scale must be an integer between 1 and 6'));
        return null;
      }
      const minRes = scaleDecimalRaw(spec.minRaw, spec.scale);
      const maxRes = scaleDecimalRaw(spec.maxRaw, spec.scale);
      if (!minRes.ok || !maxRes.ok) {
        const badPrec = (!minRes.ok && minRes.reason === 'precision') || (!maxRes.ok && maxRes.reason === 'precision');
        diags.push(
          diag(
            badPrec ? 'E_DECIMAL_PRECISION' : 'E_TYPE_RANGE',
            unit,
            span,
            badPrec
              ? '(decimal ...) bound fractional digits exceed scale ' + spec.scale
              : '(decimal ...) scaled bounds exceed safe range (+/-10^10)',
          ),
        );
        return null;
      }
      if (minRes.value > maxRes.value) {
        diags.push(diag('E_TYPE_RANGE', unit, span, '(decimal ' + spec.minRaw + ' ' + spec.maxRaw + ' ' + spec.scale + ') min is greater than max'));
        return null;
      }
      return { kind: 'decimal', min: minRes.value, max: maxRes.value, scale: spec.scale };
    }
    case 'str':
      if (spec.min < 0 || spec.min > spec.max) {
        diags.push(diag('E_TYPE_RANGE', unit, span, '(str ' + spec.min + ' ' + spec.max + ') invalid length range (requires 0 <= min <= max)'));
        return null;
      }
      return { kind: 'str', min: spec.min, max: spec.max };
    case 'bool':
      return { kind: 'bool' };
    case 'date':
      return { kind: 'date' };
    case 'enum': {
      if (spec.values.length === 0) {
        diags.push(diag('E_TYPE_ENUM', unit, span, 'enum cannot be empty'));
        return null;
      }
      if (new Set(spec.values).size !== spec.values.length) {
        diags.push(diag('E_TYPE_ENUM', unit, span, 'enum members must be unique'));
        return null;
      }
      return { kind: 'enum', values: spec.values, name };
    }
  }
}

function resolveNamed(name: string, span: Span, unit: string, ctx: TypeCtx): RType | null {
  if (ctx.cache.has(name)) return ctx.cache.get(name) ?? null;
  const decl = ctx.decls.get(name);
  if (!decl) {
    ctx.diags.push(diag('E_UNKNOWN_TYPE', unit, span, 'Undeclared type ' + name, 'Declare it with (type ' + name + ' ...) first, or use an inline type'));
    return null;
  }
  if (ctx.visiting.has(name)) {
    ctx.diags.push(diag('E_TYPE_CYCLE', unit, decl.span, 'Cyclic type reference on ' + name));
    return null;
  }
  ctx.visiting.add(name);
  const resolved = resolveRef(decl.ref, name, decl.name, ctx);
  ctx.visiting.delete(name);
  ctx.cache.set(name, resolved);
  return resolved;
}

function resolveRef(ref: TypeRef, enumName: string, unit: string, ctx: TypeCtx): RType | null {
  if (ref.kind === 'named') return resolveNamed(ref.name, ref.span, unit, ctx);
  return resolveSpec(ref.spec, enumName, ref.span, unit, ctx.diags);
}

// ---------- Expression type inference ----------

function sameEnum(a: RType, b: RType): boolean {
  if (a.kind !== 'enum' || b.kind !== 'enum') return false;
  return [...a.values].sort().join('\u0000') === [...b.values].sort().join('\u0000');
}

/** Whether two types can be compared with = / != (no implicit casts allowed). */
function comparable(a: RType, b: RType): 'ok' | 'bad' | 'not_member' {
  if (a.kind === 'strlit' && b.kind === 'strlit') return 'ok';
  if (a.kind === 'strlit' || b.kind === 'strlit') {
    const lit = (a.kind === 'strlit' ? a : b) as { kind: 'strlit'; value: string };
    const other = a.kind === 'strlit' ? b : a;
    if (other.kind === 'str') return 'ok';
    if (other.kind === 'enum') return other.values.includes(lit.value) ? 'ok' : 'not_member';
    return 'bad';
  }
  if (a.kind !== b.kind) return 'bad';
  if (a.kind === 'enum') return sameEnum(a, b) ? 'ok' : 'bad';
  return 'ok';
}

const WIDE_INT: RType = { kind: 'int', min: Number.MIN_SAFE_INTEGER, max: Number.MAX_SAFE_INTEGER };

function stampDecLit(expr: Expr, scale: number, unit: string, diags: Diagnostic[]): Extract<RType, { kind: 'decimal' }> | null {
  if (expr.kind !== 'dec') return expr.ty?.kind === 'decimal' ? expr.ty : null;
  const res = scaleDecimalRaw(expr.raw, scale);
  if (!res.ok) {
    diags.push(
      diag(
        res.reason === 'precision' ? 'E_DECIMAL_PRECISION' : 'E_TYPE_RANGE',
        unit,
        expr.span,
        res.reason === 'precision'
          ? 'Decimal literal ' + expr.raw + ' exceeds target decimal scale ' + scale
          : 'Decimal literal ' + expr.raw + ' exceeds safe range',
        res.reason === 'precision' ? 'Reduce fractional digits or increase the decimal scale' : undefined,
      ),
    );
    return null;
  }
  const ty: Extract<RType, { kind: 'decimal' }> = { kind: 'decimal', min: res.value, max: res.value, scale };
  expr.ty = ty;
  return ty;
}

function isDecKind(t: RType): boolean {
  return t.kind === 'decimal' || t.kind === 'declit';
}

function unifyDecimalPair(
  e0: Expr,
  t0: RType,
  e1: Expr,
  t1: RType,
  unit: string,
  span: Span,
  diags: Diagnostic[],
): [Extract<RType, { kind: 'decimal' }>, Extract<RType, { kind: 'decimal' }>] | null {
  if (!isDecKind(t0) || !isDecKind(t1)) {
    diags.push(
      diag(
        'E_IMPLICIT_CAST_FORBIDDEN',
        unit,
        span,
        'Cannot mix ' + typeLabel(t0) + ' and ' + typeLabel(t1) + ' (implicit casts are forbidden)',
        'Both operands must be int or decimal with the same scale',
      ),
    );
    return null;
  }
  if (t0.kind === 'decimal' && t1.kind === 'decimal') {
    if (t0.scale !== t1.scale) {
      diags.push(
        diag(
          'E_IMPLICIT_CAST_FORBIDDEN',
          unit,
          span,
          'Mismatched decimal scales (scale ' + t0.scale + ' vs ' + t1.scale + '; implicit casts are forbidden)',
          'Use the same decimal scale on both sides',
        ),
      );
      return null;
    }
    return [t0, t1];
  }
  const scale =
    t0.kind === 'decimal'
      ? t0.scale
      : t1.kind === 'decimal'
        ? t1.scale
        : Math.max(fracLength((t0 as { raw: string }).raw), fracLength((t1 as { raw: string }).raw), 1);
  const r0 = t0.kind === 'decimal' ? t0 : stampDecLit(e0, scale, unit, diags);
  const r1 = t1.kind === 'decimal' ? t1 : stampDecLit(e1, scale, unit, diags);
  if (!r0 || !r1) return null;
  return [r0, r1];
}

function infer(e: Expr, env: Env, unit: string, diags: Diagnostic[]): RType | null {
  const set = (t: RType | null): RType | null => {
    if (t) e.ty = t;
    return t;
  };
  switch (e.kind) {
    case 'int':
      return set({ kind: 'int', min: e.value, max: e.value });
    case 'dec':
      return set({ kind: 'declit', raw: e.raw });
    case 'str':
      return set({ kind: 'strlit', value: e.value });
    case 'bool':
      return set({ kind: 'bool' });
    case 'var': {
      const t = env.types.get(e.name);
      if (t) return set(t);
      if (!env.bad.has(e.name)) {
        diags.push(
          diag(
            'E_ISOLATION_VIOLATION',
            unit,
            e.span,
            'Variable ' + e.name + ' is not in this rule\'s (inputs ...); rules may only access their own declared inputs',
            'Add (' + e.name + ' <type>) to (inputs ...) instead of relying on external variables',
          ),
        );
      }
      return null;
    }
    case 'call':
      return set(inferCall(e, env, unit, diags));
  }
}

function inferCall(e: Extract<Expr, { kind: 'call' }>, env: Env, unit: string, diags: Diagnostic[]): RType | null {
  const tys = e.args.map((a) => infer(a, env, unit, diags));
  if (tys.some((t) => t === null)) return null;
  const [a, b] = tys as RType[];
  const castError = (msg: string, hint: string): null => {
    diags.push(diag('E_IMPLICIT_CAST_FORBIDDEN', unit, e.span, msg, hint));
    return null;
  };
  switch (e.op) {
    case '=':
    case '!=': {
      if (isDecKind(a as RType) || isDecKind(b as RType)) {
        return unifyDecimalPair(e.args[0] as Expr, a as RType, e.args[1] as Expr, b as RType, unit, e.span, diags) ? { kind: 'bool' } : null;
      }
      const r = comparable(a as RType, b as RType);
      if (r === 'ok') return { kind: 'bool' };
      if (r === 'not_member') {
        diags.push(diag('E_ENUM_MEMBER', unit, e.span, 'String literal is not a member of this enum', 'Compare only against declared enum members'));
        return null;
      }
      return castError(
        'Cannot compare ' + typeLabel(a as RType) + ' and ' + typeLabel(b as RType) + ': implicit casts are forbidden',
        'Both sides must have the same type; declare the proper type on the input if needed',
      );
    }
    case '<':
    case '<=':
    case '>':
    case '>=': {
      const x = a as RType;
      const y = b as RType;
      if ((x.kind === 'int' && y.kind === 'int') || (x.kind === 'date' && y.kind === 'date')) return { kind: 'bool' };
      if (isDecKind(x) || isDecKind(y)) {
        return unifyDecimalPair(e.args[0] as Expr, x, e.args[1] as Expr, y, unit, e.span, diags) ? { kind: 'bool' } : null;
      }
      return castError(
        e.op + ' only compares (int, int), (decimal, decimal), or (date, date), got (' + typeLabel(x) + ', ' + typeLabel(y) + ')',
        'Make both operands int, decimal with matching scale, or date',
      );
    }
    case '+':
    case '-': {
      const x = a as RType;
      const y = b as RType;
      if (x.kind === 'int' && y.kind === 'int') return WIDE_INT;
      if (isDecKind(x) || isDecKind(y)) {
        const pair = unifyDecimalPair(e.args[0] as Expr, x, e.args[1] as Expr, y, unit, e.span, diags);
        if (!pair) return null;
        return { kind: 'decimal', min: -10_000_000_000, max: 10_000_000_000, scale: pair[0].scale };
      }
      return castError(e.op + ' only supports (int, int) or (decimal, decimal), got (' + typeLabel(x) + ', ' + typeLabel(y) + ')', 'Make both operands int or decimal with matching scale');
    }
    case 'len': {
      const x = a as RType;
      if (x.kind === 'str' || x.kind === 'strlit') return { kind: 'int', min: 0, max: Number.MAX_SAFE_INTEGER };
      return castError('len only accepts str, got ' + typeLabel(x), 'Pass a str input to len');
    }
    case 'and':
    case 'or':
    case 'not':
    case 'implies': {
      for (const t of tys as RType[]) {
        if (t.kind !== 'bool') {
          return castError('Every argument to ' + e.op + ' must be bool, got ' + typeLabel(t), 'Write an explicit comparison such as (> x 0)');
        }
      }
      return { kind: 'bool' };
    }
    case 'date':
      return { kind: 'date' };
    case 'date_diff': {
      const x = a as RType;
      const y = b as RType;
      if (x.kind === 'date' && y.kind === 'date') return { kind: 'int', min: -3652058, max: 3652058 };
      return castError(
        'date_diff only accepts (date, date), got (' + typeLabel(x) + ', ' + typeLabel(y) + ')',
        'Both arguments must be date inputs or (date "YYYY-MM-DD")',
      );
    }
    case 'in': {
      const target = a as RType;
      if (isDecKind(target)) {
        let scale = target.kind === 'decimal' ? target.scale : fracLength((target as { raw: string }).raw);
        if (target.kind === 'declit') {
          for (let i = 1; i < tys.length; i++) {
            const it = tys[i] as RType;
            if (it.kind === 'decimal') {
              scale = it.scale;
              break;
            }
            if (it.kind === 'declit') scale = Math.max(scale, fracLength(it.raw));
          }
          scale = Math.max(scale, 1);
          if (!stampDecLit(e.args[0] as Expr, scale, unit, diags)) return null;
        }
        for (let i = 1; i < tys.length; i++) {
          const item = tys[i] as RType;
          const argExpr = e.args[i] as Expr;
          if (!isDecKind(item)) {
            return castError('in cannot compare ' + typeLabel(target) + ' with ' + typeLabel(item) + ': implicit casts are forbidden', 'All candidate values in in must match the type of the first argument');
          }
          if (item.kind === 'decimal' && item.scale !== scale) {
            return castError('in cannot compare decimals with different scales', 'All candidate values must share the same scale');
          }
          if (item.kind === 'declit' && !stampDecLit(argExpr, scale, unit, diags)) return null;
        }
        return { kind: 'bool' };
      }
      for (let i = 1; i < tys.length; i++) {
        const item = tys[i] as RType;
        const r = comparable(target, item);
        if (r === 'not_member') {
          const valid = target.kind === 'enum' ? ' (valid members: ' + target.values.join(', ') + ')' : '';
          diags.push(
            diag(
              'E_ENUM_MEMBER',
              unit,
              (e.args[i] as Expr).span,
              'String literal is not a member of this enum' + valid,
              'Use only declared enum members',
            ),
          );
          return null;
        }
        if (r === 'bad') {
          return castError(
            'in cannot compare ' + typeLabel(target) + ' with ' + typeLabel(item) + ': implicit casts are forbidden',
            'All candidate values in in must match the type of the first argument',
          );
        }
      }
      return { kind: 'bool' };
    }
    case 'min':
    case 'max': {
      const x = a as RType;
      const y = b as RType;
      if (x.kind === 'int' && y.kind === 'int') {
        return { kind: 'int', min: Math.min(x.min, y.min), max: Math.max(x.max, y.max) };
      }
      if (isDecKind(x) || isDecKind(y)) {
        const pair = unifyDecimalPair(e.args[0] as Expr, x, e.args[1] as Expr, y, unit, e.span, diags);
        if (!pair) return null;
        return { kind: 'decimal', min: Math.min(pair[0].min, pair[1].min), max: Math.max(pair[0].max, pair[1].max), scale: pair[0].scale };
      }
      return castError(e.op + ' only supports (int, int) or (decimal, decimal), got (' + typeLabel(x) + ', ' + typeLabel(y) + ')', 'Make both operands int or decimal with matching scale');
    }
    case 'abs': {
      const x = a as RType;
      if (x.kind === 'int') {
        const minAbs = x.min <= 0 && x.max >= 0 ? 0 : Math.min(Math.abs(x.min), Math.abs(x.max));
        const maxAbs = Math.max(Math.abs(x.min), Math.abs(x.max));
        return { kind: 'int', min: minAbs, max: maxAbs };
      }
      if (x.kind === 'decimal') {
        const minAbs = x.min <= 0 && x.max >= 0 ? 0 : Math.min(Math.abs(x.min), Math.abs(x.max));
        const maxAbs = Math.max(Math.abs(x.min), Math.abs(x.max));
        return { kind: 'decimal', min: minAbs, max: maxAbs, scale: x.scale };
      }
      if (x.kind === 'declit') {
        const scale = Math.max(fracLength(x.raw), 1);
        const stamped = stampDecLit(e.args[0] as Expr, scale, unit, diags);
        if (!stamped) return null;
        return { kind: 'decimal', min: Math.abs(stamped.min), max: Math.abs(stamped.max), scale };
      }
      return castError('abs only accepts int or decimal, got ' + typeLabel(x), 'Pass an int or decimal to abs');
    }
    case 'trim':
    case 'upper':
    case 'lower': {
      const x = a as RType;
      if (x.kind === 'str') {
        return e.op === 'trim' ? { kind: 'str', min: 0, max: x.max } : { kind: 'str', min: x.min, max: x.max };
      }
      if (x.kind === 'strlit') {
        const l = Array.from(x.value).length;
        return e.op === 'trim' ? { kind: 'str', min: 0, max: l } : { kind: 'str', min: l, max: l };
      }
      return castError(e.op + ' only accepts str, got ' + typeLabel(x), 'Pass a str to ' + e.op);
    }
    case 'if': {
      const cond = tys[0] as RType;
      const th = tys[1] as RType;
      const el = tys[2] as RType;
      if (cond.kind !== 'bool') {
        return castError('First argument (condition) of if must be bool, got ' + typeLabel(cond), 'Write an explicit comparison');
      }
      const cpLen = (s: string): number => Array.from(s).length;
      if (th.kind === 'strlit' && el.kind === 'strlit') {
        return { kind: 'str', min: Math.min(cpLen(th.value), cpLen(el.value)), max: Math.max(cpLen(th.value), cpLen(el.value)) };
      }
      if ((th.kind === 'strlit' && el.kind === 'str') || (el.kind === 'strlit' && th.kind === 'str')) {
        const lit = (th.kind === 'strlit' ? th : el) as { kind: 'strlit'; value: string };
        const st = (th.kind === 'str' ? th : el) as { kind: 'str'; min: number; max: number };
        const l = cpLen(lit.value);
        return { kind: 'str', min: Math.min(l, st.min), max: Math.max(l, st.max) };
      }
      if ((th.kind === 'strlit' && el.kind === 'enum') || (el.kind === 'strlit' && th.kind === 'enum')) {
        const lit = (th.kind === 'strlit' ? th : el) as { kind: 'strlit'; value: string };
        const en = (th.kind === 'enum' ? th : el) as { kind: 'enum'; values: string[]; name: string };
        if (!en.values.includes(lit.value)) {
          diags.push(diag('E_ENUM_MEMBER', unit, e.span, 'String "' + lit.value + '" is not a member of enum ' + en.name));
          return null;
        }
        return en;
      }
      if (isDecKind(th) || isDecKind(el)) {
        const pair = unifyDecimalPair(e.args[1] as Expr, th, e.args[2] as Expr, el, unit, e.span, diags);
        if (!pair) return null;
        return { kind: 'decimal', min: Math.min(pair[0].min, pair[1].min), max: Math.max(pair[0].max, pair[1].max), scale: pair[0].scale };
      }
      if (th.kind !== el.kind) {
        return castError('if branches have different types: ' + typeLabel(th) + ' vs ' + typeLabel(el) + ' (implicit casts are forbidden)', 'Both branches must return the same type');
      }
      if (th.kind === 'int' && el.kind === 'int') return { kind: 'int', min: Math.min(th.min, el.min), max: Math.max(th.max, el.max) };
      if (th.kind === 'str' && el.kind === 'str') return { kind: 'str', min: Math.min(th.min, el.min), max: Math.max(th.max, el.max) };
      if (th.kind === 'enum' && el.kind === 'enum') {
        if (!sameEnum(th, el)) return castError('if branches return different enum types', 'Use the same enum type in both branches');
        return th;
      }
      return th;
    }
  }
  return null;
}

// ---------- Shared rule / transform checks ----------

function checkFieldList(
  fields: InputDecl[],
  what: string,
  unit: string,
  ctx: TypeCtx,
  env?: Env,
): { name: string; ty: RType }[] {
  const diags = ctx.diags;
  const seen = new Set<string>();
  const resolved: { name: string; ty: RType }[] = [];
  for (const f of fields) {
    if (!IDENT.test(f.name) || RESERVED_WORDS.has(f.name)) {
      diags.push(diag('E_BAD_IDENTIFIER', unit, f.span, 'Invalid ' + what + ' name ' + f.name + ' (must be lowercase alphanumeric/underscore and not a reserved word)'));
    }
    if (seen.has(f.name)) {
      diags.push(diag('E_DUPLICATE', unit, f.span, 'Duplicate ' + what + ' name ' + f.name));
      continue;
    }
    seen.add(f.name);
    const ty = resolveRef(f.type, '', unit, ctx);
    if (ty) {
      env?.types.set(f.name, ty);
      resolved.push({ name: f.name, ty });
    } else {
      env?.bad.add(f.name);
    }
  }
  return resolved;
}

function checkRequiresList(requires: RequireClause[], unit: string, env: Env, diags: Diagnostic[]): void {
  const codes = new Set<string>();
  for (const req of requires) {
    if (req.code.trim() === '') {
      diags.push(diag('E_EMPTY_ERROR_CODE', unit, req.span, 'require error code cannot be empty'));
    } else if (codes.has(req.code)) {
      diags.push(diag('E_DUPLICATE', unit, req.span, 'Duplicate error code in the same unit: ' + req.code, 'Each require must have a unique error code'));
    }
    codes.add(req.code);
    const ty = infer(req.expr, env, unit, diags);
    if (ty && ty.kind !== 'bool') {
      diags.push(
        diag('E_IMPLICIT_CAST_FORBIDDEN', unit, req.span, 'require condition must be bool, got ' + typeLabel(ty), 'Write an explicit comparison such as (> x 0)'),
      );
    }
  }
}

function checkEnumEmitExpr(
  expr: Expr,
  targetEnum: Extract<RType, { kind: 'enum' }>,
  env: Env,
  field: string,
  unit: string,
  diags: Diagnostic[],
): boolean {
  if (expr.kind === 'str') {
    if (!targetEnum.values.includes(expr.value)) {
      diags.push(
        diag(
          'E_ENUM_MEMBER',
          unit,
          expr.span,
          'Value "' + expr.value + '" emitted for ' + field + ' is not a member of enum ' + (targetEnum.name || field),
          'Valid members: ' + targetEnum.values.join(', '),
        ),
      );
      return false;
    }
    expr.ty = targetEnum;
    return true;
  }
  if (expr.kind === 'call' && expr.op === 'if') {
    const [cond, th, el] = expr.args as [Expr, Expr, Expr];
    const condTy = infer(cond, env, unit, diags);
    let ok = true;
    if (condTy && condTy.kind !== 'bool') {
      diags.push(diag('E_IMPLICIT_CAST_FORBIDDEN', unit, cond.span, 'First argument (condition) of if must be bool, got ' + typeLabel(condTy), 'Write an explicit comparison'));
      ok = false;
    } else if (!condTy) {
      ok = false;
    }
    const okTh = checkEnumEmitExpr(th, targetEnum, env, field, unit, diags);
    const okEl = checkEnumEmitExpr(el, targetEnum, env, field, unit, diags);
    if (ok && okTh && okEl) {
      expr.ty = targetEnum;
      return true;
    }
    return false;
  }
  const actual = infer(expr, env, unit, diags);
  if (!actual) return false;
  if (actual.kind === 'enum' && sameEnum(actual, targetEnum)) return true;
  diags.push(
    diag(
      'E_IMPLICIT_CAST_FORBIDDEN',
      unit,
      expr.span,
      'emit ' + field + ' type mismatch: expected ' + typeLabel(targetEnum) + ', got ' + typeLabel(actual) + ' (implicit casts are forbidden)',
    ),
  );
  return false;
}

function checkEmitExpr(expr: Expr, actual: RType, target: RType, span: Span, field: string, unit: string, diags: Diagnostic[]): void {
  if (actual.kind === 'strlit') {
    if (target.kind === 'str') return;
    if (target.kind === 'enum') {
      if (!target.values.includes(actual.value)) {
        diags.push(diag('E_ENUM_MEMBER', unit, span, 'Value "' + actual.value + '" emitted for ' + field + ' is not a member of this enum'));
      }
      return;
    }
    diags.push(diag('E_IMPLICIT_CAST_FORBIDDEN', unit, span, 'emit ' + field + ' expects ' + typeLabel(target) + ', cannot emit a string literal (implicit casts are forbidden)'));
    return;
  }
  if (actual.kind === 'declit') {
    if (target.kind === 'decimal') {
      stampDecLit(expr, target.scale, unit, diags);
      return;
    }
    diags.push(diag('E_IMPLICIT_CAST_FORBIDDEN', unit, span, 'emit ' + field + ' expects ' + typeLabel(target) + ', cannot emit a decimal literal (implicit casts are forbidden)'));
    return;
  }
  if (actual.kind !== target.kind || (actual.kind === 'enum' && target.kind === 'enum' && !sameEnum(actual, target))) {
    diags.push(
      diag('E_IMPLICIT_CAST_FORBIDDEN', unit, span, 'emit ' + field + ' type mismatch: expected ' + typeLabel(target) + ', got ' + typeLabel(actual) + ' (implicit casts are forbidden)'),
    );
    return;
  }
  if (actual.kind === 'decimal' && target.kind === 'decimal' && actual.scale !== target.scale) {
    diags.push(
      diag(
        'E_IMPLICIT_CAST_FORBIDDEN',
        unit,
        span,
        'emit ' + field + ' decimal scale mismatch: expected ' + target.scale + ', got ' + actual.scale + ' (implicit casts are forbidden)',
      ),
    );
  }
}

function checkRule(rule: RuleDecl, ctx: TypeCtx, seen: Set<string>): void {
  const diags = ctx.diags;
  const unit = rule.name;
  if (!IDENT.test(rule.name)) diags.push(diag('E_BAD_IDENTIFIER', unit, rule.span, 'rule name must be lowercase alphanumeric/underscore starting with a letter'));
  if (seen.has(rule.name)) diags.push(diag('E_DUPLICATE', unit, rule.span, 'Duplicate rule / transform name ' + rule.name));
  seen.add(rule.name);

  const env: Env = { types: new Map(), bad: new Set() };
  rule.resolved = checkFieldList(rule.inputs, 'input', unit, ctx, env);
  checkRequiresList(rule.requires, unit, env, diags);
}

function checkTransform(tr: TransformDecl, ctx: TypeCtx, seen: Set<string>): void {
  const diags = ctx.diags;
  const unit = tr.name;
  if (!IDENT.test(tr.name)) diags.push(diag('E_BAD_IDENTIFIER', unit, tr.span, 'transform name must be lowercase alphanumeric/underscore starting with a letter'));
  if (seen.has(tr.name)) diags.push(diag('E_DUPLICATE', unit, tr.span, 'Duplicate rule / transform name ' + tr.name));
  seen.add(tr.name);

  const env: Env = { types: new Map(), bad: new Set() };
  tr.resolvedInputs = checkFieldList(tr.inputs, 'input', unit, ctx, env);
  tr.resolvedOutputs = checkFieldList(tr.outputs, 'output', unit, ctx);
  checkRequiresList(tr.requires, unit, env, diags);

  const outMap = new Map(tr.resolvedOutputs.map((o) => [o.name, o.ty]));
  const emitted = new Set<string>();
  for (const em of tr.emits) {
    const target = outMap.get(em.field);
    if (!target) {
      if (!tr.outputs.some((o) => o.name === em.field)) {
        diags.push(diag('E_ISOLATION_VIOLATION', unit, em.span, 'Emitted field ' + em.field + ' is not declared in this transform\'s (outputs ...)'));
      }
      continue;
    }
    if (emitted.has(em.field)) {
      diags.push(diag('E_DUPLICATE', unit, em.span, 'Output field ' + em.field + ' is emitted more than once'));
      continue;
    }
    emitted.add(em.field);
    if (target.kind === 'enum') {
      checkEnumEmitExpr(em.expr, target, env, em.field, unit, diags);
    } else {
      const actual = infer(em.expr, env, unit, diags);
      if (actual) checkEmitExpr(em.expr, actual, target, em.span, em.field, unit, diags);
    }
  }
  for (const o of tr.outputs) {
    if (!emitted.has(o.name)) {
      diags.push(diag('E_MISSING_OUTPUT', unit, tr.span, 'Output field ' + o.name + ' has no corresponding (emit ' + o.name + ' ...)', 'Add (emit ' + o.name + ' <expr>)'));
    }
  }
}

// ---------- flow ----------

function checkFlow(flow: FlowDecl, seen: Set<string>, knownRules: Set<string>, diags: Diagnostic[]): void {
  const unit = flow.name;
  if (!IDENT.test(flow.name)) {
    diags.push(diag('E_BAD_IDENTIFIER', unit, flow.span, 'flow name must be lowercase alphanumeric/underscore starting with a letter'));
  }
  if (seen.has(flow.name)) diags.push(diag('E_DUPLICATE', unit, flow.span, 'Duplicate flow name ' + flow.name));
  seen.add(flow.name);

  const dupCheck = (names: string[], what: string): Set<string> => {
    const set = new Set<string>();
    for (const n of names) {
      if (!IDENT.test(n)) diags.push(diag('E_BAD_IDENTIFIER', unit, flow.span, 'Invalid ' + what + ' name ' + n + ' (must be lowercase alphanumeric/underscore)'));
      if (set.has(n)) diags.push(diag('E_DUPLICATE', unit, flow.stateSpans[n] ?? flow.span, 'Duplicate ' + what + ' ' + n));
      set.add(n);
    }
    return set;
  };

  const states = dupCheck(flow.states, 'state');
  const effects = dupCheck(flow.effects, 'effect');
  const gates = dupCheck(flow.gates, 'gate');
  const budgets = new Map<string, number>();
  for (const b of flow.budgets) {
    if (!IDENT.test(b.name)) diags.push(diag('E_BAD_IDENTIFIER', unit, b.span, 'Invalid budget name ' + b.name + ' (must be lowercase alphanumeric/underscore)'));
    if (budgets.has(b.name)) diags.push(diag('E_DUPLICATE', unit, b.span, 'Duplicate budget ' + b.name));
    if (!Number.isInteger(b.limit) || b.limit < 1) {
      diags.push(diag('E_BAD_MAX_LOOPS', unit, b.span, 'budget ' + b.name + ' limit must be an integer >= 1'));
    }
    budgets.set(b.name, b.limit);
  }
  if (flow.states.length === 0) diags.push(diag('E_SYNTAX', unit, flow.span, 'states cannot be empty'));

  if (flow.start !== '' && !states.has(flow.start)) {
    diags.push(diag('E_UNKNOWN_STATE', unit, flow.span, 'start state ' + flow.start + ' is not in states'));
  }
  for (const e of flow.ends) {
    if (!states.has(e)) diags.push(diag('E_UNKNOWN_STATE', unit, flow.span, 'end state ' + e + ' is not in states'));
  }
  for (const rg of flow.requireGates) {
    if (!effects.has(rg.effect)) {
      diags.push(diag('E_ISOLATION_VIOLATION', unit, rg.span, 'Effect ' + rg.effect + ' in require_gate is not declared in this flow\'s (effects ...)', 'Add (effects ... ' + rg.effect + ') to the flow'));
    }
    if (!gates.has(rg.gate)) {
      diags.push(diag('E_ISOLATION_VIOLATION', unit, rg.span, 'Gate ' + rg.gate + ' in require_gate is not declared in this flow\'s (gates ...)', 'Add (gates ... ' + rg.gate + ') to the flow'));
    }
  }
  for (const rr of flow.requireRules) {
    if (!effects.has(rr.effect)) {
      diags.push(diag('E_ISOLATION_VIOLATION', unit, rr.span, 'Effect ' + rr.effect + ' in require_rule is not declared in this flow\'s (effects ...)', 'Add (effects ... ' + rr.effect + ') to the flow'));
    }
    if (!knownRules.has(rr.rule)) {
      diags.push(diag('E_UNKNOWN_RULE', unit, rr.span, 'Rule ' + rr.rule + ' referenced by require_rule does not exist in this file', 'Declare (rule ' + rr.rule + ' ...) or (transform ' + rr.rule + ' ...) in the same file'));
    }
  }

  const keys = new Set<string>();
  for (const edge of flow.edges) {
    if (!states.has(edge.from)) diags.push(diag('E_UNKNOWN_STATE', unit, edge.span, 'edge source state ' + edge.from + ' is not in states'));
    if (!states.has(edge.to)) diags.push(diag('E_UNKNOWN_STATE', unit, edge.span, 'edge target state ' + edge.to + ' is not in states'));
    for (const g of edge.passes) {
      if (!gates.has(g)) diags.push(diag('E_ISOLATION_VIOLATION', unit, edge.span, 'Gate ' + g + ' in passes is not declared in this flow\'s (gates ...)', 'Add (gates ... ' + g + ') to the flow'));
    }
    for (const g of edge.clearsGates) {
      if (!gates.has(g)) diags.push(diag('E_ISOLATION_VIOLATION', unit, edge.span, 'Gate ' + g + ' in clears_gates is not declared in this flow\'s (gates ...)', 'Add (gates ... ' + g + ') to the flow'));
    }
    for (const rn of edge.clearsRules) {
      if (!knownRules.has(rn)) diags.push(diag('E_UNKNOWN_RULE', unit, edge.span, 'Rule ' + rn + ' referenced by clears_rules does not exist in this file', 'Declare (rule ' + rn + ' ...) or (transform ' + rn + ' ...) in the same file'));
    }
    for (const ef of edge.effects) {
      if (!effects.has(ef)) diags.push(diag('E_ISOLATION_VIOLATION', unit, edge.span, 'Effect ' + ef + ' in effects is not declared in this flow\'s (effects ...)', 'Add (effects ... ' + ef + ') to the flow'));
    }
    for (const rn of edge.requiresRules) {
      if (!knownRules.has(rn)) diags.push(diag('E_UNKNOWN_RULE', unit, edge.span, 'Rule ' + rn + ' referenced by requires_rule does not exist in this file', 'Declare (rule ' + rn + ' ...) or (transform ' + rn + ' ...) in the same file'));
    }
    for (const b of edge.usesBudgets) {
      if (!budgets.has(b)) diags.push(diag('E_ISOLATION_VIOLATION', unit, edge.span, 'Budget ' + b + ' in uses_budget is not declared in this flow\'s (budget ' + b + ' N)', 'Add (budget ' + b + ' <limit>) to the flow'));
    }
    if (edge.maxLoops !== null && (!Number.isInteger(edge.maxLoops) || edge.maxLoops < 1)) {
      diags.push(diag('E_BAD_MAX_LOOPS', unit, edge.span, 'max_loops must be an integer >= 1'));
    }
    if (edge.action !== '') {
      const key = edge.from + '\u0000' + edge.action;
      if (keys.has(key)) {
        diags.push(
          diag('E_NONDETERMINISTIC_EDGE', unit, edge.span, 'State ' + edge.from + ' already has an outgoing edge for action "' + edge.action + '"', 'Use a distinct action name'),
        );
      }
      keys.add(key);
    }
  }
}

// ---------- Entry ----------

export function checkProgram(ast: ProgramAst): Diagnostic[] {
  const diags: Diagnostic[] = [];
  const ctx: TypeCtx = { decls: new Map(), cache: new Map(), visiting: new Set(), diags };

  for (const decl of ast.types) {
    if (!TYPE_NAME.test(decl.name) || RESERVED_TYPES.has(decl.name)) {
      diags.push(diag('E_BAD_IDENTIFIER', decl.name, decl.span, 'Invalid type name ' + decl.name + ' (must be alphanumeric/underscore and not int/str/bool/date/enum)'));
    }
    if (ctx.decls.has(decl.name)) {
      diags.push(diag('E_DUPLICATE', decl.name, decl.span, 'Duplicate type name ' + decl.name));
      continue;
    }
    ctx.decls.set(decl.name, decl);
  }
  for (const decl of ctx.decls.values()) resolveNamed(decl.name, decl.span, decl.name, ctx);

  const ruleNames = new Set<string>();
  for (const rule of ast.rules) checkRule(rule, ctx, ruleNames);
  for (const tr of ast.transforms) checkTransform(tr, ctx, ruleNames);
  const flowNames = new Set<string>();
  for (const flow of ast.flows) checkFlow(flow, flowNames, ruleNames, diags);
  return diags;
}
