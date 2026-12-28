/**
 * 靜態檢查器：型別、禁止隱式轉換、強局部隔離。
 * 每個 rule 只能看見自己 (inputs ...) 宣告的變數；flow 的狀態 / 閘門 / 副作用必須在自己區塊內宣告。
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
/** 不可當成變數名：會和語言 / SMT-LIB2 關鍵字衝突。 */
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
  /** 型別本身就有錯的輸入：用到它時不再重複報錯。 */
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
      return '字串字面量 "' + t.value + '"';
    case 'declit':
      return '小數字面量 ' + t.raw;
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

// ---------- 型別解析 ----------

function resolveSpec(spec: TypeSpec, name: string, span: Span, unit: string, diags: Diagnostic[]): RType | null {
  switch (spec.kind) {
    case 'int':
      if (spec.min > spec.max) {
        diags.push(diag('E_TYPE_RANGE', unit, span, '(int ' + spec.min + ' ' + spec.max + ') 最小值大於最大值'));
        return null;
      }
      return { kind: 'int', min: spec.min, max: spec.max };
    case 'decimal': {
      if (!Number.isInteger(spec.scale) || spec.scale < 1 || spec.scale > 6) {
        diags.push(diag('E_TYPE_RANGE', unit, span, '(decimal ...) 小數位數 scale 必須是 1 到 6 的整數'));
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
              ? '(decimal ...) 上下界的小數位數超過 scale ' + spec.scale
              : '(decimal ...) 上下界換算後超出安全範圍（±10^10）',
          ),
        );
        return null;
      }
      if (minRes.value > maxRes.value) {
        diags.push(diag('E_TYPE_RANGE', unit, span, '(decimal ' + spec.minRaw + ' ' + spec.maxRaw + ' ' + spec.scale + ') 最小值大於最大值'));
        return null;
      }
      return { kind: 'decimal', min: minRes.value, max: maxRes.value, scale: spec.scale };
    }
    case 'str':
      if (spec.min < 0 || spec.min > spec.max) {
        diags.push(diag('E_TYPE_RANGE', unit, span, '(str ' + spec.min + ' ' + spec.max + ') 長度範圍不合法（需 0 <= 最小 <= 最大）'));
        return null;
      }
      return { kind: 'str', min: spec.min, max: spec.max };
    case 'bool':
      return { kind: 'bool' };
    case 'date':
      return { kind: 'date' };
    case 'enum': {
      if (spec.values.length === 0) {
        diags.push(diag('E_TYPE_ENUM', unit, span, 'enum 不能是空的'));
        return null;
      }
      if (new Set(spec.values).size !== spec.values.length) {
        diags.push(diag('E_TYPE_ENUM', unit, span, 'enum 成員不可重複'));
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
    ctx.diags.push(diag('E_UNKNOWN_TYPE', unit, span, '未宣告的型別 ' + name, '先用 (type ' + name + ' ...) 宣告，或直接寫內嵌型別'));
    return null;
  }
  if (ctx.visiting.has(name)) {
    ctx.diags.push(diag('E_TYPE_CYCLE', unit, decl.span, '型別 ' + name + ' 循環引用'));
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

// ---------- 運算式型別推導 ----------

function sameEnum(a: RType, b: RType): boolean {
  if (a.kind !== 'enum' || b.kind !== 'enum') return false;
  return [...a.values].sort().join('\u0000') === [...b.values].sort().join('\u0000');
}

/** 兩個型別能不能用 = / != 比較（不允許任何隱式轉換）。 */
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
          ? '小數字面量 ' + expr.raw + ' 超過目標 decimal 的小數位數 ' + scale
          : '小數字面量 ' + expr.raw + ' 超出安全範圍',
        res.reason === 'precision' ? '減少小數位數或調大 decimal 的 scale' : undefined,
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
        '無法混用 ' + typeLabel(t0) + ' 與 ' + typeLabel(t1) + '（禁止隱式轉換）',
        '兩邊必須同為 int 或同為相同 scale 的 decimal',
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
          '兩個 decimal 的小數位數不同（scale ' + t0.scale + ' vs ' + t1.scale + '，禁止隱式轉換）',
          '讓兩邊使用相同的 decimal scale',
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
            '變數 ' + e.name + ' 不在此 rule 的 (inputs ...) 內；rule 只能存取自己宣告的輸入',
            '在 (inputs ...) 加上 (' + e.name + ' <型別>)，不要依賴外部變數',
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
        diags.push(diag('E_ENUM_MEMBER', unit, e.span, '字串字面量不是該 enum 的成員', '只能和 enum 宣告過的成員比較'));
        return null;
      }
      return castError(
        '無法比較 ' + typeLabel(a as RType) + ' 與 ' + typeLabel(b as RType) + '：本語言禁止隱式轉換',
        '兩邊必須是同一型別；需要不同型別請在輸入端宣告正確的型別',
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
        e.op + ' 只能比較 (int, int)、(decimal, decimal) 或 (date, date)，但這是 (' + typeLabel(x) + ', ' + typeLabel(y) + ')',
        '兩邊改成同為 int、同 scale 的 decimal 或同為 date',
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
      return castError(e.op + ' 只能用在 (int, int) 或 (decimal, decimal)，但這是 (' + typeLabel(x) + ', ' + typeLabel(y) + ')', '兩邊都改成 int 或相同 scale 的 decimal');
    }
    case 'len': {
      const x = a as RType;
      if (x.kind === 'str' || x.kind === 'strlit') return { kind: 'int', min: 0, max: Number.MAX_SAFE_INTEGER };
      return castError('len 只能用在 str，但這是 ' + typeLabel(x), 'len 的參數必須是 str 型別的輸入');
    }
    case 'and':
    case 'or':
    case 'not':
    case 'implies': {
      for (const t of tys as RType[]) {
        if (t.kind !== 'bool') {
          return castError(e.op + ' 的每個參數都必須是 bool，但出現 ' + typeLabel(t), '把非 bool 的值先寫成明確的比較式，例如 (> x 0)');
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
        'date_diff 只能用在 (date, date)，但這是 (' + typeLabel(x) + ', ' + typeLabel(y) + ')',
        '兩個參數都必須是 date 型別或 (date "YYYY-MM-DD")',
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
            return castError('in 無法比較 ' + typeLabel(target) + ' 與 ' + typeLabel(item) + '：本語言禁止隱式轉換', 'in 的所有候選值都必須與第一個參數同型別');
          }
          if (item.kind === 'decimal' && item.scale !== scale) {
            return castError('in 無法比較不同小數位數的 decimal', '所有候選值必須同 scale');
          }
          if (item.kind === 'declit' && !stampDecLit(argExpr, scale, unit, diags)) return null;
        }
        return { kind: 'bool' };
      }
      for (let i = 1; i < tys.length; i++) {
        const item = tys[i] as RType;
        const r = comparable(target, item);
        if (r === 'not_member') {
          const valid = target.kind === 'enum' ? '（合法成員：' + target.values.join(', ') + '）' : '';
          diags.push(
            diag(
              'E_ENUM_MEMBER',
              unit,
              (e.args[i] as Expr).span,
              '字串字面量不是該 enum 的成員' + valid,
              '只能使用 enum 宣告過的成員',
            ),
          );
          return null;
        }
        if (r === 'bad') {
          return castError(
            'in 無法比較 ' + typeLabel(target) + ' 與 ' + typeLabel(item) + '：本語言禁止隱式轉換',
            'in 的所有候選值都必須與第一個參數同型別',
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
      return castError(e.op + ' 只能用在 (int, int) 或 (decimal, decimal)，但這是 (' + typeLabel(x) + ', ' + typeLabel(y) + ')', '兩邊都改成 int 或相同 scale 的 decimal');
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
      return castError('abs 只能用在 int 或 decimal，但這是 ' + typeLabel(x), 'abs 的參數必須是 int 或 decimal');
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
      return castError(e.op + ' 只能用在 str，但這是 ' + typeLabel(x), e.op + ' 的參數必須是 str');
    }
    case 'if': {
      const cond = tys[0] as RType;
      const th = tys[1] as RType;
      const el = tys[2] as RType;
      if (cond.kind !== 'bool') {
        return castError('if 的第 1 個條件參數必須是 bool，但這是 ' + typeLabel(cond), '寫成明確的比較式');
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
          diags.push(diag('E_ENUM_MEMBER', unit, e.span, '字串 "' + lit.value + '" 不是 enum ' + en.name + ' 的成員'));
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
        return castError('if 的兩個分支型別不同：' + typeLabel(th) + ' 與 ' + typeLabel(el) + '（禁止隱式轉換）', '兩個分支必須回傳相同型別');
      }
      if (th.kind === 'int' && el.kind === 'int') return { kind: 'int', min: Math.min(th.min, el.min), max: Math.max(th.max, el.max) };
      if (th.kind === 'str' && el.kind === 'str') return { kind: 'str', min: Math.min(th.min, el.min), max: Math.max(th.max, el.max) };
      if (th.kind === 'enum' && el.kind === 'enum') {
        if (!sameEnum(th, el)) return castError('if 兩個分支的 enum 型別不同', '改用同一個 enum 型別');
        return th;
      }
      return th;
    }
  }
  return null;
}

// ---------- rule / transform 共用檢查 ----------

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
      diags.push(diag('E_BAD_IDENTIFIER', unit, f.span, what + '名稱 ' + f.name + ' 不合法（小寫英數底線、不可是保留字）'));
    }
    if (seen.has(f.name)) {
      diags.push(diag('E_DUPLICATE', unit, f.span, '重複的' + what + '名稱 ' + f.name));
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
      diags.push(diag('E_EMPTY_ERROR_CODE', unit, req.span, 'require 的錯誤碼不可為空'));
    } else if (codes.has(req.code)) {
      diags.push(diag('E_DUPLICATE', unit, req.span, '同一個區塊內錯誤碼重複：' + req.code, '每條 require 要有獨一無二的錯誤碼'));
    }
    codes.add(req.code);
    const ty = infer(req.expr, env, unit, diags);
    if (ty && ty.kind !== 'bool') {
      diags.push(
        diag('E_IMPLICIT_CAST_FORBIDDEN', unit, req.span, 'require 的條件必須是 bool，但這是 ' + typeLabel(ty), '寫成明確的比較式，例如 (> x 0)'),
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
          'emit ' + field + ' 的值 "' + expr.value + '" 不是 enum ' + (targetEnum.name || field) + ' 的成員',
          '合法成員：' + targetEnum.values.join(', '),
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
      diags.push(diag('E_IMPLICIT_CAST_FORBIDDEN', unit, cond.span, 'if 的第 1 個條件參數必須是 bool，但這是 ' + typeLabel(condTy), '寫成明確的比較式'));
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
      'emit ' + field + ' 型別不符：需要 ' + typeLabel(targetEnum) + '，但算出 ' + typeLabel(actual) + '（禁止隱式轉換）',
    ),
  );
  return false;
}

function checkEmitExpr(expr: Expr, actual: RType, target: RType, span: Span, field: string, unit: string, diags: Diagnostic[]): void {
  if (actual.kind === 'strlit') {
    if (target.kind === 'str') return;
    if (target.kind === 'enum') {
      if (!target.values.includes(actual.value)) {
        diags.push(diag('E_ENUM_MEMBER', unit, span, 'emit ' + field + ' 的值 "' + actual.value + '" 不是該 enum 的成員'));
      }
      return;
    }
    diags.push(diag('E_IMPLICIT_CAST_FORBIDDEN', unit, span, 'emit ' + field + ' 需要 ' + typeLabel(target) + '，不能給字串字面量（禁止隱式轉換）'));
    return;
  }
  if (actual.kind === 'declit') {
    if (target.kind === 'decimal') {
      stampDecLit(expr, target.scale, unit, diags);
      return;
    }
    diags.push(diag('E_IMPLICIT_CAST_FORBIDDEN', unit, span, 'emit ' + field + ' 需要 ' + typeLabel(target) + '，不能給小數字面量（禁止隱式轉換）'));
    return;
  }
  if (actual.kind !== target.kind || (actual.kind === 'enum' && target.kind === 'enum' && !sameEnum(actual, target))) {
    diags.push(
      diag('E_IMPLICIT_CAST_FORBIDDEN', unit, span, 'emit ' + field + ' 型別不符：需要 ' + typeLabel(target) + '，但算出 ' + typeLabel(actual) + '（禁止隱式轉換）'),
    );
    return;
  }
  if (actual.kind === 'decimal' && target.kind === 'decimal' && actual.scale !== target.scale) {
    diags.push(
      diag(
        'E_IMPLICIT_CAST_FORBIDDEN',
        unit,
        span,
        'emit ' + field + ' 的 decimal scale 不符：需要 ' + target.scale + '，但算出 ' + actual.scale + '（禁止隱式轉換）',
      ),
    );
  }
}

function checkRule(rule: RuleDecl, ctx: TypeCtx, seen: Set<string>): void {
  const diags = ctx.diags;
  const unit = rule.name;
  if (!IDENT.test(rule.name)) diags.push(diag('E_BAD_IDENTIFIER', unit, rule.span, 'rule 名稱必須是小寫英數底線（以字母開頭）'));
  if (seen.has(rule.name)) diags.push(diag('E_DUPLICATE', unit, rule.span, '重複的 rule / transform 名稱 ' + rule.name));
  seen.add(rule.name);

  const env: Env = { types: new Map(), bad: new Set() };
  rule.resolved = checkFieldList(rule.inputs, '輸入', unit, ctx, env);
  checkRequiresList(rule.requires, unit, env, diags);
}

function checkTransform(tr: TransformDecl, ctx: TypeCtx, seen: Set<string>): void {
  const diags = ctx.diags;
  const unit = tr.name;
  if (!IDENT.test(tr.name)) diags.push(diag('E_BAD_IDENTIFIER', unit, tr.span, 'transform 名稱必須是小寫英數底線（以字母開頭）'));
  if (seen.has(tr.name)) diags.push(diag('E_DUPLICATE', unit, tr.span, '重複的 rule / transform 名稱 ' + tr.name));
  seen.add(tr.name);

  const env: Env = { types: new Map(), bad: new Set() };
  tr.resolvedInputs = checkFieldList(tr.inputs, '輸入', unit, ctx, env);
  tr.resolvedOutputs = checkFieldList(tr.outputs, '輸出', unit, ctx);
  checkRequiresList(tr.requires, unit, env, diags);

  const outMap = new Map(tr.resolvedOutputs.map((o) => [o.name, o.ty]));
  const emitted = new Set<string>();
  for (const em of tr.emits) {
    const target = outMap.get(em.field);
    if (!target) {
      if (!tr.outputs.some((o) => o.name === em.field)) {
        diags.push(diag('E_ISOLATION_VIOLATION', unit, em.span, 'emit 的欄位 ' + em.field + ' 不在此 transform 的 (outputs ...) 內'));
      }
      continue;
    }
    if (emitted.has(em.field)) {
      diags.push(diag('E_DUPLICATE', unit, em.span, '輸出欄位 ' + em.field + ' 被 emit 超過一次'));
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
      diags.push(diag('E_MISSING_OUTPUT', unit, tr.span, '輸出欄位 ' + o.name + ' 沒有對應的 (emit ' + o.name + ' ...)', '補上 (emit ' + o.name + ' <運算式>)'));
    }
  }
}

// ---------- flow ----------

function checkFlow(flow: FlowDecl, seen: Set<string>, knownRules: Set<string>, diags: Diagnostic[]): void {
  const unit = flow.name;
  if (!IDENT.test(flow.name)) {
    diags.push(diag('E_BAD_IDENTIFIER', unit, flow.span, 'flow 名稱必須是小寫英數底線（以字母開頭）'));
  }
  if (seen.has(flow.name)) diags.push(diag('E_DUPLICATE', unit, flow.span, '重複的 flow 名稱 ' + flow.name));
  seen.add(flow.name);

  const dupCheck = (names: string[], what: string): Set<string> => {
    const set = new Set<string>();
    for (const n of names) {
      if (!IDENT.test(n)) diags.push(diag('E_BAD_IDENTIFIER', unit, flow.span, what + ' 名稱 ' + n + ' 不合法（小寫英數底線）'));
      if (set.has(n)) diags.push(diag('E_DUPLICATE', unit, flow.stateSpans[n] ?? flow.span, '重複的' + what + ' ' + n));
      set.add(n);
    }
    return set;
  };

  const states = dupCheck(flow.states, '狀態');
  const effects = dupCheck(flow.effects, '副作用');
  const gates = dupCheck(flow.gates, '閘門');
  const budgets = new Map<string, number>();
  for (const b of flow.budgets) {
    if (!IDENT.test(b.name)) diags.push(diag('E_BAD_IDENTIFIER', unit, b.span, 'budget 名稱 ' + b.name + ' 不合法（小寫英數底線）'));
    if (budgets.has(b.name)) diags.push(diag('E_DUPLICATE', unit, b.span, '重複的 budget ' + b.name));
    if (!Number.isInteger(b.limit) || b.limit < 1) {
      diags.push(diag('E_BAD_MAX_LOOPS', unit, b.span, 'budget ' + b.name + ' 的上限必須是 >= 1 的整數'));
    }
    budgets.set(b.name, b.limit);
  }
  if (flow.states.length === 0) diags.push(diag('E_SYNTAX', unit, flow.span, 'states 不可為空'));

  if (flow.start !== '' && !states.has(flow.start)) {
    diags.push(diag('E_UNKNOWN_STATE', unit, flow.span, 'start 狀態 ' + flow.start + ' 不在 states 內'));
  }
  for (const e of flow.ends) {
    if (!states.has(e)) diags.push(diag('E_UNKNOWN_STATE', unit, flow.span, 'ends 狀態 ' + e + ' 不在 states 內'));
  }
  for (const rg of flow.requireGates) {
    if (!effects.has(rg.effect)) {
      diags.push(diag('E_ISOLATION_VIOLATION', unit, rg.span, 'require_gate 的副作用 ' + rg.effect + ' 沒有在本 flow 的 (effects ...) 宣告', '在 flow 加上 (effects ... ' + rg.effect + ')'));
    }
    if (!gates.has(rg.gate)) {
      diags.push(diag('E_ISOLATION_VIOLATION', unit, rg.span, 'require_gate 的閘門 ' + rg.gate + ' 沒有在本 flow 的 (gates ...) 宣告', '在 flow 加上 (gates ... ' + rg.gate + ')'));
    }
  }
  for (const rr of flow.requireRules) {
    if (!effects.has(rr.effect)) {
      diags.push(diag('E_ISOLATION_VIOLATION', unit, rr.span, 'require_rule 的副作用 ' + rr.effect + ' 沒有在本 flow 的 (effects ...) 宣告', '在 flow 加上 (effects ... ' + rr.effect + ')'));
    }
    if (!knownRules.has(rr.rule)) {
      diags.push(diag('E_UNKNOWN_RULE', unit, rr.span, 'require_rule 指定的規則 ' + rr.rule + ' 不存在於此檔案', '先在同檔案宣告 (rule ' + rr.rule + ' ...) 或 (transform ' + rr.rule + ' ...)'));
    }
  }

  const keys = new Set<string>();
  for (const edge of flow.edges) {
    if (!states.has(edge.from)) diags.push(diag('E_UNKNOWN_STATE', unit, edge.span, 'edge 來源狀態 ' + edge.from + ' 不在 states 內'));
    if (!states.has(edge.to)) diags.push(diag('E_UNKNOWN_STATE', unit, edge.span, 'edge 目標狀態 ' + edge.to + ' 不在 states 內'));
    for (const g of edge.passes) {
      if (!gates.has(g)) diags.push(diag('E_ISOLATION_VIOLATION', unit, edge.span, 'passes 的閘門 ' + g + ' 沒有在本 flow 的 (gates ...) 宣告', '在 flow 加上 (gates ... ' + g + ')'));
    }
    for (const g of edge.clearsGates) {
      if (!gates.has(g)) diags.push(diag('E_ISOLATION_VIOLATION', unit, edge.span, 'clears_gates 的閘門 ' + g + ' 沒有在本 flow 的 (gates ...) 宣告', '在 flow 加上 (gates ... ' + g + ')'));
    }
    for (const rn of edge.clearsRules) {
      if (!knownRules.has(rn)) diags.push(diag('E_UNKNOWN_RULE', unit, edge.span, 'clears_rules 指定的規則 ' + rn + ' 不存在於此檔案', '先在同檔案宣告 (rule ' + rn + ' ...) 或 (transform ' + rn + ' ...)'));
    }
    for (const ef of edge.effects) {
      if (!effects.has(ef)) diags.push(diag('E_ISOLATION_VIOLATION', unit, edge.span, 'effects 的副作用 ' + ef + ' 沒有在本 flow 的 (effects ...) 宣告', '在 flow 加上 (effects ... ' + ef + ')'));
    }
    for (const rn of edge.requiresRules) {
      if (!knownRules.has(rn)) diags.push(diag('E_UNKNOWN_RULE', unit, edge.span, 'requires_rule 指定的規則 ' + rn + ' 不存在於此檔案', '先在同檔案宣告 (rule ' + rn + ' ...) 或 (transform ' + rn + ' ...)'));
    }
    for (const b of edge.usesBudgets) {
      if (!budgets.has(b)) diags.push(diag('E_ISOLATION_VIOLATION', unit, edge.span, 'uses_budget 的預算 ' + b + ' 沒有在本 flow 的 (budget ' + b + ' N) 宣告', '在 flow 加上 (budget ' + b + ' <次數>)'));
    }
    if (edge.maxLoops !== null && (!Number.isInteger(edge.maxLoops) || edge.maxLoops < 1)) {
      diags.push(diag('E_BAD_MAX_LOOPS', unit, edge.span, 'max_loops 必須是 >= 1 的整數'));
    }
    if (edge.action !== '') {
      const key = edge.from + '\u0000' + edge.action;
      if (keys.has(key)) {
        diags.push(
          diag('E_NONDETERMINISTIC_EDGE', unit, edge.span, '狀態 ' + edge.from + ' 已經有 action "' + edge.action + '"，同一個動作不可有兩條出邊', '改用不同的 action 名稱'),
        );
      }
      keys.add(key);
    }
  }
}

// ---------- 入口 ----------

export function checkProgram(ast: ProgramAst): Diagnostic[] {
  const diags: Diagnostic[] = [];
  const ctx: TypeCtx = { decls: new Map(), cache: new Map(), visiting: new Set(), diags };

  for (const decl of ast.types) {
    if (!TYPE_NAME.test(decl.name) || RESERVED_TYPES.has(decl.name)) {
      diags.push(diag('E_BAD_IDENTIFIER', decl.name, decl.span, '型別名稱 ' + decl.name + ' 不合法（英數底線、不可是 int/str/bool/date/enum）'));
    }
    if (ctx.decls.has(decl.name)) {
      diags.push(diag('E_DUPLICATE', decl.name, decl.span, '重複的型別名稱 ' + decl.name));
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
