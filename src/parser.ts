/**
 * S-expression parser and program AST builder.
 * Design:
 *  - Syntax has only parentheses, atoms, strings, and numbers; no syntactic sugar.
 *  - Forbids quote/quasiquote (' ` ,), macros, and top-level mutable global state.
 *  - Collects errors as Diagnostics instead of throwing so AI agents see all issues at once.
 */

import { diag } from './diag.ts';
import type {
  Diagnostic,
  EdgeDecl,
  EmitClause,
  Expr,
  FlowDecl,
  InputDecl,
  ProgramAst,
  RequireClause,
  RuleDecl,
  SExpr,
  Span,
  TransformDecl,
  TypeRef,
} from './types.ts';

interface Token {
  t: 'lp' | 'rp' | 'atom' | 'str' | 'num' | 'dec';
  v: string;
  n: number;
  line: number;
  col: number;
}

type ListExpr = Extract<SExpr, { kind: 'list' }>;

const QUOTE_CHARS = new Set(["'", '`', ',']);
const MACRO_HEADS = new Set(['macro', 'defmacro', 'define-syntax', 'let-syntax', 'quote', 'quasiquote', 'unquote']);
const GLOBAL_HEADS = new Set(['var', 'set!', 'global', 'define', 'setq']);
const ISO_DATE = /^\d{4}-\d{2}-\d{2}$/;

/** Operators and their arity bounds. */
const OPS = new Map<string, { min: number; max: number }>([
  ['=', { min: 2, max: 2 }],
  ['!=', { min: 2, max: 2 }],
  ['<', { min: 2, max: 2 }],
  ['<=', { min: 2, max: 2 }],
  ['>', { min: 2, max: 2 }],
  ['>=', { min: 2, max: 2 }],
  ['+', { min: 2, max: 2 }],
  ['-', { min: 2, max: 2 }],
  ['len', { min: 1, max: 1 }],
  ['not', { min: 1, max: 1 }],
  ['implies', { min: 2, max: 2 }],
  ['and', { min: 2, max: Infinity }],
  ['or', { min: 2, max: Infinity }],
  ['date', { min: 1, max: 1 }],
  ['trim', { min: 1, max: 1 }],
  ['upper', { min: 1, max: 1 }],
  ['lower', { min: 1, max: 1 }],
  ['if', { min: 3, max: 3 }],
  ['date_diff', { min: 2, max: 2 }],
  ['in', { min: 2, max: Infinity }],
  ['min', { min: 2, max: 2 }],
  ['max', { min: 2, max: 2 }],
  ['abs', { min: 1, max: 1 }],
]);

// ---------- Lexer ----------

export function tokenize(source: string, diags: Diagnostic[]): Token[] {
  const tokens: Token[] = [];
  let i = 0;
  let line = 1;
  let col = 1;
  const adv = (): string => {
    const c = source[i] as string;
    i++;
    if (c === '\n') {
      line++;
      col = 1;
    } else {
      col++;
    }
    return c;
  };

  while (i < source.length) {
    const c = source[i] as string;
    if (c === '\n' || c === ' ' || c === '\t' || c === '\r') {
      adv();
      continue;
    }
    if (c === ';') {
      while (i < source.length && source[i] !== '\n') adv();
      continue;
    }
    const span: Span = { line, col };
    if (c === '(' || c === ')') {
      adv();
      tokens.push({ t: c === '(' ? 'lp' : 'rp', v: c, n: 0, line: span.line, col: span.col });
      continue;
    }
    if (QUOTE_CHARS.has(c)) {
      adv();
      diags.push(
        diag(
          'E_MACRO_FORBIDDEN',
          'top',
          span,
          'Quote / quasiquote symbol ' + c + ' is forbidden (no macros or code-as-data)',
          'Remove this symbol; all values must be written explicitly',
        ),
      );
      continue;
    }
    if (c === '"') {
      adv();
      let text = '';
      let closed = false;
      while (i < source.length) {
        const ch = adv();
        if (ch === '"') {
          closed = true;
          break;
        }
        if (ch === '\\') {
          if (i >= source.length) break;
          const e = adv();
          if (e === 'n') text += '\n';
          else if (e === 't') text += '\t';
          else if (e === '"' || e === '\\') text += e;
          else {
            diags.push(diag('E_SYNTAX', 'top', span, 'Unsupported escape sequence \\' + e + ' in string', 'Only \\n \\t \\" \\\\ are supported'));
            text += e;
          }
          continue;
        }
        text += ch;
      }
      if (!closed) diags.push(diag('E_SYNTAX', 'top', span, 'Unterminated string literal', 'Add the closing "'));
      tokens.push({ t: 'str', v: text, n: 0, line: span.line, col: span.col });
      continue;
    }
    let text = '';
    while (i < source.length && !/[\s()";'`,]/.test(source[i] as string)) text += adv();
    if (/^-?\d+$/.test(text)) {
      const n = Number(text);
      if (!Number.isSafeInteger(n)) diags.push(diag('E_SYNTAX', 'top', span, 'Integer exceeds safe range: ' + text));
      tokens.push({ t: 'num', v: text, n, line: span.line, col: span.col });
    } else if (/^-?\d+\.\d+$/.test(text)) {
      tokens.push({ t: 'dec', v: text, n: 0, line: span.line, col: span.col });
    } else {
      tokens.push({ t: 'atom', v: text, n: 0, line: span.line, col: span.col });
    }
  }
  return tokens;
}

// ---------- S-expression ----------

export function parseSExprs(tokens: Token[], diags: Diagnostic[]): SExpr[] {
  let pos = 0;

  const parseOne = (): SExpr | null => {
    const tok = tokens[pos] as Token;
    pos++;
    const span: Span = { line: tok.line, col: tok.col };
    if (tok.t === 'atom') return { kind: 'atom', value: tok.v, span };
    if (tok.t === 'str') return { kind: 'str', value: tok.v, span };
    if (tok.t === 'num') return { kind: 'num', value: tok.n, span };
    if (tok.t === 'dec') return { kind: 'dec', value: tok.v, span };
    if (tok.t === 'rp') {
      diags.push(diag('E_SYNTAX', 'top', span, 'Unexpected closing parenthesis )', 'Remove the extra )'));
      return null;
    }
    const items: SExpr[] = [];
    while (pos < tokens.length && (tokens[pos] as Token).t !== 'rp') {
      const it = parseOne();
      if (it) items.push(it);
    }
    if (pos >= tokens.length) {
      diags.push(diag('E_SYNTAX', 'top', span, 'Unclosed opening parenthesis', 'Add the missing )'));
    } else {
      pos++;
    }
    return { kind: 'list', items, span };
  };

  const out: SExpr[] = [];
  while (pos < tokens.length) {
    const s = parseOne();
    if (s) out.push(s);
  }
  return out;
}

// ---------- Helpers ----------

function headOf(sx: SExpr): string | null {
  if (sx.kind !== 'list' || sx.items.length === 0) return null;
  const first = sx.items[0] as SExpr;
  return first.kind === 'atom' ? first.value : null;
}

/** Extract a list of atoms as identifier names, reporting diagnostics for non-atoms. */
function atomList(items: SExpr[], unit: string, what: string, diags: Diagnostic[]): { name: string; span: Span }[] {
  const out: { name: string; span: Span }[] = [];
  for (const it of items) {
    if (it.kind !== 'atom') {
      diags.push(diag('E_SYNTAX', unit, it.span, '(' + what + ' ...) only accepts identifier names (unquoted atoms)'));
      continue;
    }
    out.push({ name: it.value, span: it.span });
  }
  return out;
}

// ---------- Types ----------

function parseTypeRef(sx: SExpr, unit: string, diags: Diagnostic[]): TypeRef | null {
  if (sx.kind === 'atom') {
    if (sx.value === 'bool') return { kind: 'inline', spec: { kind: 'bool' }, span: sx.span };
    if (sx.value === 'date') return { kind: 'inline', spec: { kind: 'date' }, span: sx.span };
    if (sx.value === 'int' || sx.value === 'str' || sx.value === 'decimal') {
      diags.push(
        diag(
          'E_TYPE_RANGE_REQUIRED',
          unit,
          sx.span,
          sx.value + ' requires explicit bounds',
          sx.value === 'int'
            ? 'Write (int min max)'
            : sx.value === 'str'
              ? 'Write (str min_len max_len)'
              : 'Write (decimal min max scale)',
        ),
      );
      return null;
    }
    return { kind: 'named', name: sx.value, span: sx.span };
  }
  if (sx.kind === 'list') {
    const h = headOf(sx);
    if (h === 'int' || h === 'str') {
      const a = sx.items[1];
      const b = sx.items[2];
      if (sx.items.length !== 3 || !a || !b || a.kind !== 'num' || b.kind !== 'num') {
        diags.push(diag('E_SYNTAX', unit, sx.span, '(' + h + ' min max) requires two integers'));
        return null;
      }
      return { kind: 'inline', spec: { kind: h, min: a.value, max: b.value }, span: sx.span };
    }
    if (h === 'decimal') {
      const a = sx.items[1];
      const b = sx.items[2];
      const s = sx.items[3];
      const numRaw = (x: SExpr | undefined): string | null =>
        x?.kind === 'num' ? String(x.value) : x?.kind === 'dec' ? x.value : null;
      const minRaw = numRaw(a);
      const maxRaw = numRaw(b);
      if (sx.items.length !== 4 || minRaw === null || maxRaw === null || !s || s.kind !== 'num') {
        diags.push(diag('E_SYNTAX', unit, sx.span, '(decimal min max scale) requires two numbers and an integer scale'));
        return null;
      }
      return { kind: 'inline', spec: { kind: 'decimal', minRaw, maxRaw, scale: s.value }, span: sx.span };
    }
    if (h === 'enum') {
      const values: string[] = [];
      for (const it of sx.items.slice(1)) {
        if (it.kind !== 'str') {
          diags.push(diag('E_SYNTAX', unit, it.span, 'enum members must be double-quoted strings'));
          return null;
        }
        values.push(it.value);
      }
      return { kind: 'inline', spec: { kind: 'enum', values }, span: sx.span };
    }
  }
  diags.push(diag('E_SYNTAX', unit, sx.span, 'Unrecognized type syntax', 'Allowed: bool, date, (int min max), (str min_len max_len), (enum "a" "b"), or a declared type name'));
  return null;
}

// ---------- Expressions ----------

function parseExpr(sx: SExpr, unit: string, diags: Diagnostic[]): Expr | null {
  switch (sx.kind) {
    case 'num':
      return { kind: 'int', value: sx.value, span: sx.span };
    case 'dec':
      return { kind: 'dec', raw: sx.value, span: sx.span };
    case 'str':
      return { kind: 'str', value: sx.value, span: sx.span };
    case 'atom':
      if (sx.value === 'true') return { kind: 'bool', value: true, span: sx.span };
      if (sx.value === 'false') return { kind: 'bool', value: false, span: sx.span };
      return { kind: 'var', name: sx.value, span: sx.span };
    case 'list': {
      const h = headOf(sx);
      if (h === null) {
        diags.push(diag('E_SYNTAX', unit, sx.span, 'Expression must be of the form (operator arg...)'));
        return null;
      }
      if (MACRO_HEADS.has(h)) {
        diags.push(diag('E_MACRO_FORBIDDEN', unit, sx.span, 'Macros are forbidden: ' + h));
        return null;
      }
      const arity = OPS.get(h);
      if (!arity) {
        diags.push(
          diag(
            'E_UNKNOWN_OPERATOR',
            unit,
            sx.span,
            'Unknown operator ' + h,
            'Available operators: ' + [...OPS.keys()].join(' '),
          ),
        );
        return null;
      }
      const rawArgs = sx.items.slice(1);
      if (rawArgs.length < arity.min || rawArgs.length > arity.max) {
        const hint =
          (h === '+' || h === '-') && rawArgs.length > 2
            ? 'Operator ' + h + ' is strictly binary; nest calls instead, e.g. (' + h + ' a (' + h + ' b c))'
            : undefined;
        diags.push(
          diag(
            'E_ARITY',
            unit,
            sx.span,
            h + ' expects ' + (arity.min === arity.max ? String(arity.min) : 'at least ' + arity.min) + ' argument(s), got ' + rawArgs.length,
            hint,
          ),
        );
        return null;
      }
      const args: Expr[] = [];
      let bad = false;
      for (const a of rawArgs) {
        const e = parseExpr(a, unit, diags);
        if (e) args.push(e);
        else bad = true;
      }
      if (bad) return null;
      if (h === 'date') {
        const lit = args[0] as Expr;
        if (lit.kind !== 'str' || !ISO_DATE.test(lit.value)) {
          diags.push(diag('E_BAD_DATE_LITERAL', unit, sx.span, '(date "YYYY-MM-DD") requires an ISO date string literal'));
          return null;
        }
      }
      return { kind: 'call', op: h, args, span: sx.span };
    }
  }
}

// ---------- Shared rule / transform field parsing ----------

function parseFieldDecls(item: ListExpr, what: string, unit: string, diags: Diagnostic[]): InputDecl[] {
  const out: InputDecl[] = [];
  for (const entry of item.items.slice(1)) {
    const nameAtom = entry.kind === 'list' ? entry.items[0] : undefined;
    const typeSx = entry.kind === 'list' ? entry.items[1] : undefined;
    if (entry.kind !== 'list' || entry.items.length !== 2 || !nameAtom || nameAtom.kind !== 'atom' || !typeSx) {
      diags.push(diag('E_SYNTAX', unit, entry.span, 'Each entry in ' + what + ' must be (name type)'));
      continue;
    }
    const ref = parseTypeRef(typeSx, unit, diags);
    if (ref) out.push({ name: nameAtom.value, type: ref, span: entry.span });
  }
  return out;
}

function parseRequireClause(item: ListExpr, unit: string, diags: Diagnostic[]): RequireClause | null {
  const exprSx = item.items[1];
  const codeSx = item.items[2];
  if (item.items.length !== 3 || !exprSx || !codeSx || codeSx.kind !== 'str') {
    diags.push(diag('E_SYNTAX', unit, item.span, '(require <condition> "<error_code>") requires a condition and a string error code'));
    return null;
  }
  const expr = parseExpr(exprSx, unit, diags);
  return expr ? { expr, code: codeSx.value, span: item.span } : null;
}

// ---------- rule ----------

function parseRule(form: ListExpr, ast: ProgramAst, diags: Diagnostic[]): void {
  const nameSx = form.items[1];
  if (!nameSx || nameSx.kind !== 'atom') {
    diags.push(diag('E_SYNTAX', 'top', form.span, '(rule <name> ...) is missing a name'));
    return;
  }
  const unit = nameSx.value;
  const rule: RuleDecl = { name: unit, inputs: [], requires: [], span: form.span };
  let sawInputs = false;
  for (const item of form.items.slice(2)) {
    const h = headOf(item);
    if (item.kind !== 'list' || h === null) {
      diags.push(diag('E_SYNTAX', unit, item.span, 'rule only allows (inputs ...) and (require ...)'));
      continue;
    }
    if (h === 'inputs') {
      if (sawInputs) diags.push(diag('E_SYNTAX', unit, item.span, 'rule can only have one (inputs ...)'));
      sawInputs = true;
      rule.inputs.push(...parseFieldDecls(item, 'inputs', unit, diags));
    } else if (h === 'require') {
      const req = parseRequireClause(item, unit, diags);
      if (req) rule.requires.push(req);
    } else {
      diags.push(diag('E_SYNTAX', unit, item.span, 'rule only allows (inputs ...) and (require ...); unrecognized ' + h));
    }
  }
  if (!sawInputs) diags.push(diag('E_SYNTAX', unit, form.span, 'rule must declare (inputs ...) (use (inputs) if none)'));
  ast.rules.push(rule);
}

// ---------- transform ----------

function parseTransform(form: ListExpr, ast: ProgramAst, diags: Diagnostic[]): void {
  const nameSx = form.items[1];
  if (!nameSx || nameSx.kind !== 'atom') {
    diags.push(diag('E_SYNTAX', 'top', form.span, '(transform <name> ...) is missing a name'));
    return;
  }
  const unit = nameSx.value;
  const tr: TransformDecl = { name: unit, inputs: [], outputs: [], requires: [], emits: [], span: form.span };
  let sawInputs = false;
  let sawOutputs = false;
  for (const item of form.items.slice(2)) {
    const h = headOf(item);
    if (item.kind !== 'list' || h === null) {
      diags.push(diag('E_SYNTAX', unit, item.span, 'transform only allows (inputs ...) (outputs ...) (require ...) (emit ...)'));
      continue;
    }
    if (h === 'inputs') {
      if (sawInputs) diags.push(diag('E_SYNTAX', unit, item.span, 'transform can only have one (inputs ...)'));
      sawInputs = true;
      tr.inputs.push(...parseFieldDecls(item, 'inputs', unit, diags));
    } else if (h === 'outputs') {
      if (sawOutputs) diags.push(diag('E_SYNTAX', unit, item.span, 'transform can only have one (outputs ...)'));
      sawOutputs = true;
      tr.outputs.push(...parseFieldDecls(item, 'outputs', unit, diags));
    } else if (h === 'require') {
      const req = parseRequireClause(item, unit, diags);
      if (req) tr.requires.push(req);
    } else if (h === 'emit') {
      const fieldSx = item.items[1];
      const exprSx = item.items[2];
      if (item.items.length !== 3 || !fieldSx || fieldSx.kind !== 'atom' || !exprSx) {
        diags.push(diag('E_SYNTAX', unit, item.span, '(emit <field> <expr>) requires an output field name and an expression'));
        continue;
      }
      const expr = parseExpr(exprSx, unit, diags);
      if (expr) tr.emits.push({ field: fieldSx.value, expr, span: item.span } as EmitClause);
    } else {
      diags.push(diag('E_SYNTAX', unit, item.span, 'Unrecognized clause in transform: ' + h));
    }
  }
  if (!sawInputs) diags.push(diag('E_SYNTAX', unit, form.span, 'transform must declare (inputs ...)'));
  if (!sawOutputs) diags.push(diag('E_SYNTAX', unit, form.span, 'transform must declare (outputs ...)'));
  ast.transforms.push(tr);
}

// ---------- flow ----------

function parseEdge(clause: ListExpr, unit: string, diags: Diagnostic[]): EdgeDecl | null {
  const from = clause.items[1];
  const to = clause.items[2];
  if (!from || !to || from.kind !== 'atom' || to.kind !== 'atom') {
    diags.push(diag('E_SYNTAX', unit, clause.span, '(edge <from_state> <to_state> ...) first two items must be state names'));
    return null;
  }
  const edge: EdgeDecl = {
    from: from.value,
    to: to.value,
    action: '',
    passes: [],
    clearsGates: [],
    clearsRules: [],
    effects: [],
    requiresRules: [],
    usesBudgets: [],
    maxLoops: null,
    span: clause.span,
  };
  let hasAction = false;
  for (const c of clause.items.slice(3)) {
    const h = headOf(c);
    if (c.kind !== 'list' || h === null) {
      diags.push(
        diag(
          'E_SYNTAX',
          unit,
          c.span,
          'edge only allows (action ...) (passes ...) (clears_gates ...) (clears_rules ...) (effects ...) (requires_rule ...) (uses_budget ...) (max_loops N)',
        ),
      );
      continue;
    }
    if (h === 'action') {
      const a = c.items[1];
      if (c.items.length !== 2 || !a || a.kind !== 'str') {
        diags.push(diag('E_SYNTAX', unit, c.span, '(action "<name>") requires a string'));
      } else {
        edge.action = a.value;
        hasAction = true;
      }
    } else if (h === 'passes') {
      edge.passes.push(...atomList(c.items.slice(1), unit, 'passes', diags).map((x) => x.name));
    } else if (h === 'clears_gates') {
      edge.clearsGates.push(...atomList(c.items.slice(1), unit, 'clears_gates', diags).map((x) => x.name));
    } else if (h === 'clears_rules') {
      edge.clearsRules.push(...atomList(c.items.slice(1), unit, 'clears_rules', diags).map((x) => x.name));
    } else if (h === 'effects') {
      edge.effects.push(...atomList(c.items.slice(1), unit, 'effects', diags).map((x) => x.name));
    } else if (h === 'requires_rule') {
      edge.requiresRules.push(...atomList(c.items.slice(1), unit, 'requires_rule', diags).map((x) => x.name));
    } else if (h === 'uses_budget') {
      edge.usesBudgets.push(...atomList(c.items.slice(1), unit, 'uses_budget', diags).map((x) => x.name));
    } else if (h === 'max_loops') {
      const n = c.items[1];
      if (c.items.length !== 2 || !n || n.kind !== 'num') {
        diags.push(diag('E_SYNTAX', unit, c.span, '(max_loops N) requires an integer'));
      } else {
        edge.maxLoops = n.value;
      }
    } else {
      diags.push(diag('E_SYNTAX', unit, c.span, 'Unrecognized clause in edge: ' + h));
    }
  }
  if (!hasAction) diags.push(diag('E_SYNTAX', unit, clause.span, 'edge must have (action "<name>")'));
  return edge;
}

function parseFlow(form: ListExpr, ast: ProgramAst, diags: Diagnostic[]): void {
  const nameSx = form.items[1];
  if (!nameSx || nameSx.kind !== 'atom') {
    diags.push(diag('E_SYNTAX', 'top', form.span, '(flow <name> ...) is missing a name'));
    return;
  }
  const unit = nameSx.value;
  const flow: FlowDecl = {
    name: unit,
    states: [],
    stateSpans: {},
    start: '',
    ends: [],
    effects: [],
    gates: [],
    budgets: [],
    requireGates: [],
    requireRules: [],
    edges: [],
    span: form.span,
  };
  const seen = new Set<string>();
  for (const clause of form.items.slice(2)) {
    const h = headOf(clause);
    if (clause.kind !== 'list' || h === null) {
      diags.push(diag('E_SYNTAX', unit, clause.span, 'Each clause in flow must be (keyword ...)'));
      continue;
    }
    const args = clause.items.slice(1);
    if (h === 'states' || h === 'ends' || h === 'effects' || h === 'gates' || h === 'start') {
      if (seen.has(h)) diags.push(diag('E_SYNTAX', unit, clause.span, '(' + h + ' ...) can only appear once'));
      seen.add(h);
    }
    if (h === 'states') {
      const names = atomList(args, unit, 'states', diags);
      flow.states = names.map((n) => n.name);
      for (const n of names) flow.stateSpans[n.name] = n.span;
    } else if (h === 'ends') {
      flow.ends = atomList(args, unit, 'ends', diags).map((n) => n.name);
    } else if (h === 'effects') {
      flow.effects = atomList(args, unit, 'effects', diags).map((n) => n.name);
    } else if (h === 'gates') {
      flow.gates = atomList(args, unit, 'gates', diags).map((n) => n.name);
    } else if (h === 'budget') {
      const bName = clause.items[1];
      const bLim = clause.items[2];
      if (clause.items.length !== 3 || !bName || bName.kind !== 'atom' || !bLim || bLim.kind !== 'num') {
        diags.push(diag('E_SYNTAX', unit, clause.span, '(budget <name> <limit>) requires a name and an integer'));
      } else {
        flow.budgets.push({ name: bName.value, limit: bLim.value, span: clause.span });
      }
    } else if (h === 'start') {
      const names = atomList(args, unit, 'start', diags);
      if (names.length !== 1) diags.push(diag('E_SYNTAX', unit, clause.span, '(start <state>) requires exactly one state'));
      else flow.start = (names[0] as { name: string }).name;
    } else if (h === 'require_gate') {
      const names = atomList(args, unit, 'require_gate', diags);
      if (names.length !== 2) {
        diags.push(diag('E_SYNTAX', unit, clause.span, '(require_gate <effect> <gate>) requires two names'));
      } else {
        flow.requireGates.push({
          effect: (names[0] as { name: string }).name,
          gate: (names[1] as { name: string }).name,
          span: clause.span,
        });
      }
    } else if (h === 'require_rule') {
      const names = atomList(args, unit, 'require_rule', diags);
      if (names.length !== 2) {
        diags.push(diag('E_SYNTAX', unit, clause.span, '(require_rule <effect> <rule>) requires two names'));
      } else {
        flow.requireRules.push({
          effect: (names[0] as { name: string }).name,
          rule: (names[1] as { name: string }).name,
          span: clause.span,
        });
      }
    } else if (h === 'edge') {
      const edge = parseEdge(clause, unit, diags);
      if (edge) flow.edges.push(edge);
    } else {
      diags.push(diag('E_SYNTAX', unit, clause.span, 'Unrecognized clause in flow: ' + h));
    }
  }
  if (!seen.has('states')) diags.push(diag('E_SYNTAX', unit, form.span, 'flow is missing (states ...)'));
  if (!seen.has('start')) diags.push(diag('E_SYNTAX', unit, form.span, 'flow is missing (start ...)'));
  if (!seen.has('ends')) diags.push(diag('E_SYNTAX', unit, form.span, 'flow is missing (ends ...)'));
  ast.flows.push(flow);
}

// ---------- Entry ----------

export function parseProgram(source: string): { ast: ProgramAst; diagnostics: Diagnostic[] } {
  const diagnostics: Diagnostic[] = [];
  const forms = parseSExprs(tokenize(source, diagnostics), diagnostics);
  const ast: ProgramAst = { module: null, types: [], rules: [], transforms: [], flows: [] };

  for (const form of forms) {
    const h = headOf(form);
    if (form.kind !== 'list' || h === null) {
      diagnostics.push(
        diag('E_UNKNOWN_TOPLEVEL', 'top', form.span, 'Top-level forms must be (module ...) (type ...) (rule ...) (transform ...) or (flow ...)'),
      );
      continue;
    }
    if (MACRO_HEADS.has(h)) {
      diagnostics.push(
        diag('E_MACRO_FORBIDDEN', 'top', form.span, 'Macros are forbidden: ' + h, 'Write each rule / transform / flow explicitly instead of generating code'),
      );
      continue;
    }
    if (GLOBAL_HEADS.has(h)) {
      diagnostics.push(
        diag(
          'E_GLOBAL_STATE_FORBIDDEN',
          'top',
          form.span,
          'Global mutable state is forbidden: ' + h,
          'Pass values via (inputs ...) in rule / transform, or model them as flow states',
        ),
      );
      continue;
    }
    switch (h) {
      case 'module': {
        const m = form.items[1];
        if (form.items.length !== 2 || !m || (m.kind !== 'str' && m.kind !== 'atom')) {
          diagnostics.push(diag('E_SYNTAX', 'top', form.span, '(module "name") requires a name'));
        } else {
          ast.module = m.value;
        }
        break;
      }
      case 'type': {
        const n = form.items[1];
        const r = form.items[2];
        if (form.items.length !== 3 || !n || n.kind !== 'atom' || !r) {
          diagnostics.push(diag('E_SYNTAX', 'top', form.span, 'Invalid (type <name> <type>) syntax'));
          break;
        }
        const ref = parseTypeRef(r, n.value, diagnostics);
        if (ref) ast.types.push({ name: n.value, ref, span: form.span });
        break;
      }
      case 'rule':
        parseRule(form, ast, diagnostics);
        break;
      case 'transform':
        parseTransform(form, ast, diagnostics);
        break;
      case 'flow':
        parseFlow(form, ast, diagnostics);
        break;
      default:
        diagnostics.push(
          diag('E_UNKNOWN_TOPLEVEL', 'top', form.span, 'Unknown top-level form ' + h, 'Top-level forms can only be module / type / rule / transform / flow'),
        );
    }
  }
  return { ast, diagnostics };
}
