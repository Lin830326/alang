/**
 * A-Lang 共用型別。只有型別，沒有執行期程式碼（Node 原生 type stripping 會整個略過）。
 */

export interface Span {
  line: number;
  col: number;
}

/** S-expression 的四種節點。 */
export type SExpr =
  | { kind: 'atom'; value: string; span: Span }
  | { kind: 'str'; value: string; span: Span }
  | { kind: 'num'; value: number; span: Span }
  | { kind: 'dec'; value: string; span: Span }
  | { kind: 'list'; items: SExpr[]; span: Span };

/** 給 AI 看的結構化診斷：錯誤碼 + 位置 + 反例 + 修法。 */
export interface Diagnostic {
  severity: 'error' | 'warning';
  code: string;
  unit: string;
  line: number;
  col: number;
  message: string;
  counterexample?: unknown;
  fix_hint?: string;
}

// ---------- 型別 ----------

export type TypeSpec =
  | { kind: 'int'; min: number; max: number }
  | { kind: 'decimal'; minRaw: string; maxRaw: string; scale: number }
  | { kind: 'str'; min: number; max: number }
  | { kind: 'bool' }
  | { kind: 'date' }
  | { kind: 'enum'; values: string[] };

export type TypeRef =
  | { kind: 'named'; name: string; span: Span }
  | { kind: 'inline'; spec: TypeSpec; span: Span };

export interface TypeDecl {
  name: string;
  ref: TypeRef;
  span: Span;
}

/** 檢查器解析後的型別。strlit / declit 是字面量。 */
export type RType =
  | { kind: 'int'; min: number; max: number }
  | { kind: 'decimal'; min: number; max: number; scale: number }
  | { kind: 'str'; min: number; max: number }
  | { kind: 'bool' }
  | { kind: 'date' }
  | { kind: 'enum'; values: string[]; name: string }
  | { kind: 'strlit'; value: string }
  | { kind: 'declit'; raw: string };

// ---------- 運算式 ----------

export type Expr =
  | { kind: 'var'; name: string; span: Span; ty?: RType }
  | { kind: 'int'; value: number; span: Span; ty?: RType }
  | { kind: 'dec'; raw: string; span: Span; ty?: RType }
  | { kind: 'str'; value: string; span: Span; ty?: RType }
  | { kind: 'bool'; value: boolean; span: Span; ty?: RType }
  | { kind: 'call'; op: string; args: Expr[]; span: Span; ty?: RType };

// ---------- rule ----------

export interface InputDecl {
  name: string;
  type: TypeRef;
  span: Span;
}

export interface RequireClause {
  expr: Expr;
  code: string;
  span: Span;
}

export interface EmitClause {
  field: string;
  expr: Expr;
  span: Span;
}

export interface RuleDecl {
  name: string;
  inputs: InputDecl[];
  requires: RequireClause[];
  span: Span;
  /** 檢查器填入：每個輸入解析後的型別。 */
  resolved?: { name: string; ty: RType }[];
}

export interface TransformDecl {
  name: string;
  inputs: InputDecl[];
  outputs: InputDecl[];
  requires: RequireClause[];
  emits: EmitClause[];
  span: Span;
  resolvedInputs?: { name: string; ty: RType }[];
  resolvedOutputs?: { name: string; ty: RType }[];
}

export interface RuleProof {
  unit: string;
  kind: 'rule' | 'transform';
  witness?: Record<string, unknown>;
  require_counterexamples: Record<string, Record<string, unknown>>;
  proven_properties: string[];
}

// ---------- flow ----------

export interface EdgeDecl {
  from: string;
  to: string;
  action: string;
  passes: string[];
  clearsGates: string[];
  clearsRules: string[];
  effects: string[];
  requiresRules: string[];
  usesBudgets: string[];
  maxLoops: number | null;
  span: Span;
}

export interface BudgetDecl {
  name: string;
  limit: number;
  span: Span;
}

export interface RequireGate {
  effect: string;
  gate: string;
  span: Span;
}

export interface RequireRule {
  effect: string;
  rule: string;
  span: Span;
}

export interface FlowDecl {
  name: string;
  states: string[];
  stateSpans: Record<string, Span>;
  start: string;
  ends: string[];
  effects: string[];
  gates: string[];
  budgets: BudgetDecl[];
  requireGates: RequireGate[];
  requireRules: RequireRule[];
  edges: EdgeDecl[];
  span: Span;
}

export interface ProgramAst {
  module: string | null;
  types: TypeDecl[];
  rules: RuleDecl[];
  transforms: TransformDecl[];
  flows: FlowDecl[];
}
