/**
 * Shared A-Lang types. Type-only module with no runtime code (stripped completely by Node native type stripping).
 */

export interface Span {
  line: number;
  col: number;
}

/** S-expression node variants. */
export type SExpr =
  | { kind: 'atom'; value: string; span: Span }
  | { kind: 'str'; value: string; span: Span }
  | { kind: 'num'; value: number; span: Span }
  | { kind: 'dec'; value: string; span: Span }
  | { kind: 'list'; items: SExpr[]; span: Span };

/** Structured diagnostic for AI agents: error code, source location, counterexample, and fix hint. */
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

// ---------- Types ----------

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

/** Resolved type produced by the checker. strlit / declit represent literals. */
export type RType =
  | { kind: 'int'; min: number; max: number }
  | { kind: 'decimal'; min: number; max: number; scale: number }
  | { kind: 'str'; min: number; max: number }
  | { kind: 'bool' }
  | { kind: 'date' }
  | { kind: 'enum'; values: string[]; name: string }
  | { kind: 'strlit'; value: string }
  | { kind: 'declit'; raw: string };

// ---------- Expressions ----------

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
  /** Populated by the checker: resolved types for each input. */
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
