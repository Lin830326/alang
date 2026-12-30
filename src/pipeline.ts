/**
 * Pipeline: parse -> check -> verify (rule / transform / flow) -> emit (ts / py) + auto-tests.
 */

import { hasError } from './diag.ts';
import { checkProgram } from './checker.ts';
import { emitPython } from './emitter_py.ts';
import { emitTests } from './emitter_test.ts';
import { emitTypeScript } from './emitter_ts.ts';
import { parseProgram } from './parser.ts';
import { verifyFlows } from './verifier_flow.ts';
import { verifyRules } from './verifier_rule.ts';
import type { Z3Status } from './verifier_rule.ts';
import type { Diagnostic, ProgramAst, RuleProof } from './types.ts';

export type TargetLang = 'ts' | 'py';

export interface CompileOptions {
  z3?: boolean;
  strict?: boolean;
  emit?: boolean;
  target?: TargetLang;
  emitTests?: boolean;
  testImportPath?: string;
  sourceName?: string;
}

export interface CompileResult {
  ok: boolean;
  elapsed_ms: number;
  summary: { rules: number; transforms: number; flows: number; errors: number; warnings: number; z3: Z3Status };
  diagnostics: Diagnostic[];
  proofs: RuleProof[];
  ast: ProgramAst;
  code: string | null;
  ts: string | null;
  testsTs: string | null;
}

export function compile(source: string, opts: CompileOptions = {}): CompileResult {
  const t0 = performance.now();
  const { ast, diagnostics } = parseProgram(source.replace(/^\uFEFF/, ''));
  diagnostics.push(...checkProgram(ast));

  let z3: Z3Status = opts.z3 ? 'ok' : 'off';
  let proofs: RuleProof[] = [];
  if (!hasError(diagnostics)) {
    const r = verifyRules(ast, { z3: opts.z3 === true });
    diagnostics.push(...r.diagnostics);
    z3 = r.z3;
    proofs = r.proofs;
    diagnostics.push(...verifyFlows(ast));
  }
  diagnostics.sort((a, b) => a.line - b.line || a.col - b.col);

  const errors = diagnostics.filter((d) => d.severity === 'error').length;
  const warnings = diagnostics.filter((d) => d.severity === 'warning').length;
  const ok = !hasError(diagnostics) && !(opts.strict === true && warnings > 0);
  const target: TargetLang = opts.target ?? 'ts';
  const sourceName = opts.sourceName ?? 'input.alang';
  const code = ok && opts.emit ? (target === 'py' ? emitPython(ast, sourceName) : emitTypeScript(ast, sourceName)) : null;
  const ts = target === 'ts' ? code : null;
  const testsTs = ok && opts.emitTests && target === 'ts' ? emitTests(ast, proofs, opts.testImportPath ?? './out.ts') : null;
  const elapsed = performance.now() - t0;
  return {
    ok,
    elapsed_ms: Math.round(elapsed * 100) / 100,
    summary: {
      rules: ast.rules.length,
      transforms: ast.transforms.length,
      flows: ast.flows.length,
      errors,
      warnings,
      z3,
    },
    diagnostics,
    proofs,
    ast,
    code,
    ts,
    testsTs,
  };
}
