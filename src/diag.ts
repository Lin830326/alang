import type { Diagnostic, Span } from './types.ts';

/** Create a diagnostic entry. */
export function diag(
  code: string,
  unit: string,
  span: Span,
  message: string,
  fix_hint?: string,
  severity: 'error' | 'warning' = 'error',
  counterexample?: unknown,
): Diagnostic {
  const d: Diagnostic = { severity, code, unit, line: span.line, col: span.col, message };
  if (counterexample !== undefined) d.counterexample = counterexample;
  if (fix_hint !== undefined) d.fix_hint = fix_hint;
  return d;
}

export function hasError(diags: Diagnostic[]): boolean {
  return diags.some((d) => d.severity === 'error');
}
