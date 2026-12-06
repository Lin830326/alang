/**
 * 人類可讀驗收說明書生成器（零 LLM、純確定性 AST + Z3 證明轉譯）。
 * 讓非工程人員或審查者不看括號也能確認業務規則、邊界案例與流程安全鐵律。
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
      if (ty.min <= Number.MIN_SAFE_INTEGER / 2 && ty.max >= Number.MAX_SAFE_INTEGER / 2) return '整數';
      return '整數 (' + ty.min + ' ~ ' + ty.max + ')';
    case 'decimal':
      return '定點數 (' + ty.min / 10 ** ty.scale + ' ~ ' + ty.max / 10 ** ty.scale + '，小數 ' + ty.scale + ' 位)';
    case 'str':
      return '字串（長度 ' + ty.min + ' ~ ' + ty.max + '）';
    case 'bool':
      return '布林值（是 / 否）';
    case 'date':
      return '日期 (YYYY-MM-DD)';
    case 'enum':
      return (ty.name ? ty.name + '：' : '') + '列舉（' + ty.values.join(' / ') + '）';
    case 'strlit':
      return '字串 ' + JSON.stringify(ty.value);
    case 'declit':
      return '小數 ' + ty.raw;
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
      return e.value ? '是' : '否';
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
          return wrap(e.args.map((a) => formatExpr(a, true)).join(' 且 '));
        case 'or':
          return wrap(e.args.map((a) => formatExpr(a, true)).join(' 或 '));
        case 'not':
          return '非 ' + formatExpr(e.args[0] as Expr, true);
        case 'implies':
          return wrap('若 ' + formatExpr(e.args[0] as Expr, true) + ' 則 ' + formatExpr(e.args[1] as Expr, true));
        case 'if':
          return wrap(
            '若 ' +
              formatExpr(e.args[0] as Expr) +
              ' 則 ' +
              formatExpr(e.args[1] as Expr) +
              '，否則 ' +
              formatExpr(e.args[2] as Expr),
          );
        case 'len':
          return '長度(' + formatExpr(e.args[0] as Expr) + ')';
        case 'trim':
          return '去空白(' + formatExpr(e.args[0] as Expr) + ')';
        case 'upper':
          return '轉大寫(' + formatExpr(e.args[0] as Expr) + ')';
        case 'lower':
          return '轉小寫(' + formatExpr(e.args[0] as Expr) + ')';
        case 'date': {
          const arg = e.args[0] as Expr;
          return arg.kind === 'str' ? arg.value : '日期(' + formatExpr(arg) + ')';
        }
        case 'date_diff':
          return '日期差(' + formatExpr(e.args[0] as Expr) + ', ' + formatExpr(e.args[1] as Expr) + ')';
        case 'in':
          return wrap(formatExpr(e.args[0] as Expr) + ' 屬於 {' + e.args.slice(1).map((x) => formatExpr(x)).join(', ') + '}');
        case 'min':
          return '較小值(' + formatExpr(e.args[0] as Expr) + ', ' + formatExpr(e.args[1] as Expr) + ')';
        case 'max':
          return '較大值(' + formatExpr(e.args[0] as Expr) + ', ' + formatExpr(e.args[1] as Expr) + ')';
        case 'abs':
          return '絕對值(' + formatExpr(e.args[0] as Expr) + ')';
      }
    }
  }
  return '';
}

function formatInputs(vals: Record<string, unknown> | undefined): string {
  if (!vals) return '（無）';
  const keys = Object.keys(vals).sort((a, b) => a.localeCompare(b));
  if (keys.length === 0) return '（無輸入）';
  return keys.map((k) => '`' + escCell(k + '=' + JSON.stringify(vals[k])) + '`').join(', ');
}

function formatProperty(p: string): string {
  if (p === 'all_requires_satisfiable') return '所有規則條件可同時滿足（無互相矛盾）';
  if (p === 'no_dead_requires') return '無死規則或冗餘條件（每條皆有獨立把關作用）';
  if (p.startsWith('output_within_bounds:')) {
    const field = p.slice('output_within_bounds:'.length);
    return '輸出欄位 `' + field + '` 經數學證明永遠不超出宣告範圍';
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
  out.push('**輸入欄位**');
  out.push('');
  if (inputs.length === 0) {
    out.push('- （無輸入欄位）');
  } else {
    out.push('| 欄位 | 型別與合法範圍 |');
    out.push('| --- | --- |');
    for (const f of inputs) {
      out.push('| `' + escCell(f.name) + '` | ' + escCell(formatRType(f.ty)) + ' |');
    }
  }
  out.push('');

  out.push('**必須滿足的業務規則**');
  out.push('');
  if (requires.length === 0) {
    out.push('- （無額外前置條件）');
  } else {
    for (const req of requires) {
      out.push('- ' + formatExpr(req.expr) + '（違反時回報 `' + req.code + '`）');
    }
  }
  out.push('');

  if (outputs.length > 0) {
    const emitByField = new Map(emits.map((e) => [e.field, e.expr]));
    out.push('**輸出欄位與計算公式**');
    out.push('');
    out.push('| 輸出欄位 | 型別與合法範圍 | 計算／決策邏輯 |');
    out.push('| --- | --- | --- |');
    for (const f of outputs) {
      const emExpr = emitByField.get(f.name);
      const formula = emExpr ? formatExpr(emExpr) : '—';
      out.push('| `' + escCell(f.name) + '` | ' + escCell(formatRType(f.ty)) + ' | ' + escCell(formula) + ' |');
    }
    out.push('');
  }

  if (proof) {
    if (proof.proven_properties.length > 0) {
      out.push('**數學證明結果（Z3）**');
      out.push('');
      for (const prop of proof.proven_properties) {
        out.push('- ✅ ' + formatProperty(prop));
      }
      out.push('');
    }
    const hasRows = proof.witness !== undefined || requires.some((r) => proof.require_counterexamples[r.code] !== undefined);
    if (hasRows) {
      out.push('**Z3 實例驗收表（拿來給業務／PM 核對）**');
      out.push('');
      out.push('| 情境 | 預期結果 | 具體輸入範例 |');
      out.push('| --- | --- | --- |');
      if (proof.witness !== undefined) {
        out.push('| 正常案例（符合所有規則） | ✅ 應通過 | ' + formatInputs(proof.witness) + ' |');
      }
      for (const req of requires) {
        const cex = proof.require_counterexamples[req.code];
        if (cex !== undefined) {
          out.push('| 違反 `' + escCell(req.code) + '` | ❌ 應擋下（`' + escCell(req.code) + '`） | ' + formatInputs(cex) + ' |');
        }
      }
      out.push('');
    }
  }
}

function emitFlowSection(flow: FlowDecl, out: string[]): void {
  out.push('### 流程 `' + flow.name + '`');
  out.push('');
  out.push('- **起始狀態**：`' + flow.start + '`');
  out.push('- **終止狀態**：' + flow.ends.map((s) => '`' + s + '`').join('、'));
  out.push('- **宣告副作用**：' + (flow.effects.length > 0 ? flow.effects.map((e) => '`' + e + '`').join('、') : '（無）'));
  out.push('- **人工／安全閘門**：' + (flow.gates.length > 0 ? flow.gates.map((g) => '`' + g + '`').join('、') : '（無）'));
  if (flow.budgets.length > 0) {
    out.push('- **共享迴圈預算**：' + flow.budgets.map((b) => '`' + b.name + '`（最多 ' + b.limit + ' 次）').join('、'));
  }
  out.push('');

  out.push('**安全鐵律（靜態圖論證明）**');
  out.push('');
  out.push('- ✅ 所有狀態皆從起點可達且無死胡同／孤兒狀態，所有循環路徑皆已設定最大次數上限。');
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
    if (gs && gs.length > 0) parts.push('閘門 ' + gs.map((g) => '`' + g + '`').join('、'));
    if (rs && rs.length > 0) parts.push('規則 ' + rs.map((r) => '`' + r + '`').join('、'));
    out.push('- 🛡️ 觸發副作用 `' + eff + '` 前，所有執行路徑皆必經：' + parts.join(' 且 ') + '。');
  }
  out.push('');

  out.push('**狀態轉移一覽表**');
  out.push('');
  out.push('| 來源狀態 | 動作 | 目標狀態 | 檢核規則 | 通過閘門 | 觸發副作用 | 迴圈上限 |');
  out.push('| --- | --- | --- | --- | --- | --- | --- |');
  for (const e of flow.edges) {
    const rules = e.requiresRules.length > 0 ? e.requiresRules.map((r) => '`' + escCell(r) + '`').join(', ') : '—';
    const passes = e.passes.length > 0 ? e.passes.map((g) => '`' + escCell(g) + '`').join(', ') : '—';
    const effects = e.effects.length > 0 ? e.effects.map((x) => '`' + escCell(x) + '`').join(', ') : '—';
    const maxParts: string[] = [];
    if (e.maxLoops !== null) maxParts.push(String(e.maxLoops) + ' 次');
    if (e.usesBudgets.length > 0) maxParts.push('預算 ' + e.usesBudgets.map((b) => '`' + escCell(b) + '`').join(', '));
    if (e.clearsGates.length > 0) maxParts.push('清除閘門 ' + e.clearsGates.map((g) => '`' + escCell(g) + '`').join(', '));
    if (e.clearsRules.length > 0) maxParts.push('清除規則 ' + e.clearsRules.map((r) => '`' + escCell(r) + '`').join(', '));
    const maxL = maxParts.length > 0 ? maxParts.join('；') : '—';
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

  out.push('# 規格驗收說明：' + title);
  out.push('');
  const z3Badge = res.summary.z3 === 'ok' ? '✅ 已通過 Z3 數學驗證（含自動實例表）' : '⚪ 靜態與圖論檢查通過（加上 `--z3` 可產生實例驗收表）';
  out.push('- **規格來源**：`' + sourceName + '`' + (ast.module ? '（模組 `' + ast.module + '`）' : ''));
  out.push(
    '- **單元統計**：' +
      ast.rules.length +
      ' 條檢核規則、' +
      ast.transforms.length +
      ' 條資料轉換、' +
      ast.flows.length +
      ' 條狀態流程',
  );
  out.push('- **驗證狀態**：' + z3Badge);
  out.push('');

  if (ast.types.length > 0) {
    out.push('## 1. 共用型別與值域定義');
    out.push('');
    out.push('| 型別名稱 | 定義與合法範圍 |');
    out.push('| --- | --- |');
    for (const t of ast.types) {
      let desc = '';
      if (t.ref.kind === 'named') {
        desc = '別名 → `' + t.ref.name + '`';
      } else {
        const s = t.ref.spec;
        switch (s.kind) {
          case 'int':
            desc = formatRType({ kind: 'int', min: s.min, max: s.max });
            break;
          case 'decimal':
            desc = '定點數 (' + s.minRaw + ' ~ ' + s.maxRaw + '，小數 ' + s.scale + ' 位)';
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
            desc = '列舉（' + s.values.join(' / ') + '）';
            break;
        }
      }
      out.push('| `' + escCell(t.name) + '` | ' + escCell(desc) + ' |');
    }
    out.push('');
  }

  let secIdx = ast.types.length > 0 ? 2 : 1;
  if (ast.rules.length > 0 || ast.transforms.length > 0) {
    out.push('## ' + secIdx + '. 商業規則與資料轉換');
    out.push('');
    secIdx++;
    for (const r of ast.rules as RuleDecl[]) {
      emitUnitSection(r.name, '檢核規則', r.resolved ?? [], r.requires, [], [], proofMap.get(r.name), out);
    }
    for (const tr of ast.transforms as TransformDecl[]) {
      emitUnitSection(
        tr.name,
        '資料轉換',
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
    out.push('## ' + secIdx + '. 狀態流程與安全保證');
    out.push('');
    for (const f of ast.flows) {
      emitFlowSection(f, out);
    }
  }

  return out.join('\n').trimEnd() + '\n';
}
