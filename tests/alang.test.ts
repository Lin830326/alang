import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { test } from 'node:test';
import { compile } from '../src/pipeline.ts';
import { emitExplain } from '../src/explain.ts';
import { parseProgram } from '../src/parser.ts';

const root = fileURLToPath(new URL('..', import.meta.url));
const example = (name: string): string => readFileSync(new URL('../examples/' + name, import.meta.url), 'utf8');
const codes = (r: { diagnostics: { code: string }[] }): Set<string> => new Set(r.diagnostics.map((d) => d.code));

/** 把範例編成 TS，寫進 dist/ 後用 Node 直接 import 執行。 */
async function buildAndImport(name: string): Promise<any> {
  const result = compile(example(name), { emit: true, sourceName: name });
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
  mkdirSync(root + 'dist', { recursive: true });
  const out = root + 'dist/_test_' + name.replace(/\.(alang|al)$/, '.ts');
  writeFileSync(out, result.ts as string, 'utf8');
  return await import(pathToFileURL(out).href);
}

// ---------- 1. 正例通過 ----------

test('正例：outsourcing_rules.alang 通過檢查且 < 200ms', () => {
  const r = compile(example('outsourcing_rules.alang'));
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics));
  assert.equal(r.summary.errors, 0);
  assert.ok(r.elapsed_ms < 200, '耗時 ' + r.elapsed_ms + 'ms');
});

test('正例：defects_ai_flow.alang 通過檢查且 < 200ms', () => {
  const r = compile(example('defects_ai_flow.alang'));
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics));
  assert.equal(r.summary.errors, 0);
  assert.ok(r.elapsed_ms < 200, '耗時 ' + r.elapsed_ms + 'ms');
});

// ---------- 2. 禁止巨集 / 全域狀態 / 隱式轉換 / 違反隔離 ----------

test('反例：巨集、全域狀態、隱式轉換、隔離違規都被精準抓出', () => {
  const r = compile(example('bad_implicit_cast.alang'));
  assert.equal(r.ok, false);
  const c = codes(r);
  for (const code of ['E_MACRO_FORBIDDEN', 'E_GLOBAL_STATE_FORBIDDEN', 'E_IMPLICIT_CAST_FORBIDDEN', 'E_ISOLATION_VIOLATION']) {
    assert.ok(c.has(code), '缺少 ' + code + '：' + JSON.stringify([...c]));
  }
  // 每條診斷都要有位置與訊息，方便 AI 修
  for (const d of r.diagnostics) {
    assert.ok(d.line > 0 && d.message.length > 0);
  }
});

test('quote / quasiquote 符號被拒絕', () => {
  const { diagnostics } = parseProgram("(module \"x\") '(1 2)");
  assert.ok(diagnostics.some((d) => d.code === 'E_MACRO_FORBIDDEN'));
});

test('int / str / decimal 不寫範圍被拒絕、int 與小數混用被拒絕', () => {
  const a = compile('(rule r (inputs (x int)) (require (> x 0) "p"))');
  assert.ok(codes(a).has('E_TYPE_RANGE_REQUIRED'));
  const d = compile('(rule r (inputs (x decimal)) (require (> x 0.5) "p"))');
  assert.ok(codes(d).has('E_TYPE_RANGE_REQUIRED'));
  const b = compile('(rule r (inputs (x (int 0 10))) (require (> x 1.5) "p"))');
  assert.ok(codes(b).has('E_IMPLICIT_CAST_FORBIDDEN'), JSON.stringify(b.diagnostics));
});

// ---------- 3. 規則矛盾 ----------

test('反例：條件矛盾被證明並附衝突循環', () => {
  const r = compile(example('bad_contradiction.alang'));
  assert.equal(r.ok, false);
  const d = r.diagnostics.find((x) => x.code === 'E_RULE_CONTRADICTION');
  assert.ok(d, JSON.stringify(r.diagnostics));
  const cex = d.counterexample as { conflicting_requires: string[]; constraint_cycle: string[]; total_weight: number };
  assert.deepEqual([...cex.conflicting_requires].sort(), ['defect_le_inspected', 'inspected_le_output', 'output_lt_defect']);
  assert.ok(cex.total_weight < 0);
  assert.ok(cex.constraint_cycle.length >= 3);
});

test('單條 require 在型別範圍內不可能成立 → E_UNSAT_REQUIRE；恆真 → 警告', () => {
  const a = compile('(rule r (inputs (x (int 0 10))) (require (> x 10) "never"))');
  assert.ok(codes(a).has('E_UNSAT_REQUIRE'));
  const b = compile('(rule r (inputs (x (int 0 10))) (require (<= x 10) "always"))');
  assert.equal(b.ok, true);
  assert.ok(codes(b).has('W_TAUTOLOGY'));
});

// ---------- 3b. z3：內建證明器看不到的 or / implies / != 矛盾 ----------

const OR_CONTRADICTION = `(rule or_conflict
  (inputs (x (int 0 10)) (y (int 0 100)))
  (require (or (= x 1) (= x 2))        "x_is_1_or_2")
  (require (implies (= x 1) (= y 10))  "x1_means_y10")
  (require (implies (= x 2) (= y 10))  "x2_means_y10")
  (require (!= y 10)                   "y_not_10"))`;

test('z3：含 or / implies 的矛盾，內建證明器看不到，加 --z3 才抓得到', () => {
  const builtin = compile(OR_CONTRADICTION);
  assert.equal(builtin.ok, true, '內建差值證明器本來就不處理 or/implies');
  assert.equal(builtin.summary.z3, 'off');

  const withZ3 = compile(OR_CONTRADICTION, { z3: true });
  assert.equal(withZ3.summary.z3, 'ok', '本機需已安裝 z3');
  assert.equal(withZ3.ok, false);
  const d = withZ3.diagnostics.find((x) => x.code === 'E_RULE_CONTRADICTION');
  assert.ok(d, JSON.stringify(withZ3.diagnostics));
  const cex = d.counterexample as { source: string; unsat_core: string[] };
  assert.equal(cex.source, 'z3');
  assert.deepEqual([...cex.unsat_core].sort(), ['x1_means_y10', 'x2_means_y10', 'x_is_1_or_2', 'y_not_10']);
});

test('z3：含 or 的正常規則（外發回報）與日期比較在 z3 下為 sat、不誤報', () => {
  const r = compile(example('outsourcing_rules.alang'), { z3: true });
  assert.equal(r.summary.z3, 'ok');
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics));
});

// ---------- 4. 流程安全性 ----------

test('反例：閘門繞過、無窮迴圈、孤兒狀態都被抓出（含反例路徑）', () => {
  const r = compile(example('bad_flow_bypass.alang'));
  assert.equal(r.ok, false);
  const bypass = r.diagnostics.find((d) => d.code === 'E_GATE_BYPASS');
  assert.ok(bypass, JSON.stringify(r.diagnostics));
  const bex = bypass.counterexample as { effect: string; missing_gate: string; bypass_path: string[] };
  assert.equal(bex.effect, 'mail_send');
  assert.equal(bex.missing_gate, 'human_approve');
  assert.deepEqual(bex.bypass_path, ['idle', 'running', 'sent']);

  const loop = r.diagnostics.find((d) => d.code === 'E_UNBOUNDED_LOOP');
  assert.ok(loop);
  const cycle = (loop.counterexample as { cycle: string[] }).cycle;
  assert.equal(cycle[0], cycle[cycle.length - 1]);
  assert.ok(cycle.includes('rejected') && cycle.includes('running'));

  const orphan = r.diagnostics.find((d) => d.code === 'E_UNREACHABLE_STATE');
  assert.ok(orphan);
  assert.equal((orphan.counterexample as { state: string }).state, 'orphan');
});

test('同一動作兩條出邊 → E_NONDETERMINISTIC_EDGE；未宣告閘門 → 隔離違規', () => {
  const r = compile(`(flow f (states a b) (start a) (ends b) (effects e) (gates g) (require_gate e g)
    (edge a b (action "go"))
    (edge a b (action "go") (passes zzz)))`);
  const c = codes(r);
  assert.ok(c.has('E_NONDETERMINISTIC_EDGE'));
  assert.ok(c.has('E_ISOLATION_VIOLATION'));
});

// ---------- 5. 端對端：編譯成 TS 並實際執行 ----------

test('編譯後的 check_outsourcing_row 實際執行', async () => {
  const m = await buildAndImport('outsourcing_rules.alang');
  const ok = { work_date: '2026-11-01', today: '2026-12-05', output: 100, inspected: 90, defect: 0, reason: '' };
  assert.deepEqual(m.check_outsourcing_row(ok), { ok: true });
  assert.deepEqual(m.check_outsourcing_row({ ...ok, defect: 5, reason: '刮傷' }), { ok: true });

  assert.deepEqual(m.check_outsourcing_row({ ...ok, defect: 95, reason: 'x' }), { ok: false, errors: ['defect_gt_inspected'] });
  assert.deepEqual(m.check_outsourcing_row({ ...ok, work_date: '2027-01-01' }), { ok: false, errors: ['future'] });
  assert.deepEqual(m.check_outsourcing_row({ ...ok, defect: 3, reason: '' }), { ok: false, errors: ['reason'] });
  assert.deepEqual(m.check_outsourcing_row({ ...ok, inspected: 120 }), { ok: false, errors: ['inspected_gt_output'] });
  // 型別層：超出範圍、非整數、壞日期
  assert.deepEqual(m.check_outsourcing_row({ ...ok, output: 2000000 }), { ok: false, errors: ['output:out_of_range'] });
  assert.deepEqual(m.check_outsourcing_row({ ...ok, output: 1.5 }), { ok: false, errors: ['output:not_integer'] });
  assert.deepEqual(m.check_outsourcing_row({ ...ok, work_date: '2026-02-30' }), { ok: false, errors: ['work_date:bad_date'] });
});

test('編譯後的 ai_meeting_summary 狀態機實際執行', async () => {
  const m = await buildAndImport('defects_ai_flow.alang');
  let ctx = m.create_ai_meeting_summary();
  const run = (action: string) => {
    const r = m.step_ai_meeting_summary(ctx, action);
    if (r.ok) ctx = r.ctx;
    return r;
  };

  // 正常路徑：請求 → 草稿 → 核准 → 寄信
  assert.equal(run('request').ok, true);
  assert.equal(run('draft_ready').ok, true);
  assert.equal(run('approve').ok, true);
  const sent = run('send_mail');
  assert.equal(sent.ok, true);
  assert.deepEqual(sent.effects, ['mail_send']);
  assert.equal(ctx.state, 'sent');
  assert.equal(ctx.history.length, 4);

  // 非法跳步
  const fresh = m.create_ai_meeting_summary();
  assert.deepEqual(m.step_ai_meeting_summary(fresh, 'send_mail'), { ok: false, error: 'illegal_transition' });
  assert.deepEqual(m.step_ai_meeting_summary(fresh, 'approve'), { ok: false, error: 'illegal_transition' });

  // 執行期雙保險：硬塞一個沒通過閘門的 ctx，寄信會被擋
  const forged = { ...fresh, state: 'approved' };
  assert.deepEqual(m.step_ai_meeting_summary(forged, 'send_mail'), { ok: false, error: 'gate_missing:human_approve' });

  // 退回重寫最多 3 次，第 4 次被擋
  ctx = m.create_ai_meeting_summary();
  run('request');
  for (let i = 0; i < 3; i++) {
    assert.equal(run('draft_ready').ok, true);
    assert.equal(run('reject').ok, true);
    assert.equal(run('redraft').ok, true);
  }
  assert.equal(run('draft_ready').ok, true);
  assert.equal(run('reject').ok, true);
  assert.deepEqual(run('redraft'), { ok: false, error: 'loop_limit_exceeded' });
});

// ---------- 6. CLI ----------

test('CLI：正例 exit 0、反例 exit 1 且輸出結構化 JSON', () => {
  const run = (...args: string[]) => spawnSync(process.execPath, ['src/cli.ts', ...args], { cwd: root, encoding: 'utf8' });
  const good = run('check', 'examples/outsourcing_rules.alang');
  assert.equal(good.status, 0, good.stderr);
  assert.equal(JSON.parse(good.stdout).ok, true);

  const bad = run('check', 'examples/bad_flow_bypass.alang');
  assert.equal(bad.status, 1);
  const parsed = JSON.parse(bad.stdout);
  assert.equal(parsed.ok, false);
  assert.ok(parsed.diagnostics.some((d: { code: string }) => d.code === 'E_GATE_BYPASS'));
});

// ---------- 7. Milestone 1：transform / Z3 輸出邊界 / 死規則 / 雙主管簽核 / 自動產測 ----------

test('transform：outsourcing_etl.alang 通過 Z3 證明且證實輸出邊界與實際轉換正確', async () => {
  const r = compile(example('outsourcing_etl.alang'), { z3: true });
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics));
  assert.equal(r.summary.transforms, 1);
  const proof = r.proofs.find((p) => p.unit === 'normalize_outsourcing_row');
  assert.ok(proof);
  assert.ok(proof.witness);
  assert.ok(proof.proven_properties.includes('output_within_bounds:good_qty'));

  const m = await buildAndImport('outsourcing_etl.alang');
  const res = m.transform_normalize_outsourcing_row({
    work_date: '2026-11-20',
    today: '2026-12-05',
    output: 100,
    inspected: 80,
    defect: 5,
    reason: '  刮傷  ',
  });
  assert.deepEqual(res, {
    ok: true,
    value: { work_date: '2026-11-20', good_qty: 95, has_defect: true, clean_reason: '刮傷' },
  });
});

test('Z3 抓出 transform 輸出可能超出宣告範圍（E_OUTPUT_OUT_OF_RANGE）並附反例', () => {
  const r = compile(example('bad_output_overflow.alang'), { z3: true });
  assert.equal(r.ok, false);
  const d = r.diagnostics.find((x) => x.code === 'E_OUTPUT_OUT_OF_RANGE');
  assert.ok(d, JSON.stringify(r.diagnostics));
  const cex = d.counterexample as { field: string; allowed_range: number[]; input: { output: number; defect: number } };
  assert.equal(cex.field, 'good_qty');
  assert.deepEqual(cex.allowed_range, [0, 1000000]);
  assert.ok(cex.input.output - cex.input.defect < 0, '反例應該真的讓 good_qty < 0');
});

test('Z3 抓出被吸收的死規則（W_DEAD_REQUIRE）', () => {
  const r = compile(example('bad_dead_require.alang'), { z3: true });
  assert.equal(r.ok, true);
  assert.ok(r.diagnostics.some((d) => d.code === 'W_DEAD_REQUIRE'), JSON.stringify(r.diagnostics));
});

test('flow + requires_rule：繞過必要規則報 E_RULE_BYPASS', () => {
  const r = compile(`(rule r (inputs (x (int 0 10))) (require (> x 0) "pos"))
    (flow f (states a b c) (start a) (ends c) (effects fire) (require_rule fire r)
      (edge a b (action "check") (requires_rule r))
      (edge a c (action "bypass") (effects fire))
      (edge b c (action "go") (effects fire)))`);
  assert.equal(r.ok, false);
  const d = r.diagnostics.find((x) => x.code === 'E_RULE_BYPASS');
  assert.ok(d, JSON.stringify(r.diagnostics));
  assert.deepEqual((d.counterexample as { bypass_path: string[] }).bypass_path, ['a', 'c']);
});

test('quote_dual_approval.alang：雙主管聯合簽核 + rule 強制把關端對端執行', async () => {
  const m = await buildAndImport('quote_dual_approval.alang');
  let ctx = m.create_quote_approval();

  // 報價低於成本 → submit 失敗
  const bad = m.step_quote_approval(ctx, 'submit', { quote_math: { cost: 500, price: 300, discount_pct: 10 } });
  assert.equal(bad.ok, false);
  assert.equal(bad.error, 'rule_failed:quote_math');
  assert.deepEqual(bad.ruleErrors, ['price_below_cost']);

  // 正常提交 → 業務核准 → 生管核准 → 寄出
  let r = m.step_quote_approval(ctx, 'submit', { quote_math: { cost: 500, price: 800, discount_pct: 10 } });
  assert.equal(r.ok, true);
  ctx = r.ctx;
  r = m.step_quote_approval(ctx, 'sales_ok');
  assert.equal(r.ok, true);
  ctx = r.ctx;
  r = m.step_quote_approval(ctx, 'prod_ok');
  assert.equal(r.ok, true);
  ctx = r.ctx;
  r = m.step_quote_approval(ctx, 'send');
  assert.equal(r.ok, true);
  ctx = r.ctx;
  assert.deepEqual(r.effects, ['send_quote']);
  assert.equal(ctx.state, 'sent');

  // 執行期雙保險：偽造只過業務沒過生管的上下文，寄出被擋
  const missingProd = { ...m.create_quote_approval(), state: 'approved', passedGates: ['sales_approve'], passedRules: ['quote_math'] };
  assert.deepEqual(m.step_quote_approval(missingProd, 'send'), { ok: false, error: 'gate_missing:prod_approve' });
});

test('CLI：build --z3 --emit-tests 產出測試並可直接跑 node --test 通過', () => {
  const run = (...args: string[]) => spawnSync(process.execPath, args, { cwd: root, encoding: 'utf8' });
  const b = run('src/cli.ts', 'build', 'examples/outsourcing_etl.alang', '--out', 'dist/_auto_etl.ts', '--z3', '--emit-tests', 'dist/_auto_etl.test.ts');
  assert.equal(b.status, 0, b.stdout + b.stderr);
  const t = run('--test', 'dist/_auto_etl.test.ts');
  assert.equal(t.status, 0, t.stdout + t.stderr);
});

test('UX 調校回歸：三元 + 給巢狀建議、未宣告規則給 fix_hint、自動產測含 rule_missing', () => {
  const a = compile('(rule r (inputs (a (int 0 10)) (b (int 0 10)) (c (int 0 10))) (require (> (+ a b c) 0) "pos"))');
  assert.equal(a.ok, false);
  const arity = a.diagnostics.find((d) => d.code === 'E_ARITY');
  assert.ok(arity && arity.fix_hint?.includes('巢狀'));

  const b = compile('(flow f (states a b) (start a) (ends b) (effects e) (require_rule e missing_r) (edge a b (action "go") (effects e)))');
  assert.equal(b.ok, false);
  const unk = b.diagnostics.find((d) => d.code === 'E_UNKNOWN_RULE');
  assert.ok(unk && unk.fix_hint?.includes('missing_r'));
});

// ---------- 8. Milestone 3：Python 跨語言等價與批次 CLI ----------

test('跨語言等價（TS vs Python 3.12）：outsourcing_etl 與 quote_dual_approval 結果一致，含 bool 不偷轉 int', async () => {
  const tsEtl = await buildAndImport('outsourcing_etl.alang');
  const tsQuote = await buildAndImport('quote_dual_approval.alang');

  const pyEtlRes = compile(example('outsourcing_etl.alang'), { z3: true, emit: true, target: 'py', sourceName: 'outsourcing_etl.alang' });
  const pyQuoteRes = compile(example('quote_dual_approval.alang'), { z3: true, emit: true, target: 'py', sourceName: 'quote_dual_approval.alang' });
  assert.equal(pyEtlRes.ok, true);
  assert.equal(pyQuoteRes.ok, true);

  mkdirSync(root + 'dist/py_parity', { recursive: true });
  writeFileSync(root + 'dist/py_parity/outsourcing_etl.py', pyEtlRes.code as string, 'utf8');
  writeFileSync(root + 'dist/py_parity/quote_dual_approval.py', pyQuoteRes.code as string, 'utf8');

  const cases = [
    { work_date: '2026-11-20', today: '2026-12-05', output: 100, inspected: 80, defect: 5, reason: '  刮傷  ' },
    { work_date: '2026-11-20', today: '2026-12-05', output: 100, inspected: 80, defect: 0, reason: '' },
    { work_date: '2027-01-01', today: '2026-12-05', output: 100, inspected: 80, defect: 0, reason: '' },
    { work_date: '2026-11-20', today: '2026-12-05', output: 100, inspected: 120, defect: 0, reason: '' },
    { work_date: '2026-11-20', today: '2026-12-05', output: 100, inspected: 80, defect: 5, reason: '' },
    { work_date: '2026-02-30', today: '2026-12-05', output: 100, inspected: 80, defect: 0, reason: '' },
    { work_date: '20260101', today: '2026-12-05', output: 100, inspected: 80, defect: 0, reason: '' },
    { work_date: '2026-11-20', today: '2026-12-05', output: true, inspected: 0, defect: 0, reason: '' },
  ];
  const tsOutcomes = cases.map((c) => tsEtl.transform_normalize_outsourcing_row(c));

  let ctx = tsQuote.create_quote_approval();
  const s1 = tsQuote.step_quote_approval(ctx, 'submit', { quote_math: { cost: 500, price: 800, discount_pct: 10 } });
  const s2 = tsQuote.step_quote_approval(s1.ctx, 'sales_ok');
  const s3 = tsQuote.step_quote_approval(s2.ctx, 'prod_ok');
  const s4 = tsQuote.step_quote_approval(s3.ctx, 'send');
  const forgedMissingProd = { ...tsQuote.create_quote_approval(), state: 'approved', passedGates: ['sales_approve'], passedRules: ['quote_math'] };
  const forgedMissingRule = { ...tsQuote.create_quote_approval(), state: 'approved', passedGates: ['sales_approve', 'prod_approve'], passedRules: [] };

  const pyScript = `
import json, sys
sys.path.insert(0, sys.argv[1])
import outsourcing_etl as etl
import quote_dual_approval as q

cases = json.loads(sys.argv[2])
py_outcomes = [etl.transform_normalize_outsourcing_row(c) for c in cases]

ctx = q.create_quote_approval()
s1 = q.step_quote_approval(ctx, "submit", {"quote_math": {"cost": 500, "price": 800, "discount_pct": 10}})
s2 = q.step_quote_approval(s1["ctx"], "sales_ok")
s3 = q.step_quote_approval(s2["ctx"], "prod_ok")
s4 = q.step_quote_approval(s3["ctx"], "send")

forged_prod = q.QuoteApprovalContext(state="approved", passed_gates=["sales_approve"], passed_rules=["quote_math"])
forged_rule = q.QuoteApprovalContext(state="approved", passed_gates=["sales_approve", "prod_approve"], passed_rules=[])
bad_rule = q.step_quote_approval(ctx, "submit", {"quote_math": {"cost": 500, "price": 300, "discount_pct": 10}})

print(json.dumps({
  "etl": py_outcomes,
  "sent_state": s4["ctx"].state if s4["ok"] else None,
  "sent_effects": s4.get("effects"),
  "forged_prod": q.step_quote_approval(forged_prod, "send"),
  "forged_rule": q.step_quote_approval(forged_rule, "send"),
  "bad_rule": bad_rule,
}, ensure_ascii=False))
`;
  const pyRun = spawnSync('python', ['-c', pyScript, root + 'dist/py_parity', JSON.stringify(cases)], { encoding: 'utf8' });
  assert.equal(pyRun.status, 0, pyRun.stderr + pyRun.stdout);
  const pyOut = JSON.parse(pyRun.stdout);

  assert.deepEqual(pyOut.etl, tsOutcomes, 'Python 與 TypeScript 的 ETL 每一筆輸出/錯誤都必須 100% 相同');
  assert.deepEqual(pyOut.etl[7], { ok: false, errors: ['output:not_integer'] });
  assert.equal(pyOut.sent_state, s4.ctx.state);
  assert.deepEqual(pyOut.sent_effects, s4.effects);
  assert.deepEqual(pyOut.forged_prod, tsQuote.step_quote_approval(forgedMissingProd, 'send'));
  assert.deepEqual(pyOut.forged_rule, tsQuote.step_quote_approval(forgedMissingRule, 'send'));
  assert.deepEqual(pyOut.bad_rule, { ok: false, error: 'rule_failed:quote_math', rule_errors: ['price_below_cost'] });
});

test('trim / upper / lower：TS 與 Python 都照內建 VM 的規則，不用各語言自己的規則', async () => {
  const src = `(transform text (inputs (s (str 0 8))) (outputs (t (str 0 8)) (u (str 0 8)) (l (str 0 8)))
    (emit t (trim s)) (emit u (upper s)) (emit l (lower s)))`;
  const outcomes: [string, string, string, string][] = [
    ['\ufeffa', '\ufeffa', '\ufeffA', '\ufeffa'],
    ['\u0085a\u3000', 'a', '\u0085A\u3000', '\u0085a\u3000'],
    ['\x1ca', '\x1ca', '\x1cA', '\x1ca'],
    ['ßŉᾳ', 'ßŉᾳ', 'ßŉᾼ', 'ßŉᾳ'],
    ['İΑΣ', 'İΑΣ', 'İΑΣ', 'iασ'],
    ['\u{10d50}\u{10d70}', '\u{10d50}\u{10d70}', '\u{10d50}\u{10d50}', '\u{10d70}\u{10d70}'], // Unicode 16 才有大小寫
  ];
  const expected = outcomes.map(([, t, u, l]) => ({ ok: true, value: { t, u, l } }));
  const inputs = outcomes.map(([s]) => ({ s }));

  const dir = root + 'dist/text_functions';
  mkdirSync(dir, { recursive: true });
  for (const target of ['ts', 'py'] as const) {
    const res = compile(src, { emit: true, target, sourceName: 'text.alang' });
    assert.equal(res.ok, true, JSON.stringify(res.diagnostics));
    writeFileSync(dir + '/text_fn.' + target, res.code as string, 'utf8');
  }
  const mod = await import(pathToFileURL(dir + '/text_fn.ts').href);
  assert.deepEqual(inputs.map((c) => mod.transform_text(c)), expected);

  const py = spawnSync('python', [
    '-c',
    'import json, sys; sys.path.insert(0, sys.argv[1]); import text_fn; print(json.dumps([text_fn.transform_text(c) for c in json.loads(sys.argv[2])]))',
    dir,
    JSON.stringify(inputs).replace(/[^ -~]/g, (ch) => '\\u' + ch.charCodeAt(0).toString(16).padStart(4, '0')),
  ], { encoding: 'utf8' });
  assert.equal(py.status, 0, py.stderr);
  assert.deepEqual(JSON.parse(py.stdout), expected);
});

test('批次 CLI 與 --strict 模式：check / build 資料夾支援 TS 與 Python', () => {
  const run = (...args: string[]) => spawnSync(process.execPath, ['src/cli.ts', ...args], { cwd: root, encoding: 'utf8' });

  const strictFail = run('check', 'examples/bad_dead_require.alang', '--z3', '--strict');
  assert.equal(strictFail.status, 1);
  assert.equal(JSON.parse(strictFail.stdout).ok, false);

  const nonStrict = run('check', 'examples/bad_dead_require.alang', '--z3');
  assert.equal(nonStrict.status, 0);

  const batchCheck = run('check', 'bench', '--z3', '--strict');
  assert.equal(batchCheck.status, 0, batchCheck.stdout + batchCheck.stderr);
  const bc = JSON.parse(batchCheck.stdout);
  assert.equal(bc.ok, true);
  assert.equal(bc.files_checked, 3);

  const batchTs = run('build', 'bench', '--out-dir', 'dist/_test_batch_ts', '--target', 'ts', '--z3', '--strict', '--emit-tests-dir', 'dist/_test_batch_ts');
  assert.equal(batchTs.status, 0, batchTs.stdout + batchTs.stderr);
  const tRun = spawnSync(
    process.execPath,
    ['--test', 'dist/_test_batch_ts/shopfloor_alert.test.ts', 'dist/_test_batch_ts/quote_escalation.test.ts', 'dist/_test_batch_ts/erp_writeback.test.ts'],
    { cwd: root, encoding: 'utf8' },
  );
  assert.equal(tRun.status, 0, tRun.stdout + tRun.stderr);

  const batchPy = run('build', 'bench', '--out-dir', 'dist/_test_batch_py', '--target', 'py', '--z3', '--strict');
  assert.equal(batchPy.status, 0, batchPy.stdout + batchPy.stderr);
  const pyCompile = spawnSync(
    'python',
    ['-m', 'py_compile', 'dist/_test_batch_py/shopfloor_alert.py', 'dist/_test_batch_py/quote_escalation.py', 'dist/_test_batch_py/erp_writeback.py'],
    { cwd: root, encoding: 'utf8' },
  );
  assert.equal(pyCompile.status, 0, pyCompile.stderr + pyCompile.stdout);
});

// ---------- 9. v0.5.0：enum 條件輸出、5 個 SMT 內建函式、explain 驗收單 ----------

test('v0.5.0：transform enum 巢狀 if 輸出 + 非法列舉成員報 E_ENUM_MEMBER', async () => {
  const goodSrc = `(module "triage")
    (type Severity (enum "low" "medium" "high" "critical"))
    (transform classify
      (inputs (overdue (int 0 365)) (vip bool))
      (outputs (severity Severity))
      (emit severity
        (if (or (>= overdue 14) (and vip (>= overdue 7)))
          "critical"
          (if (>= overdue 7) "high" (if (>= overdue 3) "medium" "low")))))`;

  const tsRes = compile(goodSrc, { z3: true, strict: true, emit: true, target: 'ts', sourceName: 'triage.alang' });
  assert.equal(tsRes.ok, true, JSON.stringify(tsRes.diagnostics));
  const pyRes = compile(goodSrc, { z3: true, strict: true, emit: true, target: 'py', sourceName: 'triage.alang' });
  assert.equal(pyRes.ok, true, JSON.stringify(pyRes.diagnostics));

  mkdirSync(root + 'dist/v05_enum', { recursive: true });
  const tsPath = root + 'dist/v05_enum/triage.ts';
  writeFileSync(tsPath, tsRes.code as string, 'utf8');
  writeFileSync(root + 'dist/v05_enum/triage.py', pyRes.code as string, 'utf8');
  const mod = await import(pathToFileURL(tsPath).href);

  assert.deepEqual(mod.transform_classify({ overdue: 15, vip: false }), { ok: true, value: { severity: 'critical' } });
  assert.deepEqual(mod.transform_classify({ overdue: 7, vip: true }), { ok: true, value: { severity: 'critical' } });
  assert.deepEqual(mod.transform_classify({ overdue: 7, vip: false }), { ok: true, value: { severity: 'high' } });
  assert.deepEqual(mod.transform_classify({ overdue: 4, vip: false }), { ok: true, value: { severity: 'medium' } });
  assert.deepEqual(mod.transform_classify({ overdue: 0, vip: false }), { ok: true, value: { severity: 'low' } });

  const pyOut = spawnSync('python', [
    '-c',
    'import json, sys; sys.path.insert(0, sys.argv[1]); import triage; print(json.dumps([triage.transform_classify(c) for c in json.loads(sys.argv[2])]))',
    root + 'dist/v05_enum',
    JSON.stringify([{ overdue: 15, vip: false }, { overdue: 7, vip: true }, { overdue: 7, vip: false }, { overdue: 4, vip: false }, { overdue: 0, vip: false }]),
  ], { encoding: 'utf8' });
  assert.equal(pyOut.status, 0, pyOut.stderr);
  assert.deepEqual(JSON.parse(pyOut.stdout).map((x: { value: { severity: string } }) => x.value.severity), ['critical', 'critical', 'high', 'medium', 'low']);

  const badEnum = compile(`(type Sev (enum "low" "high"))
    (transform c (inputs (x (int 0 10))) (outputs (s Sev))
      (emit s (if (> x 5) "urgent" "low")))`);
  assert.equal(badEnum.ok, false);
  assert.ok(codes(badEnum).has('E_ENUM_MEMBER'), JSON.stringify(badEnum.diagnostics));
});

test('v0.5.0：date_diff / in / min / max / abs 的 Z3 證明與 TS/Python 跨語言執行', async () => {
  const spec = `(module "ops_v05")
    (type Stage (enum "draft" "review" "approved" "closed"))
    (transform sla_eval
      (inputs (due date) (today date) (stage Stage) (a (int -50 100)) (b (int -50 100)))
      (outputs (days_left (int 0 365)) (bounded_low (int -50 100)) (bounded_high (int -50 100)) (spread (int 0 150)))
      (require (>= (date_diff due today) 0) "past_due")
      (require (<= (date_diff due today) 365) "too_far")
      (require (in stage "draft" "review" "approved") "already_closed")
      (emit days_left (date_diff due today))
      (emit bounded_low (min a b))
      (emit bounded_high (max a b))
      (emit spread (abs (- a b))))`;

  const tsRes = compile(spec, { z3: true, strict: true, emit: true, target: 'ts', sourceName: 'ops_v05.alang' });
  assert.equal(tsRes.ok, true, JSON.stringify(tsRes.diagnostics));
  const proof = tsRes.proofs.find((p) => p.unit === 'sla_eval');
  assert.ok(proof?.witness);
  assert.ok(proof?.proven_properties.includes('output_within_bounds:days_left'));
  assert.ok(proof?.proven_properties.includes('output_within_bounds:spread'));
  assert.ok(proof?.require_counterexamples['past_due']);
  assert.ok(proof?.require_counterexamples['already_closed']);

  const pyRes = compile(spec, { z3: true, strict: true, emit: true, target: 'py', sourceName: 'ops_v05.alang' });
  assert.equal(pyRes.ok, true, JSON.stringify(pyRes.diagnostics));

  mkdirSync(root + 'dist/v05_builtins', { recursive: true });
  const tsFile = root + 'dist/v05_builtins/ops_v05.ts';
  writeFileSync(tsFile, tsRes.code as string, 'utf8');
  writeFileSync(root + 'dist/v05_builtins/ops_v05.py', pyRes.code as string, 'utf8');
  const mod = await import(pathToFileURL(tsFile).href);

  // 包含閏年跨月測試：2024-03-01 vs 2024-02-28 = 2 天
  const inputs = [
    { due: '2024-03-01', today: '2024-02-28', stage: 'review', a: -12, b: 25 },
    { due: '2026-01-01', today: '2026-01-01', stage: 'draft', a: 10, b: -5 },
    { due: '2026-01-01', today: '2026-01-02', stage: 'approved', a: 0, b: 0 },
    { due: '2026-05-01', today: '2026-01-01', stage: 'closed', a: 1, b: 2 },
  ];
  const tsOut = inputs.map((x) => mod.transform_sla_eval(x));
  assert.deepEqual(tsOut[0], { ok: true, value: { days_left: 2, bounded_low: -12, bounded_high: 25, spread: 37 } });
  assert.deepEqual(tsOut[2], { ok: false, errors: ['past_due'] });
  assert.deepEqual(tsOut[3], { ok: false, errors: ['already_closed'] });

  const pyRun = spawnSync('python', [
    '-c',
    'import json, sys; sys.path.insert(0, sys.argv[1]); import ops_v05; print(json.dumps([ops_v05.transform_sla_eval(c) for c in json.loads(sys.argv[2])]))',
    root + 'dist/v05_builtins',
    JSON.stringify(inputs),
  ], { encoding: 'utf8' });
  assert.equal(pyRun.status, 0, pyRun.stderr);
  assert.deepEqual(JSON.parse(pyRun.stdout), tsOut);

  // Z3 能抓出沒限制 date_diff 的輸出溢位
  const oob = compile(`(transform d (inputs (a date) (b date)) (outputs (diff (int 0 30)))
    (require (>= (date_diff a b) 0) "non_neg")
    (emit diff (date_diff a b)))`, { z3: true });
  assert.equal(oob.ok, false);
  assert.ok(codes(oob).has('E_OUTPUT_OUT_OF_RANGE'), JSON.stringify(oob.diagnostics));

  // in 若填入非 enum 成員報 E_ENUM_MEMBER
  const badIn = compile(`(type S (enum "a" "b")) (rule r (inputs (s S)) (require (in s "a" "c") "ok"))`);
  assert.equal(badIn.ok, false);
  assert.ok(codes(badIn).has('E_ENUM_MEMBER'), JSON.stringify(badIn.diagnostics));
});

test('v0.5.0：emitExplain 與 CLI explain（含 --z3 與 --out）產出人類可讀驗收單', () => {
  const resNoZ3 = compile(example('quote_dual_approval.alang'), { z3: false, strict: true, sourceName: 'quote_dual_approval.alang' });
  assert.equal(resNoZ3.ok, true);
  const mdNoZ3 = emitExplain(resNoZ3, 'quote_dual_approval.alang');
  assert.ok(mdNoZ3.includes('# 規格驗收說明：'), mdNoZ3);
  assert.ok(mdNoZ3.includes('--z3'), mdNoZ3);
  assert.ok(mdNoZ3.includes('```mermaid'), mdNoZ3);
  assert.ok(mdNoZ3.includes('🛡️ 觸發副作用 `send_quote` 前'), mdNoZ3);

  const outMd = 'dist/_explain_quote.md';
  const cliRun = spawnSync(process.execPath, ['src/cli.ts', 'explain', 'examples/quote_dual_approval.alang', '--z3', '--strict', '--out', outMd], {
    cwd: root,
    encoding: 'utf8',
  });
  assert.equal(cliRun.status, 0, cliRun.stdout + cliRun.stderr);
  const meta = JSON.parse(cliRun.stdout);
  assert.equal(meta.ok, true);
  const mdZ3 = readFileSync(root + outMd, 'utf8');
  assert.ok(mdZ3.includes('Z3 實例驗收表'), mdZ3);
  assert.ok(mdZ3.includes('✅ 應通過'), mdZ3);
  assert.ok(mdZ3.includes('❌ 應擋下（`price_below_cost`）'), mdZ3);
  assert.ok(mdZ3.includes('discount_pct ≤ 30') && !mdZ3.includes('(<= discount_pct 30)'), mdZ3);
});

// ---------- 10. v0.6.0：clears_gates / clears_rules、共享 budget、定點 decimal ----------

test('v0.6.0：clears_gates / clears_rules 靜態防繞過 + budget 共享迴圈預算（TS vs Python）', async () => {
  // 1) clears_gates 後不重新過閘門就觸發副作用 → E_GATE_BYPASS
  const bypassGate = compile(`
    (flow f
      (states start reviewed done)
      (start start)
      (ends done)
      (effects ship)
      (gates qa)
      (require_gate ship qa)
      (edge start reviewed (action "ok") (passes qa))
      (edge reviewed start (action "reset") (clears_gates qa) (max_loops 2))
      (edge start done (action "shortcut") (effects ship))
      (edge reviewed done (action "finish") (effects ship)))`);
  assert.equal(bypassGate.ok, false);
  assert.ok(codes(bypassGate).has('E_GATE_BYPASS'), JSON.stringify(bypassGate.diagnostics));

  // 2) clears_rules 後未重驗規則就直接走無 requires_rule 的副作用 → E_RULE_BYPASS
  const bypassRule = compile(`
    (rule chk (inputs (x (int 1 10))) (require (> x 1) "gt1"))
    (flow f
      (states a b done)
      (start a)
      (ends done)
      (effects commit)
      (require_rule commit chk)
      (edge a b (action "check") (requires_rule chk))
      (edge b a (action "rework") (clears_rules chk) (max_loops 2))
      (edge a done (action "bad_commit") (effects commit))
      (edge b done (action "good_commit") (effects commit)))`);
  assert.equal(bypassRule.ok, false);
  assert.ok(codes(bypassRule).has('E_RULE_BYPASS'), JSON.stringify(bypassRule.diagnostics));

  // 3) 多退回邊共用同一 (budget returns 2)，且每次退回清除 passedGates / passedRules
  const spec = `
    (rule doc_ok (inputs (qty (int 0 100))) (require (>= qty 1) "pos"))
    (flow intake
      (states pending checked accepted archived)
      (start pending)
      (ends archived)
      (effects accept archive)
      (gates qa_ok)
      (budget returns 2)
      (require_gate accept qa_ok)
      (require_rule accept doc_ok)
      (edge pending checked (action "qa") (passes qa_ok) (requires_rule doc_ok))
      (edge checked accepted (action "ok") (effects accept))
      (edge checked pending (action "return_a") (clears_gates qa_ok) (clears_rules doc_ok) (uses_budget returns))
      (edge accepted pending (action "return_b") (clears_gates qa_ok) (clears_rules doc_ok) (uses_budget returns))
      (edge accepted archived (action "done") (effects archive)))`;

  const tsRes = compile(spec, { z3: true, strict: true, emit: true, target: 'ts', sourceName: 'v06_flow.alang' });
  assert.equal(tsRes.ok, true, JSON.stringify(tsRes.diagnostics));
  const pyRes = compile(spec, { z3: true, strict: true, emit: true, target: 'py', sourceName: 'v06_flow.alang' });
  assert.equal(pyRes.ok, true, JSON.stringify(pyRes.diagnostics));

  const explainMd = emitExplain(tsRes, 'v06_flow.alang');
  assert.ok(explainMd.includes('預算 `returns`') && explainMd.includes('清除閘門 `qa_ok`'), explainMd);

  mkdirSync(root + 'dist/v06_flow', { recursive: true });
  const tsFile = root + 'dist/v06_flow/v06_flow.ts';
  writeFileSync(tsFile, tsRes.code as string, 'utf8');
  writeFileSync(root + 'dist/v06_flow/v06_flow.py', pyRes.code as string, 'utf8');
  const mod = await import(pathToFileURL(tsFile).href);

  // 執行：pending -> checked -> pending (return_a, 清空閘門/規則, budget=1)
  let c = mod.create_intake();
  const s1 = mod.step_intake(c, 'qa', { doc_ok: { qty: 10 } });
  assert.equal(s1.ok, true);
  assert.deepEqual(s1.ctx.passedGates, ['qa_ok']);
  assert.deepEqual(s1.ctx.passedRules, ['doc_ok']);

  const r1 = mod.step_intake(s1.ctx, 'return_a');
  assert.equal(r1.ok, true);
  assert.deepEqual(r1.ctx.passedGates, []);
  assert.deepEqual(r1.ctx.passedRules, []);
  assert.equal(r1.ctx.loopCounts['budget:returns'], 1);

  // 再 qa -> ok -> return_b (budget=2) -> qa -> ok -> return_a (應遭 loop_limit_exceeded)
  const s2 = mod.step_intake(r1.ctx, 'qa', { doc_ok: { qty: 20 } });
  const a1 = mod.step_intake(s2.ctx, 'ok');
  assert.equal(a1.ok, true);
  const r2 = mod.step_intake(a1.ctx, 'return_b');
  assert.equal(r2.ok, true);
  assert.equal(r2.ctx.loopCounts['budget:returns'], 2);

  const s3 = mod.step_intake(r2.ctx, 'qa', { doc_ok: { qty: 5 } });
  const r3 = mod.step_intake(s3.ctx, 'return_a');
  assert.deepEqual(r3, { ok: false, error: 'loop_limit_exceeded' });

  const pyOut = spawnSync('python', [
    '-c',
    `import json, sys
sys.path.insert(0, sys.argv[1])
import v06_flow as m
c = m.create_intake()
s1 = m.step_intake(c, "qa", {"doc_ok": {"qty": 10}})
r1 = m.step_intake(s1["ctx"], "return_a")
s2 = m.step_intake(r1["ctx"], "qa", {"doc_ok": {"qty": 20}})
a1 = m.step_intake(s2["ctx"], "ok")
r2 = m.step_intake(a1["ctx"], "return_b")
s3 = m.step_intake(r2["ctx"], "qa", {"doc_ok": {"qty": 5}})
r3 = m.step_intake(s3["ctx"], "return_a")
print(json.dumps({
  "cleared": [r1["ctx"].passed_gates, r1["ctx"].passed_rules, r1["ctx"].loop_counts.get("budget:returns")],
  "used2": r2["ctx"].loop_counts.get("budget:returns"),
  "r3": r3,
}))`,
    root + 'dist/v06_flow',
  ], { encoding: 'utf8' });
  assert.equal(pyOut.status, 0, pyOut.stderr);
  assert.deepEqual(JSON.parse(pyOut.stdout), { cleared: [[], [], 1], used2: 2, r3: { ok: false, error: 'loop_limit_exceeded' } });
});

test('v0.6.0：decimal 定點數（靜態檢查 / Z3 / OOB / 自動產測 / TS vs Python 無浮點誤差）', async () => {
  // 1) 精度與混用錯誤
  const badPrecLit = compile('(rule r (inputs (x (decimal 0.0 10.0 2))) (require (> x 1.234) "p"))');
  assert.ok(codes(badPrecLit).has('E_DECIMAL_PRECISION'), JSON.stringify(badPrecLit.diagnostics));

  const badPrecBound = compile('(rule r (inputs (x (decimal 0.005 10.0 2))) (require (> x 0.1) "p"))');
  assert.ok(codes(badPrecBound).has('E_DECIMAL_PRECISION'), JSON.stringify(badPrecBound.diagnostics));

  const badScaleMix = compile('(rule r (inputs (a (decimal 0.0 10.0 2)) (b (decimal 0.0 10.0 3))) (require (< a b) "p"))');
  assert.ok(codes(badScaleMix).has('E_IMPLICIT_CAST_FORBIDDEN'), JSON.stringify(badScaleMix.diagnostics));

  // 2) Bellman-Ford + Z3 矛盾與輸出越界
  const contra = compile(`(rule r (inputs (x (decimal 0.00 10.00 2)))
    (require (>= x 6.00) "hi")
    (require (<= x 5.00) "lo"))`, { z3: true });
  assert.ok(codes(contra).has('E_RULE_CONTRADICTION'), JSON.stringify(contra.diagnostics));

  const oob = compile(`(transform t
    (inputs (a (decimal 0.00 10.00 2)) (b (decimal 0.00 10.00 2)))
    (outputs (s (decimal 0.00 15.00 2)))
    (emit s (+ a b)))`, { z3: true });
  assert.equal(oob.ok, false);
  assert.ok(codes(oob).has('E_OUTPUT_OUT_OF_RANGE'), JSON.stringify(oob.diagnostics));

  // 3) 正例：含 0.1 + 0.2 == 0.30 與 decimal 輸出邊界證明
  const spec = `(module "v06_dec")
    (type Money (decimal -1000.00 1000.00 2))
    (rule exact_sum
      (inputs (a Money) (b Money))
      (require (= (+ a b) 0.30) "must_equal_point_three"))
    (transform calc_total
      (inputs (price Money) (tax (decimal 0.00 100.00 2)))
      (outputs (total (decimal 0.00 1100.00 2)))
      (require (>= price 0.00) "non_neg")
      (emit total (+ price tax)))`;

  mkdirSync(root + 'dist/v06_dec', { recursive: true });
  writeFileSync(root + 'dist/v06_dec/v06_dec.alang', spec, 'utf8');
  const cliBuild = spawnSync(
    process.execPath,
    ['src/cli.ts', 'build', 'dist/v06_dec/v06_dec.alang', '--out', 'dist/v06_dec/v06_dec.ts', '--z3', '--strict', '--emit-tests', 'dist/v06_dec/v06_dec.test.ts'],
    { cwd: root, encoding: 'utf8' },
  );
  assert.equal(cliBuild.status, 0, cliBuild.stdout + cliBuild.stderr);
  const autoTestRun = spawnSync(process.execPath, ['--test', 'dist/v06_dec/v06_dec.test.ts'], { cwd: root, encoding: 'utf8' });
  assert.equal(autoTestRun.status, 0, autoTestRun.stdout + autoTestRun.stderr);

  const tsMod = await import(pathToFileURL(root + 'dist/v06_dec/v06_dec.ts').href);
  const pyRes = compile(spec, { z3: true, strict: true, emit: true, target: 'py', sourceName: 'v06_dec.alang' });
  assert.equal(pyRes.ok, true, JSON.stringify(pyRes.diagnostics));
  writeFileSync(root + 'dist/v06_dec/v06_dec.py', pyRes.code as string, 'utf8');

  // 經典 IEEE-754 測試：0.1 + 0.2 在定點整數下精確等於 0.30；1.234 應被判為 a:bad_precision
  const checkInputs = [
    { a: 0.1, b: 0.2 },
    { a: 0.1, b: 0.25 },
    { a: 1.234, b: 0.2 },
    { a: true, b: 0.2 },
  ];
  const tsChecks = checkInputs.map((x) => tsMod.check_exact_sum(x));
  assert.deepEqual(tsChecks, [
    { ok: true },
    { ok: false, errors: ['must_equal_point_three'] },
    { ok: false, errors: ['a:bad_precision'] },
    { ok: false, errors: ['a:not_number'] },
  ]);
  const trOk = tsMod.transform_calc_total({ price: 0.1, tax: 0.2 });
  assert.deepEqual(trOk, { ok: true, value: { total: 0.3 } });

  const pyRun = spawnSync('python', [
    '-c',
    'import json, sys; sys.path.insert(0, sys.argv[1]); import v06_dec as d; xs = json.loads(sys.argv[2]); print(json.dumps({"checks": [d.check_exact_sum(x) for x in xs], "tr": d.transform_calc_total({"price": 0.1, "tax": 0.2})}))',
    root + 'dist/v06_dec',
    JSON.stringify(checkInputs),
  ], { encoding: 'utf8' });
  assert.equal(pyRun.status, 0, pyRun.stderr);
  assert.deepEqual(JSON.parse(pyRun.stdout), { checks: tsChecks, tr: trOk });
});

// ---------- 11. v2.2.0 強化：a2a partial-eval 預設淨空與 build HTTP/MCP Stub ----------

test('v2.2.0 強化：CLI partial-eval 預設淨空 known 與 build --emit-http-stub / --emit-mcp-stub 委派', () => {
  const work = mkdtempSync(join(tmpdir(), 'alang-v22-enh-'));
  try {
    const specFile = join(work, 'simple_quote.alang');
    const spec = `(module "simple_quote")
(rule price_floor
  (inputs (secret_cost (int 100 5000)) (offer (int 100 8000)))
  (require (>= offer (+ secret_cost 200)) "below_floor"))
(transform calc_net
  (inputs (amount (int 10 10000)) (fee (int 0 500)))
  (outputs (net (int 10 10500)))
  (emit net (+ amount fee)))`;
    writeFileSync(specFile, spec, 'utf8');

    // 1) a2a partial-eval 預設淨空 known，--keep-known 顯式保留
    const peDefault = spawnSync(
      process.execPath,
      ['src/cli.ts', 'a2a', 'partial-eval', specFile, '--unit', 'price_floor', '--known', '{"secret_cost":1500}'],
      { cwd: root, encoding: 'utf8' },
    );
    assert.equal(peDefault.status, 0, peDefault.stdout + peDefault.stderr);
    const pktDefault = JSON.parse(peDefault.stdout);
    assert.deepEqual(pktDefault.known, {});
    assert.equal(peDefault.stdout.includes('secret_cost'), false);
    assert.equal(peDefault.stdout.includes('1500'), false);
    assert.ok(String(pktDefault.residual_alang).includes('1700'));

    const peKept = spawnSync(
      process.execPath,
      ['src/cli.ts', 'a2a', 'partial-eval', specFile, '--unit', 'price_floor', '--known', '{"secret_cost":1500}', '--keep-known'],
      { cwd: root, encoding: 'utf8' },
    );
    assert.equal(peKept.status, 0, peKept.stdout + peKept.stderr);
    const pktKept = JSON.parse(peKept.stdout);
    assert.deepEqual(pktKept.known, { secret_cost: 1500 });
    assert.notEqual(pktDefault.world_hash, pktKept.world_hash);

    // 2) 不含 v1/v2 marker 的簡單規格搭配 --emit-http-stub / --emit-mcp-stub 必須自動委派 Go 引擎
    const pyOut = join(work, 'simple_quote.py');
    const pyHttp = join(work, 'simple_quote_http_stub.py');
    const pyMcp = join(work, 'simple_quote_mcp_stub.py');
    const bPy = spawnSync(
      process.execPath,
      ['src/cli.ts', 'build', specFile, '--out', pyOut, '--target', 'py', '--z3', '--strict', '--emit-http-stub', pyHttp, '--emit-mcp-stub', pyMcp],
      { cwd: root, encoding: 'utf8' },
    );
    assert.equal(bPy.status, 0, bPy.stdout + bPy.stderr);
    const pyReport = JSON.parse(bPy.stdout);
    assert.equal(pyReport.ok, true);
    assert.ok(pyReport.out_http_stub);
    assert.ok(pyReport.out_mcp_stub);

    const pyVerify = spawnSync(
      'python',
      [
        '-c',
        'import json, sys; sys.path.insert(0, sys.argv[1]); import simple_quote_http_stub as h, simple_quote_mcp_stub as m; st, b = h.dispatch_alang_http("POST", "/transform/calc_net", {"amount": 300, "fee": 50}); r = m.call_mcp_tool("transform_calc_net", {"amount": 300, "fee": 50}); print(json.dumps({"st": st, "b": b, "r": r}))',
        work,
      ],
      { encoding: 'utf8' },
    );
    assert.equal(pyVerify.status, 0, pyVerify.stderr + pyVerify.stdout);
    const pyV = JSON.parse(pyVerify.stdout);
    assert.equal(pyV.st, 200);
    assert.deepEqual(pyV.b, { ok: true, value: { net: 350 } });
    assert.deepEqual(pyV.r, { ok: true, value: { net: 350 } });

    const tsOut = join(work, 'simple_quote.ts');
    const tsHttp = join(work, 'simple_quote.http.ts');
    const tsMcp = join(work, 'simple_quote.mcp.ts');
    const bTs = spawnSync(
      process.execPath,
      ['src/cli.ts', 'build', specFile, '--out', tsOut, '--target', 'ts', '--z3', '--strict', '--emit-http-stub', tsHttp, '--emit-mcp-stub', tsMcp],
      { cwd: root, encoding: 'utf8' },
    );
    assert.equal(bTs.status, 0, bTs.stdout + bTs.stderr);
    const tsReport = JSON.parse(bTs.stdout);
    assert.equal(tsReport.ok, true);
    assert.ok(tsReport.out_http_stub);
    assert.ok(tsReport.out_mcp_stub);
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
});

test('日期與文字：Z3 證明時看的範圍和執行時接受的一致', () => {
  const cases: [string, string, unknown][] = [
    // 只看 2000 到 2099 年的話，這幾條會被說成恆真，也找不到反例
    ['(v date)', '(>= v (date "1950-01-01"))', '1949-12-31'],
    ['(v date)', '(<= v (date "2150-01-01"))', '2150-01-02'],
    ['(v date)', '(>= v (date "0050-06-01"))', '0050-05-31'],
    ['(v (str 1 6))', '(!= v "黑名單客戶甲")', '黑名單客戶甲'],
    // 對照：原本就看得出來的
    ['(v date)', '(>= v (date "2010-01-01"))', '2009-12-31'],
    ['(v (str 1 6))', '(!= v "BADGUY")', 'BADGUY'],
  ];
  for (const [input, cond, refused] of cases) {
    const r = compile(`(rule r (inputs ${input}) (require ${cond} "E"))`, { z3: true });
    assert.deepEqual(r.diagnostics.map((d) => d.code), [], cond);
    assert.deepEqual(r.proofs?.[0]?.require_counterexamples.E, { v: refused }, cond);
  }
  const never = compile('(rule r (inputs (v date)) (require (< v (date "0001-01-01")) "E"))', { z3: true });
  assert.equal(never.ok, false);
  // 這六個字元不是跳脫後的 "a"
  const both = compile('(rule r (inputs (v (str 1 6))) (require (= v "\\\\u{61}") "E1") (require (= v "a") "E2"))', { z3: true });
  assert.ok(codes(both).has('E_RULE_CONTRADICTION'), JSON.stringify(both.diagnostics));
});
