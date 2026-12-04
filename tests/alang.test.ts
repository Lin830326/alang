import assert from 'node:assert/strict';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { test } from 'node:test';
import { compile } from '../src/pipeline.ts';
import { parseProgram } from '../src/parser.ts';

const root = fileURLToPath(new URL('..', import.meta.url));
const example = (name: string): string => readFileSync(new URL('../examples/' + name, import.meta.url), 'utf8');
const codes = (r: { diagnostics: { code: string }[] }): Set<string> => new Set(r.diagnostics.map((d) => d.code));

/** 把範例編成 TS，寫進 dist/ 後用 Node 直接 import 執行。 */
async function buildAndImport(name: string): Promise<any> {
  const result = compile(example(name), { emit: true, sourceName: name });
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
  mkdirSync(root + 'dist', { recursive: true });
  const out = root + 'dist/_test_' + name.replace('.al', '.ts');
  writeFileSync(out, result.ts as string, 'utf8');
  return await import(pathToFileURL(out).href);
}

// ---------- 1. 正例通過 ----------

test('正例：outsourcing_rules.al 通過檢查且 < 200ms', () => {
  const r = compile(example('outsourcing_rules.al'));
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics));
  assert.equal(r.summary.errors, 0);
  assert.ok(r.elapsed_ms < 200, '耗時 ' + r.elapsed_ms + 'ms');
});

test('正例：defects_ai_flow.al 通過檢查且 < 200ms', () => {
  const r = compile(example('defects_ai_flow.al'));
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics));
  assert.equal(r.summary.errors, 0);
  assert.ok(r.elapsed_ms < 200, '耗時 ' + r.elapsed_ms + 'ms');
});

// ---------- 2. 禁止巨集 / 全域狀態 / 隱式轉換 / 違反隔離 ----------

test('反例：巨集、全域狀態、隱式轉換、隔離違規都被精準抓出', () => {
  const r = compile(example('bad_implicit_cast.al'));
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

test('int / str 不寫範圍被拒絕、小數被拒絕', () => {
  const a = compile('(rule r (inputs (x int)) (require (> x 0) "p"))');
  assert.ok(codes(a).has('E_TYPE_RANGE_REQUIRED'));
  const b = compile('(rule r (inputs (x (int 0 10))) (require (> x 1.5) "p"))');
  assert.ok(b.diagnostics.some((d) => d.code === 'E_SYNTAX' && d.message.includes('小數')));
});

// ---------- 3. 規則矛盾 ----------

test('反例：條件矛盾被證明並附衝突循環', () => {
  const r = compile(example('bad_contradiction.al'));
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
  const r = compile(example('outsourcing_rules.al'), { z3: true });
  assert.equal(r.summary.z3, 'ok');
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics));
});

// ---------- 4. 流程安全性 ----------

test('反例：閘門繞過、無窮迴圈、孤兒狀態都被抓出（含反例路徑）', () => {
  const r = compile(example('bad_flow_bypass.al'));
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
  const m = await buildAndImport('outsourcing_rules.al');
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
  const m = await buildAndImport('defects_ai_flow.al');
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
  const good = run('check', 'examples/outsourcing_rules.al');
  assert.equal(good.status, 0, good.stderr);
  assert.equal(JSON.parse(good.stdout).ok, true);

  const bad = run('check', 'examples/bad_flow_bypass.al');
  assert.equal(bad.status, 1);
  const parsed = JSON.parse(bad.stdout);
  assert.equal(parsed.ok, false);
  assert.ok(parsed.diagnostics.some((d: { code: string }) => d.code === 'E_GATE_BYPASS'));
});

// ---------- 7. Milestone 1：transform / Z3 輸出邊界 / 死規則 / 雙主管簽核 / 自動產測 ----------

test('transform：outsourcing_etl.al 通過 Z3 證明且證實輸出邊界與實際轉換正確', async () => {
  const r = compile(example('outsourcing_etl.al'), { z3: true });
  assert.equal(r.ok, true, JSON.stringify(r.diagnostics));
  assert.equal(r.summary.transforms, 1);
  const proof = r.proofs.find((p) => p.unit === 'normalize_outsourcing_row');
  assert.ok(proof);
  assert.ok(proof.witness);
  assert.ok(proof.proven_properties.includes('output_within_bounds:good_qty'));

  const m = await buildAndImport('outsourcing_etl.al');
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
  const r = compile(example('bad_output_overflow.al'), { z3: true });
  assert.equal(r.ok, false);
  const d = r.diagnostics.find((x) => x.code === 'E_OUTPUT_OUT_OF_RANGE');
  assert.ok(d, JSON.stringify(r.diagnostics));
  const cex = d.counterexample as { field: string; allowed_range: number[]; input: { output: number; defect: number } };
  assert.equal(cex.field, 'good_qty');
  assert.deepEqual(cex.allowed_range, [0, 1000000]);
  assert.ok(cex.input.output - cex.input.defect < 0, '反例應該真的讓 good_qty < 0');
});

test('Z3 抓出被吸收的死規則（W_DEAD_REQUIRE）', () => {
  const r = compile(example('bad_dead_require.al'), { z3: true });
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

test('quote_dual_approval.al：雙主管聯合簽核 + rule 強制把關端對端執行', async () => {
  const m = await buildAndImport('quote_dual_approval.al');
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
  const b = run('src/cli.ts', 'build', 'examples/outsourcing_etl.al', '--out', 'dist/_auto_etl.ts', '--z3', '--emit-tests', 'dist/_auto_etl.test.ts');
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
  const tsEtl = await buildAndImport('outsourcing_etl.al');
  const tsQuote = await buildAndImport('quote_dual_approval.al');

  const pyEtlRes = compile(example('outsourcing_etl.al'), { z3: true, emit: true, target: 'py', sourceName: 'outsourcing_etl.al' });
  const pyQuoteRes = compile(example('quote_dual_approval.al'), { z3: true, emit: true, target: 'py', sourceName: 'quote_dual_approval.al' });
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

test('批次 CLI 與 --strict 模式：check / build 資料夾支援 TS 與 Python', () => {
  const run = (...args: string[]) => spawnSync(process.execPath, ['src/cli.ts', ...args], { cwd: root, encoding: 'utf8' });

  const strictFail = run('check', 'examples/bad_dead_require.al', '--z3', '--strict');
  assert.equal(strictFail.status, 1);
  assert.equal(JSON.parse(strictFail.stdout).ok, false);

  const nonStrict = run('check', 'examples/bad_dead_require.al', '--z3');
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
