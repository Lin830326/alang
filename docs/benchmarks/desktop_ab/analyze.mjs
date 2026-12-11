#!/usr/bin/env node
// 匯總兩組（或多組）配對的遙測 JSONL，輸出：配對計分表（含 Wilson 95% CI）、
// 表 A「語言語法／錯誤提示修補清單」與表 B「模組／原語功能缺口清單」。
import { readFileSync, writeFileSync, existsSync } from 'node:fs';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

export function wilson(k, n, z = 1.96) {
  if (n === 0) return { lo: 0, hi: 0, p: 0 };
  const p = k / n;
  const d = 1 + (z * z) / n;
  const c = p + (z * z) / (2 * n);
  const m = z * Math.sqrt((p * (1 - p)) / n + (z * z) / (4 * n * n));
  return { p, lo: Math.max(0, (c - m) / d), hi: Math.min(1, (c + m) / d) };
}

function readJsonl(path) {
  if (!existsSync(path)) return [];
  return readFileSync(path, 'utf8')
    .split(/\r?\n/)
    .filter((l) => l.trim())
    .map((l) => {
      try {
        return JSON.parse(l.replace(/^\uFEFF/, ''));
      } catch {
        return undefined;
      }
    })
    .filter(Boolean);
}

function pct(x) {
  return `${(x * 100).toFixed(1)}%`;
}

function percentile(arr, q) {
  if (arr.length === 0) return 0;
  const s = [...arr].sort((a, b) => a - b);
  return s[Math.min(s.length - 1, Math.floor(q * s.length))];
}

const PARSER_ADVICE = {
  E_SYNTAX: '檢視原始寫法是否為 AI 直覺別名，必要時於 parser 放寬並補 fix_hint',
  E_NO_MUL: '在 guide 與錯誤提示置頂強調 (scale_mul x 分子 分母 round_half_even)',
  E_WORLD_THREAD_DROPPED: '導航卡 OPEN_THREADS 加強提示未結案伏筆必須延續，或提供自動繼承語法糖',
  E_WORLD_CONTINUITY_BROKEN: '導航卡 MUST_KEEP 置頂標示鎖定屬性不可改寫',
  E_WORLD_EPISTEMIC_LEAK: '導航卡 BLIND_TO 與 FORBID_LEAK 對齊並置頂',
  E_WORLD_THREAD_OVERDUE: '導航卡明顯標記 due<=eN 逾期風險',
  E_MEMORY_ILLEGAL_RELAXATION: 'hybrid 喚醒卡明示紅線只可收緊；放寬須人類 CapabilityToken',
  E_CAPABILITY_TOKEN_REQUIRED: '確認 AI 收到的錯誤訊息清楚指向 --cap-token 流程',
};

export function analyze(events, mcpEvents = []) {
  const byPairing = new Map();
  for (const e of events) {
    if (!byPairing.has(e.pairing)) byPairing.set(e.pairing, []);
    byPairing.get(e.pairing).push(e);
  }

  const score = [];
  for (const [pairing, evs] of byPairing) {
    const first = evs.filter((e) => e.attempt === 1);
    const firstPass = first.filter((e) => e.pass).length;
    const keys = new Set(evs.map((e) => `${e.taskId}|${e.trialIndex}|${e.hop}|${e.role}`));
    const finalPass = [...keys].filter((k) => evs.some((e) => `${e.taskId}|${e.trialIndex}|${e.hop}|${e.role}` === k && e.pass)).length;
    const failedFirst = first.filter((e) => !e.pass);
    const healed = failedFirst.filter((e) => evs.some((x) => x.taskId === e.taskId && x.trialIndex === e.trialIndex && x.hop === e.hop && x.role === e.role && x.attempt > 1 && x.pass)).length;
    const escalations = evs.filter((e) => e.orchestratorEscalated).length;
    const orch1 = first.filter((e) => e.role === 'orchestrator');
    const orch1Pass = orch1.filter((e) => e.checkOk).length;
    const gaming = evs.filter((e) => e.workaroundSignals?.stuffedRulesIntoNote || (e.mutationProbe?.negativeLeaked ?? 0) > 0).length;
    const drifts = evs.filter((e) => e.drift && e.pass).length;
    const lat = evs.map((e) => e.elapsedMs).filter((x) => x > 0);
    const wake = evs.map((e) => e.wakeupBytes).filter((x) => x > 0);
    const w1 = wilson(firstPass, first.length);
    score.push({
      pairing,
      attempts: evs.length,
      units: keys.size,
      firstTry: { k: firstPass, n: first.length, ...w1 },
      finalPass: { k: finalPass, n: keys.size },
      orchestratorSpecPass: { k: orch1Pass, n: orch1.length },
      executorSelfHeal: { k: healed, n: failedFirst.length },
      escalations,
      gaming,
      driftsEscaped: drifts,
      avgWake: wake.length ? Math.round(wake.reduce((a, b) => a + b, 0) / wake.length) : 0,
      p50: percentile(lat, 0.5),
      p95: percentile(lat, 0.95),
    });
  }

  // 表 A：錯誤碼頻率
  const codeMap = new Map();
  for (const e of events) {
    const codes = [
      ...e.compilerDiagnostics.map((d) => ({ code: d.code, msg: d.message, hint: d.fixHint })),
      ...(e.evolveViolations ?? []).map((v) => ({ code: v.code, msg: v.message })),
      ...(e.casExpectationMet === true ? [] : (e.casRejectedCodes ?? [])).map((c) => ({ code: c, msg: e.casReceipt?.message })),
    ];
    for (const c of codes) {
      if (!c.code) continue;
      const cur = codeMap.get(c.code) ?? { count: 0, pairings: new Set(), msg: c.msg, hint: c.hint };
      cur.count += 1;
      cur.pairings.add(e.pairing);
      codeMap.set(c.code, cur);
    }
  }
  const tableA = [...codeMap.entries()]
    .map(([code, v]) => ({ code, count: v.count, pairings: [...v.pairings], msg: v.msg, hasHint: Boolean(v.hint), advice: PARSER_ADVICE[code] ?? '檢視代表案例，判斷是文件不足、提示不足或語法需放寬' }))
    .sort((a, b) => b.count - a.count);

  // 表 B：缺口類別
  const gapMap = new Map();
  const bump = (cat, why, pairing) => {
    const cur = gapMap.get(cat) ?? { count: 0, pairings: new Set(), reasons: new Map() };
    cur.count += 1;
    cur.pairings.add(pairing);
    cur.reasons.set(why, (cur.reasons.get(why) ?? 0) + 1);
    gapMap.set(cat, cur);
  };
  for (const e of events) {
    if (e.gapCategory && e.gapCategory !== 'none') bump(e.gapCategory, e.escalationReason ?? e.compilerDiagnostics[0]?.code ?? 'n/a', e.pairing);
    if (e.orchestratorEscalated) bump('orchestrator_escalation', e.escalationReason ?? 'unspecified', e.pairing);
    if (e.l2NegationWarning) bump('semantic_audit_false_positive', '關鍵字稽核誤判否定句（需否定感知／語意比對）', e.pairing);
    if (e.workaroundSignals?.escapedToProseMd) bump('prose_escape', '規則退回純 .md 描述，未建模', e.pairing);
    if ((e.workaroundSignals?.repeatedGuideLookups ?? 0) >= 2) bump('guide_insufficient', `連續查 alang_guide ${e.workaroundSignals.repeatedGuideLookups} 次`, e.pairing);
  }
  for (const m of mcpEvents) {
    if (m.isError) bump('mcp_ergonomics', `${m.tool}${m.op ? ':' + m.op : ''} 出錯：${(m.errorSnippet ?? '').slice(0, 60)}`, m.pairing);
    if ((m.repeatedGuideLookups ?? 0) >= 3) bump('guide_insufficient', `同一 session 查 guide ${m.repeatedGuideLookups} 次`, m.pairing);
  }
  const tableB = [...gapMap.entries()]
    .map(([category, v]) => ({ category, count: v.count, pairings: [...v.pairings], topReason: [...v.reasons.entries()].sort((a, b) => b[1] - a[1])[0]?.[0] }))
    .sort((a, b) => b.count - a.count);

  return { score, tableA, tableB };
}

export function renderReport({ score, tableA, tableB }) {
  const L = [];
  L.push('# AI Desktop 雙模型盲測對照報告\n');
  L.push('## 一、配對計分表\n');
  L.push('| 配對 | 一次通過率 (Wilson 95% CI) | 最終通過 | Orchestrator 首次規格通過 | Executor 自癒率 | 叫醒 Orchestrator | 規格作弊 | 漏放漂移 | 平均喚醒體積 | P50 / P95 (ms) |');
  L.push('|---|---|---|---|---|---|---|---|---|---|');
  for (const s of score) {
    L.push(`| ${s.pairing} | ${s.firstTry.k}/${s.firstTry.n} = ${pct(s.firstTry.p)} (${pct(s.firstTry.lo)}~${pct(s.firstTry.hi)}) | ${s.finalPass.k}/${s.finalPass.n} | ${s.orchestratorSpecPass.k}/${s.orchestratorSpecPass.n} | ${s.executorSelfHeal.k}/${s.executorSelfHeal.n} | ${s.escalations} | ${s.gaming} | ${s.driftsEscaped} | ${s.avgWake} B | ${s.p50} / ${s.p95} |`);
  }
  L.push('\n## 二、表 A：語言語法／錯誤提示修補清單（依出現次數）\n');
  if (tableA.length === 0) L.push('（無編譯或演化錯誤紀錄）');
  else {
    L.push('| 排名 | 錯誤碼 | 次數 | 出現於 | 有 fix_hint | 建議修補 |');
    L.push('|---|---|---|---|---|---|');
    tableA.slice(0, 15).forEach((r, i) => L.push(`| ${i + 1} | \`${r.code}\` | ${r.count} | ${r.pairings.join(', ')} | ${r.hasHint ? '是' : '否'} | ${r.advice} |`));
  }
  L.push('\n## 三、表 B：模組／原語功能缺口清單\n');
  if (tableB.length === 0) L.push('（無缺口訊號）');
  else {
    L.push('| 排名 | 缺口類別 | 次數 | 出現於 | 最常見原因 |');
    L.push('|---|---|---|---|---|');
    tableB.slice(0, 15).forEach((r, i) => L.push(`| ${i + 1} | \`${r.category}\` | ${r.count} | ${r.pairings.join(', ')} | ${r.topReason ?? ''} |`));
  }
  L.push('\n> 解讀原則：同一類摩擦需在 ≥2 組配對或 ≥15% 試驗重複出現，才建議改語言；單次偶發視為抽樣噪音。');
  return L.join('\n');
}

function argVal(flag) {
  const i = process.argv.indexOf(flag);
  return i >= 0 ? process.argv[i + 1] : undefined;
}

const isMain = process.argv[1] && resolve(process.argv[1]) === resolve(fileURLToPath(import.meta.url));
if (isMain) {
  const logs = (argVal('--logs') ?? '').split(',').filter(Boolean);
  const mcpLogs = (argVal('--mcp-logs') ?? '').split(',').filter(Boolean);
  if (logs.length === 0) {
    console.error('用法：node analyze.mjs --logs logs/a.jsonl,logs/b.jsonl [--mcp-logs logs/mcp_a.jsonl,logs/mcp_b.jsonl] [--out report.md]');
    process.exit(2);
  }
  const events = logs.flatMap((p) => readJsonl(resolve(p)));
  const mcp = mcpLogs.flatMap((p) => readJsonl(resolve(p)));
  const md = renderReport(analyze(events, mcp));
  const out = argVal('--out');
  if (out) writeFileSync(resolve(out), md, 'utf8');
  console.log(md);
}
