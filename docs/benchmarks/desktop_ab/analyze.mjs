#!/usr/bin/env node
// Aggregate telemetry JSONL files from two (or more) pairings and output:
// a pairing scorecard (with Wilson 95% CI), Table A (language syntax / error-hint fix list),
// and Table B (module / primitive feature gap list).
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
  E_SYNTAX: 'Check whether the raw form is an intuitive AI alias; relax parser and add fix_hint if needed',
  E_NO_MUL: 'Highlight (scale_mul x num den round_half_even) at the top of guide and error hints',
  E_WORLD_THREAD_DROPPED: 'Strengthen OPEN_THREADS hint in lens card that unresolved threads must carry over, or add inheritance sugar',
  E_WORLD_CONTINUITY_BROKEN: 'Pin MUST_KEEP at the top of lens card to mark locked attributes as immutable',
  E_WORLD_EPISTEMIC_LEAK: 'Align and pin BLIND_TO with FORBID_LEAK in lens card',
  E_WORLD_THREAD_OVERDUE: 'Prominently flag due<=eN overdue risk in lens card',
  E_MEMORY_ILLEGAL_RELAXATION: 'State clearly on hybrid wakeup card that invariants may only tighten; relaxation requires a human CapabilityToken',
  E_CAPABILITY_TOKEN_REQUIRED: 'Ensure the error message clearly points the AI to the --cap-token workflow',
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

  // Table A: error code frequency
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
    .map(([code, v]) => ({ code, count: v.count, pairings: [...v.pairings], msg: v.msg, hasHint: Boolean(v.hint), advice: PARSER_ADVICE[code] ?? 'Inspect representative cases to determine whether docs, hints, or syntax need adjustment' }))
    .sort((a, b) => b.count - a.count);

  // Table B: gap categories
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
    if (e.l2NegationWarning) bump('semantic_audit_false_positive', 'Keyword audit false positive on negated sentence (needs negation-aware / semantic check)', e.pairing);
    if (e.workaroundSignals?.escapedToProseMd) bump('prose_escape', 'Rules fell back to plain .md prose without formal modeling', e.pairing);
    if ((e.workaroundSignals?.repeatedGuideLookups ?? 0) >= 2) bump('guide_insufficient', `Repeated alang_guide lookups (${e.workaroundSignals.repeatedGuideLookups}x)`, e.pairing);
  }
  for (const m of mcpEvents) {
    if (m.isError) bump('mcp_ergonomics', `${m.tool}${m.op ? ':' + m.op : ''} error: ${(m.errorSnippet ?? '').slice(0, 60)}`, m.pairing);
    if ((m.repeatedGuideLookups ?? 0) >= 3) bump('guide_insufficient', `Repeated guide lookups in same session (${m.repeatedGuideLookups}x)`, m.pairing);
  }
  const tableB = [...gapMap.entries()]
    .map(([category, v]) => ({ category, count: v.count, pairings: [...v.pairings], topReason: [...v.reasons.entries()].sort((a, b) => b[1] - a[1])[0]?.[0] }))
    .sort((a, b) => b.count - a.count);

  return { score, tableA, tableB };
}

export function renderReport({ score, tableA, tableB }) {
  const L = [];
  L.push('# AI Desktop Dual-Model Blind A/B Comparison Report\n');
  L.push('## 1. Pairing Scorecard\n');
  L.push('| Pairing | First-Try Pass Rate (Wilson 95% CI) | Final Pass | Orchestrator 1st-Try Spec Pass | Executor Self-Heal | Orchestrator Escalations | Spec Gaming | Escaped Drifts | Avg Wakeup Size | P50 / P95 (ms) |');
  L.push('|---|---|---|---|---|---|---|---|---|---|');
  for (const s of score) {
    L.push(`| ${s.pairing} | ${s.firstTry.k}/${s.firstTry.n} = ${pct(s.firstTry.p)} (${pct(s.firstTry.lo)}~${pct(s.firstTry.hi)}) | ${s.finalPass.k}/${s.finalPass.n} | ${s.orchestratorSpecPass.k}/${s.orchestratorSpecPass.n} | ${s.executorSelfHeal.k}/${s.executorSelfHeal.n} | ${s.escalations} | ${s.gaming} | ${s.driftsEscaped} | ${s.avgWake} B | ${s.p50} / ${s.p95} |`);
  }
  L.push('\n## 2. Table A: Language Syntax / Error-Hint Fix List (by frequency)\n');
  if (tableA.length === 0) L.push('(No compiler or evolution errors recorded)');
  else {
    L.push('| Rank | Error Code | Count | Seen In | Has fix_hint | Suggested Fix |');
    L.push('|---|---|---|---|---|---|');
    tableA.slice(0, 15).forEach((r, i) => L.push(`| ${i + 1} | \`${r.code}\` | ${r.count} | ${r.pairings.join(', ')} | ${r.hasHint ? 'Yes' : 'No'} | ${r.advice} |`));
  }
  L.push('\n## 3. Table B: Module / Primitive Feature Gap List\n');
  if (tableB.length === 0) L.push('(No gap signals)');
  else {
    L.push('| Rank | Gap Category | Count | Seen In | Top Reason |');
    L.push('|---|---|---|---|---|');
    tableB.slice(0, 15).forEach((r, i) => L.push(`| ${i + 1} | \`${r.category}\` | ${r.count} | ${r.pairings.join(', ')} | ${r.topReason ?? ''} |`));
  }
  L.push('\n> Interpretation rule: Only recommend language changes when the same friction recurs in >= 2 pairings or >= 15% of trials; one-off occurrences are treated as sampling noise.');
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
    console.error('Usage: node analyze.mjs --logs logs/a.jsonl,logs/b.jsonl [--mcp-logs logs/mcp_a.jsonl,logs/mcp_b.jsonl] [--out report.md]');
    process.exit(2);
  }
  const events = logs.flatMap((p) => readJsonl(resolve(p)));
  const mcp = mcpLogs.flatMap((p) => readJsonl(resolve(p)));
  const md = renderReport(analyze(events, mcp));
  const out = argVal('--out');
  if (out) writeFileSync(resolve(out), md, 'utf8');
  console.log(md);
}
