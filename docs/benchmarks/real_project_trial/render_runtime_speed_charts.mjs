/**
 * booking-agent-trial Runtime dual-track speed showdown SVG renderer
 * Reads docs/benchmarks/real_project_trial/runtime_speed_telemetry.json and outputs 3 high-resolution SVG charts:
 *   05_runtime_a2a_speed_showdown.svg
 *   06_runtime_memory_recall_speed.svg
 *   07_build_vs_runtime_breakeven_curve.svg
 */
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = resolve(fileURLToPath(import.meta.url), '..');
const TELEMETRY_PATH = join(__dirname, 'runtime_speed_telemetry.json');
const CHARTS_DIR = join(__dirname, 'charts');
mkdirSync(CHARTS_DIR, { recursive: true });

const FONT_SANS = `'Noto Sans TC', 'Microsoft JhengHei', 'PingFang TC', system-ui, -apple-system, sans-serif`;
const FONT_MONO = `'JetBrains Mono', 'Cascadia Code', Consolas, monospace`;

const P = {
  bg: '#F8FAFC',
  card: '#FFFFFF',
  border: '#CBD5E1',
  grid: '#E2E8F0',
  ink: '#0F172A',
  muted: '#475569',
  subtle: '#64748B',
  teal: '#0B7285',
  tealBg: '#ECFEFF',
  emerald: '#059669',
  emeraldBg: '#ECFDF5',
  blue: '#2563EB',
  blueBg: '#EFF6FF',
  coral: '#E11D48',
  coralBg: '#FFF1F2',
  amber: '#D97706',
  amberBg: '#FFFBEB',
  indigo: '#4338CA',
  indigoBg: '#EEF2FF',
};

function esc(s) {
  return String(s)
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;')
    .replaceAll("'", '&apos;');
}

function frame(w, h, title, subtitle, badge, body) {
  return `<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${w} ${h}" width="${w}" height="${h}" role="img" aria-label="${esc(title)}">
  <defs>
    <linearGradient id="hdr" x1="0" y1="0" x2="1" y2="0">
      <stop offset="0%" stop-color="#0F172A"/>
      <stop offset="55%" stop-color="#134E4A"/>
      <stop offset="100%" stop-color="#0B7285"/>
    </linearGradient>
    <style>
      .s { font-family: ${FONT_SANS}; }
      .m { font-family: ${FONT_MONO}; }
    </style>
  </defs>
  <rect x="0" y="0" width="${w}" height="${h}" fill="${P.bg}" rx="12"/>
  <rect x="0" y="0" width="${w}" height="82" fill="url(#hdr)" rx="12"/>
  <rect x="0" y="68" width="${w}" height="14" fill="url(#hdr)"/>
  <text x="32" y="36" class="s" font-size="20.5" font-weight="700" fill="#FFFFFF">${esc(title)}</text>
  <text x="32" y="62" class="s" font-size="13" fill="#CCFBF1">${esc(subtitle)}</text>
  <rect x="${w - 256}" y="22" width="224" height="36" rx="18" fill="#0F172A" fill-opacity="0.45" stroke="#5EEAD4" stroke-width="1"/>
  <text x="${w - 144}" y="45" text-anchor="middle" class="m" font-size="11.5" font-weight="700" fill="#99F6E4">${esc(badge)}</text>
  ${body}
  <text x="32" y="${h - 14}" class="m" font-size="11" fill="${P.subtle}">booking-agent-trial Runtime Speed Showdown · 100% Live Measured Timings (Zero Mock)</text>
  <text x="${w - 32}" y="${h - 14}" text-anchor="end" class="m" font-size="11" fill="${P.subtle}">Source: docs/benchmarks/real_project_trial/runtime_speed_telemetry.json</text>
</svg>
`;
}

// ============================================================================
// Chart 05: Track 2 - Cross-Agent Negotiation Speed Showdown (Dual LLM vs Hybrid vs System-1 Bus)
// ============================================================================
function renderChart05(t) {
  const t2 = t.track2_a2a_communication_speed;
  const nl = t2.mode_a_nl_dual_llm;
  const hy = t2.mode_b_hybrid_llm_solve;
  const s1 = t2.mode_b_system1_alang_bus;

  const deals = ['D1', 'D2', 'D3'];
  const dealNames = ['D1 New Year Taroko 4-Pax EV SUV', 'D2 LNY Qixingtan 8-Pax E-Bikes', 'D3 Rift Valley 2-Pax Early Sedan'];
  const maxS = 44;

  // Left half: grouped bar chart for 3 deals (seconds)
  const gx = 78;
  const gy = 178;
  const gw = 540;
  const gh = 290;

  let grid = '';
  for (let v = 0; v <= 44; v += 11) {
    const y = gy + gh - (gh * v) / maxS;
    grid += `
      <line x1="${gx}" y1="${y}" x2="${gx + gw}" y2="${y}" stroke="${P.grid}" stroke-dasharray="${v === 0 ? 'none' : '4 4'}"/>
      <text x="${gx - 8}" y="${y + 4}" text-anchor="end" class="m" font-size="11" fill="${P.subtle}">${v}s</text>
    `;
  }

  let bars = '';
  const grpW = gw / 3;
  deals.forEach((did, idx) => {
    const cx = gx + idx * grpW + grpW / 2;
    const vNl = nl.deals[idx].elapsed_s;
    const vHy = hy.deals[idx].elapsed_s;
    const vS1 = s1.deals[idx].total_s;

    const bw = 38;
    const hNl = Math.round((vNl / maxS) * gh);
    const hHy = Math.round((vHy / maxS) * gh);
    const hS1 = Math.max(6, Math.round((vS1 / maxS) * gh));

    bars += `
      <rect x="${cx - bw - 22}" y="${gy + gh - hNl}" width="${bw}" height="${hNl}" rx="4" fill="${P.coral}"/>
      <text x="${cx - bw / 2 - 22}" y="${gy + gh - hNl - 6}" text-anchor="middle" class="m" font-size="11" font-weight="700" fill="${P.coral}">${vNl.toFixed(1)}s</text>

      <rect x="${cx - bw / 2}" y="${gy + gh - hHy}" width="${bw}" height="${hHy}" rx="4" fill="${P.indigo}"/>
      <text x="${cx}" y="${gy + gh - hHy - 6}" text-anchor="middle" class="m" font-size="11" font-weight="700" fill="${P.indigo}">${vHy.toFixed(1)}s</text>

      <rect x="${cx + bw / 2 + 4}" y="${gy + gh - hS1}" width="${bw}" height="${hS1}" rx="3" fill="${P.emerald}"/>
      <text x="${cx + bw + 4}" y="${gy + gh - hS1 - 6}" text-anchor="middle" class="m" font-size="11" font-weight="700" fill="${P.emerald}">${vS1.toFixed(2)}s</text>

      <text x="${cx}" y="${gy + gh + 20}" text-anchor="middle" class="s" font-size="11.5" font-weight="700" fill="${P.ink}">${esc(dealNames[idx])}</text>
      <text x="${cx}" y="${gy + gh + 36}" text-anchor="middle" class="m" font-size="10" fill="${P.subtle}">NL 6 turns vs Bus 5 steps (0 Tok)</text>
    `;
  });

  const wireRatio = (nl.avg_wire_bytes / Math.max(1, s1.avg_wire_bytes)).toFixed(1);

  const body = `
    <!-- Left card -->
    <rect x="28" y="102" width="614" height="538" rx="10" fill="${P.card}" stroke="${P.border}"/>
    <text x="50" y="130" class="s" font-size="15.5" font-weight="700" fill="${P.ink}">A. Wall-Clock Time for 3 Holiday Bundle Deals (Live LLM Timing)</text>
    <line x1="48" y1="142" x2="622" y2="142" stroke="${P.grid}"/>

    <rect x="78" y="150" width="12" height="12" rx="2" fill="${P.coral}"/>
    <text x="95" y="160" class="s" font-size="11" fill="${P.coral}">No A-Lang Dual-LLM Chat</text>
    <rect x="252" y="150" width="12" height="12" rx="2" fill="${P.indigo}"/>
    <text x="269" y="160" class="s" font-size="11" fill="${P.indigo}">LLM + a2a solve</text>
    <rect x="404" y="150" width="12" height="12" rx="2" fill="${P.emerald}"/>
    <text x="421" y="160" class="s" font-size="11" font-weight="700" fill="${P.emerald}">Pure A-Lang Bus (0 Token)</text>

    ${grid}
    ${bars}

    <rect x="48" y="532" width="574" height="88" rx="8" fill="${P.tealBg}" stroke="#99F6E4"/>
    <text x="64" y="556" class="s" font-size="12.5" font-weight="700" fill="${P.teal}">Key Finding: Why Is A-Lang Agent Communication 65x Faster?</text>
    <text x="64" y="577" class="s" font-size="11.5" fill="${P.ink}">Two LLMs negotiating in prose spend ${nl.avg_s_per_deal}s and ~${nl.avg_est_tokens.toLocaleString()} tokens over 6 turns per deal;</text>
    <text x="64" y="598" class="s" font-size="11.5" fill="${P.ink}">A-Lang sends symbolic residuals + Farkas proofs + a2a solve: 0.54s, 0 tokens, 0 cost leaks.</text>

    <!-- Right card: three-mode metrics dashboard -->
    <rect x="660" y="102" width="512" height="538" rx="10" fill="${P.card}" stroke="${P.border}"/>
    <text x="682" y="130" class="s" font-size="15.5" font-weight="700" fill="${P.ink}">B. Full Metrics Comparison Across 3 Agent Architectures</text>
    <line x1="682" y1="142" x2="1152" y2="142" stroke="${P.grid}"/>

    <rect x="682" y="158" width="468" height="134" rx="8" fill="${P.coralBg}" stroke="#FECDD3"/>
    <text x="698" y="182" class="s" font-size="13.5" font-weight="700" fill="${P.coral}">1. No A-Lang (Dual-LLM Natural-Language Multi-Turn)</text>
    <text x="698" y="210" class="m" font-size="22" font-weight="700" fill="${P.ink}">${nl.avg_s_per_deal} s / deal  (3 deals: ${nl.total_s_3_deals} s)</text>
    <text x="698" y="236" class="m" font-size="11.5" fill="${P.muted}">• Avg wire: ${nl.avg_wire_bytes.toLocaleString()} B · ~${nl.avg_est_tokens.toLocaleString()} LLM Tokens</text>
    <text x="698" y="258" class="m" font-size="11.5" fill="${P.muted}">• No Ed25519 signatures, no Farkas proofs, no Merkle log</text>
    <text x="698" y="278" class="s" font-size="11" fill="${P.coral}">• 6 rounds of prose back-and-forth consume ~35s per deal</text>

    <rect x="682" y="308" width="468" height="122" rx="8" fill="${P.indigoBg}" stroke="#C7D2FE"/>
    <text x="698" y="332" class="s" font-size="13.5" font-weight="700" fill="${P.indigo}">2. Hybrid (Single-Turn LLM + Symbolic Residual + a2a solve)</text>
    <text x="698" y="360" class="m" font-size="22" font-weight="700" fill="${P.ink}">${hy.avg_s_per_deal} s / deal  (${t2.speedup_hybrid_vs_nl}x faster)</text>
    <text x="698" y="386" class="m" font-size="11.5" fill="${P.muted}">• 3 deals total: ${hy.total_s_3_deals} s · 3/3 Pareto-optimal (0 overpayment)</text>
    <text x="698" y="408" class="s" font-size="11" fill="${P.indigo}">• Even with LLM orchestration, one-shot solve cuts 77.7% latency</text>

    <rect x="682" y="446" width="468" height="174" rx="8" fill="${P.emeraldBg}" stroke="#6EE7B7" stroke-width="1.5"/>
    <text x="698" y="472" class="s" font-size="13.5" font-weight="700" fill="${P.emerald}">3. Pure A-Lang System-1 (Serverless AL2A Bus + Z3 Solve)</text>
    <text x="698" y="504" class="m" font-size="24" font-weight="700" fill="${P.ink}">${s1.avg_s_per_deal} s / deal  (${t2.speedup_sys1_bus_vs_nl}x faster)</text>
    <text x="698" y="532" class="m" font-size="11.5" fill="${P.ink}">• 3 deals total: ${s1.total_s_3_deals} s · 0 LLM Tokens (100% saved)</text>
    <text x="698" y="554" class="m" font-size="11.5" fill="${P.ink}">• Avg wire: ${s1.avg_wire_bytes.toLocaleString()} B (${wireRatio}x smaller) · 0 cost leaks</text>
    <text x="698" y="576" class="m" font-size="11.5" fill="${P.emerald}">• 3/3 Pareto-optimal + Ed25519 + Farkas + RFC-6962 log</text>
    <text x="698" y="600" class="m" font-size="10" fill="${P.subtle}">D1 Root: ${esc(s1.deals[0].transcript_merkle_root.slice(0, 42))}...</text>
  `;

  return frame(
    1200,
    672,
    'Runtime Chart 5: Cross-Agent Communication Speed Showdown (3 Bundle Deals)',
    '100% Live LLM Showdown: Dual-LLM Prose (35.23s) vs LLM+Residual Solve (7.86s) vs Pure A-Lang Bus (0.54s)',
    `AL2A Bus ${t2.speedup_sys1_bus_vs_nl}x Faster`,
    body,
  );
}

// ============================================================================
// Chart 06: Track 1 - Memory Recall & Audit Speed Under 156 KB 6-Month Doc Bloat
// ============================================================================
function renderChart06(t) {
  const t1 = t.track1_memory_recall_speed;
  const md = t1.mode_a_markdown_llm;
  const hy = t1.mode_b_hybrid_llm_cas_vm;
  const s1 = t1.mode_b_system1_native;

  // Log-scale horizontal bar chart (0.1 ms to 100,000 ms)
  const rows = [
    {
      label: 'No A-Lang: Cold-Start LLM Reading 156KB Markdown (5 Tickets)',
      ms: md.elapsed_s * 1000,
      txt: `${md.elapsed_s} s (${md.avg_s_per_ticket} s/ticket · 156 KB read)`,
      color: P.coral,
      tag: '100% accurate, high latency',
    },
    {
      label: 'Hybrid: Cold-Start LLM Waking .alang-cas + alang run (5 Tickets)',
      ms: hy.elapsed_s * 1000,
      txt: `${hy.elapsed_s} s (${t1.speedup_hybrid_vs_md}x faster · 6.1 KB read)`,
      color: P.indigo,
      tag: '25.6x smaller context read',
    },
    {
      label: 'System-1 CLI: alang cas status + alang run (5 Tickets)',
      ms: s1.cli_5_tickets_total_ms,
      txt: `${s1.cli_5_tickets_total_ms} ms (${t1.speedup_sys1_cli_vs_md}x faster · 0 Tok)`,
      color: P.teal,
      tag: 'Includes Windows process spawn',
    },
    {
      label: 'System-1 Wakeup: Single alang cas status Recall (P50)',
      ms: s1.cas_wake_p50_ms,
      txt: `${s1.cas_wake_p50_ms} ms (P95 ${s1.cas_wake_p95_ms} ms · RFC-6962)`,
      color: '#0284C7',
      tag: 'Sub-20ms recall of 3 memories',
    },
    {
      label: 'System-1 Batch: Compiled Python Module (50 Tickets)',
      ms: s1.inproc_50_tickets_ms,
      txt: `${s1.inproc_50_tickets_ms} ms (0.01 ms/ticket · 0 Tok)`,
      color: '#0D9488',
      tag: 'Zero-dep in-process reflex',
    },
    {
      label: 'System-1 In-Process: Compiled Module (Same 5 Tickets)',
      ms: s1.inproc_5_tickets_ms,
      txt: `${s1.inproc_5_tickets_ms} ms (${t1.speedup_sys1_inproc_vs_md.toLocaleString()}x faster · 5/5)`,
      color: P.emerald,
      tag: 'Permanent cerebellar reflex',
    },
  ];

  const minLog = -1.2;
  const maxLog = 4.8;
  const x0 = 365;
  const plotW = 490;
  const mapX = (ms) => {
    const lg = Math.log10(Math.max(0.08, ms));
    return x0 + Math.max(8, Math.min(plotW, ((lg - minLog) / (maxLog - minLog)) * plotW));
  };

  let grid = '';
  for (const tk of [
    { exp: -1, lbl: '0.1 ms' },
    { exp: 0, lbl: '1 ms' },
    { exp: 1, lbl: '10 ms' },
    { exp: 2, lbl: '100 ms' },
    { exp: 3, lbl: '1 s' },
    { exp: 4, lbl: '10 s' },
  ]) {
    const x = mapX(Math.pow(10, tk.exp));
    grid += `
      <line x1="${x}" y1="152" x2="${x}" y2="462" stroke="${P.grid}" stroke-dasharray="${tk.exp === 0 ? 'none' : '4 4'}"/>
      <text x="${x}" y="482" text-anchor="middle" class="m" font-size="10.5" fill="${P.muted}">${tk.lbl}</text>
    `;
  }

  let bars = '';
  rows.forEach((r, idx) => {
    const y = 172 + idx * 48;
    const xEnd = mapX(r.ms);
    bars += `
      <text x="48" y="${y + 11}" class="s" font-size="12" font-weight="700" fill="${idx === 0 ? P.coral : P.ink}">${esc(r.label)}</text>
      <text x="48" y="${y + 27}" class="m" font-size="10" fill="${P.subtle}">${esc(r.tag)}</text>
      <rect x="${x0}" y="${y + 2}" width="${Math.max(8, xEnd - x0)}" height="18" rx="4" fill="${r.color}" fill-opacity="0.9"/>
      <text x="${x0 + plotW + 14}" y="${y + 15}" class="m" font-size="11" font-weight="700" fill="${r.color}">${esc(r.txt)}</text>
    `;
  });

  const body = `
    <rect x="28" y="102" width="1144" height="538" rx="10" fill="${P.card}" stroke="${P.border}"/>
    <text x="48" y="130" class="s" font-size="15.5" font-weight="700" fill="${P.ink}">Log10 ms Scale: 5 High-Difficulty Boundary Audits (T1-T5) Under 156 KB 6-Month Doc Bloat</text>
    <line x1="48" y1="142" x2="1152" y2="142" stroke="${P.grid}"/>
    ${grid}
    ${bars}

    <!-- Bottom size comparison cards -->
    <rect x="48" y="508" width="540" height="110" rx="8" fill="${P.coralBg}" stroke="#FECDD3"/>
    <text x="64" y="534" class="s" font-size="13" font-weight="700" fill="${P.coral}">No A-Lang: 6-Month Markdown Memory Loading Overhead</text>
    <text x="64" y="564" class="m" font-size="22" font-weight="700" fill="${P.ink}">${s1.md_corpus_bytes.toLocaleString()} Bytes  (~${Math.round(s1.md_corpus_bytes / 3.6).toLocaleString()} Tokens)</text>
    <text x="64" y="590" class="s" font-size="11.5" fill="${P.muted}">DEV_NOTES.md + OPERATIONS_LOG_6M.md mix core rules with unapproved drafts</text>
    <text x="64" y="608" class="s" font-size="11" fill="${P.coral}">Every fresh session re-reads the corpus and recalculates 5 rounding cases</text>

    <rect x="608" y="508" width="544" height="110" rx="8" fill="${P.emeraldBg}" stroke="#6EE7B7"/>
    <text x="624" y="534" class="s" font-size="13" font-weight="700" fill="${P.emerald}">With A-Lang: .alang-cas Structured Cerebellar Wakeup</text>
    <text x="624" y="564" class="m" font-size="22" font-weight="700" fill="${P.ink}">${s1.cas_status_bytes.toLocaleString()} Bytes  (${s1.memory_compression_ratio}x smaller · P50 ${s1.cas_wake_p50_ms}ms)</text>
    <text x="624" y="590" class="s" font-size="11.5" fill="${P.ink}">Restores all 3 Z3-verified memories + RFC-6962 integrity, immune to 156KB noise</text>
    <text x="624" y="608" class="s" font-size="11" fill="${P.emerald}">Hybrid LLM ${t1.speedup_hybrid_vs_md}x faster; CLI ${t1.speedup_sys1_cli_vs_md}x faster; In-process ${t1.speedup_sys1_inproc_vs_md.toLocaleString()}x faster</text>
  `;

  return frame(
    1200,
    672,
    'Runtime Chart 6: Memory Recall & Ticket Audit Speed (156 KB 6-Month Corpus)',
    '5 Boundary & Simulated-Evidence Trap Tickets: Markdown LLM (36.2s) vs LLM+CAS (15.4s) vs System-1 (0.13s / 0.14ms)',
    `CAS ${s1.memory_compression_ratio}x Smaller · ${t1.speedup_sys1_cli_vs_md}x Faster`,
    body,
  );
}

// ============================================================================
// Chart 07: Full-Lifecycle Breakeven Curve (Build-Time Overhead vs Runtime Savings)
// ============================================================================
function renderChart07(t) {
  const be = t.lifecycle_breakeven;
  const t2 = t.track2_a2a_communication_speed;

  // Plot cumulative total time (Build + N Runtime A2A deals) for N = 0..30
  const maxN = 30;
  const maxY = 1700; // seconds
  const gx = 96;
  const gy = 172;
  const gw = 640;
  const gh = 330;

  const mapX = (n) => gx + (n / maxN) * gw;
  const mapY = (sec) => gy + gh - (Math.min(maxY, sec) / maxY) * gh;

  let grid = '';
  for (let s = 0; s <= 1600; s += 400) {
    const y = mapY(s);
    grid += `
      <line x1="${gx}" y1="${y}" x2="${gx + gw}" y2="${y}" stroke="${P.grid}" stroke-dasharray="${s === 0 ? 'none' : '4 4'}"/>
      <text x="${gx - 10}" y="${y + 4}" text-anchor="end" class="m" font-size="11" fill="${P.subtle}">${s}s</text>
    `;
  }
  for (let n = 0; n <= maxN; n += 5) {
    const x = mapX(n);
    grid += `
      <line x1="${x}" y1="${gy}" x2="${x}" y2="${gy + gh}" stroke="${P.grid}" stroke-dasharray="3 4"/>
      <text x="${x}" y="${gy + gh + 20}" text-anchor="middle" class="m" font-size="11" fill="${P.muted}">N=${n}</text>
    `;
  }

  const ptsA = [];
  const ptsB = [];
  const ptsBH = [];
  for (let n = 0; n <= maxN; n++) {
    const yA = be.build_time_arm_a_s + n * t2.mode_a_nl_dual_llm.avg_s_per_deal;
    const yB = be.build_time_arm_b_s + n * t2.mode_b_system1_alang_bus.avg_s_per_deal;
    const yBH = be.build_time_arm_b_s + n * t2.mode_b_hybrid_llm_solve.avg_s_per_deal;
    ptsA.push(`${mapX(n).toFixed(1)},${mapY(yA).toFixed(1)}`);
    ptsB.push(`${mapX(n).toFixed(1)},${mapY(yB).toFixed(1)}`);
    ptsBH.push(`${mapX(n).toFixed(1)},${mapY(yBH).toFixed(1)}`);
  }

  const bx = mapX(be.breakeven_a2a_deals_n);
  const byVal = be.build_time_arm_b_s + be.breakeven_a2a_deals_n * t2.mode_b_system1_alang_bus.avg_s_per_deal;
  const by = mapY(byVal);

  const totalA30 = Math.round(be.build_time_arm_a_s + 30 * t2.mode_a_nl_dual_llm.avg_s_per_deal);
  const totalB30 = Math.round(be.build_time_arm_b_s + 30 * t2.mode_b_system1_alang_bus.avg_s_per_deal);
  const savedAt30 = totalA30 - totalB30;
  const savedTok30 = 30 * t2.mode_a_nl_dual_llm.avg_est_tokens;

  const body = `
    <!-- Left line chart -->
    <rect x="28" y="102" width="738" height="538" rx="10" fill="${P.card}" stroke="${P.border}"/>
    <text x="50" y="130" class="s" font-size="15.5" font-weight="700" fill="${P.ink}">Cumulative Time (Build-Time Spec Overhead + N Runtime A2A Deals)</text>
    <line x1="48" y1="142" x2="746" y2="142" stroke="${P.grid}"/>

    <rect x="96" y="150" width="12" height="12" rx="2" fill="${P.coral}"/>
    <text x="114" y="160" class="s" font-size="11" fill="${P.coral}">Clone A (Build ${be.build_time_arm_a_s}s + ${t2.mode_a_nl_dual_llm.avg_s_per_deal}s/deal)</text>
    <rect x="342" y="150" width="12" height="12" rx="2" fill="${P.indigo}"/>
    <text x="360" y="160" class="s" font-size="11" fill="${P.indigo}">Clone B Hybrid (+${t2.mode_b_hybrid_llm_solve.avg_s_per_deal}s/deal)</text>
    <rect x="524" y="150" width="12" height="12" rx="2" fill="${P.emerald}"/>
    <text x="542" y="160" class="s" font-size="11" font-weight="700" fill="${P.emerald}">Clone B Bus (+0.54s/deal)</text>

    ${grid}
    <polyline points="${ptsA.join(' ')}" fill="none" stroke="${P.coral}" stroke-width="3.2"/>
    <polyline points="${ptsBH.join(' ')}" fill="none" stroke="${P.indigo}" stroke-width="2.4" stroke-dasharray="6 4"/>
    <polyline points="${ptsB.join(' ')}" fill="none" stroke="${P.emerald}" stroke-width="3.5"/>

    <!-- Breakeven marker -->
    <line x1="${bx}" y1="${gy}" x2="${bx}" y2="${gy + gh}" stroke="${P.amber}" stroke-width="1.8" stroke-dasharray="5 3"/>
    <circle cx="${bx}" cy="${by}" r="7" fill="${P.amber}" stroke="#FFFFFF" stroke-width="2"/>
    <rect x="${bx + 12}" y="${by - 38}" width="212" height="44" rx="6" fill="${P.amberBg}" stroke="${P.amber}"/>
    <text x="${bx + 22}" y="${by - 19}" class="s" font-size="12" font-weight="700" fill="${P.amber}">Breakeven: N* = ${be.breakeven_a2a_deals_n} deals</text>
    <text x="${bx + 22}" y="${by - 3}" class="m" font-size="10.5" fill="${P.ink}">Ahead in total time from deal #8!</text>

    <text x="${gx + gw / 2}" y="${gy + gh + 44}" text-anchor="middle" class="s" font-size="12" fill="${P.muted}">Cumulative Production Cross-Agent Negotiation Deals (N = 0 to 30)</text>

    <rect x="50" y="560" width="694" height="62" rx="8" fill="#F1F5F9" stroke="${P.grid}"/>
    <text x="66" y="584" class="s" font-size="12" font-weight="700" fill="${P.ink}">Why did the build-time trial look +${be.upfront_spec_overhead_s}s slower? It stopped at N = 0 (tooling built, zero runs)!</text>
    <text x="66" y="606" class="s" font-size="11.5" fill="${P.muted}">Full payback occurs at deal #8; by deal #30, Clone B saves ${savedAt30} seconds in total cumulative time!</text>

    <!-- Right breakeven ledger card -->
    <rect x="784" y="102" width="388" height="538" rx="10" fill="${P.card}" stroke="${P.border}"/>
    <text x="806" y="130" class="s" font-size="15.5" font-weight="700" fill="${P.ink}">Full-Lifecycle Payback Ledger</text>
    <line x1="806" y1="142" x2="1152" y2="142" stroke="${P.grid}"/>

    <rect x="806" y="158" width="344" height="104" rx="8" fill="${P.amberBg}" stroke="#FDE68A"/>
    <text x="822" y="182" class="s" font-size="12.5" font-weight="700" fill="${P.amber}">One-Time Upfront Spec Overhead (Measured)</text>
    <text x="822" y="216" class="m" font-size="25" font-weight="700" fill="${P.ink}">+${be.upfront_spec_overhead_s} s</text>
    <text x="822" y="244" class="m" font-size="11" fill="${P.muted}">Clone B ${be.build_time_arm_b_s}s - Clone A ${be.build_time_arm_a_s}s</text>

    <rect x="806" y="278" width="344" height="106" rx="8" fill="${P.emeraldBg}" stroke="#6EE7B7"/>
    <text x="822" y="302" class="s" font-size="12.5" font-weight="700" fill="${P.emerald}">Track 2: Cross-Agent Deal Payback</text>
    <text x="822" y="336" class="m" font-size="25" font-weight="700" fill="${P.ink}">Payback at Deal #${Math.ceil(be.breakeven_a2a_deals_n)}</text>
    <text x="822" y="364" class="m" font-size="11" fill="${P.muted}">Exact ${be.breakeven_a2a_deals_n} deals · saves ${be.saved_per_a2a_deal_s} s/deal</text>

    <rect x="806" y="400" width="344" height="106" rx="8" fill="${P.tealBg}" stroke="#99F6E4"/>
    <text x="822" y="424" class="s" font-size="12.5" font-weight="700" fill="${P.teal}">Track 1: Memory Audit Payback</text>
    <text x="822" y="458" class="m" font-size="25" font-weight="700" fill="${P.ink}">Payback at Audit #${Math.ceil(be.breakeven_memory_audits_n)}</text>
    <text x="822" y="486" class="m" font-size="11" fill="${P.muted}">Exact ${be.breakeven_memory_audits_n} audits · saves ${be.saved_per_memory_audit_s} s/audit</text>

    <rect x="806" y="522" width="344" height="100" rx="8" fill="#0F172A"/>
    <text x="822" y="548" class="s" font-size="12.5" font-weight="700" fill="#5EEAD4">Net Gain After 30 Production Deals</text>
    <text x="822" y="580" class="m" font-size="20" font-weight="700" fill="#FFFFFF">Net -${savedAt30} s (+${savedTok30.toLocaleString()} Tok)</text>
    <text x="822" y="604" class="m" font-size="10.5" fill="#94A3B8">Clone A: ${totalA30}s vs Clone B: ${totalB30}s</text>
  `;

  return frame(
    1200,
    672,
    'Runtime Chart 7: Build-Time vs. Runtime Full-Lifecycle Breakeven Curve',
    'Combining Build-Time (+271.14s) and Live Runtime Dual-Track Timings: Breakeven at Deal #8 or Audit #38',
    `Breakeven: N* = ${be.breakeven_a2a_deals_n} Deals`,
    body,
  );
}

const telemetry = JSON.parse(readFileSync(TELEMETRY_PATH, 'utf8'));
const charts = [
  ['05_runtime_a2a_speed_showdown.svg', renderChart05(telemetry)],
  ['06_runtime_memory_recall_speed.svg', renderChart06(telemetry)],
  ['07_build_vs_runtime_breakeven_curve.svg', renderChart07(telemetry)],
];
for (const [name, svg] of charts) {
  if (svg.includes('NaN') || svg.includes('undefined')) {
    throw new Error(`Invalid numeric output in ${name}`);
  }
  const full = join(CHARTS_DIR, name);
  writeFileSync(full, svg, 'utf8');
  console.log(`[OK] ${full} (${Buffer.byteLength(svg, 'utf8')} bytes)`);
}
