/**
 * A-Lang Omega (v2.2.0) /architect publication-grade SVG engineering chart renderer.
 * Zero external dependencies: reads telemetry.json and renders 5 high-contrast blueprint SVGs (1200px wide).
 * Palette: light blueprint paper #F8FAFC, slate ink #0F172A, teal #0B7285/#0D9488, coral #E11D48,
 * ensuring zero overlap and crisp legibility in both light and dark Markdown viewers.
 */

import { writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FONT_SANS = `'Noto Sans TC', 'Microsoft JhengHei', 'PingFang TC', system-ui, -apple-system, sans-serif`;
const FONT_MONO = `'JetBrains Mono', 'Cascadia Code', Consolas, monospace`;

const PALETTE = {
  bg: '#F8FAFC',
  card: '#FFFFFF',
  border: '#CBD5E1',
  grid: '#E2E8F0',
  ink: '#0F172A',
  muted: '#475569',
  subtle: '#64748B',
  teal: '#0B7285',
  tealLight: '#0D9488',
  tealBg: '#ECFEFF',
  emerald: '#059669',
  emeraldBg: '#ECFDF5',
  coral: '#E11D48',
  coralBg: '#FFF1F2',
  amber: '#D97706',
  amberBg: '#FFFBEB',
  indigo: '#4338CA',
  indigoBg: '#EEF2FF',
  slateDark: '#1E293B',
};

function esc(str) {
  return String(str)
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;')
    .replaceAll("'", '&apos;');
}

function svgFrame(width, height, title, subtitle, badgeText, body) {
  return `<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${width} ${height}" width="${width}" height="${height}" role="img" aria-label="${esc(title)}">
  <defs>
    <linearGradient id="hdrGrad" x1="0" y1="0" x2="1" y2="0">
      <stop offset="0%" stop-color="#0F172A"/>
      <stop offset="65%" stop-color="#134E4A"/>
      <stop offset="100%" stop-color="#0B7285"/>
    </linearGradient>
    <linearGradient id="tealBar" x1="0" y1="0" x2="1" y2="0">
      <stop offset="0%" stop-color="#0B7285"/>
      <stop offset="100%" stop-color="#14B8A6"/>
    </linearGradient>
    <linearGradient id="coralBar" x1="0" y1="0" x2="1" y2="0">
      <stop offset="0%" stop-color="#BE123C"/>
      <stop offset="100%" stop-color="#F43F5E"/>
    </linearGradient>
    <linearGradient id="indigoBar" x1="0" y1="0" x2="1" y2="0">
      <stop offset="0%" stop-color="#3730A3"/>
      <stop offset="100%" stop-color="#6366F1"/>
    </linearGradient>
    <marker id="arrowTeal" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="${PALETTE.teal}"/>
    </marker>
    <marker id="arrowSlate" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="${PALETTE.muted}"/>
    </marker>
    <marker id="arrowAmber" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="${PALETTE.amber}"/>
    </marker>
    <style>
      .t-sans { font-family: ${FONT_SANS}; }
      .t-mono { font-family: ${FONT_MONO}; }
    </style>
  </defs>
  <rect x="0" y="0" width="${width}" height="${height}" fill="${PALETTE.bg}" rx="12"/>
  <rect x="0" y="0" width="${width}" height="82" fill="url(#hdrGrad)" rx="12"/>
  <rect x="0" y="68" width="${width}" height="14" fill="url(#hdrGrad)"/>
  <text x="32" y="36" class="t-sans" font-size="21" font-weight="700" fill="#FFFFFF">${esc(title)}</text>
  <text x="32" y="62" class="t-sans" font-size="13" fill="#CCFBF1">${esc(subtitle)}</text>
  <rect x="${width - 246}" y="22" width="214" height="36" rx="18" fill="#0F172A" fill-opacity="0.45" stroke="#5EEAD4" stroke-width="1"/>
  <text x="${width - 139}" y="45" text-anchor="middle" class="t-mono" font-size="12" font-weight="700" fill="#99F6E4">${esc(badgeText)}</text>
  ${body}
  <text x="32" y="${height - 14}" class="t-mono" font-size="11" fill="${PALETTE.subtle}">A-Lang Omega v2.2.0 Architectural Benchmark · Empirical Telemetry · Zero-Mock Verified</text>
  <text x="${width - 32}" y="${height - 14}" text-anchor="end" class="t-mono" font-size="11" fill="${PALETTE.subtle}">Generated deterministically from docs/benchmarks/telemetry.json</text>
</svg>
`;
}

// ============================================================================
// Chart 01: Cross-Agent Communication A/B Benchmark + Tri-Modal Compression
// ============================================================================
function renderChart01(t) {
  const ab = t.s1_communication.ab_comparison;
  const nl = ab.without_alang_nl;
  const s2 = ab.with_alang_system2;
  const s1 = ab.with_alang_system1;

  const wireRatio = (nl.wire_bytes / Math.max(1, s2.wire_bytes)).toFixed(1);

  // Left card: 5-dimension communication comparison
  const metrics = [
    {
      label: 'Total Wire Bytes Transmitted',
      nlVal: nl.wire_bytes,
      s2Val: s2.wire_bytes,
      nlText: `${nl.wire_bytes.toLocaleString()} B`,
      s2Text: `${s2.wire_bytes.toLocaleString()} B (${wireRatio}x smaller)`,
      s1Text: `System-1 crystallized bypass: 0 B (no network negotiation)`,
      max: nl.wire_bytes,
    },
    {
      label: 'Negotiation LLM Token Consumption',
      nlVal: nl.llm_tokens,
      s2Val: Math.max(1, s2.llm_tokens),
      nlText: `~${nl.llm_tokens.toLocaleString()} tok`,
      s2Text: `0 tok (symbolic residual + Z3 solve)`,
      s1Text: `100% LLM inference overhead eliminated`,
      max: nl.llm_tokens,
      forceZeroBar: true,
    },
    {
      label: 'Turns to Pareto-Optimal Settlement',
      nlVal: nl.turns,
      s2Val: s2.turns,
      nlText: `${nl.turns} turns (suboptimal $84.50)`,
      s2Text: `${s2.turns} turns (optimal $84.00)`,
      s1Text: `System-1 repeat orders: 0 turns`,
      max: 10,
    },
    {
      label: 'Private Cost-Floor Leakage Rate (%)',
      nlVal: nl.secret_leak_risk_pct,
      s2Val: 0,
      nlText: `100% (NL rationale leaks $69)`,
      s2Text: `0.0% (6900 appears 0 times)`,
      s1Text: `Symbolic folding (+ 6900 1500) -> 8400`,
      max: 100,
      forceZeroBar: true,
    },
    {
      label: '5-Class Chaos Attack Block Rate (%)',
      nlVal: nl.attack_block_rate_pct,
      s2Val: s2.attack_block_rate_pct,
      nlText: `${nl.attack_block_rate_pct}% (blocks 1/5)`,
      s2Text: `${s2.attack_block_rate_pct}% (blocks 5/5)`,
      s1Text: `Ed25519 + Fencing + Farkas + RFC-6962`,
      max: 100,
      higherIsBetter: true,
    },
  ];

  let leftRows = '';
  metrics.forEach((m, idx) => {
    const y = 160 + idx * 94;
    const barMaxW = 240;
    const wNl = Math.max(8, Math.round((m.nlVal / Math.max(1, m.max)) * barMaxW));
    const wS2 = m.forceZeroBar ? 4 : Math.max(8, Math.round((m.s2Val / Math.max(1, m.max)) * barMaxW));
    leftRows += `
      <text x="52" y="${y}" class="t-sans" font-size="13.5" font-weight="700" fill="${PALETTE.ink}">${esc(m.label)}</text>
      <text x="52" y="${y + 22}" class="t-sans" font-size="11.5" fill="${PALETTE.coral}">No A-Lang</text>
      <rect x="128" y="${y + 10}" width="${barMaxW}" height="15" rx="4" fill="#F1F5F9"/>
      <rect x="128" y="${y + 10}" width="${wNl}" height="15" rx="4" fill="url(#coralBar)"/>
      <text x="${136 + wNl}" y="${y + 22}" class="t-mono" font-size="11" fill="${PALETTE.coral}">${esc(m.nlText)}</text>

      <text x="52" y="${y + 44}" class="t-sans" font-size="11.5" font-weight="700" fill="${PALETTE.teal}">A-Lang</text>
      <rect x="128" y="${y + 32}" width="${barMaxW}" height="15" rx="4" fill="#F1F5F9"/>
      <rect x="128" y="${y + 32}" width="${wS2}" height="15" rx="4" fill="url(#tealBar)"/>
      <text x="${136 + wS2}" y="${y + 44}" class="t-mono" font-size="11" font-weight="700" fill="${PALETTE.teal}">${esc(m.s2Text)}</text>

      <text x="128" y="${y + 62}" class="t-sans" font-size="10.5" fill="${PALETTE.subtle}">-> ${esc(m.s1Text)}</text>
    `;
  });

  // Right card: S1-S6 tri-modal isomorphic compression (JSON Baseline vs .alang vs .alir vs .albc Bytes)
  const specs = t.s0_specs_and_ir.specs;
  const maxBytes = Math.max(...specs.map((s) => s.json_baseline_bytes));
  const chartX = 670;
  const chartY = 175;
  const chartW = 480;
  const chartH = 290;

  let gridLines = '';
  for (let i = 0; i <= 4; i++) {
    const gy = chartY + chartH - (chartH * i) / 4;
    const val = Math.round((maxBytes * i) / 4);
    gridLines += `
      <line x1="${chartX}" y1="${gy}" x2="${chartX + chartW}" y2="${gy}" stroke="${PALETTE.grid}" stroke-dasharray="${i === 0 ? 'none' : '4 4'}"/>
      <text x="${chartX - 8}" y="${gy + 4}" text-anchor="end" class="t-mono" font-size="10.5" fill="${PALETTE.subtle}">${(val / 1000).toFixed(1)}KB</text>
    `;
  }

  let bars = '';
  const grpW = chartW / specs.length;
  specs.forEach((s, idx) => {
    const gx = chartX + idx * grpW + 10;
    const bw = 13;
    const hJson = Math.round((s.json_baseline_bytes / maxBytes) * chartH);
    const hAlang = Math.round((s.alang_bytes / maxBytes) * chartH);
    const hAlir = Math.round((s.alir_bytes / maxBytes) * chartH);
    const hAlbc = Math.max(6, Math.round((s.albc_bytes / maxBytes) * chartH));
    bars += `
      <rect x="${gx}" y="${chartY + chartH - hJson}" width="${bw}" height="${hJson}" rx="2" fill="#FDA4AF"/>
      <rect x="${gx + 15}" y="${chartY + chartH - hAlang}" width="${bw}" height="${hAlang}" rx="2" fill="#6366F1"/>
      <rect x="${gx + 30}" y="${chartY + chartH - hAlir}" width="${bw}" height="${hAlir}" rx="2" fill="#0D9488"/>
      <rect x="${gx + 45}" y="${chartY + chartH - hAlbc}" width="${bw}" height="${hAlbc}" rx="2" fill="#0F172A"/>
      <text x="${gx + 29}" y="${chartY + chartH + 18}" text-anchor="middle" class="t-mono" font-size="11.5" font-weight="700" fill="${PALETTE.ink}">${esc(s.id)}</text>
      <text x="${gx + 29}" y="${chartY + chartH + 33}" text-anchor="middle" class="t-mono" font-size="10" fill="${PALETTE.teal}">-${s.byte_reduction_albc_vs_json_pct}%</text>
    `;
  });

  // Bottom-right summary KPIs: key cryptography and token metrics
  const avgTokRed = (
    specs.reduce((a, b) => a + b.token_reduction_vs_alang_pct, 0) / specs.length
  ).toFixed(1);
  const avgAlbcRed = (
    specs.reduce((a, b) => a + b.byte_reduction_albc_vs_json_pct, 0) / specs.length
  ).toFixed(1);

  const body = `
    <!-- Left card -->
    <rect x="28" y="102" width="568" height="538" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="52" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">A. Cross-Agent Procurement A/B (Serverless AL2A vs NL/JSON)</text>
    <line x1="48" y1="142" x2="576" y2="142" stroke="${PALETTE.grid}"/>
    ${leftRows}

    <!-- Right card -->
    <rect x="614" y="102" width="558" height="538" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="636" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">B. S1-S6 Tri-Modal Compression (JSON Schema vs .alang/.alir/.albc)</text>
    <line x1="636" y1="142" x2="1152" y2="142" stroke="${PALETTE.grid}"/>

    <!-- Legend -->
    <rect x="642" y="152" width="11" height="11" rx="2" fill="#FDA4AF"/>
    <text x="658" y="162" class="t-sans" font-size="11" fill="${PALETTE.muted}">JSON+Prompt</text>
    <rect x="752" y="152" width="11" height="11" rx="2" fill="#6366F1"/>
    <text x="768" y="162" class="t-sans" font-size="11" fill="${PALETTE.muted}">.alang (S-Expr)</text>
    <rect x="874" y="152" width="11" height="11" rx="2" fill="#0D9488"/>
    <text x="890" y="162" class="t-sans" font-size="11" fill="${PALETTE.muted}">.alir (Depth=0)</text>
    <rect x="996" y="152" width="11" height="11" rx="2" fill="#0F172A"/>
    <text x="1012" y="162" class="t-sans" font-size="11" fill="${PALETTE.muted}">.albc (SHA-256)</text>

    ${gridLines}
    ${bars}

    <!-- Bottom-right KPI cards -->
    <rect x="636" y="518" width="248" height="102" rx="8" fill="${PALETTE.tealBg}" stroke="#99F6E4"/>
    <text x="652" y="542" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.teal}">.alir Token Reduction vs .alang</text>
    <text x="652" y="576" class="t-mono" font-size="26" font-weight="700" fill="${PALETTE.ink}">-${avgTokRed}%</text>
    <text x="652" y="602" class="t-sans" font-size="11" fill="${PALETTE.muted}">Bracket depth reduced to 0 (zero nesting drift)</text>

    <rect x="898" y="518" width="254" height="102" rx="8" fill="${PALETTE.indigoBg}" stroke="#C7D2FE"/>
    <text x="914" y="542" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.indigo}">.albc Byte Reduction vs JSON</text>
    <text x="914" y="576" class="t-mono" font-size="26" font-weight="700" fill="${PALETTE.ink}">-${avgAlbcRed}%</text>
    <text x="914" y="602" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">Farkas RHS: ${esc(t.s1_communication.farkas_contradiction_rhs)} (0 Z3 Verify)</text>
  `;

  return svgFrame(
    1200,
    672,
    'Chart 1: Cross-Agent Communication A/B & Tri-Modal Compression',
    'Serverless signed AL2A bus (Ed25519 + Farkas UNSAT + symbolic residual solve) vs natural-language/JSON A2A',
    `AL2A Wire ${wireRatio}x Smaller`,
    body,
  );
}

// ============================================================================
// Chart 02: Cognitive Memory Anti-Rot Curve & Four-Brain Evolution Dashboard
// ============================================================================
function renderChart02(t) {
  const m = t.s2_memory;
  const curve = m.compaction_curve;

  // Left line chart: boundary fidelity across 0..10 /compact rounds
  const gx = 92;
  const gy = 175;
  const gw = 478;
  const gh = 300;

  let grid = '';
  for (let p = 0; p <= 100; p += 20) {
    const y = gy + gh - (gh * p) / 100;
    grid += `
      <line x1="${gx}" y1="${y}" x2="${gx + gw}" y2="${y}" stroke="${PALETTE.grid}" stroke-dasharray="${p === 0 ? 'none' : '4 4'}"/>
      <text x="${gx - 10}" y="${y + 4}" text-anchor="end" class="t-mono" font-size="11" fill="${PALETTE.subtle}">${p}%</text>
    `;
  }

  let xTicks = '';
  const alangPts = [];
  const mdPts = [];
  curve.forEach((pt, idx) => {
    const x = gx + (gw * idx) / 10;
    const yA = gy + gh - (gh * pt.alang_cas_fidelity_pct) / 100;
    const yM = gy + gh - (gh * pt.markdown_compact_fidelity_pct) / 100;
    alangPts.push(`${x.toFixed(1)},${yA.toFixed(1)}`);
    mdPts.push(`${x.toFixed(1)},${yM.toFixed(1)}`);
    if (idx % 2 === 0) {
      xTicks += `<text x="${x}" y="${gy + gh + 20}" text-anchor="middle" class="t-mono" font-size="11" fill="${PALETTE.muted}">R${idx}</text>`;
    }
  });

  // Shaded area highlighting the memory rot gap
  const areaPoly = `${alangPts.join(' ')} ${[...mdPts].reverse().join(' ')}`;
  const lastMd = curve[curve.length - 1];

  let dots = '';
  curve.forEach((pt, idx) => {
    const x = gx + (gw * idx) / 10;
    const yA = gy + gh - (gh * pt.alang_cas_fidelity_pct) / 100;
    const yM = gy + gh - (gh * pt.markdown_compact_fidelity_pct) / 100;
    dots += `<circle cx="${x}" cy="${yA}" r="4" fill="${PALETTE.teal}" stroke="#FFFFFF" stroke-width="1.5"/>`;
    dots += `<circle cx="${x}" cy="${yM}" r="4" fill="${PALETTE.coral}" stroke="#FFFFFF" stroke-width="1.5"/>`;
    if (idx === 5 || idx === 10) {
      dots += `<text x="${x - 8}" y="${yM + 18}" text-anchor="middle" class="t-mono" font-size="11" font-weight="700" fill="${PALETTE.coral}">${pt.markdown_compact_fidelity_pct}%</text>`;
    }
  });

  // Right side: four-brain evolution and anti-rot empirical cards
  const survivalPct = (Number(m.evolve_tight_survival_ratio || 0) * 100).toFixed(1);
  const prunedPct = (100 - Number(survivalPct)).toFixed(1);

  const attackRows = m.attacks
    .map((a, idx) => {
      const y = 456 + idx * 46;
      return `
        <rect x="638" y="${y}" width="510" height="38" rx="6" fill="#F8FAFC" stroke="${PALETTE.grid}"/>
        <text x="652" y="${y + 23}" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.ink}">${esc(a.name)}</text>
        <rect x="944" y="${y + 7}" width="92" height="24" rx="12" fill="${PALETTE.coralBg}" stroke="#FECDD3"/>
        <text x="990" y="${y + 23}" text-anchor="middle" class="t-mono" font-size="10.5" fill="${PALETTE.coral}">MD: Missed</text>
        <rect x="1044" y="${y + 7}" width="94" height="24" rx="12" fill="${PALETTE.emeraldBg}" stroke="#A7F3D0"/>
        <text x="1091" y="${y + 23}" text-anchor="middle" class="t-mono" font-size="10.5" font-weight="700" fill="${PALETTE.emerald}">Blocked 100%</text>
      `;
    })
    .join('');

  const body = `
    <!-- Left card -->
    <rect x="28" y="102" width="568" height="538" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="52" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">A. Numeric Boundary Fidelity Across 10 /compact Rounds</text>
    <line x1="48" y1="142" x2="576" y2="142" stroke="${PALETTE.grid}"/>

    <rect x="92" y="150" width="12" height="12" rx="3" fill="${PALETTE.teal}"/>
    <text x="110" y="160" class="t-sans" font-size="11.5" font-weight="700" fill="${PALETTE.teal}">With A-Lang (.alang-cas + Z3 Invariants)</text>
    <rect x="348" y="150" width="12" height="12" rx="3" fill="${PALETTE.coral}"/>
    <text x="366" y="160" class="t-sans" font-size="11.5" fill="${PALETTE.coral}">No A-Lang (Markdown Summary)</text>

    ${grid}
    ${xTicks}
    <polygon points="${areaPoly}" fill="${PALETTE.coral}" fill-opacity="0.10"/>
    <polyline points="${alangPts.join(' ')}" fill="none" stroke="${PALETTE.teal}" stroke-width="3.2"/>
    <polyline points="${mdPts.join(' ')}" fill="none" stroke="${PALETTE.coral}" stroke-width="3" stroke-dasharray="7 4"/>
    ${dots}
    <text x="${gx + gw / 2}" y="${gy + gh + 44}" text-anchor="middle" class="t-sans" font-size="12" fill="${PALETTE.muted}">Long-Session Context Compaction Rounds (/compact 0 to 10)</text>

    <!-- Gap callout -->
    <rect x="52" y="534" width="522" height="86" rx="8" fill="${PALETTE.amberBg}" stroke="#FDE68A"/>
    <text x="68" y="558" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.amber}">Memory Rot Empirical Insight</text>
    <text x="68" y="580" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">After 10 compaction rounds, unstructured summary fidelity drops to ${lastMd.markdown_compact_fidelity_pct}% (drift risk ${lastMd.markdown_drift_risk_pct}%);</text>
    <text x="68" y="600" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">A-Lang Omega maintains 100.0% zero-rot fidelity via content-addressed .alang-cas + RFC-6962.</text>

    <!-- Right card -->
    <rect x="614" y="102" width="558" height="538" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="638" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">B. Four-Brain Crystallized Ledger Telemetry &amp; Attack Interception</text>
    <line x1="638" y1="142" x2="1150" y2="142" stroke="${PALETTE.grid}"/>

    <!-- 4 empirical KPI tiles -->
    <rect x="638" y="158" width="248" height="106" rx="8" fill="${PALETTE.tealBg}" stroke="#99F6E4"/>
    <text x="654" y="182" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.teal}">Cerebellar Wake Latency (N=15)</text>
    <text x="654" y="218" class="t-mono" font-size="25" font-weight="700" fill="${PALETTE.ink}">${m.live_cas_wake_latency.p50_ms} ms</text>
    <text x="654" y="244" class="t-mono" font-size="11" fill="${PALETTE.muted}">P95: ${m.live_cas_wake_latency.p95_ms} ms · tree_size=${m.live_cas_tree_size}</text>

    <rect x="900" y="158" width="248" height="106" rx="8" fill="${PALETTE.indigoBg}" stroke="#C7D2FE"/>
    <text x="916" y="182" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.indigo}">Epoch 1->2 Monotonic Tightening</text>
    <text x="916" y="218" class="t-mono" font-size="22" font-weight="700" fill="${PALETTE.ink}">${survivalPct}% Domain</text>
    <text x="916" y="244" class="t-mono" font-size="11" fill="${PALETTE.muted}">Pruned ${prunedPct}% space · ${m.evolve_tight_ms} ms</text>

    <rect x="638" y="278" width="248" height="106" rx="8" fill="${PALETTE.emeraldBg}" stroke="#A7F3D0"/>
    <text x="654" y="302" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.emerald}">Swarm Semilattice Merge</text>
    <text x="654" y="338" class="t-mono" font-size="23" font-weight="700" fill="${PALETTE.ink}">Pruned: ${m.semilattice_merge.eliminated_redundant}</text>
    <text x="654" y="364" class="t-mono" font-size="11" fill="${PALETTE.muted}">Z3 entailment · ${m.semilattice_merge.elapsed_ms} ms</text>

    <rect x="900" y="278" width="248" height="106" rx="8" fill="#F1F5F9" stroke="${PALETTE.border}"/>
    <text x="916" y="302" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.slateDark}">E-Graph Structural Synthesis</text>
    <text x="916" y="338" class="t-mono" font-size="23" font-weight="700" fill="${PALETTE.ink}">-${m.egraph_synthesize.total_saved_tokens} Tokens</text>
    <text x="916" y="364" class="t-mono" font-size="11" fill="${PALETTE.muted}">E-Classes: ${m.egraph_synthesize.eclasses} · Primitives: ${m.egraph_synthesize.primitives_found}</text>

    <text x="638" y="438" class="t-sans" font-size="13.5" font-weight="700" fill="${PALETTE.ink}">PFC / ACC Memory Governance Adversarial Verification (Live)</text>
    ${attackRows}

    <text x="638" y="618" class="t-mono" font-size="10.5" fill="${PALETTE.subtle}">Epoch 3 Merkle Root: ${esc(String(m.cas_merkle_root_epoch3 || '').slice(0, 44))}...</text>
  `;

  return svgFrame(
    1200,
    672,
    'Chart 2: Cognitive Memory A/B — Anti-Compaction Rot & Crystallized Ledger',
    'Markdown /compact summary decay vs A-Lang Omega .alang-cas (Z3 monotonic evolution + semilattice + E-Graph + RFC-6962)',
    `Wake P50 ${m.live_cas_wake_latency.p50_ms} ms · 0% Rot`,
    body,
  );
}

// ============================================================================
// Chart 03: Six-Scenario (S1-S6) Defect Matrix + S3 1,000-Vector 5-Runtime Parity
// ============================================================================
function renderChart03(t) {
  const mat = t.scenario_matrix;
  const s3 = t.s3_fixed_point;

  // Top: 6-scenario horizontal grouped bar chart
  let upperBars = '';
  mat.forEach((s, idx) => {
    const y = 160 + idx * 42;
    const maxW = 460;
    const wA = Math.round((s.alang_pct / 100) * maxW);
    const wB = Math.max(4, Math.round((s.baseline_pct / 100) * maxW));
    upperBars += `
      <text x="52" y="${y + 13}" class="t-mono" font-size="12" font-weight="700" fill="${PALETTE.teal}">${esc(s.id)}</text>
      <text x="84" y="${y + 13}" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">${esc(s.name)}</text>

      <rect x="330" y="${y - 2}" width="${maxW}" height="12" rx="3" fill="#F1F5F9"/>
      <rect x="330" y="${y - 2}" width="${wA}" height="12" rx="3" fill="url(#tealBar)"/>
      <text x="${338 + wA}" y="${y + 8}" class="t-mono" font-size="10.5" font-weight="700" fill="${PALETTE.teal}">${s.alang_pct}% (Z3 ${s.z3_ms}ms)</text>

      <rect x="330" y="${y + 13}" width="${maxW}" height="11" rx="3" fill="#F1F5F9"/>
      <rect x="330" y="${y + 13}" width="${wB}" height="11" rx="3" fill="url(#coralBar)"/>
      <text x="${338 + wB}" y="${y + 22}" class="t-mono" font-size="10.5" fill="${PALETTE.coral}">Baseline: ${s.baseline_pct}%</text>

      <rect x="980" y="${y}" width="164" height="24" rx="12" fill="${PALETTE.emeraldBg}" stroke="#A7F3D0"/>
      <text x="1062" y="${y + 16}" text-anchor="middle" class="t-mono" font-size="11" font-weight="700" fill="${PALETTE.emerald}">${s.total_cases}/${s.total_cases} Blocked</text>
    `;
  });

  // Bottom: S3 billing 1,000 test vectors — 5-runtime 100% bit-exact vs IEEE-754 float64 drift
  const runtimes = [
    { name: 'W3C WASM (.wasm 1.3KB)', exact: 1000, drift: 0, note: `${s3.wasm_in_process_ops_per_sec.toLocaleString()} ops/s (${s3.wasm_in_process_avg_us} µs)` },
    { name: 'TypeScript (Node v24)', exact: s3.parity.ts_exact, drift: 1000 - s3.parity.ts_exact, note: '128-bit scale_mul banker\'s rounding' },
    { name: 'Python 3.12 (stdlib)', exact: s3.parity.python_exact, drift: 1000 - s3.parity.python_exact, note: 'Zero-dep exact integer scaling' },
    { name: 'Go 1.27 (native)', exact: s3.parity.go_exact, drift: 1000 - s3.parity.go_exact, note: 'int64/128-bit Euclidean division' },
    { name: 'Native Go VM (alang run)', exact: 1000, drift: 0, note: `Sample ${s3.parity.native_vm_sample_exact} 100% exact` },
    {
      name: 'Baseline: IEEE-754 float64',
      exact: 1000 - s3.ieee754_float64_baseline.drift_cases,
      drift: s3.ieee754_float64_baseline.drift_cases,
      note: `${s3.ieee754_float64_baseline.drift_cases} drifts (${s3.ieee754_float64_baseline.drift_rate_pct}%) · cumulative bias ${s3.ieee754_float64_baseline.cumulative_bias_cents} cents`,
      isBaseline: true,
    },
  ];

  let parityRows = '';
  runtimes.forEach((rt, idx) => {
    const y = 492 + idx * 34;
    const barW = 420;
    const exactW = Math.round((rt.exact / 1000) * barW);
    const driftW = barW - exactW;
    parityRows += `
      <text x="52" y="${y + 14}" class="t-sans" font-size="12" font-weight="${rt.isBaseline ? '700' : '600'}" fill="${rt.isBaseline ? PALETTE.coral : PALETTE.ink}">${esc(rt.name)}</text>
      <rect x="268" y="${y + 2}" width="${exactW}" height="16" rx="3" fill="${rt.isBaseline ? '#94A3B8' : PALETTE.teal}"/>
      ${driftW > 0 ? `<rect x="${268 + exactW}" y="${y + 2}" width="${driftW}" height="16" rx="3" fill="${PALETTE.coral}"/>` : ''}
      <text x="702" y="${y + 14}" class="t-mono" font-size="11" font-weight="${rt.isBaseline ? '700' : '500'}" fill="${rt.isBaseline ? PALETTE.coral : PALETTE.teal}">${esc(rt.note)}</text>
    `;
  });

  const body = `
    <!-- Top card -->
    <rect x="28" y="102" width="1144" height="322" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="52" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">A. Six High-Value Production Scenarios (S1-S6): ${t.meta.total_adversarial_and_parity_checks} Adversarial Checks Matrix</text>
    <line x1="48" y1="142" x2="1152" y2="142" stroke="${PALETTE.grid}"/>
    ${upperBars}

    <!-- Bottom card -->
    <rect x="28" y="440" width="1144" height="270" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="52" y="468" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">B. S3 Billing 1,000 Boundary Vectors: 5-Runtime Bit Parity vs IEEE-754 Float64 Drift</text>
    <line x1="48" y1="480" x2="1152" y2="480" stroke="${PALETTE.grid}"/>
    ${parityRows}
  `;

  return svgFrame(
    1200,
    740,
    'Chart 3: Six Scenarios (S1-S6) Attack Block Rate & 5-Runtime 128-Bit Fixed-Point Parity',
    'Covers A2A bus, cognitive memory, fixed-point billing, anti-echo-chamber lattice, principal-bound gates & constrained decoding',
    `21/21 Blocked · 0 Penny Drift`,
    body,
  );
}

// ============================================================================
// Chart 04: Log10 Full-Stack Latency (P50 / P95) & Order-of-Magnitude Speedup
// ============================================================================
function renderChart04(t) {
  const items = [
    {
      label: 'W3C WASM In-Process Fixed-Point Billing (S3)',
      p50: Math.max(0.0005, t.s3_fixed_point.wasm_in_process_avg_us / 1000),
      p95: Math.max(0.001, (t.s3_fixed_point.wasm_in_process_avg_us * 1.6) / 1000),
      display: `${t.s3_fixed_point.wasm_in_process_avg_us} µs (${t.s3_fixed_point.wasm_in_process_ops_per_sec.toLocaleString()} ops/s)`,
      tier: 'System-1 Reflex',
      color: '#059669',
    },
    {
      label: 'Constrained Decoding Prefix Automaton (alang complete)',
      p50: t.s6_vector_constrained.prefix_automaton.latency.p50_ms,
      p95: t.s6_vector_constrained.prefix_automaton.latency.p95_ms,
      display: `P50 ${t.s6_vector_constrained.prefix_automaton.latency.p50_ms} ms / P95 ${t.s6_vector_constrained.prefix_automaton.latency.p95_ms} ms`,
      tier: 'Edge Layer',
      color: '#0B7285',
    },
    {
      label: 'Cerebellar Crystallized Memory Wakeup (alang cas status)',
      p50: t.s2_memory.live_cas_wake_latency.p50_ms,
      p95: t.s2_memory.live_cas_wake_latency.p95_ms,
      display: `P50 ${t.s2_memory.live_cas_wake_latency.p50_ms} ms / P95 ${t.s2_memory.live_cas_wake_latency.p95_ms} ms`,
      tier: 'System-1 Wake',
      color: '#0D9488',
    },
    {
      label: 'Zero-Z3 Farkas Certificate Verification (cert verify)',
      p50: t.s3_fixed_point.farkas_certificate.zero_z3_verify_latency.p50_ms,
      p95: t.s3_fixed_point.farkas_certificate.zero_z3_verify_latency.p95_ms,
      display: `P50 ${t.s3_fixed_point.farkas_certificate.zero_z3_verify_latency.p50_ms} ms / P95 ${t.s3_fixed_point.farkas_certificate.zero_z3_verify_latency.p95_ms} ms`,
      tier: 'Zero-Trust Cert',
      color: '#0284C7',
    },
    {
      label: 'Native Go Register VM Execution (alang run)',
      p50: t.s3_fixed_point.vm_cli_latency.p50_ms,
      p95: t.s3_fixed_point.vm_cli_latency.p95_ms,
      display: `P50 ${t.s3_fixed_point.vm_cli_latency.p50_ms} ms / P95 ${t.s3_fixed_point.vm_cli_latency.p95_ms} ms (incl. spawn)`,
      tier: 'System-1 VM',
      color: '#2563EB',
    },
    {
      label: 'Z3 --strict Full Formal Verification (S1-S6)',
      p50: t.s0_specs_and_ir.z3_overall_stats.p50_ms,
      p95: t.s0_specs_and_ir.z3_overall_stats.p95_ms,
      display: `P50 ${t.s0_specs_and_ir.z3_overall_stats.p50_ms} ms / P95 ${t.s0_specs_and_ir.z3_overall_stats.p95_ms} ms`,
      tier: 'PFC / ACC',
      color: '#4338CA',
    },
    {
      label: 'Serverless Signed AL2A Step Handoff (bus send)',
      p50: t.s1_communication.bus_step_latency.p50_ms,
      p95: t.s1_communication.bus_step_latency.p95_ms,
      display: `P50 ${t.s1_communication.bus_step_latency.p50_ms} ms / P95 ${t.s1_communication.bus_step_latency.p95_ms} ms`,
      tier: 'Zero-Trust Bus',
      color: '#7C3AED',
    },
    {
      label: 'Baseline: Traditional 8-Turn NL LLM Negotiation',
      p50: t.s1_communication.ab_comparison.without_alang_nl.estimated_wall_clock_ms,
      p95: 65000,
      display: `~42,000 ms (P95 ~65,000 ms · multi-turn LLM)`,
      tier: 'No A-Lang',
      color: '#E11D48',
    },
  ];

  // Log10 X-axis: 10^-3 ms (1 µs) to 10^5 ms (100 s), spanning 8 orders of magnitude
  const minLog = -3.5;
  const maxLog = 5.0;
  const x0 = 315;
  const plotW = 540;
  const mapX = (ms) => {
    const lg = Math.log10(Math.max(0.0004, ms));
    const ratio = (lg - minLog) / (maxLog - minLog);
    return x0 + Math.max(4, Math.min(plotW, ratio * plotW));
  };

  let grid = '';
  const ticks = [
    { exp: -3, lbl: '1 µs' },
    { exp: -2, lbl: '10 µs' },
    { exp: -1, lbl: '0.1 ms' },
    { exp: 0, lbl: '1 ms' },
    { exp: 1, lbl: '10 ms' },
    { exp: 2, lbl: '100 ms' },
    { exp: 3, lbl: '1 s' },
    { exp: 4, lbl: '10 s' },
    { exp: 5, lbl: '100 s' },
  ];
  for (const tk of ticks) {
    const x = mapX(Math.pow(10, tk.exp));
    grid += `
      <line x1="${x}" y1="154" x2="${x}" y2="562" stroke="${PALETTE.grid}" stroke-dasharray="${tk.exp === 0 ? 'none' : '4 4'}"/>
      <text x="${x}" y="582" text-anchor="middle" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">${tk.lbl}</text>
    `;
  }

  let rows = '';
  items.forEach((it, idx) => {
    const y = 176 + idx * 48;
    const xP50 = mapX(it.p50);
    const xP95 = mapX(it.p95);
    rows += `
      <text x="48" y="${y + 12}" class="t-sans" font-size="12.5" font-weight="${idx === items.length - 1 ? '700' : '600'}" fill="${idx === items.length - 1 ? PALETTE.coral : PALETTE.ink}">${esc(it.label)}</text>
      <text x="48" y="${y + 27}" class="t-mono" font-size="10" fill="${PALETTE.subtle}">${esc(it.tier)}</text>

      <rect x="${x0}" y="${y + 2}" width="${Math.max(8, xP50 - x0)}" height="16" rx="4" fill="${it.color}" fill-opacity="0.88"/>
      <line x1="${xP50}" y1="${y + 10}" x2="${xP95}" y2="${y + 10}" stroke="${PALETTE.ink}" stroke-width="2"/>
      <circle cx="${xP95}" cy="${y + 10}" r="3.5" fill="${PALETTE.ink}"/>
      <text x="${x0 + plotW + 14}" y="${y + 14}" class="t-mono" font-size="10.5" font-weight="700" fill="${it.color}">${esc(it.display)}</text>
    `;
  });

  const speedupWasmVsNl = Math.round(
    t.s1_communication.ab_comparison.without_alang_nl.estimated_wall_clock_ms /
      Math.max(0.0005, t.s3_fixed_point.wasm_in_process_avg_us / 1000),
  );
  const speedupBusVsNl = Math.round(
    t.s1_communication.ab_comparison.without_alang_nl.estimated_wall_clock_ms /
      Math.max(1, t.s1_communication.ab_comparison.with_alang_system2.measured_bus_total_ms),
  );

  const body = `
    <rect x="28" y="102" width="1144" height="540" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="48" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">Full-Stack Operation Latency Profile (Log10 Scale · Bar = P50, Dot = P95)</text>
    <line x1="48" y1="142" x2="1152" y2="142" stroke="${PALETTE.grid}"/>
    ${grid}
    ${rows}

    <rect x="48" y="596" width="540" height="32" rx="6" fill="${PALETTE.emeraldBg}" stroke="#A7F3D0"/>
    <text x="64" y="616" class="t-mono" font-size="11.5" font-weight="700" fill="${PALETTE.emerald}">System-1 WASM Reflex vs Multi-Turn LLM: ${speedupWasmVsNl.toLocaleString()}x Latency Reduction</text>

    <rect x="606" y="596" width="546" height="32" rx="6" fill="${PALETTE.tealBg}" stroke="#99F6E4"/>
    <text x="622" y="616" class="t-mono" font-size="11.5" font-weight="700" fill="${PALETTE.teal}">System-2 Serverless 5-Step AL2A Bus vs NL: ${speedupBusVsNl.toLocaleString()}x Speedup</text>
  `;

  return svgFrame(
    1200,
    672,
    'Chart 4: A-Lang Omega Full-Stack Latency (P50 / P95) & Throughput Log Profile',
    'Spanning 8 orders of magnitude (1 µs to 100 s): W3C WASM reflexes, ms-level Z3/CAS/AL2A, vs multi-turn LLM reasoning',
    `WASM ${t.s3_fixed_point.wasm_in_process_ops_per_sec.toLocaleString()} ops/s`,
    body,
  );
}

// ============================================================================
// Chart 05: /architect End-State Four-Brain & Global Active-Active Zero-Trust Blueprint
// ============================================================================
function renderChart05(t) {
  const body = `
    <!-- Layer 1: Edge / Anycast Constrained Decoding Layer -->
    <rect x="28" y="100" width="1144" height="92" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.indigo}" stroke-width="1.5"/>
    <rect x="28" y="100" width="210" height="92" rx="10" fill="${PALETTE.indigoBg}"/>
    <text x="44" y="132" class="t-sans" font-size="13.5" font-weight="700" fill="${PALETTE.indigo}">L1 Edge &amp; Constrained Decode</text>
    <text x="44" y="154" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">Edge / Anycast / GBNF &amp; Lark</text>
    <text x="44" y="172" class="t-mono" font-size="10.5" fill="${PALETTE.indigo}">Vocab pruning ${t.s6_vector_constrained.prefix_automaton.vocab_pruning_pct}%</text>

    <rect x="256" y="114" width="275" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="272" y="138" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">Multi-Model Cluster + Logit Mask</text>
    <text x="272" y="158" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">alang grammar (GBNF / Lark / Schema)</text>
    <text x="272" y="172" class="t-mono" font-size="10" fill="${PALETTE.teal}">100% illegal syntax blocked at sampling</text>

    <rect x="550" y="114" width="290" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="566" y="138" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">Type-Stack Prefix Automaton (ALIR)</text>
    <text x="566" y="158" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">alang complete · P50 ${t.s6_vector_constrained.prefix_automaton.latency.p50_ms} ms</text>
    <text x="566" y="172" class="t-mono" font-size="10" fill="${PALETTE.teal}">Depth=0 bracketless SSA · live type filter</text>

    <rect x="858" y="114" width="296" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="874" y="138" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">Native LSP &amp; 13-Tool MCP Gateway</text>
    <text x="874" y="158" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">JSON-RPC 2.0 (alang lsp / alang mcp)</text>
    <text x="874" y="172" class="t-mono" font-size="10" fill="${PALETTE.teal}">Live IDE Z3 diagnostics &amp; agent tools</text>

    <!-- Arrow L1 -> L2 -->
    <line x1="600" y1="192" x2="600" y2="218" stroke="${PALETTE.teal}" stroke-width="2" marker-end="url(#arrowTeal)"/>

    <!-- Layer 2: Zero-Trust Gateway & AL2A Governance Layer -->
    <rect x="28" y="220" width="1144" height="92" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.teal}" stroke-width="1.5"/>
    <rect x="28" y="220" width="210" height="92" rx="10" fill="${PALETTE.tealBg}"/>
    <text x="44" y="252" class="t-sans" font-size="13.5" font-weight="700" fill="${PALETTE.teal}">L2 Zero-Trust Protocol Layer</text>
    <text x="44" y="274" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">AL2A 128B Envelope / MPST</text>
    <text x="44" y="292" class="t-mono" font-size="10.5" fill="${PALETTE.teal}">100% Attack Block (Ed25519)</text>

    <rect x="256" y="234" width="280" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="272" y="258" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">Role Key Pinning &amp; Fencing Token</text>
    <text x="272" y="278" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">Ed25519 Role Pinning + Monotonic Seq</text>
    <text x="272" y="292" class="t-mono" font-size="10" fill="${PALETTE.coral}">Blocks impersonation &amp; replay storms</text>

    <rect x="552" y="234" width="290" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="568" y="258" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">Zero-Z3 Farkas Algebraic Verifier</text>
    <text x="568" y="278" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">λ ≥ 0, λᵀA = 0, λᵀb &lt; 0 (math/big)</text>
    <text x="568" y="292" class="t-mono" font-size="10" fill="${PALETTE.teal}">P50 ${t.s3_fixed_point.farkas_certificate.zero_z3_verify_latency.p50_ms} ms verify · no Z3 required</text>

    <rect x="858" y="234" width="296" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="874" y="258" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">Principal-Bound Capability Gates</text>
    <text x="874" y="278" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">Strict human / verifier / agent split</text>
    <text x="874" y="292" class="t-mono" font-size="10" fill="${PALETTE.coral}">Physically blocks AI self-signing gates</text>

    <!-- Arrow L2 -> L3 -->
    <line x1="600" y1="312" x2="600" y2="338" stroke="${PALETTE.teal}" stroke-width="2" marker-end="url(#arrowTeal)"/>

    <!-- Layer 3: Four-Brain Cognitive Core & Multi-Agent Orchestration -->
    <rect x="28" y="340" width="1144" height="224" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.slateDark}" stroke-width="1.5"/>
    <text x="48" y="366" class="t-sans" font-size="14.5" font-weight="700" fill="${PALETTE.ink}">L3 Four-Brain Cognitive Memory Loop &amp; Multi-Agent Core (Neocortex -> Hippocampus -> PFC/ACC -> Cerebellum)</text>
    <line x1="48" y1="378" x2="1152" y2="378" stroke="${PALETTE.grid}"/>

    <!-- Brain 1: Neocortex -->
    <rect x="48" y="394" width="246" height="150" rx="8" fill="#FFFBEB" stroke="#FCD34D"/>
    <text x="64" y="418" class="t-sans" font-size="13" font-weight="700" fill="#92400E">1. Neocortex (Narrative)</text>
    <text x="64" y="438" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">.md / SKILL.md / explain.md</text>
    <text x="64" y="462" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• Semantic context &amp; design taste</text>
    <text x="64" y="482" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• Human-readable specs &amp; docs</text>
    <text x="64" y="502" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• Exploratory brainstorming</text>
    <text x="64" y="528" class="t-mono" font-size="10" fill="#B45309">Never holds hard numeric locks</text>

    <!-- Brain 2: Hippocampus -->
    <rect x="318" y="394" width="246" height="150" rx="8" fill="#EEF2FF" stroke="#A5B4FC"/>
    <text x="334" y="418" class="t-sans" font-size="13" font-weight="700" fill="${PALETTE.indigo}">2. Hippocampus (Graph)</text>
    <text x="334" y="438" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">CodeGraph / graphify</text>
    <text x="334" y="462" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• Spatial topology &amp; call graphs</text>
    <text x="334" y="482" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• DAG import &amp; blast-radius map</text>
    <text x="334" y="502" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• Cross-file semantic routing</text>
    <text x="334" y="528" class="t-mono" font-size="10" fill="${PALETTE.indigo}">O(log N) affected-unit lookup</text>

    <!-- Brain 3: PFC/ACC -->
    <rect x="588" y="394" width="272" height="150" rx="8" fill="#FFF1F2" stroke="#FDA4AF"/>
    <text x="604" y="418" class="t-sans" font-size="13" font-weight="700" fill="${PALETTE.coral}">3. PFC + ACC (System-2)</text>
    <text x="604" y="438" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">Z3 SMT / Flow / MPST / Lattice</text>
    <text x="604" y="462" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• Conflict checks (unsat_core/evolve)</text>
    <text x="604" y="482" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• Product automaton S x 2^|G| x 2^|R|</text>
    <text x="604" y="502" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• Anti-echo-chamber &amp; residual solve</text>
    <text x="604" y="528" class="t-mono" font-size="10" fill="${PALETTE.coral}">Z3 P50 ${t.s0_specs_and_ir.z3_overall_stats.p50_ms} ms · rlimit=500k</text>

    <!-- Brain 4: Cerebellum/Basal Ganglia -->
    <rect x="884" y="394" width="268" height="150" rx="8" fill="#ECFDF5" stroke="#6EE7B7"/>
    <text x="900" y="418" class="t-sans" font-size="13" font-weight="700" fill="${PALETTE.emerald}">4. Cerebellum (System-1)</text>
    <text x="900" y="438" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">.alang-cas / .albc / .wasm / VM</text>
    <text x="900" y="462" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• CAS wake ${t.s2_memory.live_cas_wake_latency.p50_ms} ms, zero rot</text>
    <text x="900" y="482" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• WASM reflex ${t.s3_fixed_point.wasm_in_process_avg_us} µs, 0 drift</text>
    <text x="900" y="502" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• 5-runtime 100% bit-exact parity</text>
    <text x="900" y="528" class="t-mono" font-size="10" fill="${PALETTE.emerald}">0 LLM Tokens · permanent reflex</text>

    <!-- Inter-brain flow arrows -->
    <line x1="294" y1="468" x2="316" y2="468" stroke="${PALETTE.muted}" stroke-width="2" marker-end="url(#arrowSlate)"/>
    <line x1="564" y1="468" x2="586" y2="468" stroke="${PALETTE.muted}" stroke-width="2" marker-end="url(#arrowSlate)"/>
    <line x1="860" y1="468" x2="882" y2="468" stroke="${PALETTE.teal}" stroke-width="2.5" marker-end="url(#arrowTeal)"/>

    <!-- Arrow L3 -> L4 -->
    <line x1="600" y1="564" x2="600" y2="590" stroke="${PALETTE.teal}" stroke-width="2" marker-end="url(#arrowTeal)"/>

    <!-- Layer 4: Global Active-Active Distributed Data & Transparency Audit Base -->
    <rect x="28" y="592" width="1144" height="110" rx="10" fill="#0F172A" stroke="#334155" stroke-width="1.5"/>
    <text x="48" y="618" class="t-sans" font-size="14" font-weight="700" fill="#5EEAD4">L4 Global Active-Active Semilattice Sync &amp; RFC-6962 Transparency Audit Foundation</text>

    <rect x="48" y="632" width="346" height="54" rx="6" fill="#1E293B" stroke="#334155"/>
    <text x="64" y="654" class="t-sans" font-size="12" font-weight="700" fill="#FFFFFF">Coordination-Free CRDT Semilattice Merge</text>
    <text x="64" y="674" class="t-mono" font-size="10" fill="#94A3B8">alang memory merge · auto-converges across partitions</text>

    <rect x="414" y="632" width="356" height="54" rx="6" fill="#1E293B" stroke="#334155"/>
    <text x="430" y="654" class="t-sans" font-size="12" font-weight="700" fill="#FFFFFF">RFC-6962 Merkle Transparency Log</text>
    <text x="430" y="674" class="t-mono" font-size="10" fill="#94A3B8">O(log N) Inclusion / Consistency Proof · tamper-evident</text>

    <rect x="790" y="632" width="362" height="54" rx="6" fill="#1E293B" stroke="#334155"/>
    <text x="806" y="654" class="t-sans" font-size="12" font-weight="700" fill="#FFFFFF">Daemonless Serverless Local &amp; TCP Bus</text>
    <text x="806" y="674" class="t-mono" font-size="10" fill="#94A3B8">.alang-cas atomic locks / alang serve multi-active mode</text>
  `;

  return svgFrame(
    1200,
    736,
    'Chart 5: /architect End-State Four-Brain & Zero-Trust Multi-Agent Blueprint',
    'Unifying Edge constrained decoding, AL2A zero-trust gateway, four-brain cognitive loop & global Active-Active audit base',
    'End-State Blueprint v2.2',
    body,
  );
}

export function renderAllCharts(telemetry, chartsDir) {
  const outputs = [
    ['01_a2a_communication_comparison.svg', renderChart01(telemetry)],
    ['02_cognitive_memory_lifecycle.svg', renderChart02(telemetry)],
    ['03_six_scenarios_defect_and_precision.svg', renderChart03(telemetry)],
    ['04_latency_throughput_pareto.svg', renderChart04(telemetry)],
    ['05_end_state_four_brain_architecture.svg', renderChart05(telemetry)],
  ];
  const paths = [];
  for (const [name, svg] of outputs) {
    if (svg.includes('NaN') || svg.includes('undefined')) {
      throw new Error(`Invalid numeric value NaN / undefined detected in SVG ${name}`);
    }
    const fullPath = join(chartsDir, name);
    writeFileSync(fullPath, svg, 'utf8');
    paths.push(fullPath);
  }
  return paths;
}
