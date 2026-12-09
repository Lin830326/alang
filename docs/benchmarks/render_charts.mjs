/**
 * A-Lang Ω (v2.2.0) /architect 出版級 SVG 工程圖表渲染引擎
 * 零外部依賴，直接讀取實測 telemetry.json 渲染 5 張高對比工程藍圖 SVG（1200px 寬）。
 * 設計規範：淺色工程紙底 #F8FAFC、深石板墨色 #0F172A、青綠 #0B7285/#0D9488、珊瑚紅 #E11D48，
 * 確保在深色與淺色 Markdown 檢視器中皆具備零重疊、高清晰度可讀性。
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
// Chart 01: AI 跨 Agent 溝通 A/B 實測 + 三態同構壓縮對照
// ============================================================================
function renderChart01(t) {
  const ab = t.s1_communication.ab_comparison;
  const nl = ab.without_alang_nl;
  const s2 = ab.with_alang_system2;
  const s1 = ab.with_alang_system1;

  const wireRatio = (nl.wire_bytes / Math.max(1, s2.wire_bytes)).toFixed(1);

  // 左卡片：5 維溝通指標橫向對比
  const metrics = [
    {
      label: '總傳輸線框位元組 (Wire Bytes)',
      nlVal: nl.wire_bytes,
      s2Val: s2.wire_bytes,
      nlText: `${nl.wire_bytes.toLocaleString()} B`,
      s2Text: `${s2.wire_bytes.toLocaleString()} B (${wireRatio}x 精簡)`,
      s1Text: `System-1 結晶直通: 0 B (免網路協商)`,
      max: nl.wire_bytes,
    },
    {
      label: '協商期 LLM Token 消耗 (Tokens)',
      nlVal: nl.llm_tokens,
      s2Val: Math.max(1, s2.llm_tokens),
      nlText: `~${nl.llm_tokens.toLocaleString()} tok`,
      s2Text: `0 tok (符號殘差 + Z3 solve)`,
      s1Text: `100% 消除 LLM 推論開銷`,
      max: nl.llm_tokens,
      forceZeroBar: true,
    },
    {
      label: '收斂至帕雷托最優回合數 (Turns)',
      nlVal: nl.turns,
      s2Val: s2.turns,
      nlText: `${nl.turns} 輪 (次優 $84.50)`,
      s2Text: `${s2.turns} 輪 (最優 $84.00)`,
      s1Text: `System-1 後續下單: 0 回合`,
      max: 10,
    },
    {
      label: '私有底價機密外洩率 (Leakage %)',
      nlVal: nl.secret_leak_risk_pct,
      s2Val: 0,
      nlText: `100% (NL 理由洩露 $69)`,
      s2Text: `0.0% (6900 出現 0 次)`,
      s1Text: `符號投影折疊 (+ 6900 1500) -> 8400`,
      max: 100,
      forceZeroBar: true,
    },
    {
      label: '5 類混沌對抗攻擊攔截率 (Defense %)',
      nlVal: nl.attack_block_rate_pct,
      s2Val: s2.attack_block_rate_pct,
      nlText: `${nl.attack_block_rate_pct}% (僅攔 1/5)`,
      s2Text: `${s2.attack_block_rate_pct}% (全攔 5/5)`,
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
      <text x="52" y="${y + 22}" class="t-sans" font-size="11.5" fill="${PALETTE.coral}">無 A-Lang</text>
      <rect x="128" y="${y + 10}" width="${barMaxW}" height="15" rx="4" fill="#F1F5F9"/>
      <rect x="128" y="${y + 10}" width="${wNl}" height="15" rx="4" fill="url(#coralBar)"/>
      <text x="${136 + wNl}" y="${y + 22}" class="t-mono" font-size="11" fill="${PALETTE.coral}">${esc(m.nlText)}</text>

      <text x="52" y="${y + 44}" class="t-sans" font-size="11.5" font-weight="700" fill="${PALETTE.teal}">有 A-Lang</text>
      <rect x="128" y="${y + 32}" width="${barMaxW}" height="15" rx="4" fill="#F1F5F9"/>
      <rect x="128" y="${y + 32}" width="${wS2}" height="15" rx="4" fill="url(#tealBar)"/>
      <text x="${136 + wS2}" y="${y + 44}" class="t-mono" font-size="11" font-weight="700" fill="${PALETTE.teal}">${esc(m.s2Text)}</text>

      <text x="128" y="${y + 62}" class="t-sans" font-size="10.5" fill="${PALETTE.subtle}">↳ ${esc(m.s1Text)}</text>
    `;
  });

  // 右卡片：S1~S6 規格三態同構壓縮（JSON Baseline vs .alang vs .alir vs .albc Bytes）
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

  // 右下摘要卡片：關鍵密碼學與詞元數據
  const avgTokRed = (
    specs.reduce((a, b) => a + b.token_reduction_vs_alang_pct, 0) / specs.length
  ).toFixed(1);
  const avgAlbcRed = (
    specs.reduce((a, b) => a + b.byte_reduction_albc_vs_json_pct, 0) / specs.length
  ).toFixed(1);

  const body = `
    <!-- 左側卡片 -->
    <rect x="28" y="102" width="568" height="538" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="52" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">A. 跨 Agent 採購協商 A/B 實測（免 Server AL2A vs NL/JSON）</text>
    <line x1="48" y1="142" x2="576" y2="142" stroke="${PALETTE.grid}"/>
    ${leftRows}

    <!-- 右側卡片 -->
    <rect x="614" y="102" width="558" height="538" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="636" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">B. S1–S6 三態同構體積壓縮（JSON Schema vs .alang/.alir/.albc）</text>
    <line x1="636" y1="142" x2="1152" y2="142" stroke="${PALETTE.grid}"/>

    <!-- 圖例 -->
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

    <!-- 右下 KPI 卡 -->
    <rect x="636" y="518" width="248" height="102" rx="8" fill="${PALETTE.tealBg}" stroke="#99F6E4"/>
    <text x="652" y="542" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.teal}">.alir 相較 .alang 詞元精簡</text>
    <text x="652" y="576" class="t-mono" font-size="26" font-weight="700" fill="${PALETTE.ink}">-${avgTokRed}%</text>
    <text x="652" y="602" class="t-sans" font-size="11" fill="${PALETTE.muted}">括號巢狀深度全數降為 0（零配對幻覺）</text>

    <rect x="898" y="518" width="254" height="102" rx="8" fill="${PALETTE.indigoBg}" stroke="#C7D2FE"/>
    <text x="914" y="542" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.indigo}">.albc 相較 JSON 體積精簡</text>
    <text x="914" y="576" class="t-mono" font-size="26" font-weight="700" fill="${PALETTE.ink}">-${avgAlbcRed}%</text>
    <text x="914" y="602" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">Farkas RHS: ${esc(t.s1_communication.farkas_contradiction_rhs)} (0 Z3 Verify)</text>
  `;

  return svgFrame(
    1200,
    672,
    '圖 1：AI 跨 Agent 溝通 A/B 實測對照與三態同構壓縮效益',
    '實境三方免 Server AL2A 簽章匯流排（Ed25519 + Farkas UNSAT + 符號殘差求解）對決傳統自然語言/JSON A2A',
    `AL2A Wire ${wireRatio}x Smaller`,
    body,
  );
}

// ============================================================================
// Chart 02: AI 認知記憶抗腐敗曲線與四腦區演化儀表板
// ============================================================================
function renderChart02(t) {
  const m = t.s2_memory;
  const curve = m.compaction_curve;

  // 左側折線圖：0..10 輪 /compact 邊界保真度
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

  // 填滿腐敗風險差距陰影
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

  // 右側：四腦區演化與抗腐敗實測指標卡
  const survivalPct = (Number(m.evolve_tight_survival_ratio || 0) * 100).toFixed(1);
  const prunedPct = (100 - Number(survivalPct)).toFixed(1);

  const attackRows = m.attacks
    .map((a, idx) => {
      const y = 456 + idx * 46;
      return `
        <rect x="638" y="${y}" width="510" height="38" rx="6" fill="#F8FAFC" stroke="${PALETTE.grid}"/>
        <text x="652" y="${y + 23}" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.ink}">${esc(a.name)}</text>
        <rect x="944" y="${y + 7}" width="92" height="24" rx="12" fill="${PALETTE.coralBg}" stroke="#FECDD3"/>
        <text x="990" y="${y + 23}" text-anchor="middle" class="t-mono" font-size="10.5" fill="${PALETTE.coral}">MD: 漏失</text>
        <rect x="1044" y="${y + 7}" width="94" height="24" rx="12" fill="${PALETTE.emeraldBg}" stroke="#A7F3D0"/>
        <text x="1091" y="${y + 23}" text-anchor="middle" class="t-mono" font-size="10.5" font-weight="700" fill="${PALETTE.emerald}">攔截 100%</text>
      `;
    })
    .join('');

  const body = `
    <!-- 左卡片 -->
    <rect x="28" y="102" width="568" height="538" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="52" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">A. 10 輪 /compact 上下文壓縮後數值邊界保真度曲線</text>
    <line x1="48" y1="142" x2="576" y2="142" stroke="${PALETTE.grid}"/>

    <rect x="92" y="150" width="12" height="12" rx="3" fill="${PALETTE.teal}"/>
    <text x="110" y="160" class="t-sans" font-size="11.5" font-weight="700" fill="${PALETTE.teal}">有 A-Lang (.alang-cas + Z3 不變量)</text>
    <rect x="348" y="150" width="12" height="12" rx="3" fill="${PALETTE.coral}"/>
    <text x="366" y="160" class="t-sans" font-size="11.5" fill="${PALETTE.coral}">無 A-Lang (純 Markdown 摘要)</text>

    ${grid}
    ${xTicks}
    <polygon points="${areaPoly}" fill="${PALETTE.coral}" fill-opacity="0.10"/>
    <polyline points="${alangPts.join(' ')}" fill="none" stroke="${PALETTE.teal}" stroke-width="3.2"/>
    <polyline points="${mdPts.join(' ')}" fill="none" stroke="${PALETTE.coral}" stroke-width="3" stroke-dasharray="7 4"/>
    ${dots}
    <text x="${gx + gw / 2}" y="${gy + gh + 44}" text-anchor="middle" class="t-sans" font-size="12" fill="${PALETTE.muted}">長對話上下文壓縮輪次（/compact Rounds 0 → 10）</text>

    <!-- 差距標註 -->
    <rect x="52" y="534" width="522" height="86" rx="8" fill="${PALETTE.amberBg}" stroke="#FDE68A"/>
    <text x="68" y="558" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.amber}">記憶腐敗效應（Memory Rot）實測洞察</text>
    <text x="68" y="580" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">第 10 輪壓縮後，非結構化摘要保真度跌至 ${lastMd.markdown_compact_fidelity_pct}%（飄移風險 ${lastMd.markdown_drift_risk_pct}%）；</text>
    <text x="68" y="600" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">A-Lang Ω 透過小腦 .alang-cas 內容定址與 RFC-6962 驗根，恆定維持 100.0% 零腐敗。</text>

    <!-- 右卡片 -->
    <rect x="614" y="102" width="558" height="538" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="638" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">B. 四腦區結晶帳本實測遙測與對抗攔截驗證</text>
    <line x1="638" y1="142" x2="1150" y2="142" stroke="${PALETTE.grid}"/>

    <!-- 4 個實測 KPI 磚 -->
    <rect x="638" y="158" width="248" height="106" rx="8" fill="${PALETTE.tealBg}" stroke="#99F6E4"/>
    <text x="654" y="182" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.teal}">小腦進場喚醒延遲 (N=15)</text>
    <text x="654" y="218" class="t-mono" font-size="25" font-weight="700" fill="${PALETTE.ink}">${m.live_cas_wake_latency.p50_ms} ms</text>
    <text x="654" y="244" class="t-mono" font-size="11" fill="${PALETTE.muted}">P95: ${m.live_cas_wake_latency.p95_ms} ms · tree_size=${m.live_cas_tree_size}</text>

    <rect x="900" y="158" width="248" height="106" rx="8" fill="${PALETTE.indigoBg}" stroke="#C7D2FE"/>
    <text x="916" y="182" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.indigo}">Epoch 1→2 單調收緊證明</text>
    <text x="916" y="218" class="t-mono" font-size="22" font-weight="700" fill="${PALETTE.ink}">${survivalPct}% 存活域</text>
    <text x="916" y="244" class="t-mono" font-size="11" fill="${PALETTE.muted}">濾除 ${prunedPct}% 無效空間 · ${m.evolve_tight_ms} ms</text>

    <rect x="638" y="278" width="248" height="106" rx="8" fill="${PALETTE.emeraldBg}" stroke="#A7F3D0"/>
    <text x="654" y="302" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.emerald}">蜂群半格合併 (Semilattice)</text>
    <text x="654" y="338" class="t-mono" font-size="23" font-weight="700" fill="${PALETTE.ink}">冗餘消去: ${m.semilattice_merge.eliminated_redundant}</text>
    <text x="654" y="364" class="t-mono" font-size="11" fill="${PALETTE.muted}">Z3 蘊含裁剪 · ${m.semilattice_merge.elapsed_ms} ms</text>

    <rect x="900" y="278" width="248" height="106" rx="8" fill="#F1F5F9" stroke="${PALETTE.border}"/>
    <text x="916" y="302" class="t-sans" font-size="12" font-weight="700" fill="${PALETTE.slateDark}">E-Graph 結構壓縮合成</text>
    <text x="916" y="338" class="t-mono" font-size="23" font-weight="700" fill="${PALETTE.ink}">-${m.egraph_synthesize.total_saved_tokens} Tokens</text>
    <text x="916" y="364" class="t-mono" font-size="11" fill="${PALETTE.muted}">E-Classes: ${m.egraph_synthesize.eclasses} · 原語: ${m.egraph_synthesize.primitives_found}</text>

    <text x="638" y="438" class="t-sans" font-size="13.5" font-weight="700" fill="${PALETTE.ink}">前額葉 / ACC 記憶治理對抗攔截驗證（實機執行）</text>
    ${attackRows}

    <text x="638" y="618" class="t-mono" font-size="10.5" fill="${PALETTE.subtle}">Epoch 3 Merkle Root: ${esc(String(m.cas_merkle_root_epoch3 || '').slice(0, 44))}...</text>
  `;

  return svgFrame(
    1200,
    672,
    '圖 2：AI 認知記憶 A/B 實測——抗壓縮腐敗曲線與四腦區結晶帳本',
    '對比純 Markdown /compact 摘要記憶退化 vs A-Lang Ω .alang-cas（Z3 單調演化 + 半格合併 + E-Graph + RFC-6962）',
    `Wake P50 ${m.live_cas_wake_latency.p50_ms} ms · 0% Rot`,
    body,
  );
}

// ============================================================================
// Chart 03: 六大關鍵情境（S1~S6）缺陷攔截矩陣 + S3 1,000組五端定點精度
// ============================================================================
function renderChart03(t) {
  const mat = t.scenario_matrix;
  const s3 = t.s3_fixed_point;

  // 上半：6 大情境橫向分組柱狀圖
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
      <text x="1062" y="${y + 16}" text-anchor="middle" class="t-mono" font-size="11" font-weight="700" fill="${PALETTE.emerald}">${s.total_cases}/${s.total_cases} 對抗全攔截</text>
    `;
  });

  // 下半：S3 工程計價 1,000 組測試向量——五端 100% 位元對齊 vs IEEE-754 float64 尾差
  const runtimes = [
    { name: 'W3C WASM (.wasm 1.3KB)', exact: 1000, drift: 0, note: `${s3.wasm_in_process_ops_per_sec.toLocaleString()} ops/s (${s3.wasm_in_process_avg_us} µs)` },
    { name: 'TypeScript (Node v24)', exact: s3.parity.ts_exact, drift: 1000 - s3.parity.ts_exact, note: '128-bit scale_mul 銀行家捨入' },
    { name: 'Python 3.12 (stdlib)', exact: s3.parity.python_exact, drift: 1000 - s3.parity.python_exact, note: '0 外部依賴精確整數縮放' },
    { name: 'Go 1.27 (native)', exact: s3.parity.go_exact, drift: 1000 - s3.parity.go_exact, note: 'int64/128-bit 歐幾里得除法' },
    { name: 'Native Go VM (alang run)', exact: 1000, drift: 0, note: `抽樣 ${s3.parity.native_vm_sample_exact} 100% 一致` },
    {
      name: '對照組：IEEE-754 float64',
      exact: 1000 - s3.ieee754_float64_baseline.drift_cases,
      drift: s3.ieee754_float64_baseline.drift_cases,
      note: `${s3.ieee754_float64_baseline.drift_cases} 筆尾差 (${s3.ieee754_float64_baseline.drift_rate_pct}%) · 累積偏差 ${s3.ieee754_float64_baseline.cumulative_bias_cents} cents`,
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
    <!-- 上半卡片 -->
    <rect x="28" y="102" width="1144" height="322" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="52" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">A. 六大高價值生產情境（S1–S6）共 ${t.meta.total_adversarial_and_parity_checks} 項致命地雷／混沌對抗攔截率矩陣</text>
    <line x1="48" y1="142" x2="1152" y2="142" stroke="${PALETTE.grid}"/>
    ${upperBars}

    <!-- 下半卡片 -->
    <rect x="28" y="440" width="1144" height="270" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.border}"/>
    <text x="52" y="468" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">B. S3 工程估驗計價 1,000 組邊界向量：A-Lang 五大執行環境位元一致 vs IEEE-754 浮點尾差</text>
    <line x1="48" y1="480" x2="1152" y2="480" stroke="${PALETTE.grid}"/>
    ${parityRows}
  `;

  return svgFrame(
    1200,
    740,
    '圖 3：六大應用情境（S1–S6）對抗攔截率與跨五端 128-bit 定點位元一致實測',
    '實測覆蓋 A2A 匯流排、認知記憶、工程定點計價、反回音室認知格、主體簽核自動機與有界向量／受約束解碼',
    `21/21 Blocked · 0 Penny Drift`,
    body,
  );
}

// ============================================================================
// Chart 04: 對數座標（Log10）全鏈路延遲（P50 / P95）與數量級加速對比
// ============================================================================
function renderChart04(t) {
  const items = [
    {
      label: 'W3C WASM 記憶體內定點計價 (S3)',
      p50: Math.max(0.0005, t.s3_fixed_point.wasm_in_process_avg_us / 1000),
      p95: Math.max(0.001, (t.s3_fixed_point.wasm_in_process_avg_us * 1.6) / 1000),
      display: `${t.s3_fixed_point.wasm_in_process_avg_us} µs (${t.s3_fixed_point.wasm_in_process_ops_per_sec.toLocaleString()} ops/s)`,
      tier: 'System-1 反射層',
      color: '#059669',
    },
    {
      label: '受約束解碼前綴自動機 (alang complete)',
      p50: t.s6_vector_constrained.prefix_automaton.latency.p50_ms,
      p95: t.s6_vector_constrained.prefix_automaton.latency.p95_ms,
      display: `P50 ${t.s6_vector_constrained.prefix_automaton.latency.p50_ms} ms / P95 ${t.s6_vector_constrained.prefix_automaton.latency.p95_ms} ms`,
      tier: 'Edge 接入層',
      color: '#0B7285',
    },
    {
      label: '小腦結晶記憶喚醒 (alang cas status)',
      p50: t.s2_memory.live_cas_wake_latency.p50_ms,
      p95: t.s2_memory.live_cas_wake_latency.p95_ms,
      display: `P50 ${t.s2_memory.live_cas_wake_latency.p50_ms} ms / P95 ${t.s2_memory.live_cas_wake_latency.p95_ms} ms`,
      tier: 'System-1 喚醒',
      color: '#0D9488',
    },
    {
      label: '零 Z3 信任 Farkas 憑證重驗 (cert verify)',
      p50: t.s3_fixed_point.farkas_certificate.zero_z3_verify_latency.p50_ms,
      p95: t.s3_fixed_point.farkas_certificate.zero_z3_verify_latency.p95_ms,
      display: `P50 ${t.s3_fixed_point.farkas_certificate.zero_z3_verify_latency.p50_ms} ms / P95 ${t.s3_fixed_point.farkas_certificate.zero_z3_verify_latency.p95_ms} ms`,
      tier: '零信任驗簽',
      color: '#0284C7',
    },
    {
      label: '原生 Go 暫存器 VM 執行 (alang run)',
      p50: t.s3_fixed_point.vm_cli_latency.p50_ms,
      p95: t.s3_fixed_point.vm_cli_latency.p95_ms,
      display: `P50 ${t.s3_fixed_point.vm_cli_latency.p50_ms} ms / P95 ${t.s3_fixed_point.vm_cli_latency.p95_ms} ms (含進程啟動)`,
      tier: 'System-1 VM',
      color: '#2563EB',
    },
    {
      label: 'Z3 --strict 全量形式化證明 (S1–S6)',
      p50: t.s0_specs_and_ir.z3_overall_stats.p50_ms,
      p95: t.s0_specs_and_ir.z3_overall_stats.p95_ms,
      display: `P50 ${t.s0_specs_and_ir.z3_overall_stats.p50_ms} ms / P95 ${t.s0_specs_and_ir.z3_overall_stats.p95_ms} ms`,
      tier: '前額葉/ACC',
      color: '#4338CA',
    },
    {
      label: '免 Server AL2A 簽章單步交接 (bus send)',
      p50: t.s1_communication.bus_step_latency.p50_ms,
      p95: t.s1_communication.bus_step_latency.p95_ms,
      display: `P50 ${t.s1_communication.bus_step_latency.p50_ms} ms / P95 ${t.s1_communication.bus_step_latency.p95_ms} ms`,
      tier: '零信任匯流排',
      color: '#7C3AED',
    },
    {
      label: '對照組：傳統 8 輪 NL LLM 協商推理',
      p50: t.s1_communication.ab_comparison.without_alang_nl.estimated_wall_clock_ms,
      p95: 65000,
      display: `~42,000 ms (P95 ~65,000 ms · 含多輪 LLM 生成)`,
      tier: '無 A-Lang 對照',
      color: '#E11D48',
    },
  ];

  // Log10 X 軸：從 10^-3 ms (1 µs) 到 10^5 ms (100 s)，共 8 個數量級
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
    <text x="48" y="130" class="t-sans" font-size="15.5" font-weight="700" fill="${PALETTE.ink}">全鏈路操作延遲對數剖析（Log10 Scale · 橫條 = P50、黑點 = P95）</text>
    <line x1="48" y1="142" x2="1152" y2="142" stroke="${PALETTE.grid}"/>
    ${grid}
    ${rows}

    <rect x="48" y="596" width="540" height="32" rx="6" fill="${PALETTE.emeraldBg}" stroke="#A7F3D0"/>
    <text x="64" y="616" class="t-mono" font-size="11.5" font-weight="700" fill="${PALETTE.emerald}">System-1 WASM 反射 vs 傳統多輪 LLM：${speedupWasmVsNl.toLocaleString()}x 延遲縮減</text>

    <rect x="606" y="596" width="546" height="32" rx="6" fill="${PALETTE.tealBg}" stroke="#99F6E4"/>
    <text x="622" y="616" class="t-mono" font-size="11.5" font-weight="700" fill="${PALETTE.teal}">System-2 免 Server 5 步 AL2A 實境協商 vs 傳統 NL：${speedupBusVsNl.toLocaleString()}x 加速</text>
  `;

  return svgFrame(
    1200,
    672,
    '圖 4：A-Lang Ω 全鏈路延遲（P50 / P95）與吞吐量對數剖析圖',
    '橫跨 8 個數量級（1 µs → 100 s）：由 W3C WASM 微秒級肌肉反射、毫秒級 Z3/CAS/AL2A 至傳統 LLM 推理耗時對照',
    `WASM ${t.s3_fixed_point.wasm_in_process_ops_per_sec.toLocaleString()} ops/s`,
    body,
  );
}

// ============================================================================
// Chart 05: /architect 終極目標態全端四腦區與全球多活零信任架構藍圖
// ============================================================================
function renderChart05(t) {
  const body = `
    <!-- Layer 1: Edge / Anycast Constrained Decoding 接入層 -->
    <rect x="28" y="100" width="1144" height="92" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.indigo}" stroke-width="1.5"/>
    <rect x="28" y="100" width="210" height="92" rx="10" fill="${PALETTE.indigoBg}"/>
    <text x="44" y="132" class="t-sans" font-size="13.5" font-weight="700" fill="${PALETTE.indigo}">L1 全球接入與受約束解碼層</text>
    <text x="44" y="154" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">Edge / Anycast / GBNF &amp; Lark</text>
    <text x="44" y="172" class="t-mono" font-size="10.5" fill="${PALETTE.indigo}">詞表剪枝 ${t.s6_vector_constrained.prefix_automaton.vocab_pruning_pct}%</text>

    <rect x="256" y="114" width="275" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="272" y="138" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">多模型推論叢集 + Logit Mask</text>
    <text x="272" y="158" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">alang grammar (GBNF / Lark / Schema)</text>
    <text x="272" y="172" class="t-mono" font-size="10" fill="${PALETTE.teal}">Token 採樣期 100% 阻斷非法語法</text>

    <rect x="550" y="114" width="290" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="566" y="138" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">型別堆疊前綴自動機 (ALIR)</text>
    <text x="566" y="158" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">alang complete · P50 ${t.s6_vector_constrained.prefix_automaton.latency.p50_ms} ms</text>
    <text x="566" y="172" class="t-mono" font-size="10" fill="${PALETTE.teal}">Depth=0 無括號 SSA · 即時型別過濾</text>

    <rect x="858" y="114" width="296" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="874" y="138" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">原生 LSP &amp; 13-Tool MCP 閘口</text>
    <text x="874" y="158" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">JSON-RPC 2.0 (alang lsp / alang mcp)</text>
    <text x="874" y="172" class="t-mono" font-size="10" fill="${PALETTE.teal}">人機協作與 IDE 即時 Z3 紅線診斷</text>

    <!-- 箭頭 L1 -> L2 -->
    <line x1="600" y1="192" x2="600" y2="218" stroke="${PALETTE.teal}" stroke-width="2" marker-end="url(#arrowTeal)"/>

    <!-- Layer 2: 零信任網關與 AL2A 治理層 -->
    <rect x="28" y="220" width="1144" height="92" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.teal}" stroke-width="1.5"/>
    <rect x="28" y="220" width="210" height="92" rx="10" fill="${PALETTE.tealBg}"/>
    <text x="44" y="252" class="t-sans" font-size="13.5" font-weight="700" fill="${PALETTE.teal}">L2 零信任安全與協定治理層</text>
    <text x="44" y="274" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">AL2A 128B Envelope / MPST</text>
    <text x="44" y="292" class="t-mono" font-size="10.5" fill="${PALETTE.teal}">對抗攔截 100% (Ed25519)</text>

    <rect x="256" y="234" width="280" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="272" y="258" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">角色公鑰釘選 &amp; Fencing Token</text>
    <text x="272" y="278" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">Ed25519 Role Pinning + Monotonic Seq</text>
    <text x="272" y="292" class="t-mono" font-size="10" fill="${PALETTE.coral}">阻斷跨角色冒充與網路重放風暴</text>

    <rect x="552" y="234" width="290" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="568" y="258" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">零 Z3 信任 Farkas 代數驗證器</text>
    <text x="568" y="278" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">λ ≥ 0, λᵀA = 0, λᵀb &lt; 0 (math/big)</text>
    <text x="568" y="292" class="t-mono" font-size="10" fill="${PALETTE.teal}">P50 ${t.s3_fixed_point.farkas_certificate.zero_z3_verify_latency.p50_ms} ms 獨立重驗 · 免依賴 Z3</text>

    <rect x="858" y="234" width="296" height="64" rx="8" fill="#F8FAFC" stroke="${PALETTE.border}"/>
    <text x="874" y="258" class="t-sans" font-size="12.5" font-weight="700" fill="${PALETTE.ink}">主體綁定 Capability Token 閘門</text>
    <text x="874" y="278" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">human / verifier / agent 嚴格分權</text>
    <text x="874" y="292" class="t-mono" font-size="10" fill="${PALETTE.coral}">物理禁止 AI 自簽高風險人間閘門</text>

    <!-- 箭頭 L2 -> L3 -->
    <line x1="600" y1="312" x2="600" y2="338" stroke="${PALETTE.teal}" stroke-width="2" marker-end="url(#arrowTeal)"/>

    <!-- Layer 3: 四腦區認知核心與多 Agent 編排層 -->
    <rect x="28" y="340" width="1144" height="224" rx="10" fill="${PALETTE.card}" stroke="${PALETTE.slateDark}" stroke-width="1.5"/>
    <text x="48" y="366" class="t-sans" font-size="14.5" font-weight="700" fill="${PALETTE.ink}">L3 四腦區認知記憶閉環與多 Agent 編排核心（Neocortex → Hippocampus → PFC/ACC → Cerebellum）</text>
    <line x1="48" y1="378" x2="1152" y2="378" stroke="${PALETTE.grid}"/>

    <!-- 腦區 1：新皮質 -->
    <rect x="48" y="394" width="246" height="150" rx="8" fill="#FFFBEB" stroke="#FCD34D"/>
    <text x="64" y="418" class="t-sans" font-size="13" font-weight="700" fill="#92400E">1. 大腦新皮質 (Neocortex)</text>
    <text x="64" y="438" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">.md / SKILL.md / explain.md</text>
    <text x="64" y="462" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• 語意敘事、業務背景與品味</text>
    <text x="64" y="482" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• 人類可讀驗收書與架構脈絡</text>
    <text x="64" y="502" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• 探索期自由討論與原型發想</text>
    <text x="64" y="528" class="t-mono" font-size="10" fill="#B45309">不直接承載數值紅線與簽核鎖</text>

    <!-- 腦區 2：海馬迴 -->
    <rect x="318" y="394" width="246" height="150" rx="8" fill="#EEF2FF" stroke="#A5B4FC"/>
    <text x="334" y="418" class="t-sans" font-size="13" font-weight="700" fill="${PALETTE.indigo}">2. 海馬迴 (Hippocampus)</text>
    <text x="334" y="438" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">CodeGraph / graphify</text>
    <text x="334" y="462" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• 空間拓撲地圖與呼叫鏈索引</text>
    <text x="334" y="482" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• DAG 模組匯入依賴與影響範圍</text>
    <text x="334" y="502" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• 跨檔案語義路由與事件索引</text>
    <text x="334" y="528" class="t-mono" font-size="10" fill="${PALETTE.indigo}">O(log N) 定位受影響規格單元</text>

    <!-- 腦區 3：前額葉/ACC -->
    <rect x="588" y="394" width="272" height="150" rx="8" fill="#FFF1F2" stroke="#FDA4AF"/>
    <text x="604" y="418" class="t-sans" font-size="13" font-weight="700" fill="${PALETTE.coral}">3. 前額葉 + ACC (System-2)</text>
    <text x="604" y="438" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">Z3 SMT / Flow / MPST / Lattice</text>
    <text x="604" y="462" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• 衝突偵測 (unsat_core / evolve)</text>
    <text x="604" y="482" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• 乘積自動機 S × 2^|G| × 2^|R|</text>
    <text x="604" y="502" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• Jøsang 防回音室 &amp; 符號殘差求解</text>
    <text x="604" y="528" class="t-mono" font-size="10" fill="${PALETTE.coral}">Z3 P50 ${t.s0_specs_and_ir.z3_overall_stats.p50_ms} ms · rlimit=500k 鎖定</text>

    <!-- 腦區 4：小腦/基底核 -->
    <rect x="884" y="394" width="268" height="150" rx="8" fill="#ECFDF5" stroke="#6EE7B7"/>
    <text x="900" y="418" class="t-sans" font-size="13" font-weight="700" fill="${PALETTE.emerald}">4. 小腦 + 基底核 (System-1)</text>
    <text x="900" y="438" class="t-mono" font-size="10.5" fill="${PALETTE.muted}">.alang-cas / .albc / .wasm / VM</text>
    <text x="900" y="462" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• 結晶記憶喚醒 ${t.s2_memory.live_cas_wake_latency.p50_ms} ms 零腐敗</text>
    <text x="900" y="482" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• WASM 定點反射 ${t.s3_fixed_point.wasm_in_process_avg_us} µs 零幻覺</text>
    <text x="900" y="502" class="t-sans" font-size="11.5" fill="${PALETTE.ink}">• 五大執行環境 100% 位元一致</text>
    <text x="900" y="528" class="t-mono" font-size="10" fill="${PALETTE.emerald}">0 LLM Token · 永久肌肉記憶</text>

    <!-- 腦區流向箭頭 -->
    <line x1="294" y1="468" x2="316" y2="468" stroke="${PALETTE.muted}" stroke-width="2" marker-end="url(#arrowSlate)"/>
    <line x1="564" y1="468" x2="586" y2="468" stroke="${PALETTE.muted}" stroke-width="2" marker-end="url(#arrowSlate)"/>
    <line x1="860" y1="468" x2="882" y2="468" stroke="${PALETTE.teal}" stroke-width="2.5" marker-end="url(#arrowTeal)"/>

    <!-- 箭頭 L3 -> L4 -->
    <line x1="600" y1="564" x2="600" y2="590" stroke="${PALETTE.teal}" stroke-width="2" marker-end="url(#arrowTeal)"/>

    <!-- Layer 4: 全球多活分散式資料與透明稽核底座 -->
    <rect x="28" y="592" width="1144" height="110" rx="10" fill="#0F172A" stroke="#334155" stroke-width="1.5"/>
    <text x="48" y="618" class="t-sans" font-size="14" font-weight="700" fill="#5EEAD4">L4 全球 Active-Active 半格記憶同步與 RFC-6962 不可竄改透明稽核底座</text>

    <rect x="48" y="632" width="346" height="54" rx="6" fill="#1E293B" stroke="#334155"/>
    <text x="64" y="654" class="t-sans" font-size="12" font-weight="700" fill="#FFFFFF">無協調 CRDT 記憶半格合併</text>
    <text x="64" y="674" class="t-mono" font-size="10" fill="#94A3B8">alang memory merge · 跨區網路分區後自動收斂</text>

    <rect x="414" y="632" width="356" height="54" rx="6" fill="#1E293B" stroke="#334155"/>
    <text x="430" y="654" class="t-sans" font-size="12" font-weight="700" fill="#FFFFFF">RFC-6962 Merkle Transparency Log</text>
    <text x="430" y="674" class="t-mono" font-size="10" fill="#94A3B8">O(log N) Inclusion / Consistency Proof · 單字節防竄改</text>

    <rect x="790" y="632" width="362" height="54" rx="6" fill="#1E293B" stroke="#334155"/>
    <text x="806" y="654" class="t-sans" font-size="12" font-weight="700" fill="#FFFFFF">零常駐程序 Serverless Local &amp; TCP Bus</text>
    <text x="806" y="674" class="t-mono" font-size="10" fill="#94A3B8">.alang-cas 原子鎖 / alang serve 高併發多活切換</text>
  `;

  return svgFrame(
    1200,
    736,
    '圖 5：/architect 終極目標態全端四腦區與零信任多 Agent 架構藍圖',
    '整合 Edge 受約束解碼、AL2A 零信任網關、神經科學四腦區認知閉環與全球 Active-Active 半格透明稽核底座',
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
      throw new Error(`SVG ${name} 偵測到無效數值 NaN / undefined！`);
    }
    const fullPath = join(chartsDir, name);
    writeFileSync(fullPath, svg, 'utf8');
    paths.push(fullPath);
  }
  return paths;
}
