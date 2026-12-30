/**
 * A-Lang Omega GitHub README editorial visual asset generator (zero external dependencies).
 * Style principles: warm paper #FAF8F4, single accent #0B7285, transparent adaptive wordmark,
 * flat low-saturation badges, with no dark gradient cards, glow halos, background grids, or nested colored boxes.
 */

import { mkdirSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const assetsDir = dirname(fileURLToPath(import.meta.url));
const badgesDir = join(assetsDir, 'badges');
mkdirSync(badgesDir, { recursive: true });

const SANS_ZH = `'Noto Sans TC', 'Microsoft JhengHei', 'PingFang TC', 'IBM Plex Sans', system-ui, -apple-system, sans-serif`;
const SANS_EN = `'IBM Plex Sans', -apple-system, BlinkMacSystemFont, 'Segoe UI', Helvetica, Arial, sans-serif`;
const MONO = `'JetBrains Mono', ui-monospace, SFMono-Regular, 'Cascadia Code', Consolas, monospace`;

function esc(s) {
  return String(s)
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;');
}

/** Estimate 11px badge text width (distinguishing full-width CJK and half-width chars) to keep text centered without overflow. */
function estimateBadgeTextWidth(text) {
  let w = 0;
  for (const ch of text) {
    const code = ch.codePointAt(0) ?? 0;
    if (code > 0x2e80) {
      w += 11.4;
    } else if (ch === ' ') {
      w += 3.6;
    } else if (ch === '·' || ch === '.' || ch === '-' || ch === 'i' || ch === 'l' || ch === '1') {
      w += 4.6;
    } else if (ch >= 'A' && ch <= 'Z') {
      w += 7.4;
    } else {
      w += 6.4;
    }
  }
  return Math.ceil(w);
}

/** 1. Transparent wordmark embedding the official negative-space Omega crystal logo with GitHub light/dark mode adaptation. */
function renderWordmark() {
  return `<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 268 56" width="268" height="56" role="img" aria-labelledby="title">
  <title id="title">A-Lang Ω</title>
  <style>
    :root { --ink: #16181d; --mark: #0b7285; }
    @media (prefers-color-scheme: dark) {
      :root { --ink: #f2f4f7; --mark: #2dd4bf; }
    }
  </style>
  <!-- Official A-Lang Omega negative-space faceted crystal mark (from docs/assets/alang-logo.svg) -->
  <g transform="translate(2, 3) scale(0.31)">
    <polygon points="98,14 26,64 46,138 72,138 72,158 22,158 14,138 14,60 98,4" fill="#0B7285"/>
    <polygon points="98,14 170,64 150,138 124,138 124,158 174,158 182,138 182,60 98,4" fill="#14B8A6"/>
    <polygon points="98,14 26,64 62,84 98,52" fill="#5EEAD4"/>
    <polygon points="98,14 98,52 134,84 170,64" fill="#2DD4BF"/>
    <polygon points="26,64 62,84 58,138 46,138" fill="#0F766E"/>
    <polygon points="170,64 150,138 138,138 134,84" fill="#0D9488"/>
    <polygon points="22,158 78,158 78,134 58,134 46,138" fill="#0B7285"/>
    <polygon points="174,158 118,158 118,134 138,134 150,138" fill="#14B8A6"/>
  </g>
  <!-- Clean wordmark -->
  <text x="72" y="39" font-family="${SANS_EN}" font-size="31" font-weight="700" letter-spacing="-0.6" fill="var(--ink)">A-Lang <tspan fill="var(--mark)" font-weight="600">Ω</tspan></text>
</svg>
`;
}

/** 2. Muted two-tone flat badge (inspired by openmotion/docs/readme/badges/*.svg). */
function renderBadge(label, value, valueBg = '#1f4e5f', lang = 'en') {
  const padX = 9;
  const lw = estimateBadgeTextWidth(label) + padX * 2;
  const vw = estimateBadgeTextWidth(value) + padX * 2;
  const totalW = lw + vw;
  const font = lang === 'zh-TW' ? SANS_ZH : SANS_EN;
  return `<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" width="${totalW}" height="20" viewBox="0 0 ${totalW} 20" role="img" aria-label="${esc(label)}: ${esc(value)}">
  <title>${esc(label)}: ${esc(value)}</title>
  <clipPath id="r"><rect width="${totalW}" height="20" rx="3" fill="#fff"/></clipPath>
  <g clip-path="url(#r)" shape-rendering="crispEdges">
    <rect width="${lw}" height="20" fill="#4b5158"/>
    <rect x="${lw}" width="${vw}" height="20" fill="${valueBg}"/>
  </g>
  <g fill="#ffffff" text-anchor="middle" font-family="${font}" font-size="11" font-weight="500">
    <text x="${(lw / 2).toFixed(1)}" y="14">${esc(label)}</text>
    <text x="${(lw + vw / 2).toFixed(1)}" y="14">${esc(value)}</text>
  </g>
</svg>
`;
}

/** 3. Warm-paper minimalist workflow pipeline diagram (no inner boxes, pure typography + hairline arrows, inspired by openmotion diagrams). */
function renderWorkflow(cfg) {
  const font = cfg.lang === 'zh-TW' ? SANS_ZH : SANS_EN;
  const inXs = [200, 540, 880];
  const stXs = [142, 404, 672, 938];
  const arrowSegs = [
    [226, 304],
    [496, 574],
    [764, 842],
  ];

  const inputsMarkup = cfg.inputs
    .map((item, i) => {
      const x = inXs[i];
      return `    <text x="${x}" y="114" font-size="17" font-weight="700" fill="#16181D">${esc(item.title)}</text>
    <text x="${x}" y="138" font-size="13.5" font-weight="400" fill="#4E5D63">${esc(item.sub)}</text>
    <path d="M ${x} 150 V 172" fill="none" stroke="#3D4F56" stroke-width="1.5"/>`;
    })
    .join('\n');

  const stagesMarkup = cfg.stages
    .map((item, i) => {
      const x = stXs[i];
      const titleFill = item.accent ? '#0B7285' : '#16181D';
      return `    <text x="${x}" y="244" font-size="18.5" font-weight="700" fill="${titleFill}">${esc(item.title)}</text>
    <text x="${x}" y="270" font-size="13.5" font-weight="400" fill="#4E5D63">${esc(item.sub)}</text>`;
    })
    .join('\n');

  const arrowsMarkup = arrowSegs
    .map(([x1, x2]) => `    <path d="M ${x1} 238 H ${x2}" fill="none" stroke="#3D4F56" stroke-width="1.5" marker-end="url(#chev)"/>`)
    .join('\n');

  return `<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 356" width="1080" height="356" role="img" aria-labelledby="wf-title wf-desc">
  <title id="wf-title">${esc(cfg.title)}</title>
  <desc id="wf-desc">${esc(cfg.footnote)}</desc>
  <defs>
    <marker id="chev" viewBox="0 0 8 8" refX="6.5" refY="4" markerWidth="6.5" markerHeight="6.5" orient="auto">
      <path d="M 1.2 1.2 L 6.2 4 L 1.2 6.8" fill="none" stroke="#3D4F56" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"/>
    </marker>
  </defs>

  <rect x="0.5" y="0.5" width="1079" height="355" rx="6" fill="#FAF8F4" stroke="#E4DFD5" stroke-width="1"/>

  <g font-family="${font}" text-anchor="middle">
    <text x="540" y="54" font-size="24" font-weight="700" fill="#16181D">${esc(cfg.title)}</text>

${inputsMarkup}

    <!-- Converging connectors -->
    <path d="M 200 172 H 880" fill="none" stroke="#3D4F56" stroke-width="1.5"/>
    <path d="M 540 172 V 206" fill="none" stroke="#3D4F56" stroke-width="1.5" marker-end="url(#chev)"/>

    <!-- Four-stage main pipeline -->
${stagesMarkup}
${arrowsMarkup}

    <!-- Bottom hairline divider and footnote -->
    <line x1="48" y1="302" x2="1032" y2="302" stroke="#E4DFD5" stroke-width="1"/>
    <text x="540" y="330" font-size="13.5" font-weight="400" fill="#5B696E">${esc(cfg.footnote)}</text>
  </g>
</svg>
`;
}

/** Helper: round a number to 2 decimal places and strip trailing zeros for clean SVG coordinates. */
function fmt(n) {
  return Number(n.toFixed(2));
}

/** Helper: draw a horizontal faceted crystal prism bar using the 6-color palette from alang-logo.svg (no glow, no shadow). */
function renderCrystalBar(x, y, w, h = 20) {
  const y0 = y;
  const y1 = y + h;
  const ym = y + h / 2;
  const yu = y + h * 0.28;
  const yl = y + h * 0.72;

  const leftChamfer = Math.min(4, +(w * 0.18).toFixed(1));
  const tipLen = Math.min(10, Math.max(6, Math.round(w * 0.26)));

  const x0 = x;
  const xL = x + leftChamfer;
  const xR = x + w - tipLen;
  const xTip = x + w;

  const inL = Math.min(xL + 4.5, x + w * 0.33);
  const inR = Math.max(inL + 2, xR - 3.5);
  const N = Math.max(1, Math.round((inR - inL) / 50));

  const r = [];
  const t = [];
  const b = [];
  for (let k = 0; k <= N; k++) {
    const rk = inL + ((inR - inL) * k) / N;
    r.push(rk);
    if (k === 0) {
      t.push(xL);
      b.push(xL);
    } else if (k === N) {
      t.push(xR);
      b.push(xR);
    } else {
      t.push(Math.min(xR - 2.5, Math.max(xL + 2.5, rk + (k % 2 === 1 ? 6.5 : -5.5))));
      b.push(Math.min(xR - 2.5, Math.max(xL + 2.5, rk + (k % 2 === 1 ? -5.5 : 6.5))));
    }
  }

  const pts = (...pairs) => pairs.map(([px, py]) => `${fmt(px)},${fmt(py)}`).join(' ');
  const poly = (coords, fill) =>
    `      <polygon points="${coords}" fill="${fill}" stroke="#CCFBF1" stroke-opacity="0.5" stroke-width="0.55" stroke-linejoin="bevel"/>`;

  const facets = [];

  // 1. Left chamfered facets
  facets.push(poly(pts([x0, ym], [xL, y0], [r[0], yu]), '#5EEAD4'));
  facets.push(poly(pts([x0, ym], [r[0], yu], [r[0], yl]), '#2DD4BF'));
  facets.push(poly(pts([x0, ym], [r[0], yl], [xL, y1]), '#0F766E'));

  // 2. Middle polyhedral crystal prism
  for (let k = 0; k < N; k++) {
    // Top lit crown facet
    facets.push(poly(pts([t[k], y0], [t[k + 1], y0], [r[k + 1], yu], [r[k], yu]), k % 2 === 0 ? '#5EEAD4' : '#2DD4BF'));
    // Center refracted triangular facets
    if (k % 2 === 0) {
      facets.push(poly(pts([r[k], yu], [r[k + 1], yu], [r[k + 1], yl]), '#14B8A6'));
      facets.push(poly(pts([r[k], yu], [r[k + 1], yl], [r[k], yl]), '#0D9488'));
    } else {
      facets.push(poly(pts([r[k], yu], [r[k + 1], yu], [r[k], yl]), '#14B8A6'));
      facets.push(poly(pts([r[k + 1], yu], [r[k + 1], yl], [r[k], yl]), '#0B7285'));
    }
    // Bottom deep-teal shadow facet
    facets.push(poly(pts([r[k], yl], [r[k + 1], yl], [b[k + 1], y1], [b[k], y1]), k % 2 === 0 ? '#0B7285' : '#0F766E'));
  }

  // 3. Right pointed crystal tip facets
  facets.push(poly(pts([t[N], y0], [xTip, ym], [r[N], yu]), '#2DD4BF'));
  facets.push(poly(pts([r[N], yu], [xTip, ym], [r[N], yl]), '#14B8A6'));
  facets.push(poly(pts([r[N], yl], [xTip, ym], [b[N], y1]), '#0B7285'));

  // 4. Crisp outer contour line
  const outline = `      <polygon points="${pts([xL, y0], [xR, y0], [xTip, ym], [xR, y1], [xL, y1], [x0, ym])}" fill="none" stroke="#0B7285" stroke-width="0.7" stroke-linejoin="miter"/>`;

  return `    <g>\n${facets.join('\n')}\n${outline}\n    </g>`;
}

/** 4. Warm-paper editorial benchmark chart (matte gray baseline vs. faceted crystal bars, 4 core comparisons + 3 footnote facts). */
function renderBenchmark(cfg) {
  const font = cfg.lang === 'zh-TW' ? SANS_ZH : SANS_EN;
  const barX = 316;
  const maxBarW = 376;
  const valX = 708;

  const rowsMarkup = cfg.rows
    .map((row, idx) => {
      const topY = 110 + idx * 78;
      const baseW = Math.max(8, Math.round(maxBarW * row.baseRatio));
      const alangW = row.minW
        ? Math.max(row.minW, Math.round(maxBarW * row.alangRatio))
        : Math.max(20, Math.round(maxBarW * row.alangRatio));
      return `  <!-- Row ${idx + 1} -->
  <g>
    <text x="44" y="${topY + 15}" font-family="${font}" font-size="15" font-weight="700" fill="#16181D">${esc(row.label)}</text>
    <text x="44" y="${topY + 37}" font-family="${font}" font-size="12.5" font-weight="400" fill="#5B696E">${esc(row.sub)}</text>

    <!-- Baseline track & matte bar -->
    <rect x="${barX}" y="${topY + 1}" width="${maxBarW}" height="15" rx="2" fill="#EFECE6"/>
    <rect x="${barX}" y="${topY + 1}" width="${baseW}" height="15" rx="2" fill="#CEC9BE"/>
    <text x="${valX}" y="${topY + 13}" font-family="${MONO}, ${font}" font-size="12.5" font-weight="400" fill="#525E63">${esc(row.baseText)}</text>

    <!-- A-Lang track & faceted crystal prism bar -->
    <rect x="${barX}" y="${topY + 23}" width="${maxBarW}" height="20" rx="2" fill="#EFECE6"/>
${renderCrystalBar(barX, topY + 23, alangW, 20)}
    <text x="${valX}" y="${topY + 37.5}" font-family="${MONO}, ${font}" font-size="12.5" font-weight="600" fill="#0B7285">${esc(row.alangText)}</text>
  </g>`;
    })
    .join('\n\n');

  const footPositions = cfg.footPositions ?? [44, 430, 760];
  const footMarkup = cfg.facts
    .map((f, i) => {
      const x = footPositions[i];
      return `    <text x="${x}" y="444" font-family="${font}" font-size="13" font-weight="400" fill="#4E5D63">${esc(f.prefix)}<tspan font-family="${MONO}, ${font}" font-weight="700" fill="#16181D">${esc(f.strong)}</tspan>${esc(f.suffix)}</text>`;
    })
    .join('\n');

  return `<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 472" width="1080" height="472" role="img" aria-labelledby="bm-title bm-desc">
  <title id="bm-title">${esc(cfg.title)}</title>
  <desc id="bm-desc">${esc(cfg.subtitle)}</desc>

  <rect x="0.5" y="0.5" width="1079" height="471" rx="6" fill="#FAF8F4" stroke="#E4DFD5" stroke-width="1"/>

  <!-- Header and legend (matte bar vs. faceted crystal) -->
  <text x="44" y="46" font-family="${font}" font-size="20" font-weight="700" fill="#16181D">${esc(cfg.title)}</text>
  <text x="44" y="70" font-family="${font}" font-size="13" font-weight="400" fill="#5B696E">${esc(cfg.subtitle)}</text>

  <g font-family="${font}" font-size="12.5" fill="#4E5D63">
    <rect x="${cfg.legendX1}" y="33" width="13" height="13" rx="2" fill="#CEC9BE"/>
    <text x="${cfg.legendX1 + 19}" y="44">${esc(cfg.legendBase)}</text>
${renderCrystalBar(cfg.legendX2, 33, 22, 13)}
    <text x="${cfg.legendX2 + 28}" y="44" fill="#16181D" font-weight="600">${esc(cfg.legendAlang)}</text>
  </g>

  <line x1="44" y1="90" x2="1036" y2="90" stroke="#E4DFD5" stroke-width="1"/>

${rowsMarkup}

  <line x1="44" y1="414" x2="1036" y2="414" stroke="#E4DFD5" stroke-width="1"/>
  <g>
${footMarkup}
  </g>
</svg>
`;
}

// ---------- Generate all assets ----------

writeFileSync(join(assetsDir, 'alang-wordmark.svg'), renderWordmark(), 'utf8');

const zhBadges = [
  ['version.zh-TW.svg', '版本', 'v2.2.3', '#1f4e5f'],
  ['quickstart.zh-TW.svg', '線上教學', '10 分鐘上手', '#1f4e5f'],
  ['engine.zh-TW.svg', '核心引擎', 'Go 1.27 · 零依賴', '#2f3e46'],
  ['mcp.zh-TW.svg', 'MCP 工具', '內建 13 支', '#2f3e46'],
  ['targets.zh-TW.svg', '編譯目標', 'WASM · TS · Py · Go', '#1f4e5f'],
  ['license.zh-TW.svg', '授權', 'MIT', '#3b4248'],
];
for (const [file, l, v, bg] of zhBadges) {
  writeFileSync(join(badgesDir, file), renderBadge(l, v, bg, 'zh-TW'), 'utf8');
}

const enBadges = [
  ['version.svg', 'version', 'v2.2.3', '#1f4e5f'],
  ['quickstart.svg', 'guide', '10-min quickstart', '#1f4e5f'],
  ['engine.svg', 'engine', 'Go 1.27 · 0 deps', '#2f3e46'],
  ['mcp.svg', 'MCP', '13 built-in tools', '#2f3e46'],
  ['targets.svg', 'targets', 'WASM · TS · Py · Go', '#1f4e5f'],
  ['license.svg', 'license', 'MIT', '#3b4248'],
];
for (const [file, l, v, bg] of enBadges) {
  writeFileSync(join(badgesDir, file), renderBadge(l, v, bg, 'en'), 'utf8');
}

writeFileSync(
  join(assetsDir, 'alang-workflow.zh-TW.svg'),
  renderWorkflow({
    lang: 'zh-TW',
    title: '從一份規格，到數學證明與零幻覺執行',
    inputs: [
      { title: '業務規則與定點計價', sub: '明確數值邊界 · 128-bit 銀行家捨入' },
      { title: '跨對話結晶記憶', sub: '上鎖歷史紅線 · 防止壓縮後遺忘' },
      { title: '簽核流程與代理契約', sub: '人類專屬閘門 · 多代理防死鎖協定' },
    ],
    stages: [
      { title: '撰寫規格', sub: '單一 .alang 檔案' },
      { title: 'Z3 編譯期證明', sub: '毫秒內攔截矛盾與繞過', accent: true },
      { title: '寫入記憶帳本', sub: 'Merkle 驗真 · 13 ms 喚醒' },
      { title: '零依賴直出', sub: 'WASM · TS · Py · Go · VM' },
    ],
    footnote: '程式碼尚未執行前，先由數學證明把關邊界；硬化後的規則不消耗任何推論 Token。',
  }),
  'utf8',
);

writeFileSync(
  join(assetsDir, 'alang-workflow.svg'),
  renderWorkflow({
    lang: 'en',
    title: 'From one specification to formal proof and zero-drift execution',
    inputs: [
      { title: 'Rules & fixed-point math', sub: 'Explicit bounds · 128-bit banker rounding' },
      { title: 'Crystallized memory', sub: 'Locked invariants across /compact' },
      { title: 'Flows & agent contracts', sub: 'Human-only gates · deadlock-free MPST' },
    ],
    stages: [
      { title: 'Write spec', sub: 'Single .alang file' },
      { title: 'Prove in Z3', sub: 'Catch conflicts & bypasses', accent: true },
      { title: 'Commit ledger', sub: 'Merkle-verified · 13 ms recall' },
      { title: 'Emit & run', sub: 'WASM · TS · Py · Go · VM' },
    ],
    footnote: 'Boundaries are proved mathematically before code runs; crystallized rules execute with zero LLM tokens.',
  }),
  'utf8',
);

writeFileSync(
  join(assetsDir, 'alang-benchmark.zh-TW.svg'),
  renderBenchmark({
    lang: 'zh-TW',
    title: '真實專案實測：純 LLM 慣用開發 vs. 導入 A-Lang Ω',
    subtitle: '基於交通聯票系統雙克隆盲測與 156 KB 跨季文件壓測（相同硬體與模型環境實測）',
    legendX1: 710,
    legendX2: 900,
    legendBase: '純 LLM／原生手寫對照組',
    legendAlang: '導入 A-Lang Ω',
    footPositions: [44, 430, 760],
    rows: [
      {
        label: '跨代理報價協商（單筆耗時）',
        sub: '含底價保護與雙邊預算最佳化',
        baseRatio: 1.0,
        alangRatio: 0.57 / 37.05,
        minW: 24,
        baseText: '37.05 秒 · 4,682 Tokens',
        alangText: '0.57 秒 · 0 協商 Token（快 65×）',
      },
      {
        label: '跨季記憶喚醒（冷啟動閱讀量）',
        sub: '半年累積文件壓測 · 審核 5 筆邊界單',
        baseRatio: 1.0,
        alangRatio: 6.1 / 156.0,
        minW: 34,
        baseText: '讀 156.0 KB · 耗時 36.2 秒',
        alangText: '讀 6.1 KB · 15.4 秒（縮減 25.6×）',
      },
      {
        label: '建置＋30 筆線上協商總耗時',
        sub: '含前期規格投入（第 8 筆黃金交叉回本）',
        baseRatio: 1.0,
        alangRatio: 894 / 1664,
        baseText: '累計 1,664 秒',
        alangText: '累計 894 秒（淨省 770 秒／14 萬 Tokens）',
      },
      {
        label: '跨季紅線漂移與跳關攔截率',
        sub: '事後偷改折扣上限與繞過主管簽核盲測',
        baseRatio: 0.02,
        alangRatio: 1.0,
        baseText: '0% 編譯期把關（壓縮後靜默退化）',
        alangText: '100% Z3 編譯期攔截（0 漏放）',
      },
    ],
    facts: [
      { prefix: '100 組銀行家捨入對帳：', strong: '0 分位尾差', suffix: '（對照組 3.1% 誤差）' },
      { prefix: '跨對話記憶帳本喚醒：', strong: '13 ms', suffix: '（alang cas status）' },
      { prefix: '編譯碼反射審 5 單：', strong: '0.14 ms', suffix: '（0 Token）' },
    ],
  }),
  'utf8',
);

writeFileSync(
  join(assetsDir, 'alang-benchmark.svg'),
  renderBenchmark({
    lang: 'en',
    title: 'Real-project measurements: plain LLM workflow vs. A-Lang Ω',
    subtitle: 'Dual-clone blind trial on a live booking service + 156 KB multi-quarter memory stress test',
    legendX1: 720,
    legendX2: 904,
    legendBase: 'Plain LLM / hand-coded',
    legendAlang: 'With A-Lang Ω',
    footPositions: [44, 456, 776],
    rows: [
      {
        label: 'Multi-agent price negotiation',
        sub: 'Per deal · secret floor + optimal solve',
        baseRatio: 1.0,
        alangRatio: 0.57 / 37.05,
        minW: 24,
        baseText: '37.05 s · 4,682 tokens',
        alangText: '0.57 s · 0 deal tokens (65x faster)',
      },
      {
        label: 'Cold-start memory recall volume',
        sub: '6-month doc corpus · 5 boundary checks',
        baseRatio: 1.0,
        alangRatio: 6.1 / 156.0,
        minW: 34,
        baseText: '156.0 KB read · 36.2 s',
        alangText: '6.1 KB ledger · 15.4 s (25.6x smaller)',
      },
      {
        label: 'Build + 30 live deals total time',
        sub: 'Includes spec authoring (breaks even at #8)',
        baseRatio: 1.0,
        alangRatio: 894 / 1664,
        baseText: '1,664 s cumulative',
        alangText: '894 s (saves 770 s & 140k tokens)',
      },
      {
        label: 'Rule drift & gate-bypass block',
        sub: 'Silent cap loosening & skipped-approval CI',
        baseRatio: 0.02,
        alangRatio: 1.0,
        baseText: '0% compile-time block (silent drift)',
        alangText: '100% blocked by Z3 before run',
      },
    ],
    facts: [
      { prefix: '100 rounding checks: ', strong: '0 penny drift', suffix: ' (vs 3.1% float)' },
      { prefix: 'Merkle ledger wakeup: ', strong: '13 ms', suffix: ' (alang cas status)' },
      { prefix: 'Compiled reflex (5 orders): ', strong: '0.14 ms', suffix: ' (0 tokens)' },
    ],
  }),
  'utf8',
);

console.log('Generated all editorial SVG assets in docs/assets/ and docs/assets/badges/.');
