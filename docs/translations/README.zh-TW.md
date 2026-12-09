<div align="center">

<p>
  <img src="../../docs/assets/alang-banner.svg" alt="A-Lang Omega Logo Banner" width="860"/>
</p>

<h1>A-Lang Ω（<code>alang</code>）</h1>

<p><b>給 AI Agent 數學級的安全護欄、不會退化的結晶記憶與零信任協商契約——毫秒內完成 Z3 形式化證明，直出 WebAssembly、TypeScript、Python 3.12 與 Go。</b></p>

<p>
  <a href="https://lin830326.github.io/alang/quickstart.html"><b>10 分鐘 Quickstart 與手冊網站</b></a>
  ·
  <a href="../../site/llms.txt"><code>llms.txt</code></a>
  ·
  <a href="../../README.md">English</a>
  ·
  <a href="README.zh-TW.md">繁體中文</a>
</p>

<p>
  <a href="../../CHANGELOG.md"><img src="https://img.shields.io/badge/version-2.2.1%20(%CE%A9)-0b7285" alt="Version 2.2.1 (Omega)"/></a>
  <a href="https://lin830326.github.io/alang/quickstart.html"><img src="https://img.shields.io/badge/Docs-Quickstart%20%26%20Manual-0b7285" alt="Quickstart and Manual"/></a>
  <a href="../../go/"><img src="https://img.shields.io/badge/Go-1.27%20(0%20external%20deps)-00ADD8?logo=go&logoColor=white" alt="Go 1.27"/></a>
  <a href="../../go/internal/alang/mcp.go"><img src="https://img.shields.io/badge/MCP-13%20Built--in%20Tools-1f2937" alt="MCP 13 Built-in Tools"/></a>
  <a href="../../go/internal/alang/"><img src="https://img.shields.io/badge/Targets-WASM%20%C2%B7%20TS%20%C2%B7%20Py%203.12%20%C2%B7%20Go%20%C2%B7%20Skill-118d4f" alt="Targets"/></a>
  <a href="../../LICENSE"><img src="https://img.shields.io/badge/License-MIT-blue" alt="License: MIT"/></a>
</p>

</div>

---

AI 很擅長讀檔案、寫文案與探索架構，但在長對話壓縮（`/compact`）之後還是會遺忘紅線、偶爾把浮點金額算差一分，甚至在寫流程時不小心繞過主管簽核。

**A-Lang Ω** 是一套專為人機協作設計的極簡規格語言（`.alang`），讓 **Z3 在程式碼執行前先完成數學證明**。把業務檢核規則、精準定點計價、長期記憶不變量、簽核狀態機與跨 Agent 協商契約寫進同一份規格——毫秒內抓出矛盾與繞過漏洞、下沉結晶進 Merkle 透明帳本（`.alang-cas`），再直接編譯成零依賴的原生程式碼與 WebAssembly。

### 為什麼團隊與 AI Agent 需要 A-Lang Ω

- **終結 AI 記憶漂移與靜默算數 Bug。** 所有 `int`、定點小數 `decimal`（`1..6` 位小數、128-bit 銀行家捨入 `scale_mul`）與有界陣列 `vec` 都強制宣告邊界；Z3 在編譯期直接攔截規則矛盾（`unsat_core`）、死條件、輸出溢位、陣列越界（`at`），以及未經驗證的 AI 推測（`claim`）偷渡進高可信輸出（`E_EPISTEMIC_TAINT_VIOLATION`）。
- **四腦區認知記憶架構（`alang-memory`）。** 將 `.md` 敘事脈絡（新皮質）、知識圖譜（海馬迴）、Z3 衝突煞車與不可自簽閘門（前額葉／前扣帶迴），與 `.alang-cas` Merkle 帳本及 `< 25 ms` 原生 VM／`.wasm` 肌肉反射（小腦／基底核）分工整合；新開對話或 `/compact` 後，一行 `alang cas status` 就能在 15 毫秒內完整喚醒所有已上鎖的規則紅線。
- **免 Server 零信任多 Agent 交接（`alang bus`）。** 支援防死鎖多方協定（`protocol`）、Ed25519 角色公鑰釘選、128-byte `AL2A` 簽章信封、零 Z3 信任 Farkas 代數證明憑證（`alang cert`），以及使用本地原子鎖的 Serverless 匯流排——`/swarm` 多代理協作不必額外開背景常駐 Server。

<p align="center">
  <img src="../../docs/assets/alang-pipeline.zh-TW.svg" alt="A-Lang Omega 核心運作管線圖" width="880"/>
</p>

---

## 四腦區認知記憶分工

| 大腦認知分層 | 專案對應載體 | 負責任務 | 喚醒與執行方式 |
|---|---|---|---|
| **1. 大腦新皮質** | `.md`（`docs/`、`SKILL.md`） | 語言敘事、背景脈絡、語氣溫度與設計品味 | 人類與 LLM 閱讀 |
| **2. 海馬迴** | CodeGraph / `graphify` | 檔案相依、函式呼叫鏈與系統空間拓撲 | 知識圖譜查詢 |
| **3. 前額葉＋前扣帶迴** | A-Lang `Z3` / `evolve` / `flow` / `protocol` | 抓新舊記憶矛盾（`unsat_core`）、強制人類簽核煞車 | `alang check --z3 --strict` |
| **4. 小腦＋基底核** | `.alang-cas/` + `.albc` / `.wasm` / 原生 VM | 已硬化之數值紅線與零幻覺肌肉反射（`< 25 ms`） | `alang cas status` / `alang run` |

<p align="center">
  <img src="../benchmarks/charts/05_end_state_four_brain_architecture.svg" alt="四腦區認知記憶與零信任多 Agent 架構藍圖" width="880"/>
</p>

本倉庫本身已完整實機 Dogfooding：詳見 [docs/COGNITIVE_MEMORY.md](../COGNITIVE_MEMORY.md)、[specs/alang_cognitive_architecture.alang](../../specs/alang_cognitive_architecture.alang) 與 [skills/alang-memory/SKILL.md](../../skills/alang-memory/SKILL.md)。

---

## 30 秒快速上手

> 想一步一步跟著實作？直接打開互動式 **[10 分鐘 A-Lang Quickstart 教學頁](https://lin830326.github.io/alang/quickstart.html)**（或把 [`site/llms.txt`](../../site/llms.txt) 直接交給你的 AI 助手）。

### 1. 一鍵安裝（純 Go 執行檔 ＋ 雙技能同步 ＋ 13 支 MCP 工具）

```powershell
# Windows (PowerShell 5.1+)
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/install.ps1
```

```bash
# macOS / Linux
bash scripts/install.sh
```

安裝腳本會自動編譯零外部依賴的 `alang` 單一執行檔，同步 `alang` 與 `alang-memory` 兩份全域技能至 Antigravity / Claude Code / Codex，並自動寫入 **13 支工具的標準 stdio MCP Server**（`alang mcp`）。

### 2. v2.2.0 核心工作流

```bash
# 毫秒級喚醒小腦結晶記憶並驗證 RFC-6962 Merkle 完整性
alang cas status --store .alang-cas

# 以 Z3 嚴格驗證規格（跨檔 DAG import、向量量詞、定點計價、狀態機與協定）
alang check examples/omega_v2_fleet.alang --z3 --strict

# 編譯為 WebAssembly (.wasm)、TypeScript、Python 3.12、Go 或 Dual-Brain Agent Skill
alang build examples/omega_v2_fleet.alang --out dist/fleet.wasm --target wasm --z3 --strict
alang build examples/omega_v2_fleet.alang --out-dir dist/ts --target ts --z3 --strict --emit-tests-dir dist/ts
alang build examples/omega_v2_fleet.alang --out-dir dist/py --target py --z3 --strict
alang build examples/omega_v2_fleet.alang --out-dir dist/go --target go --z3 --strict
alang build examples/omega_v2_fleet.alang --out-dir dist/skills --target skill --z3 --strict

# 簽發與零 Z3 獨立重驗 Proof Certificate（Ed25519 簽章 ＋ Farkas 代數對偶證明 ＋ VM 回放）
alang cert issue  examples/omega_v2_fleet.alang --out fleet.cert.json
alang cert verify examples/omega_v2_fleet.alang --cert fleet.cert.json

# 零 LLM 原生暫存器 VM 執行，或確定性產出人類驗收單與 Mermaid 流程圖
alang run     examples/omega_v2_fleet.alang --unit wasm_net_pricing --input '{"gross_amount":200.00,"fleet_fee":20.00}'
alang explain examples/omega_v2_fleet.alang --z3 --strict --out fleet.explain.md

# 免 Server 零信任多 Agent 匯流排（省略 --server 自動使用 .alang-cas 本地原子鎖）
alang bus open       --store .alang-cas --file specs/alang_cognitive_architecture.alang --protocol serverless_swarm_handoff --require-signed
alang bus join       --store .alang-cas --session <sid> --role coordinator_agent --key-file coord.key.json
alang bus send       --store .alang-cas --session <sid> --role coordinator_agent --performative PROPOSE --payload @task.json --key-file coord.key.json --fencing 1 --proto-hash <64-hex>
alang bus inbox      --store .alang-cas --session <sid> --role worker_agent --since 0 --wait-ms 5000
alang bus transcript --store .alang-cas --session <sid>

# 啟動 13 支工具 MCP Server、原生 LSP 或 HTTP/AL2A 常駐引擎
alang mcp
alang lsp
alang serve --addr 127.0.0.1:8080 --store .alang-cas
```

---

## 一眼看懂 `.alang` 怎麼寫

同一份規格同時定義精準定點計價（含 Z3 後置證明）與 AI 不可自行蓋章的人類簽核流程：

```lisp
(module "quote_guard")

(type Money (decimal 0.00 10000000.00 2))

(rule quote_margin
  (inputs (cost Money) (price Money) (discount_pct (int 0 50)))
  (require (>= price cost) "price_below_cost")
  (require (<= discount_pct 30) "discount_too_high"))

(transform net_quote
  (inputs (gross Money) (service_fee Money))
  (outputs (discounted Money) (payable Money))
  (require (>= gross 100.00) "gross_below_minimum")
  (require (<= (+ gross service_fee) 10000000.00) "total_within_cap")
  (emit discounted (scale_mul gross 9250 10000 round_half_even))
  (emit payable (+ (scale_mul gross 9250 10000 round_half_even) service_fee))
  (ensures (<= discounted gross) "discount_non_increasing")
  (ensures (>= payable discounted) "payable_ge_discounted"))

(flow quote_workflow
  (states draft review approved issued rejected)
  (start draft)
  (ends issued rejected)
  (effects issue_contract)
  (gates (manager_sign human))
  (require_gate issue_contract manager_sign)
  (require_rule issue_contract quote_margin)
  (edge draft    review   (action "submit")  (requires_rule quote_margin))
  (edge review   approved (action "approve") (passes manager_sign))
  (edge review   draft    (action "revise")  (max_loops 3))
  (edge review   rejected (action "reject"))
  (edge approved issued   (action "issue")   (effects issue_contract)))
```

完整實戰範例：
- [`examples/omega_v2_fleet.alang`](../../examples/omega_v2_fleet.alang) 與 [`examples/omega_shared_types.alang`](../../examples/omega_shared_types.alang) — 模組化 DAG 匯入、有界向量量詞（`forall_vec`、`exists_vec`、`at`）與 1.1 KB `.wasm` 計價模組。
- [`specs/alang_cognitive_architecture.alang`](../../specs/alang_cognitive_architecture.alang) — 四腦區認知記憶（`alang_core_memory` Epoch 3）與免 Server 蜂群交接協定。
- [`examples/a2a_live_arena.alang`](../../examples/a2a_live_arena.alang) — 三方零信任採購協商試煉（見 [docs/A2A_LIVE_TRIAL.md](../A2A_LIVE_TRIAL.md)）。

---

## 核心形式化保證一覽

| 能力支柱 | A-Lang Ω v2.2.1 如何落實保證 |
|---|---|
| **模組化 DAG 與有界向量** | 無環 `(import "path" (sha256 "..."))`、Z3 有限展開 `forall_vec` / `exists_vec` / `vec_map_sum` 與靜態 `at` 越界證明（`index_in_bounds`）。 |
| **128-bit 定點與純數值 WASM** | 位元一致 `scale_mul`（`round_floor` / `round_ceil` / `round_half_even`）、Z3 後置條件證明 `(ensures ...)` 與零依賴 W3C WebAssembly MVP 編譯器（`--target wasm`）。 |
| **五階認知安全格** | `axiom < verified < grounded < claim < untrusted` 污點追蹤、Jøsang `opinion` 單純形檢核、防女巫回音室 `consensus` 與 Z3 晉升門檻證明。 |
| **結晶記憶與 CAS 透明稽核** | 4 態 Z3 記憶演化（防非法放寬）、RFC-6962 Merkle 透明稽核樹與 `< 15 ms` 喚醒摘要（`alang cas status`）。 |
| **零 Z3 信任證明憑證** | Phase-I 單形法 Farkas 對偶乘子（$\lambda \ge 0, \lambda^T A = 0, \lambda^T b < 0$）＋ Ed25519 簽章 ＋ VM 見證回放（`alang cert`），驗收端純靠 `math/big` 即可獨立核驗。 |
| **主體簽核流程與零信任匯流排** | 位元向量乘積自動機 `flow`（`E_GATE_BYPASS`）、MPST 因果協定 `protocol`、Ed25519 角色公鑰釘選、128-byte `AL2A` 封包與免 Server 本地原子匯流排（`alang bus`）。 |
| **受約束解碼、LSP 與 MCP** | `alang grammar`（GBNF / Lark / JSON Schema）、型別堆疊前綴自動機（`alang complete`）、原生 JSON-RPC 2.0 `alang lsp` 與 **13 支內建 MCP 工具**（`alang mcp`）。 |

---

## 專案目錄結構

```text
alang/
├── go/                        純 Go 1.27 編譯器、平面暫存器 VM、Z3 求解器池、WASM/Farkas/CAS/Bus/LSP 與 13 支 MCP 工具
│   ├── cmd/alang/             CLI（check, build, ir, run, memory, a2a, bus, grammar, complete, cert, cas, serve, lsp, explain, mcp）
│   └── internal/alang/        Parser、DAG imports、Checker、Z3 驗證器、轉譯器（TS/Py/Go/WASM/Skill）、Farkas、CAS 與 Bus
├── src/                       Node >= 24 純 TS 編譯器（0 依賴）＋ v2.2.1 自動委派純 Go 核心引擎
├── site/                      仿 Mojo 風格 Quickstart 與手冊靜態網站（0 依賴、雙語切換、llms.txt 與 .md 純文字鏡像）
├── specs/                     本倉 Dogfooding 四腦區認知規格（alang_cognitive_architecture.alang）
├── .alang-cas/                實機 RFC-6962 Merkle 結晶記憶帳本（alang_core_memory Epoch 3）
├── skills/                    跨工具技能：skills/alang/SKILL.md 與 skills/alang-memory/SKILL.md
├── scripts/                   一鍵安裝與全域 MCP / Skill 同步腳本（install.ps1、install.sh）
├── docs/                      COGNITIVE_MEMORY.md、A2A_LIVE_TRIAL.md、INTEGRATION.md、translations/README.zh-TW.md
├── examples/                  omega_v2_fleet.alang、omega_supply_chain.alang、a2a_live_arena.alang、quote_dual_approval.alang
├── tests/                     Node 單元測試、Z3 與 TS/Python 跨語言等價測試
├── AI_GUIDE.md                給 AI Agent 讀的一頁式 A-Lang Ω v2.2.1 語法與工具手冊
└── CHANGELOG.md               v0.1.0 至 v2.2.1 完整更新紀錄
```

---

## 誠實的邊界限制

- 純數值 WebAssembly（`--target wasm`）匯出標量與數值單元（`int`、`decimal`、`bool`、`date`、`opinion`、純數值 `record`）；含 `str`、`enum` 或 `vec` 的單元在編譯 `.wasm` 時會安全略過，並維持在 TS、Python 3.12、Go 與原生 VM 的完整支援。
- 字串轉換（`trim`、`upper`、`lower`）、非線性 `consensus` 與 `record_lit` 條款在 Z3 SMT 層保守略過該條款，但仍保留完整靜態檢查、執行期跨語言等價與其餘條款的數學證明。
- Farkas 對偶證明適用於直線線性算術約束（`QF_LRA`/`QF_LIA` 鬆弛）；含分支或向量量詞的單元在 Proof Certificate 內仍附帶 Ed25519 簽章之 ALIR 摘要與 VM 正反例回放。

---

## 延伸閱讀

- **教學網站**：[A-Lang 10 分鐘 Quickstart](https://lin830326.github.io/alang/quickstart.html) · [完整語言手冊](https://lin830326.github.io/alang/manual.html) · [`llms.txt`](../../site/llms.txt)
- **核心文件**：[AI_GUIDE.md](../../AI_GUIDE.md) · [COGNITIVE_MEMORY.md](../COGNITIVE_MEMORY.md) · [A2A_LIVE_TRIAL.md](../A2A_LIVE_TRIAL.md) · [INTEGRATION.md](../INTEGRATION.md)
- **版本與實測**：[CHANGELOG.md](../../CHANGELOG.md) · [BENCH_REPORT.md](../../BENCH_REPORT.md) · [三部曲總報告](../../docs/benchmarks/ALANG_MASTER_EVALUATION_REPORT.md)
- **語言切換**：[English](../../README.md) · [繁體中文](README.zh-TW.md)

## 授權

採用 [MIT License](../../LICENSE) 釋出。
