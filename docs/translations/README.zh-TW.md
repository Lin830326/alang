<p align="center"><img src="../../docs/assets/alang-wordmark.svg" width="268" alt="A-Lang Ω"></p>

<p align="center"><strong>給 AI Agent 的形式化規則語言、結晶記憶與零信任契約引擎</strong></p>

<p align="center">
  <a href="https://github.com/Lin830326/alang/actions/workflows/ci.yml"><img src="https://github.com/Lin830326/alang/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/Lin830326/alang/releases/latest"><img src="https://img.shields.io/github/v/release/Lin830326/alang?color=0b7285" alt="Latest Release"></a>
  <a href="https://lin830326.github.io/alang/quickstart.html"><img src="../../docs/assets/badges/quickstart.zh-TW.svg" alt="線上教學：10 分鐘上手"></a>
  <a href="../../go/"><img src="../../docs/assets/badges/engine.zh-TW.svg" alt="核心引擎：Go 1.27 · 零依賴"></a>
  <a href="../../go/internal/alang/mcp.go"><img src="../../docs/assets/badges/mcp.zh-TW.svg" alt="MCP 工具：內建 13 支"></a>
  <a href="../../go/internal/alang/"><img src="../../docs/assets/badges/targets.zh-TW.svg" alt="編譯目標：WASM · TS · Py · Go · Rust"></a>
  <a href="#授權"><img src="../../docs/assets/badges/license.zh-TW.svg" alt="授權：MIT / Apache-2.0"></a>
</p>

<p align="center"><a href="https://glama.ai/mcp/servers/Lin830326/alang/schema"><strong>13 個 MCP 工具全數獲評 A 級</strong></a> · <a href="https://glama.ai/mcp/servers/Lin830326/alang">Glama 工具定義品質評分 A 級（4.2／5）</a> · 2026 年 12 月 15 日</p>

<p align="center">
  <a href="#30-秒快速上手"><b>30 秒上手</b></a> ·
  <a href="#實測數據">實測數據</a> ·
  <a href="#定位分工">定位分工</a> ·
  <a href="#三層結晶記憶架構">結晶記憶</a> ·
  <a href="#規格範例">規格範例</a> ·
  <a href="#核心形式化保證">核心保證</a> ·
  <a href="#狀態與邊界限制">狀態與限制</a> ·
  <a href="https://lin830326.github.io/alang/extensions/verifiable-contract/v1">A2A 擴充規格 v1</a> ·
  <a href="../../llms.txt"><code>llms.txt</code></a> ·
  <a href="../../AGENTS.md"><code>AGENTS.md</code></a>
</p>

<div align="center">

[English](../../README.md) · **繁體中文**

</div>

---

> **100% 本地執行 · 零遙測 · 零外部執行期依賴。** 純 Go 單一靜態執行檔（附 Node >= 24 純 TS 鏡像），內建 13 支 stdio MCP 工具、原生 LSP 與編譯器產出物例外聲明（產出的程式碼／WASM 完全歸你所有）。

**把這段指令直接貼給你的 Coding Agent**（Claude Code、Cursor、Codex、Antigravity、Gemini CLI）：

> Clone `https://github.com/Lin830326/alang`，在 `go/` 目錄執行 `go test ./...`（純 Go 1.27 零依賴），接著執行 `alang check examples/omega_v2_fleet.alang --z3 --strict` 或將 `alang mcp` 掛載為 stdio MCP Server。

**別再讓 AI 在 `/compact` 後忘記紅線、算錯金額尾差，或偷偷繞過人工簽核。**

**A-Lang Ω（`alang`）** 是專為 AI Agent 與高可靠軟體設計的形式化策略與狀態機語言（`.alang`）。把業務規則、128-bit 定點計價、長期記憶不變量與人工簽核流程寫進同一份規格——**Z3 在程式碼執行前毫秒內完成數學證明**，下沉結晶至 Merkle 帳本（`.alang-cas`），並直出零外部依賴的 **WebAssembly、TypeScript、Python 3.12、Go、Rust** 與 HTTP／MCP 膠水層（執行期不需依賴 Z3）。

*真實案例實證：* **[State-Loop](https://github.com/Lin830326/state-loop)**（我們單一執行檔 Rust AI Agent 治理引擎）核心的存取控制與生命週期閘門（`gates.rs` 與 `gates.mjs`），正是直接從 Z3 證明通過的 `.alang` 規格編譯生成。*（結晶 Merkle 記憶 `.alang-cas`、非數值語意世界與零信任 A2A 協商等進階模組詳見下文。）*

### 為什麼工程師會 Clone 它——在程式碼執行前毫秒內攔截違規

```lisp
(module "refund_guard")
(type Money (decimal 0.00 100000.00 2))

(rule refund_cap
  (inputs (amount Money) (discount_pct (int 0 100)))
  (require (<= discount_pct 30) "E_DISCOUNT_CAP")
  (require (<= amount 5000.00) "E_REFUND_CAP"))

(flow refund_flow
  (states draft approved paid) (start draft) (ends paid)
  (effects send_refund) (gates (manager_sign human))
  (require_gate send_refund manager_sign)
  (edge draft    approved (action "approve") (passes manager_sign))
  (edge approved paid     (action "pay")     (effects send_refund)))
```

```text
$ alang check refund_guard.alang --z3 --strict
✔ ok (15 ms) · Z3 證明全條款可滿足 + 無死規則 + 零簽核跳關

# 若 Agent 偷加一條捷徑：(edge draft paid (action "fast_track") (effects send_refund))
✘ E_GATE_BYPASS (0.5 ms) · bypass_path: ["draft", "paid"] · missing_gate: "manager_sign"

$ alang build refund_guard.alang --out-dir dist/ts --target ts --z3 --strict
✔ 直出零外部依賴 TypeScript 驗證器（同步支援：wasm · py · go · rust）
```

| Agent 常見失控情境 | A-Lang Ω 提供的硬保障 | 實測效果 |
| --- | --- | --- |
| **浮點尾差與規則自相矛盾** | 有界 `int`、128-bit 定點 `decimal`（`scale_mul`）、`vec` 邊界、Z3 `unsat_core` 與推測防外流（`E_EPISTEMIC_TAINT_VIOLATION`） | **`0 / 100`** 尾差 · **`100%`** CI 攔截跳關 |
| **`/compact` 失憶與偷放寬紅線** | 三層結晶記憶（`.md` + Z3 `evolve` + RFC-6962 `.alang-cas` Merkle 帳本） | 閱讀量縮減 **`25.6×`**（`156 KB → 6.1 KB`），**`13 ms`** 喚醒 |
| **長文／跨班接力吃書跑偏** | 非數值語意世界（`world` / `alang lens`）、角色盲區防穿幫（`--audit-doc`） | **`< 250`** Tokens 導航卡，確定性防穿幫稽核 |
| **多 Agent 協商底價外洩** | 免 Server 本地原子匯流排（`alang bus`）、Ed25519 公鑰釘選、`AL2A` 信封、`partial-eval` 與 Farkas `alang cert` | 協商快 **`65×`**（`37.05 s → 0.57 s`），**`0`** 協商 Token |

<p align="center">
  <img src="../../docs/assets/alang-workflow.zh-TW.svg" width="100%" alt="從一份規格，到數學證明與零幻覺執行">
</p>

---

<a id="實測數據"></a>

## 實測數據

我們在真實後端專案（跨運具票務預約系統）進行了雙克隆對照盲測，並對半年累積 `156 KB` 文件與多代理採購協商做同環境實機量測，關鍵結果如下：

<p align="center">
  <img src="../../docs/assets/alang-benchmark.zh-TW.svg" width="100%" alt="真實專案實測：純 LLM 慣用開發 vs. 導入 A-Lang Ω">
</p>

| 實測場景 | 純 LLM／原生手寫對照組 | 導入 A-Lang Ω | 實測差異 |
| --- | --- | --- | --- |
| **跨代理報價協商**（單筆含底價保護） | `37.05 秒` · `4,682 Tokens` | **`0.57 秒`** · **`0` 協商 Token** | **快 `65×`**，零底價外洩 |
| **跨季記憶喚醒與審單**（156 KB 半年文件） | 讀 `156.0 KB` · `36.20 秒` | 讀 **`6.1 KB`** · **`15.41 秒`**（純編譯碼 `0.14 ms`） | 閱讀量縮減 **`25.6×`**，喚醒 `13.2 ms` |
| **計價精準度與長線防偷改** | `3.1%` 浮點尾差 · `0%` 自動攔截偷放寬 | **`0 / 100`** 銀行家捨入尾差 · **`100%`** CI 攔截 | 阻斷偷改折扣上限與跳關捷徑 |
| **開發期 vs 營運期回本點**（全生命週期） | 前期較快，但線上每筆線性消耗 Token | 前期多花 `+271 秒` 開模，**第 `8` 筆交易回本** | 跑滿 30 筆淨省 **`770 秒`** 與 `14 萬 Tokens` |

**實務導入判準（誠實取捨）：**
- **值得導入**：高頻跨 Agent 協商、多端共用計價公式（前端 WASM ＋ 後端 Python/Go）、跨季多人維護或不能容忍模型在壓力下偷放寬紅線的核心業務；搭配 v2.2.3 `--emit-http-stub` / `--emit-mcp-stub` 可再省去手寫接線膠水層時間。
- **直接寫原生程式就好**：一次性短期原型（互動次數 `< 10` 次）、純 UI／CSS 排版或單純查表 CRUD。

完整測試腳本、遙測 JSON 與 13 張細部圖表見 [三部曲實測總報告](../../docs/benchmarks/ALANG_MASTER_EVALUATION_REPORT.md) 與 [BENCH_REPORT.md](../../BENCH_REPORT.md)。

---

<a id="三層結晶記憶架構"></a>

## 三層結晶記憶架構（`.md` · `Z3` · `.alang`）

| 記憶分層 | 專案對應載體 | 負責任務 | 喚醒與執行方式 |
| --- | --- | --- | --- |
| **1. 流動筆記層** | `.md`（`docs/`、`SKILL.md`） | 專案背景脈絡、設計討論與彈性敘事（易隨壓縮稀釋） | AI 與人類閱讀 |
| **2. 數學與連續性檢核層** | `Z3` + `world`（`alang check` / `evolve` / `lens --evolve-from`） | 偵測新舊規則矛盾（`unsat_core`）、防退化演化鎖、視角防穿幫與不可繞過閘門 | `alang check --z3 --strict` |
| **3. 結晶硬化層** | `.alang` + `.alang-cas/` + `.albc` / `.wasm` / 原生 VM | 已證明的數值紅線、非數值語意世界（`world`/`lens`）、A2A 契約與零幻覺毫秒反射（`< 25 ms`） | `alang cas status --compact` / `alang lens --compact` / `alang run` |

本倉庫本身已完整實機 Dogfooding：詳見 [COGNITIVE_MEMORY.md](../COGNITIVE_MEMORY.md)、[alang_cognitive_architecture.alang](../../specs/alang_cognitive_architecture.alang) 與 [skills/alang-memory/SKILL.md](../../skills/alang-memory/SKILL.md)。

---

<a id="長期記憶與-ci-防線"></a>

## 對長期記憶與 CI 的實際幫助

### 1. 對 AI 長期記憶的幫助：抗壓縮、防失憶、不讓舊教訓被洗掉

只靠 `CLAUDE.md`、`GEMINI.md` 或散落的 Markdown 文件記歷史規則，幾個月下來很容易膨脹到上百 KB——一旦遇到 `/compact` 對話壓縮或新開 Session，關鍵數字邊界常被摘要稀釋，甚至新舊規範打架、AI 自己挑錯邊。

A-Lang Ω 把「拍板定案的紅線」從散文中抽離並結晶，帶來三個具體改善：

- **閱讀量縮減 `25.6×`、`13 ms` 冷啟動喚醒**：把數值邊界、定點公式與簽核約束寫進 `.alang-cas`（RFC-6962 Merkle 透明帳本）。重開對話或 `/compact` 後，只要執行 `alang cas status --store .alang-cas`（或 MCP `alang_cas{op:"status"}`），`13 ms` 內就能精準喚醒全部作用中的不變量（實測將半年 `156.0 KB` 文件壓縮至 `6.1 KB`）。
- **Z3 防退化單調演化（拒絕靜默放寬）**：跨季調整規則時，透過 `alang memory evolve` / `alang cas commit` 由 Z3 比對新舊 Epoch 可行域——嚴格收緊（`STRICT_TIGHTENING`）或等價重構（`EQUIVALENT_NOOP`）直接通過；若 AI 或開發者試圖**偷偷放寬歷史紅線**，沒有人類明確簽核授權（`--human-authorized`）會直接退回，不讓過去踩坑換來的教訓被一段新 Prompt 靜默洗掉。
- **重複判斷硬化為 `0.14 ms` 肌肉反射**：驗證過的規則編譯成 `.wasm` 或原生程式碼後，日常計價與邊界審單 `0` Token、零浮點尾差直出，不必每次重讀十幾萬字文件再推論一次。

### 2. 對 CI／PR 自動防線的幫助：攔截「測試全綠、紅線卻被偷改」

傳統 CI 跑單元測試（Unit Tests），只能測到「當初有寫出來的那幾組範例輸入」。當 AI 為了修 Bug 或讓測試快速變綠，**順手調寬折扣上限、直接手改產出程式碼、或開一條繞過主管簽核的捷徑邊**時，一般測試往往照樣綠燈放行。

把 `alang` 放進 GitHub Actions CI，等於在程式碼合併前加上一道 **1 秒內跑完的全輸入空間數學守門員**：

- **全值域窮舉證明（不只測範例點）**：`alang check specs --z3 --strict` 對整個型別值域跑 SMT 證明，毫秒內抓出規則矛盾（`unsat_core`）、定點溢位、陣列越界與永遠觸發不到的死規則。
- **靜態封鎖跳關捷徑與帳本篡改**：乘積自動機檢查所有狀態路徑，只要存在一條沒過 `(gates (manager_sign human))` 就能觸發副作用的捷徑，直接報 `E_GATE_BYPASS`；同步透過 `alang cas status --store .alang-cas` 核驗 Merkle 記憶帳本完整性（`integrity_ok: true`）。
- **鎖定「規格即單一真相」（防 AI 偷改產出檔）**：CI 重新執行 `alang build` 並比對 `git diff --exit-code`；只要有人或 AI 繞過 `.alang` 直接手改生成碼，PR 立刻紅燈擋下（盲測中 `100%` 攔截偷改折扣上限與跳關攻擊）。

可直接貼進業務專案 `.github/workflows/alang-guard.yml` 的最小 CI 範例：

```yaml
- name: Formal proof, memory audit & single-source-of-truth check
  run: |
    alang cas status --store .alang-cas
    alang check specs --z3 --strict
    alang build specs --out-dir src/specs_generated --target ts --z3 --strict
    git diff --exit-code src/specs_generated
```

更多跨專案整合細節與設定見 [INTEGRATION.md](../INTEGRATION.md)。

---

<a id="定位分工"></a>

## 定位分工：與底層形式驗證語言的差異

形式化通用系統語言（例如 Anthropic 的實驗性專案 **Rattle**、**Verus**、**Lean** 或 **Dafny**）與 **A-Lang Ω** 共享同一個核心前提——*當 AI 產出程式碼的速度遠超人類審查極限，規格就必須交給數學驗證*——但兩者解決的是**不同架構層級的問題**：

| 架構層級 | 代表工具 | 核心任務 | 導入方式 |
| --- | --- | --- | --- |
| **底層形式驗證系統語言** | Rattle *（研究預覽）*、Verus、Lean、Dafny | 為**底層系統程式**證明記憶體安全、演算法正確性，乃至編譯後的機器碼安全 | 以該語言從頭撰寫或重寫系統元件 |
| **業務規格與 Agent 治理 DSL** | **A-Lang Ω** | 鎖死既有應用的**業務紅線、128-bit 定點計價、不可自簽核准流程、跨回合防退化記憶（`.alang-cas`）與零信任 A2A 契約** | **保留現有 TS / Python / Go / Rust / WASM 專案**，直接嵌入零依賴編譯產物與 CI 閘門 |
| **執行期狀態治理內核** | [State-Loop](https://github.com/Lin830326/state-loop)、[Phycord](https://github.com/Lin830326/phycord) | 在 A-Lang 紅線把關下，提供即時狀態 Draft / Verify / Commit / Rollback 與工具邊界治理 | 透過 SDK 或 MCP 直接接入現有 Agent 工作流 |

**互補而非取代：** A-Lang Ω 無意取代 Rust、TypeScript、Python 或 Go。即使底層程式碼已經被證明完全符合規格，團隊在實務上仍必須防止 AI Agent 在跨回合或 `/compact` 後**偷偷把規格本身放寬**、忘記歷史教訓或繞過人類簽核——這正是 A-Lang Ω 專注守護的上層治理防線。

---

<a id="30-秒快速上手"></a>

## 30 秒快速上手

想一步一步跟著實作？直接打開互動式 **[10 分鐘 A-Lang Quickstart 教學頁](https://lin830326.github.io/alang/quickstart.html)**，或把 [`site/llms.txt`](../../site/llms.txt) 直接交給你的 AI 助手。

### 1. 安裝（`macOS` / `Linux` / `Windows`）

**方式 A — 直接下載預編譯執行檔（最快，免裝 Go）：**
前往 [GitHub Releases](https://github.com/Lin830326/alang/releases/latest) 下載對應平台靜態執行檔（macOS `arm64` / `amd64`、Linux `amd64`、Windows `amd64`，附 `SHA256SUMS.txt`）。

**方式 B — 從原始碼一鍵安裝（純 Go 執行檔 ＋ 雙技能同步 ＋ 13 支 MCP 工具）：**

```powershell
# Windows (PowerShell 5.1+)
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/install.ps1
```

```bash
# macOS / Linux
bash scripts/install.sh
```

安裝腳本會自動編譯零外部依賴的 `alang` 單一執行檔，同步 `alang` 與 `alang-memory` 兩份全域技能至 Antigravity / Claude Code / Codex，並自動寫入 **13 支工具的標準 stdio MCP Server**（`alang mcp`）。*（如需啟用 `--z3` 數學證明，請另安裝 Z3：`brew install z3`、`apt install z3` 或 `winget install Microsoft.Z3`。）*

### 2. v2.6.0 核心工作流

```bash
# 毫秒級喚醒結晶記憶並驗證 RFC-6962 Merkle 完整性
alang cas status --store .alang-cas

# 以 Z3 嚴格驗證規格（命名空間匯入、大型向量 Array Theory、let / mul_bounded、定點計價、狀態機與協定）
alang check examples/omega_v2_fleet.alang --z3 --strict

# 編譯為 WASM（自動附帶 .abi.json / .d.ts / .wasm.mjs）、TS / Python 3.12 / Go（強型別 Flow RuleInput）/ Rust（--rust-serde）/ Skill，支援全目標 --emit-tests 與 HTTP/MCP Stub
# （這行不加 --strict：WASM 只放得下純數值單元，而這個檔案還有文字與向量單元）
alang build examples/omega_v2_fleet.alang --out dist/fleet.wasm --target wasm --z3
alang build examples/omega_v2_fleet.alang --out-dir dist/py --target py --z3 --strict --emit-tests-dir dist/py --emit-http-stub-dir dist/py --emit-mcp-stub-dir dist/py
alang build examples/omega_v2_fleet.alang --out-dir dist/ts --target ts --z3 --strict --emit-tests-dir dist/ts --emit-http-stub-dir dist/ts
alang build examples/omega_v2_fleet.alang --out-dir dist/go --target go --z3 --strict --emit-tests-dir dist/go --emit-http-stub-dir dist/go --emit-mcp-stub-dir dist/go
alang build examples/omega_v2_fleet.alang --out-dir dist/rs --target rust --rust-serde --z3 --strict --emit-tests-dir dist/rs
alang build examples/omega_v2_fleet.alang --out-dir dist/skills --target skill --z3 --strict

# 簽發與零 Z3 獨立重驗 Proof Certificate（Ed25519 簽章 ＋ Farkas 代數對偶證明 ＋ VM 回放）
alang cert issue  examples/omega_v2_fleet.alang --out fleet.cert.json
alang cert verify examples/omega_v2_fleet.alang --cert fleet.cert.json

# 符號殘差部分求值（預設自動淨空 known 私密底價）與零 LLM 原生 VM 執行
alang a2a partial-eval examples/omega_supply_chain.alang --unit procurement_invariants --known '{"cost":6900}'
alang run     examples/omega_v2_fleet.alang --unit wasm_net_pricing --input '{"gross_amount":200.00,"fleet_fee":20.00}'
alang inspect --json examples/omega_v2_fleet.alang   # 列出每個單元需要的欄位、型別、範圍和錯誤碼
alang diff    ../old/policy.alang policy.alang       # 列出哪條規則變鬆，各附一筆舊版會拒絕的輸入
alang explain examples/omega_v2_fleet.alang --z3 --strict --out fleet.explain.md

# 免 Server 零信任多 Agent 匯流排（可將已提交 CAS 記憶綁定釘選至協商會話）
alang bus open       --store .alang-cas --file specs/alang_cognitive_architecture.alang --protocol serverless_swarm_handoff --require-signed --bind-cas-memory
alang bus join       --store .alang-cas --session <sid> --role coordinator_agent --key-file coord.key.json
alang bus send       --store .alang-cas --session <sid> --role coordinator_agent --performative PROPOSE --payload @task.json --key-file coord.key.json --fencing 1 --proto-hash <64-hex>
alang bus inbox      --store .alang-cas --session <sid> --role worker_agent --since 0 --wait-ms 5000
alang bus transcript --store .alang-cas --session <sid>

# 啟動 13 支工具 MCP Server（支援零私鑰外洩 key_ref 鑰匙圈）、原生 LSP 或 HTTP/AL2A 常駐引擎
alang mcp --keyring keyring.json
alang lsp
alang serve --addr 127.0.0.1:8080 --store .alang-cas

# 從自己的 Node / Python / .NET 程式檢查規則：一個常駐行程，每行一個 JSON 要求（docs/INTEGRATION.md）
alang eval --stdio --allow-root rules
```

---

<a id="規格範例"></a>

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
- [`specs/alang_cognitive_architecture.alang`](../../specs/alang_cognitive_architecture.alang) — 三層結晶記憶（`alang_core_memory` Epoch 3）與免 Server 蜂群交接協定。
- [`examples/a2a_live_arena.alang`](../../examples/a2a_live_arena.alang) — 三方零信任採購協商試煉（見 [A2A_LIVE_TRIAL.md](../A2A_LIVE_TRIAL.md)）。

---

<a id="核心形式化保證"></a>

## 核心形式化保證一覽

| 能力支柱 | A-Lang Ω v2.6.0 如何落實保證 |
| --- | --- |
| **模組化 DAG、命名空間與大型向量** | 無環 `(import "path" [(sha256 "...")] (as alias))`、`(let ...)` 區域綁定、多元 `+`、`(mul_bounded ...)`、Z3 有限展開（`<=32`）＋ **Array Theory（`>32` 至 `1024`）** `forall_vec` / `exists_vec` / `at` 越界證明。 |
| **128-bit 定點、Rust 與 WASM 伴隨檔** | 位元一致 `scale_mul`、Z3 後置條件證明 `(ensures ...)`、零依賴 WASM MVP 自動附帶 **`.abi.json` / `.d.ts` / `.wasm.mjs`**、零外部 crate Rust 2021（**`--rust-serde` / `.into_result()`**）與 **Go 強型別 Flow `RuleInput`**。 |
| **五階認知安全格** | `axiom < verified < grounded < claim < untrusted` 污點追蹤、Jøsang `opinion` 單純形檢核、防女巫回音室 `consensus` 與 Z3 晉升門檻證明。 |
| **結晶記憶與 CAS 透明稽核** | 4 態 Z3 記憶演化（防非法放寬）、RFC-6962 Merkle 透明稽核樹、`13 ms` 喚醒摘要（`alang cas status`）與 `--bind-cas-memory` 會話記憶釘選。 |
| **零 Z3 信任證明憑證** | Phase-I 單形法 Farkas 對偶乘子（$\lambda \ge 0, \lambda^T A = 0, \lambda^T b < 0$）＋ Ed25519 簽章 ＋ VM 見證回放（`alang cert`），驗收端純靠 `math/big` 即可獨立核驗。 |
| **主體簽核流程、匯流排與鑰匙圈** | 位元向量乘積自動機 `flow`（`E_GATE_BYPASS`）、MPST 協定、Ed25519 角色公鑰釘選與 PoP、預設淨空 `known` 的殘差求解、免 Server 本地匯流排與 **MCP `key_ref` 零私鑰外洩鑰匙圈**。 |
| **全目標測試、膠水層、LSP 與 MCP** | **TS / Python / Go / Rust 全目標 `--emit-tests`**、`--emit-http-stub` / `--emit-mcp-stub`（TS / Python / Go）、受約束解碼文法（`alang grammar`）、前綴自動機（`alang complete`）、原生 `alang lsp` 與 **13 支內建 MCP 工具**。 |

---

## 專案目錄結構

```text
alang/
├── go/                        純 Go 1.27 編譯器、平面暫存器 VM、Z3 求解器池、WASM/Stub/Farkas/CAS/Bus/LSP 與 13 支 MCP 工具
│   ├── cmd/alang/             CLI（check, build, ir, run, eval, inspect, diff, memory, a2a, bus, grammar, complete, cert, cas, serve, lsp, explain, mcp）
│   └── internal/alang/        Parser、DAG imports、Checker、Z3 驗證器、轉譯器（TS/Py/Go/Rust/WASM/Skill/HTTP+MCP Stub）、Farkas、CAS 與 Bus
├── src/                       Node >= 24 純 TS 編譯器（0 依賴）＋ v2.6.0 自動委派純 Go 核心引擎
├── site/                      Quickstart 與手冊靜態網站（0 依賴、雙語切換、llms.txt 與 .md 純文字鏡像）
├── specs/                     本倉 Dogfooding 結晶記憶規格（alang_cognitive_architecture.alang）
├── .alang-cas/                實機 RFC-6962 Merkle 結晶記憶帳本（alang_core_memory Epoch 3）
├── skills/                    跨工具技能：skills/alang/SKILL.md 與 skills/alang-memory/SKILL.md
├── scripts/                   一鍵安裝與全域 MCP / Skill 同步腳本（install.ps1、install.sh）
├── docs/                      COGNITIVE_MEMORY.md、A2A_LIVE_TRIAL.md、INTEGRATION.md、benchmarks/、assets/、translations/
├── examples/                  omega_v2_fleet.alang、omega_supply_chain.alang、a2a_live_arena.alang、quote_dual_approval.alang
├── tests/                     Node 單元測試、Z3 與 TS/Python 跨語言等價測試
├── AI_GUIDE.md                給 AI Agent 讀的一頁式 A-Lang Ω v2.6.0 語法與工具手冊
└── CHANGELOG.md               v0.1.0 至 v2.6.0 完整更新紀錄
```

---

<a id="狀態與邊界限制"></a>

## 專案狀態、信任邊界與誠實限制

- **安全審計狀態**：A-Lang Ω（`v2.6.x`）仍在持續積極演進中，**目前尚未經過獨立第三方安全或形式化方法審計**。建議將其定位為開發／CI 護欄與縱深防禦（defense-in-depth）的一層；在未經獨立驗證前，請勿將其作為高風險金融、醫療或受法規監管生產系統的唯一安全邊界。
- **可信運算基礎（TCB）**：A-Lang 證明的是 `.alang` 規格內部的邏輯一致性與不變量；端到端安全性仍取決於 A-Lang 編譯器與轉譯器的正確性、底層 Z3 求解器（除非另外透過 `alang cert` 的純 Go Farkas 驗證器獨立核驗），以及宿主應用程式確有呼叫生成的防護函式而未在應用層繞過。
- **介面穩定度**：核心規則單元（`rule`、`transform`、`flow`）與多目標轉譯器（`ts`、`py`、`go`、`rust`、`wasm`）為最穩定的介面；較新的模組（`world`／`lens`、`.albc` 位元組碼格式與 `a2a` 擴充）仍在演進中，minor 版本間可能會微調。
- **WASM 支援子集**：純數值 WebAssembly（`--target wasm`）匯出標量與數值單元（`int`、`decimal`、`bool`、`date`、`opinion`、純數值 `record`）；含 `str`、`enum` 或 `vec` 的單元在編譯 `.wasm` 時會安全略過，並維持在 TS、Python 3.12、Go、Rust 與原生 VM 的完整支援。
- **Z3 保守略過條款**：字串轉換（`trim`、`upper`、`lower`）、非線性 `consensus` 與 `record_lit` 條款在 Z3 SMT 層保守略過該條款，但仍保留完整靜態檢查、執行期跨語言等價與其餘條款的數學證明。
- **Farkas 對偶適用範圍**：Farkas 對偶證明適用於直線線性算術約束（`QF_LRA`/`QF_LIA` 鬆弛）；含分支或向量量詞的單元在 Proof Certificate 內仍附帶 Ed25519 簽章之 ALIR 摘要與 VM 正反例回放。憑證只列出不靠 Z3 也能重新證明的性質；其他性質由 `alang cert issue` 列在 `not_certified`，單元只要有這種性質，`alang cert verify --strict-complete` 就會拒絕。

---

## 生態系關聯

| 專案 | 定位 |
| --- | --- |
| **[State-Loop](https://github.com/Lin830326/state-loop)** | **旗艦級 AI 執行與治理引擎**——單一執行檔 Rust + SQLite WAL 引擎，搭配 Python／Node／.NET SDK、MCP、HTTP 入口與 Approval Web UI（`state-loop-client@0.1.0`），其核心安全閘門（`gates.rs` 與 `gates.mjs`）皆由 Z3 證明並直接從 A-Lang 規格編譯生成。 |
| **A-Lang Ω** *（本專案）* | 形式化規格語言（`.alang`）、Z3 驗證引擎、結晶 Merkle 記憶（`.alang-cas`）與多目標編譯器（`WASM` / `TS` / `Py` / `Go` / `Rust`）。 |
| **[Phycord](https://github.com/Lin830326/phycord)** | 建構於 A-Lang Ω 之上的開箱即用 Go 護欄與 15 支 MCP 工具——補齊階段切片記憶、Ed25519 人類簽核硬閘門與仿生空間導航。 |
| **[A2A Verifiable Contract](https://github.com/Lin830326/a2a-alang-contract)** | 官方 `a2aproject/a2a-go/v2` 擴充（`v1`）——將 A-Lang Ω `partial-eval` 淨空私密底價求解與純 Go `math/big.Rat` Farkas 證明憑證接上 A2A JSON-RPC 協商。 |
| **[AGY Doctor](https://github.com/Lin830326/agy-doctor)** | 零依賴單檔 Go 診斷工具、CLI 與內嵌 SEP-1865 MCP App 側邊欄，在 Z3 `doctor_gate` 把關下稽核與安全自動修復 Antigravity 客製設定。 |
| **[UI Geometry Audit](https://github.com/Lin830326/ui-geometry-audit)** | 無截圖零依賴 Chrome CDP DOM 幾何與因果功能審計工具（`14` 項不變量＋HTTP 500 故障注入），支援可選 `specs/*.alang` Z3 業務規則驗證。 |
| **[Architect Skill](https://github.com/Lin830326/architect-skill)** | 多代理對抗式架構與安全審查 `SKILL.md`（將設計繞過率從 `41.4%` 壓至 `0.0%`），可選配 A-Lang Ω Z3 證明卸載。 |
| **[gemcast](https://github.com/Lin830326/gemcast)** | 透過隔離本地 Chrome CDP ＋ Fail-Closed 脫敏與 A-Lang Z3 閘門將重任務卸載給 Gemini Web（`0` 瀏覽器 Token）。 |
| **[Eng Toolkit](https://github.com/Lin830326/eng-toolkit)** | 具備單位校驗與可重現計算的多領域工程運算 MCP Server。 |

---

## 延伸閱讀

- **教學網站與標準規格**：[A-Lang 10 分鐘 Quickstart](https://lin830326.github.io/alang/quickstart.html) · [完整語言手冊](https://lin830326.github.io/alang/manual.html) · [A2A v1.0 可驗證契約擴充規格](https://lin830326.github.io/alang/extensions/verifiable-contract/v1) · [`llms.txt`](../../llms.txt) · [`AGENTS.md`](../../AGENTS.md)
- **核心文件**：[AI_GUIDE.md](../../AI_GUIDE.md) · [COGNITIVE_MEMORY.md](../COGNITIVE_MEMORY.md) · [A2A_LIVE_TRIAL.md](../A2A_LIVE_TRIAL.md) · [INTEGRATION.md](../INTEGRATION.md)
- **版本與實測**：[CHANGELOG.md](../../CHANGELOG.md) · [三部曲總報告](../../docs/benchmarks/ALANG_MASTER_EVALUATION_REPORT.md) · [BENCH_REPORT.md](../../BENCH_REPORT.md)
- **語言切換**：[English](../../README.md) · [繁體中文](README.zh-TW.md)

## 授權

採用 [MIT License](../../LICENSE-MIT) 與 [Apache License, Version 2.0](../../LICENSE-APACHE) 雙授權（可自由二擇一），並附帶編譯器產出物例外聲明（見 [NOTICE](../../NOTICE)：由 `.alang` 編譯產出的程式碼、`.wasm`、`.albc` 與 stub 不視為衍生作品）。

安全漏洞回報與貢獻規範請見 [SECURITY.md](../../SECURITY.md) 與 [CONTRIBUTING.md](../../CONTRIBUTING.md)。
