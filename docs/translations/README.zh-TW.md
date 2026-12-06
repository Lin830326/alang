<div align="center">

<h1>A-Lang（<code>alang</code>）</h1>

<p><b>專為 AI 讀寫設計的極簡 S-expression 規格語言——經 Z3 形式化驗證後，編譯成零依賴 TypeScript、Python 與 Go。</b></p>

<div align="center">
<details><summary><b>切換語言 / Read this in other languages</b></summary>

<a href="../../README.md">English</a> | <a href="README.zh-TW.md">繁體中文</a>

</details>
</div>

<p>
  <a href="../../CHANGELOG.md"><img src="https://img.shields.io/badge/version-0.6.1-0b7285" alt="Version 0.6.1"/></a>
  <a href="../../go/"><img src="https://img.shields.io/badge/Go-1.27%20(3.60%20MB%20single%20bin)-00ADD8?logo=go&logoColor=white" alt="Go 1.27"/></a>
  <a href="../../package.json"><img src="https://img.shields.io/badge/Node-%3E%3D24%20(0%20deps)-339933?logo=node.js&logoColor=white" alt="Node >= 24"/></a>
  <a href="../../go/internal/alang/"><img src="https://img.shields.io/badge/Targets-TS%20%C2%B7%20Python%203.12%20%C2%B7%20Go-118d4f" alt="Targets: TS, Python, Go"/></a>
  <a href="../../LICENSE"><img src="https://img.shields.io/badge/License-MIT-blue" alt="License: MIT"/></a>
</p>

<p><b>給 AI 與工程團隊共同維護、經過數學證明的業務核心。</b><br/>
用一份精簡的 S-expression 寫出資料規則（<code>rule</code>）、計價與資料轉換（<code>transform</code>）和審批狀態機（<code>flow</code>）——毫秒內證明沒有邏輯矛盾與繞過閘門的路徑，再轉譯成純淨零依賴的目標程式碼。</p>

</div>

---

將業務不變量與高風險狀態流寫成 `.alang`，通過靜態分析與 **Z3 形式化證明**後，直接編譯成可讀、可單獨運行的 TypeScript、Python 3.12 或 Go，**不帶任何執行期第三方依賴**。

- **為 AI 精準解譯而生，人也一眼看得懂。** 全語言只有括號、原子、字串、整數與定點小數 `decimal`（沒有語法糖、沒有巨集、沒有全域變數）。整份語法一頁寫完（[AI_GUIDE.md](../../AI_GUIDE.md)），還能用 `alang explain` 確定性產出含 Z3 實例見證與 Mermaid 狀態圖的驗收文件。
- **編譯前就把邏輯漏洞抓乾淨。** 內建捕捉條件矛盾（`unsat_core`）、死規則（`W_DEAD_REQUIRE`）、數值與小數輸出越界、不可達狀態、無窮退回迴圈，以及任何可能繞過必要閘門／規則就觸發副作用的路徑（`E_GATE_BYPASS` / `E_RULE_BYPASS`）。
- **雙等價引擎，10–14 ms 極速冷啟動。** 同時提供 **3.60 MB 純 Go 單一執行檔 `alang.exe`** 與 **零 `node_modules` 的 Node >= 24 CLI**（`src/cli.ts`），並附一鍵安裝與 AGY / Claude Code / Codex 全域技能同步。

> [!NOTE]
> **內建 stdio MCP 與跨工具 Skill 安裝：** 純 Go 執行檔內建零依賴 `alang mcp`（提供 `alang_guide`、`alang_check`、`alang_build`、`alang_explain` 四支工具），並可透過 [scripts/install.ps1](../../scripts/install.ps1) / [scripts/install.sh](../../scripts/install.sh) 一鍵同步 [skills/alang/SKILL.md](../../skills/alang/SKILL.md) 至 Antigravity、Claude Code 與 Codex。詳見 [docs/INTEGRATION.md](../../docs/INTEGRATION.md)。

---

## 30 秒快速上手

### 一鍵安裝（編譯執行檔 ＋ 同步全域 Skill）

```powershell
# Windows (PowerShell 5.1+)
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/install.ps1
```

```bash
# macOS / Linux
bash scripts/install.sh
```

或直接使用已安裝的 `alang` 與 **Node >= 24**：

```bash
# 1. 執行靜態與 Z3 形式化驗證
alang check bench --z3 --strict

# 2. 從規格產生確定性 Markdown 驗收說明書與 Mermaid 圖
alang explain examples/quote_dual_approval.alang --z3 --strict

# 3. 編譯成零依賴 TypeScript / Python 3.12 / Go（可同時產出測試）
alang build bench --out-dir dist/batch_ts --target ts --z3 --strict --emit-tests-dir dist/batch_ts
alang build bench --out-dir dist/batch_py --target py --z3 --strict
alang build bench --out-dir dist/batch_go --target go --z3 --strict

# 也可以免編譯直接跑 Node 24 CLI（支援 ts | py）
node src/cli.ts check bench --z3 --strict
```

從原始碼重新編譯 `alang.exe`：

```bash
cd go && go build -trimpath -ldflags="-s -w" -o ../dist/alang.exe ./cmd/alang
```

啟動標準 stdio MCP Server（給無終端機 Agent 或自建平台接入）：

```bash
alang mcp
```

---

## 實際運作範例

取自 [`examples/quote_dual_approval.alang`](../../examples/quote_dual_approval.alang)：報價單送出（`send_quote`）必須同時通過 `quote_math` 金額／折扣檢核，以及 `sales_approve` 與 `prod_approve` 雙關簽核，且退回重算受 `max_loops 3` 限制：

```lisp
(module "quote_dual_approval")

(rule quote_math
  (inputs
    (cost (int 1 10000000))
    (price (int 1 10000000))
    (discount_pct (int 0 50)))
  (require (>= price cost) "price_below_cost")
  (require (<= discount_pct 30) "discount_too_high"))

(flow quote_approval
  (states draft sales_pending prod_pending approved sent rejected)
  (start draft)
  (ends sent rejected)
  (effects send_quote)
  (gates sales_approve prod_approve)
  (require_gate send_quote sales_approve)
  (require_gate send_quote prod_approve)
  (require_rule send_quote quote_math)

  (edge draft         sales_pending (action "submit")       (requires_rule quote_math))
  (edge sales_pending prod_pending  (action "sales_ok")     (passes sales_approve))
  (edge sales_pending draft         (action "sales_back")   (max_loops 3))
  (edge sales_pending rejected      (action "sales_reject"))
  (edge prod_pending  approved      (action "prod_ok")      (passes prod_approve))
  (edge prod_pending  draft         (action "prod_back")    (max_loops 3))
  (edge prod_pending  rejected      (action "prod_reject"))
  (edge approved      sent          (action "send")         (effects send_quote)))
```

只要有任何一條邊可能沒過關就觸發 `(effects send_quote)`——或在 `(clears_gates ...)` / `(clears_rules ...)` 重置憑證後沒重新通過檢核——`alang check` 在編譯期就會直接攔下，不等到線上出事才 debug。

---

## 設計原則與保證

| 原則 | A-Lang 的具體強制方式 |
|---|---|
| **一頁式 AI 語法** | 只有括號、原子、字串、`int` 與定點數 `decimal`（scale `1..6`），零語法糖（[AI_GUIDE.md](../../AI_GUIDE.md)） |
| **嚴禁隱式轉型** | `int`、`decimal`（含不同 `scale`）、`str`、`bool`、`date`、`enum` 互不相通（`E_IMPLICIT_CAST_FORBIDDEN`）；Python 目標以 `type(v) is int` 嚴格拒收 `bool` |
| **嚴禁巨集** | 拒絕 `defmacro` 與 quote（`'`、`` ` ``、`,`），不可用程式碼生成程式碼（`E_MACRO_FORBIDDEN`） |
| **嚴禁全域狀態** | 拒絕 `var` / `set!` / `global`（`E_GLOBAL_STATE_FORBIDDEN`） |
| **強局部隔離** | `rule` / `transform` 僅能存取自身 `inputs`；`flow` 僅能於區塊內宣告狀態、閘門、預算與副作用（`E_ISOLATION_VIOLATION`） |
| **靜態 ＋ Z3 雙重證明** | `unsat_core` 衝突定位、死規則偵測、輸出越界證明與反例見證；可達性、無死胡同、跨邊共享 `budget` 與零繞過證明 |
| **跨語言零依賴** | Go 單一執行檔僅 `3.60 MB`；編譯輸出的 TS / Python 3.12 / Go 皆零外部套件依賴 |

---

## 什麼時候特別適合用 A-Lang？

| 使用情境 | 對應寫法與能力 |
|---|---|
| 計價、折扣、日期天數差或定點金額運算 | `(transform ...)` 搭配 `(decimal min max scale)` 與 Z3 輸出上下界證明 |
| 權限把關、數值不變量或業務檢核 | `(rule ...)` 主動排除條件矛盾（`unsat_core`）與死條件 |
| 多階段審批、退回重試與高風險副作用閘門 | `(flow ...)` 搭配 `(gates ...)`、`(require_gate ...)`、`(clears_gates ...)` 與 `(budget ...)` |
| 讓非工程團隊／PM 驗收狀態機與業務規則 | 執行 `alang explain spec.alang --z3 --strict` 產出人類可讀驗收表與 Mermaid 狀態圖 |

---

## 目錄結構

```text
alang/
├── go/                  純 Go 1.27 版編譯器本體（零第三方套件，編譯為 3.60 MB alang.exe）
│   ├── cmd/alang/       CLI 入口（含 check / build / explain / mcp / version 與 --target ts|py|go）
│   └── internal/alang/  Parser、型別與隔離檢查、Z3 證明器、Flow 驗證器與 TS/Py/Go 轉譯器
├── src/                 Node >= 24 原生 TS 版編譯器（--target ts|py，零 node_modules）
├── skills/alang/        跨工具標準 Agent Skill（SKILL.md）
├── scripts/             一鍵安裝與 AGY/Claude/Codex 全域同步腳本（install.ps1 / install.sh）
├── docs/INTEGRATION.md  獨立整合、全域常駐與 MCP 接入指南
├── examples/            正例與刻意錯誤反例（bad_*.alang、quote_dual_approval.alang 等）
├── bench/               Milestone 2 AI 盲測實戰規格
├── tests/alang.test.ts  單元、三語言等價與批次 CLI 測試套件
├── AI_GUIDE.md          給 AI 讀的一頁式語法手冊
├── BENCH_REPORT.md      Milestone 2 AI 盲測評估報告
└── CHANGELOG.md         v0.1.0 ~ v0.6.1 版本紀錄
```

---

## 目前的限制（誠實版）

- 字串轉換運算（`trim`、`upper`、`lower`）在 Z3 端會保守略過該條含轉換的條件，不影響其餘規則與數值／定點輸出越界證明。
- `--target go` 目前由 Go 版 `alang`（`go/`）提供；Node 版 `src/cli.ts` 提供 `--target ts|py`。
- `--emit-tests` 目前產出 `node:test` TypeScript 測試；Python 與 Go 目標則透過整合測試驗證三語言等價。
- 刻意不支援 `import` 或跨檔引用，以維持純粹的局部隔離與最小語法表面。

---

## 延伸閱讀與語言版本

- [AI_GUIDE.md](../../AI_GUIDE.md) — 完整一頁式語法手冊
- [docs/INTEGRATION.md](../../docs/INTEGRATION.md) — 全域安裝與 MCP 整合指南
- [BENCH_REPORT.md](../../BENCH_REPORT.md) 與 [CHANGELOG.md](../../CHANGELOG.md)
- Languages: [English](../../README.md) | [繁體中文](README.zh-TW.md)

---

## 授權

本專案採用 [MIT License](../../LICENSE)。
