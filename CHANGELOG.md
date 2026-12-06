# Changelog

## 0.6.1
- 新增 **零依賴內建 MCP Server（`alang mcp`）**：於純 Go 執行檔直接提供標準 stdio JSON-RPC 2.0 MCP 介面，暴露 `alang_guide`、`alang_check`、`alang_build`、`alang_explain` 四個工具，讓不開終端機的桌面 Agent 或自建 MiniMax／OpenAI-compatible 平台直接呼叫。
- 新增 **一鍵跨平台安裝與全域常駐同步腳本**：`scripts/install.ps1`（Windows PowerShell 5.1+）與 `scripts/install.sh`（macOS / Linux），自動編譯安裝 `alang`、設定 `PATH`、並將 [skills/alang/SKILL.md](skills/alang/SKILL.md) 同步到 Antigravity（`~/.gemini/config/skills/alang`）、Claude Code（`~/.claude/skills/alang`）與 Codex（`~/.codex/skills/alang`）。
- 更新 [skills/alang/SKILL.md](skills/alang/SKILL.md)，補齊「觸發邊界（何時該用／不要用）」與 MCP 工具用法。

## 0.6.0
- 新增 **`flow` 重試／清除憑證原語 `(clears_gates ...)` 與 `(clears_rules ...)`**：支援退回／重開啟邊在轉移時清除先前的閘門與規則通過紀錄（先清後記再檢核 `effects`），同時由圖論驗證器證明清除後不存在未經重過關就觸發副作用的繞過路徑（`E_GATE_BYPASS` / `E_RULE_BYPASS`）。
- 新增 **跨邊共享迴圈預算 `(budget <名> N)` 與 `(uses_budget <名> ...)`**：允許多條退回／修正邊共用同一個迴圈次數上限（記於 `loopCounts['budget:<名>']`），圖論檢查承認其有界性並在超過總次數時回傳 `loop_limit_exceeded`。
- 新增 **定點數型別 `(decimal min max scale)`**（`scale` 為 `1..6`，內部一律以定點整數儲存，避免 IEEE-754 浮點誤差）：
  - 支援小數字面量自動對齊目標 `scale`、混用 `int` 或不同 `scale` 報 `E_IMPLICIT_CAST_FORBIDDEN`、小數位數超標報 `E_DECIMAL_PRECISION`。
  - Bellman-Ford 差值證明、Z3 SMT-LIB2 證明、輸出越界證明（`E_OUTPUT_OUT_OF_RANGE`）、TS / Python 3.12 / Go 三目標轉譯器（含執行期 `bad_precision` 檢查）、`--emit-tests` 與 `explain` 全數支援，TS 與 Go 編譯器同步升版至 `0.6.0`。

## 0.5.0
- 新增 **`alang explain <file.alang> [--z3] [--strict] [--out <file.md>]`**：從通過驗證的 AST 與 Z3 證明（`witness` 與 `require_counterexamples`）確定性產出人類可讀的 Markdown 規格驗收說明書（零 LLM、含業務人話規則、Z3 實例驗收表、flow 安全鐵律與 Mermaid 狀態圖）。
- 新增 **`transform` 的 `enum` 條件輸出**：支援在 `(emit enum_field (if ... "a" (if ... "b" "c")))` 遞迴驗證所有葉節點皆為目標 `enum` 的合法成員（否則報 `E_ENUM_MEMBER`）。
- 新增 5 個純 SMT 可驗證內建函式（TS / Python / Go + Z3 verifier 全數支援）：
  - `(date_diff d1 d2)`：計算兩日期相減之整數天數。
  - `(in x v1 v2 ...)`：多選一等值檢查（對 `enum` 會檢查成員合法性）。
  - `(min a b)` / `(max a b)` / `(abs a)`：純整數極值與絕對值運算。
- Node CLI 新增 `alang version`（與 Go 版對齊並同步升版至 `0.5.0`）。

## 0.4.0 (Milestone 4)
- 新增 **純 Go（1.27，零外部依賴）完整編譯器實作**（`go/`），可編出 **3.60 MB 單一執行檔 `alang.exe`**（無 Z3 平均 14 ms、10 倍快於 Node CLI 啟動）。
- 新增第三轉譯目標 **`--target go`**（`go/internal/alang/emitter_go.go`），支援產出零依賴 Go struct 與純函式（`Check*`、`Transform*`、`Step*`），並通過 TS / Python 3.12 / Go 三語言端對端驗證。
- 更新 GitHub CI（`.github/workflows/ci.yml`），同時驗證 Node 版與 Go 版編譯器。

## 0.3.0 (Milestone 3)
- 新增零依賴 Python 3.12 轉譯後端（`src/emitter_py.ts`），支援 `--target ts|py`，嚴格以 `type(v) is int` 杜絕 `bool` 隱式轉整數，並通過 TS/Python 跨語言等價測試。
- 升級 CLI（`src/cli.ts`）與管線（`src/pipeline.ts`）：支援資料夾遞迴批次檢查／編譯（`--out-dir`、`--emit-tests-dir`）與 `--strict`（任何 warning 視為失敗）。
- 封裝獨立 GitHub CI（`.github/workflows/ci.yml`）、標準 Agent Skill（`skills/alang/SKILL.md`）、整合指南（`docs/INTEGRATION.md`）與 MIT 授權。

## 0.2.0 (Milestone 1 & 2)
- 新增 `transform`（ETL 純轉換）、`trim`/`upper`/`lower`/`if` 運算子，以及 `flow` 綁定規則檢核（`require_rule` / `requires_rule`）。
- 升級單次進程 Z3 5.4.2 驗證引擎：支援 `unsat_core`、死規則偵測（`W_DEAD_REQUIRE`）、`transform` 輸出邊界證明（`E_OUTPUT_OUT_OF_RANGE`）、合法日期編碼，以及自動生成 `*.test.ts`（`src/emitter_test.ts`）。
- 完成 3 個真實業務場景 AI 盲測（皆 1 輪通過）並調校 `AI_GUIDE.md` 與診斷 `fix_hint`（見 `BENCH_REPORT.md`）。

## 0.1.0
- 初始版本：極簡 S-expression 解析器、靜態型別與局部隔離檢查、Bellman-Ford 差值證明、狀態機圖論檢查與純 TypeScript 轉譯器。
