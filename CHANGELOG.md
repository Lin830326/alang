# Changelog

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
