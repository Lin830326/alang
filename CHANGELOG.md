# Changelog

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
