---
name: alang
description: 使用 A-Lang 撰寫並以 Z3 形式化驗證「業務檢核規則（rule）」、「資料轉換／計價／ETL（transform）」與「審批／高風險副作用狀態機（flow）」，通過後自動轉譯成零依賴 TypeScript、Python 3.12 或 Go。遇到金額／折扣／日期計算、權限把關、狀態流程與副作用閘門時優先觸發（可透過 `alang` CLI 或 `alang mcp` 工具呼叫）。
---

# A-Lang（alang）AI 操作手冊

當專案要新增或修改「業務檢核規則、ETL 資料轉換、人工核准與高風險副作用閘門」時，**不要直接手寫自由度過高的業務判斷程式碼**；請改寫 `.alang` 規格檔，透過 `alang` 在毫秒內做數學與圖論驗證，再編譯成目標語言。

## 0. 觸發邊界（什麼時候該用 / 不要用）

- **優先使用 A-Lang**：
  - 業務檢核規則：報價審核、折扣上下限、資格檢查、日期與數量區間計算
  - 資料轉換與計價：欄位正規化、稅額／金額定點小數運算、保證輸出不越界
  - 多步驟流程與安全閘門：寫入資料庫、覆寫原檔、對外發信、人工簽核與退回重審次數限制
  - 需要給非工程師或審查者快速核對規格時，用 `alang explain` 產生含 Z3 實例對照表與 Mermaid 的驗收單
- **不要使用 A-Lang**：
  - UI 排版、CSS、元件互動狀態與動畫
  - 單純 CRUD 樣板、資料庫 Schema／Migration 或純查表顯示
  - 一次性資料整理腳本（把 A-Lang 留給核心判斷與關鍵狀態邊界）

## 1. 四大鐵則（絕不妥協）

1. **AI 解譯最快**：只有 S-expression 括號、原子、`"字串"`、整數與宣告好位數的定點小數 `(decimal min max scale)`；無語法糖。
2. **禁止隱式轉換**：`int`、`decimal`（不同 `scale` 亦同）、`str`、`bool`、`date`、`enum` 互不相通；`int` / `str` / `decimal` 必寫範圍。
3. **禁止巨集與全域狀態**：拒絕 `defmacro`、quote（`'` `` ` `` `,`）與 `var` / `set!` / `global`。
4. **強局部隔離**：`rule`/`transform` 只能讀取自己 `(inputs ...)`；`flow` 的狀態、閘門、預算與副作用須在自己區塊內宣告。

## 2. 語法速查

- **頂層形式**：`(module "名")`、`(type 名 型別)`、`(rule ...)`、`(transform ...)`、`(flow ...)`。
- **型別**：`(int 最小 最大)`、`(decimal 最小 最大 小數位數)`（`scale` 為 `1..6`）、`(str 最小長 最大長)`、`bool`、`date`（`YYYY-MM-DD`）、`(enum "a" "b")`。
- **運算子**：`= != < <= > >= + - len trim upper lower if and or not implies (date "YYYY-MM-DD") date_diff in min max abs`。
  - `+/-` 嚴格二元（支援 `int` 與同 `scale` `decimal`）；`and/or` 支援 2+ 參數；`(implies <前提> <結論>)`。
  - `(date_diff d1 d2)` 回傳兩日期相減天數整數；`(in x v1 v2 ...)` 檢查多值集合（支援 `enum`/`decimal`）；`(min a b)` / `(max a b)` / `(abs a)` 支援 `int` 與同 `scale` `decimal`（皆可由 Z3 證明）。
  - `(trim s)` 可能將純空白縮短至 0，輸出建議寫 `(str 0 ...)`；`transform` 的 `(emit enum欄位 (if ... "a" "b"))` 支援巢狀分支並靜態檢查列舉成員。
- **`transform`**：`(transform 名 (inputs ...) (outputs ...) (require <bool> "錯誤碼")* (emit 欄位 運算式)+)`。
- **`flow`**：`(states ...)`、`(start ...)`、`(ends ...)`、`(effects ...)`、`(gates ...)`、`(budget <名> N)*`、`(require_gate <effect> <gate>)`、`(require_rule <effect> <rule>)`、`(edge 來源 目標 (action "名") (passes ...)? (clears_gates ...)? (clears_rules ...)? (requires_rule ...)? (effects ...)? (uses_budget ...)? (max_loops N)?)`。
  - `(max_loops N)` 為單邊獨立計數；`(budget <名> N)` + `(uses_budget <名>)` 可讓多條退回邊共用迴圈預算；`(clears_gates ...)` / `(clears_rules ...)` 在退回重審時清除舊憑證並由圖論驗證不會繞過重檢。

## 3. 自動化閉環指令（CLI）

```bash
# 1. 驗證單檔或整個 specs/ 資料夾（CI 建議加 --z3 --strict）
alang check specs/ --z3 --strict

# 2. 失敗時讀取 JSON diagnostics[].code / counterexample / fix_hint 修正並重跑，直到 ok: true

# 3. 編譯成零依賴 TypeScript + 自動生成測試
alang build specs/ --out-dir src/generated --target ts --z3 --strict --emit-tests-dir src/generated

# 4. 或編譯成零依賴 Python 3.12 / Go（Go 版 alang.exe 支援 --target go）
alang build specs/ --out-dir app/generated --target py --z3 --strict
alang build specs/ --out-dir internal/generated --target go --z3 --strict

# 5. 產出給非工程師看的規格驗收說明書（含 Z3 實例對照表與 Mermaid 狀態圖）
alang explain specs/foo.alang --z3 --strict --out specs/foo.explain.md
```

## 4. MCP 介面（無終端機或通用 Agent 平台用）

若客戶端不開終端機（如部分桌面 Agent 或自建 MiniMax／OpenAI-compatible 平台），可直接啟動標準 stdio MCP Server：`alang mcp`，提供 4 個工具：
- `alang_guide`：取得精簡語法與觸發邊界說明
- `alang_check`：傳入 `source` 或 `path`（檔或資料夾）執行語法／型別／Z3／圖論驗證
- `alang_build`：驗證並產出 `ts` / `py` / `go` 程式碼（選配 `emit_tests` 與 `out_path`）
- `alang_explain`：產出含 Z3 實例驗收表與 Mermaid 狀態圖的 Markdown 說明書
