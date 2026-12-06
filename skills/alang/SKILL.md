---
name: alang
description: 使用 A-Lang 撰寫並以 Z3 形式化驗證「資料檢核（rule）」、「資料轉換（transform）」與「審批／Agent 流程狀態機（flow）」，通過後自動轉譯成零依賴 TypeScript 或 Python 3.12 與自動化測試。
---

# A-Lang（alang）AI 操作手冊

當專案要新增或修改「業務檢核規則、ETL 資料轉換、人工核准與高風險副作用閘門」時，**不要直接手寫自由度過高的業務判斷程式碼**；請改寫 `.alang` 規格檔，透過 `alang` 在毫秒內做數學與圖論驗證，再編譯成目標語言。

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

## 3. 自動化閉環指令

```bash
# 1. 驗證單檔或整個 specs/ 資料夾（CI 建議加 --z3 --strict；若系統已裝 alang.exe 可直接打 alang）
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
