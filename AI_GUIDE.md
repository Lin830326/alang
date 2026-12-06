# A-Lang 語法手冊（給 AI 讀的）

> 一頁讀完。你寫的是 **規格**，不是程式。`alang` 會在毫秒內驗證，通過才轉譯成 TypeScript。
> 失敗時會回傳 JSON 診斷（錯誤碼 / 位置 / 反例 / 修法），**照 `fix_hint` 修改後重跑，直到 `ok: true`**。

## 0. 鐵則

1. 只有括號、原子、`"字串"`、整數、固定精度定點小數（須宣告 `(decimal 最小 最大 小數位數)`）。**沒有 quote（`'` `` ` `` `,`）、沒有巨集、沒有全域變數。**
2. **禁止隱式轉換**：`int`、`decimal`（不同 `scale` 亦同）、`str`、`date`、`bool`、`enum` 互不相通；`and/or/not` 只吃 `bool`。
3. **強局部隔離**：`rule`/`transform` 只能用自己 `(inputs ...)` 宣告的變數；`flow` 的狀態、閘門、預算與副作用都要在自己區塊宣告。
4. `int` / `str` / `decimal` 一定要寫範圍，不能寫裸的 `int` / `str` / `decimal`。
5. 名稱一律小寫英數底線（`work_date`），型別名可用 PascalCase（`Qty`）。註解用 `;`。

## 1. 頂層形式（只有這五種）

```lisp
(module "名稱")                                   ; 選填
(type 名稱 型別)                                  ; 型別別名
(rule 名稱 (inputs ...) (require ...) ...)        ; 純檢查
(transform 名稱 (inputs ...) (outputs ...) (require ...) ... (emit ...) ...) ; 純轉換
(flow 名稱 ...)                                   ; 狀態機
```

## 2. 型別與運算子

- 型別：`(int 最小 最大)`、`(decimal 最小 最大 小數位數)`（`scale` 為 `1..6`，內部以定點整數儲存以避免浮點誤差）、`(str 最小長 最大長)`、`bool`、`date`（`YYYY-MM-DD`）、`(enum "a" "b")`、或 `(type ...)` 宣告的名字。
- 運算子：`= != < <= > >= + - len trim upper lower if and or not implies (date "YYYY-MM-DD") date_diff in min max abs`
  - `= !=`：兩邊同型別（`str`/`enum` 可和字串字面量比；`decimal` 字面量自動對齊目標 `scale`，多出小數位報 `E_DECIMAL_PRECISION`）
  - `< <= > >=`：`(int,int)`、同 `scale` `(decimal,decimal)` 或 `(date,date)`；`+ -`：嚴格二元 `(int,int)` 或同 `scale` `(decimal,decimal)`（三個數請寫 `(+ a (+ b c))`）
  - `(date_diff d1 d2)`：兩參數為 `date`，回傳天數整數 `int`
  - `(in val v1 v2 ...)`：至少 2 個參數，驗證 `val` 是否等於後續任一候選值（同型別，`enum` 檢查成員合法性），回傳 `bool`
  - `(min a b)` / `(max a b)` / `(abs a)`：`int` 或同 `scale` `decimal` 運算，皆可參與 Z3 邊界證明
  - `and / or`：支援 2 個以上 `bool` 參數；`(implies <前提> <結論>)`：前提為真時結論必為真
  - `len / trim / upper / lower`：只能用在 `str`（`trim` 可能將純空白縮短至 0，經 `trim` 的輸出欄位建議宣告 `(str 0 ...)`；Z3 輸出邊界證明僅針對 `int` 輸出）
  - `(if <bool> <then> <else>)`：`then` 與 `else` 型別必須相同；當 `transform` 的 `(emit enum欄位 ...)` 目標為 `enum` 時，允許巢狀 `(if ... "成員A" "成員B")`，編譯器會逐一驗證所有葉字面量皆為合法成員

## 3. rule 與 transform（ETL）

```lisp
(transform normalize_outsourcing_row
  (inputs  (output Qty) (defect Qty) (reason (str 0 200)))
  (outputs (good_qty Qty) (has_defect bool) (clean_reason (str 0 200)))
  (require (<= defect output) "defect_gt_output")
  (emit good_qty (- output defect))
  (emit has_defect (> defect 0))
  (emit clean_reason (trim reason)))
```

- `(require <bool 條件> "錯誤碼")`：條件為 **假** 時回報該錯誤碼；同一區塊內錯誤碼不可重複。
- `outputs` 每個欄位都必須剛好有對應的 `(emit 欄位 運算式)`；`--z3` 會證明 `int` 輸出永遠不會超出宣告範圍。
- 轉譯後：`check_<rule名>(input)` 回 `{ ok: true } | { ok: false, errors }`；`transform_<名>(input)` 回 `{ ok: true, value } | { ok: false, errors }`。

## 4. flow：流程 / 審批 / Agent 狀態機

```lisp
(flow quote_approval
  (states draft sales_pending prod_pending approved sent rejected)
  (start draft)
  (ends sent rejected)
  (effects send_quote)
  (gates sales_approve prod_approve)
  (require_gate send_quote sales_approve)
  (require_gate send_quote prod_approve)
  (require_rule send_quote quote_math)       ; 寄出前必經 rule/transform 檢核
  (edge draft        sales_pending (action "submit")       (requires_rule quote_math))
  (edge sales_pending prod_pending (action "sales_ok")     (passes sales_approve))
  (edge sales_pending draft        (action "sales_back")   (max_loops 3))   ; 單邊獨立計數，最多走 3 次
  (edge sales_pending rejected     (action "sales_reject"))                  ; 失敗/駁回分支直接寫一般 edge
  (edge prod_pending approved      (action "prod_ok")      (passes prod_approve))
  (edge approved     sent          (action "send")         (effects send_quote)))
```

- 同一條 `edge` 可同時寫 `(passes ...)`、`(clears_gates ...)`、`(clears_rules ...)`、`(uses_budget ...)` 與 `(effects ...)`；同一狀態下 `action` 不可重複（決定性）。
- `(max_loops N)` 是**單邊獨立計數**；若要讓多條退回邊共用總次數上限，可在 `flow` 宣告 `(budget 名稱 N)` 並於邊上寫 `(uses_budget 名稱)`（計入 `loopCounts['budget:<名>']`）。
- `(clears_gates ...)` / `(clears_rules ...)` 會在該邊執行時先清除先前通過的閘門或規則紀錄，確保退回重開後必須重過關，圖論驗證器也會檢查清除後無繞過路徑。
- 轉譯後：`create_<flow名>()`、`step_<flow名>(ctx, action, ruleInputs?)`，錯誤碼：`illegal_transition | loop_limit_exceeded | gate_missing:<閘門> | rule_failed:<規則> | rule_missing:<規則>`。

## 5. 診斷錯誤碼速查

| 錯誤碼 | 意思 | 怎麼修 |
| --- | --- | --- |
| `E_MACRO_FORBIDDEN` / `E_GLOBAL_STATE_FORBIDDEN` | 用了巨集、quote 或 `var`/`set!` | 改成明確寫法與 `inputs` |
| `E_IMPLICIT_CAST_FORBIDDEN` | 型別不同（或 `decimal` `scale` 不同）卻比較 / 運算 / if 分支不同型 | 兩邊改成同型別與同 `scale` |
| `E_DECIMAL_PRECISION` | 小數字面量或 `decimal` 上下界小數位數超過宣告 `scale` | 減少小數位或調大 `scale` |
| `E_ISOLATION_VIOLATION` / `E_UNKNOWN_RULE` | 用了未宣告的變數 / 閘門 / 副作用 / 預算 / 規則 | 在自己的區塊內宣告 |
| `E_TYPE_RANGE_REQUIRED` / `E_MISSING_OUTPUT` | 裸 `int`/`str`/`decimal`，或 `outputs` 漏寫 `emit` | 補上範圍或 `(emit ...)` |
| `E_UNSAT_REQUIRE` / `E_RULE_CONTRADICTION` | 規則永遠不可能成立或互相矛盾（附 `unsat_core`） | 刪除 / 修正衝突條件 |
| `E_OUTPUT_OUT_OF_RANGE` | `transform` 的輸出可能超出範圍（附輸入反例） | 補 `require` 限制或放寬範圍 |
| `W_DEAD_REQUIRE` / `W_TAUTOLOGY`（警告） | 死規則（被別條吸收）或永遠為真 | 刪除冗餘規則 |
| `E_UNREACHABLE_STATE` / `E_DEAD_END_STATE` | 孤兒狀態或走不出來的狀態 | 補 edge 或加進 `ends` |
| `E_UNBOUNDED_LOOP` | 循環沒有上限（附 `cycle`） | 循環內一條邊加 `(max_loops N)` 或 `(uses_budget ...)` |
| `E_GATE_BYPASS` / `E_RULE_BYPASS` | 可不經（或清除後未重過）閘門／規則就觸發副作用（附 `bypass_path`） | 讓所有路徑都經過 `passes` / `requires_rule` |

## 6. 閉環工作流

```text
1. 寫 .alang         2. node src/cli.ts check 檔案_or_資料夾 --z3 --strict
3. ok:false → 讀 diagnostics[].fix_hint 與 counterexample → 修改 → 回到 2
4. ok:true  →
   TS:     alang build 檔案_or_資料夾 --out-dir dist --target ts --z3 --strict --emit-tests-dir dist
   Python: alang build 檔案_or_資料夾 --out-dir dist_py --target py --z3 --strict
   Go:     alang build 檔案_or_資料夾 --out-dir internal/gen --target go --z3 --strict
   驗收單: alang explain 檔案.alang --z3 --strict --out 檔案.explain.md
```
