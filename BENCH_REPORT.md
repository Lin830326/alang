# Milestone 2：AI 盲測閉環與 UX 調校報告

測試日期：2026-12-05  
測試條件：3 位獨立 AI 子代理（`alang-blind-author`）**僅允許閱讀 [AI_GUIDE.md](AI_GUIDE.md)**，嚴禁查看 `src/`、`examples/` 或 `tests/`，依自然語言業務需求獨立寫出 `.alang` 規格，並跑通 `check --z3` → `build --z3 --emit-tests` → `node --test`。

---

## 一、盲測總成績

| 考題 | 檔案 | 過關輪數（`check --z3`） | 首次驗證耗時 | 調校後自動測試 | 涵蓋核心能力 |
| --- | --- | --- | --- | --- | --- |
| 1. 現場告警處置 | [bench/shopfloor_alert.alang](bench/shopfloor_alert.alang) | **1 輪**（0 err / 0 warn） | 23.84 ms | **8 / 8 通過** | `trim`/`upper`、負數區間輸出證明、雙閘門 + `max_loops 2` |
| 2. 報價單雙關簽核 | [bench/quote_escalation.alang](bench/quote_escalation.alang) | **1 輪**（0 err / 0 warn） | 26.61 ms | **13 / 13 通過** | `enum` + `implies` 階梯折扣、雙主管閘門 + 雙向退回 `max_loops 3` |
| 3. ERP 寫回防呆 | [bench/erp_writeback.alang](bench/erp_writeback.alang) | **1 輪**（0 err / 0 warn） | 27.05 ms | **15 / 15 通過** | 多 `date` 比較、`implies` 條件必填、`require_rule` + 重試迴圈 |

> 3 個高複雜度商業情境全部 **1 輪直過**，驗證「極簡 S-expression + 一頁式手冊」大幅降低了自創語言常見的冷啟動成本。

---

## 二、子代理回報的摩擦點與實際調校

雖然 3 位盲測者都一輪過關，但它們一致指出在閱讀手冊時「必須自己猜」的 6 個模糊地帶，以及測試生成器的一處覆蓋缺口；我們已全部修正並補上回歸測試：

| 發現項目 | 盲測者困惑／缺口 | 實際調校內容 |
| --- | --- | --- |
| 1. `implies` 與多元運算子語法 | 手冊列出 `implies`，但沒寫參數順序與 `+`/`-` 是否支援三元 | 在 [AI_GUIDE.md](AI_GUIDE.md) 補上 `(implies <前提> <結論>)`、註明 `and/or` 支援 2+ 參數、`+/-` 嚴格二元；並在 [parser.ts](src/parser.ts) 針對 `+`/`-` 超過 2 參數給出巢狀改寫 `fix_hint` |
| 2. `max_loops N` 計數方式 | 不確定是「單邊各自計數」還是「整個 flow 累計」 | 在 [AI_GUIDE.md](AI_GUIDE.md) 明寫為「單邊獨立計數（該邊最多觸發 N 次）」 |
| 3. 同邊能否並存 `passes` 與 `effects` | 手冊範例把兩者拆在不同邊，作者寫在同一邊時不確定會不會過 | 在 [AI_GUIDE.md](AI_GUIDE.md) 明確說明「同一條 `edge` 可同時寫 `(passes ...)` 與 `(effects ...)`」 |
| 4. 失敗／駁回分支寫法與範例一致性 | 範例 `(ends sent rejected)` 沒寫進 `rejected` 的邊，且沒說明失敗邊怎麼寫 | 補齊 [AI_GUIDE.md](AI_GUIDE.md) 範例中的 `sales_reject` 邊，並註明失敗/駁回直接寫一般 `edge` |
| 5. `trim` 對字串最小長度的影響 | `(str 1 40)` 經 `trim` 後可能變空字串，不確定 Z3 是否檢查或該寫 `0` 還是 `1` | 在 [AI_GUIDE.md](AI_GUIDE.md) 明說 `trim` 可能縮短至 0、建議輸出寫 `(str 0 ...)`，並註明 Z3 輸出證明僅對 `int` |
| 6. 自動測試漏了 `require_rule` 執行期雙保險 | [emitter_test.ts](src/emitter_test.ts) 有產 `gate_missing` 測試，但還沒產 `rule_missing` 測試 | 在 [emitter_test.ts](src/emitter_test.ts) 新增 `require_rule` 偽造繞過測試生成（因此三題測試分別從 7/12/14 增加為 **8/13/15** 個並全數通過） |
| 7. 診斷 `fix_hint` 完整性 | `E_UNKNOWN_RULE` 與部分 `E_ISOLATION_VIOLATION` 缺明確修復提示 | 在 [checker.ts](src/checker.ts) 為 `passes`/`effects`/`require_gate`/`require_rule` 補齊結構化 `fix_hint` |
