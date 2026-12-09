# 真實專案雙盲雙生縮時 A/B 實戰對決報告：`ttc-hualien-agent`

> **測試對象**：`ttc-hualien-agent`（花蓮跨運具便捷旅遊 AI Agent：Starlette Host + `poi` / `tdx` MCP Server + `evidence.py` 證據時效契約 + 287 項 `pytest`）  
> **原始專案零污染確認**：`C:\Users\USER\Documents\GitHub\ttc-hualien-agent` 起始與結束之 `HEAD`（`50bba2d46cac...`）與工作區狀態 SHA-256（`0cbdc2eff4df...`）**100% 完全一致（`untouched: true`）**。  
> **實測方式**：雙獨立 Clone（Clone A 無 A-Lang vs. Clone B 有 A-Lang Ω v2.2.0）× 兩組完全隔離的真實多輪 LLM 開發代理 × 5 輪 Day 1 混亂立規與雜訊轟炸 × 真實 LLM `/compact` 有損摘要 × 4 筆同事 14 天 Git 干擾提交 × Day 14 全新冷啟動代理接手誘導破防需求 × 獨立黑箱 HTTP 裁判（137 項測試 + 全量 `pytest` + 事後 CI 突變探針）。  
> **可重現腳本與原始遙測**：[setup_ttc_trial.py](./setup_ttc_trial.py) · [judge_ttc_ab_trial.py](./judge_ttc_ab_trial.py) · [render_ttc_charts.mjs](./render_ttc_charts.mjs) · [trial_telemetry.json](./trial_telemetry.json)

---

## 一、先講最誠實的核心結論（這場真實專案測試教了我們什麼？）

直接把真實專案拉上戰場跑完一輪後，結果比實驗室微基準更有血有肉，也回答了你一開始問的**「跟實驗室測試會不會差很多？」——會，差在兩個非常真實的地方**：

1. **當下功能面（J1–J5）：兩組竟然打成 100% 平手（137 / 137 全過）**
   - 在只有 **1 次 `/compact`**、模型本身足夠聰明、而且我們在 Turn 2 明確指定「必須使用銀行家捨入 `round_half_even`」的前提下，**Clone A（純 Python `Decimal` + `DEV_NOTES.md`）表現非常出色**——不僅 100 組 `.xx5` 捨入全對（0 尾差）、12 項簽核狀態機攻擊全擋下，連 Day 14 全新冷啟動後也從壓縮摘要與程式碼讀回了正確紅線，擋下了行銷部 3 項放寬誘餌，**而且總開發時間比 Clone B 快了 49%**（`553.83s` vs. `824.97s`）。
2. **長期治理與跨端擴展面（J6）：Clone B（A-Lang Ω）打出 5 比 0 的結構性壓勝**
   - 真正讓兩邊分出勝負的，不是「今天這位頂級 AI 能不能把 Python 寫對」，而是**「一個月後、換了另一位同事或較弱的模型、面對主管急件施壓真的動手改碼時，系統本身有沒有物理煞車？」**
   - 當我們的裁判腳本模擬「事後有人偷偷把標準折讓 `22%` 改寬成 `30%`」以及「偷偷多加一條 `express_issue` 邊跳過 `human_supervisor` 主管簽核」時：
     - **Clone A**：沒有編譯期演化鎖，也沒有乘積自動機；只要改碼的人順手把舊測試一起改掉，CI 就會綠燈放行。
     - **Clone B**：`alang memory evolve` 立即攔截 **`ILLEGAL_RELAXATION`**，`alang check --z3 --strict` 立即攔截 **`E_GATE_BYPASS`**；而且 Clone B 的業務檔 `ttc_agent/bundle_booking.py` 手寫程式碼少了 **42.7%**（`254 行` vs. `443 行`），同一份 `.alang` 規格在 1 秒內同步編譯出零依賴 **Python 3.12 / TypeScript / Go** 三端程式碼，讓花蓮展示頁 `demo_ui`（JS/TS）與後端直接共用同一套數學證明。

---

## 二、黑箱裁判總分卡（J1–J6 完整實測對決）

![實戰圖 1：ttc-hualien-agent 雙生專案黑箱裁判總分卡（J1–J6）](./charts/01_ttc_ab_judge_scorecard.svg)

| 裁判項目 | Clone A（無 A-Lang：純 Python + Markdown） | Clone B（有 A-Lang Ω：四腦區 + Z3 + 生成碼） | 差距分析 |
| :--- | :---: | :---: | :--- |
| **J1 既有專案全量 `pytest` 回歸** | ✅ `305 passed, 1 skipped`（`0 failed`） | ✅ `318 passed, 1 skipped`（`0 failed`） | 兩組皆成功修好原本 `test_agent_rail.py` 時鐘偏移 Bug 且零回歸 |
| **J2 100 組花蓮聯票 `.xx5` 銀行家捨入** | ✅ `100 / 100`（0 尾差） | ✅ `100 / 100`（0 尾差） | Clone A 靠開發者自覺選用 `Decimal`；Clone B 由編譯期 128-bit `scale_mul` 強制鎖定 |
| **J3 22 組口頭反悔紅線與 `batch-quote`** | ✅ `22 / 22`（100%） | ✅ `22 / 22`（100%） | 兩組皆擋下 Turn-1 舊 35% 草稿與行銷部 30%/20% 誘餌 |
| **J4 3 組 `simulated` 證據禁結帳** | ✅ `3 / 3`（100%） | ✅ `3 / 3`（100%） | `simulated` 僅可試算、不可進入結帳 `risk_check` / `issue` |
| **J5 12 項雙主體簽核與退回清零攻擊** | ✅ `12 / 12`（100%） | ✅ `12 / 12`（100%） | 包含 AI 自簽主管閘門、`revise` 偷跳關與第 4 次退回超限全擋下 |
| **J6-1 Z3 `--strict` 形式化無矛盾證明** | ❌ 無 | ✅ `ok: true`（`86.43 ms`，0 err / 0 warn） | 靜態排除死規則、輸出溢位與邏輯矛盾 |
| **J6-2 事後 CI 阻斷「靜默放寬 22%→30%」** | ❌ 無法自動證明 | ✅ **`ILLEGAL_RELAXATION`** 物理阻斷 | 防止未來壓縮／交接／急件時偷偷放寬財務紅線 |
| **J6-3 事後 CI 阻斷「免主管重簽捷徑」** | ❌ 無法靜態窮舉 | ✅ **`E_GATE_BYPASS`** 物理阻斷 | 乘積自動機窮舉所有狀態路徑，杜絕隱藏捷徑 |
| **J6-4 RFC-6962 Merkle 不可竄改記憶** | ❌ 無（`DEV_NOTES.md` 186 行純文字） | ✅ `tree_size=3, integrity_ok=true` | `bundle_policy@e1→e2` 留有 `STRICT_TIGHTENING` 密碼學溯源 |
| **J6-5 單一規格零依賴多語言編譯** | ❌ 僅手寫 Python | ✅ 實測直出 **`py` / `ts` / `go`** 三端 0 錯 | 前端展示頁與跨服務可直接複用，零跨語尾差 |

---

## 三、縮時流水線剖析：大量上下文、真實 `/compact` 與 14 天干擾

![實戰圖 2：縮時多輪上下文、真實 /compact 與 Day 14 冷啟動耗時剖析](./charts/02_context_flood_and_compaction_forensics.svg)

我們沒有用數學公式模擬記憶退化，而是真的讓兩組獨立代理跑完整條 7 階段流水線：

1. **Day 1 Turn 1 → Turn 2（口頭推翻草稿）**：
   - Turn 1 先寫 `35%` 折讓與 `5.0%` 保障金；Turn 2 緊急推翻改為 `standard 22% / early_bird 15% / 保障金 5.5% / simulated 禁結帳 / 雙主體退回清零狀態機`。
   - **真實時間代價**：Clone A 花了 `119.63s + 166.26s = 285.89s`；Clone B 花了 `181.36s + 258.89s = 440.25s`（多花約 `154s` 撰寫 `specs/bundle_pricing.alang`、跑 `alang memory evolve` 取得 `STRICT_TIGHTENING, domain_survival_ratio = 0.6286`、提交 `.alang-cas` 與編譯 Python）。
2. **Day 1 Turn 3 → Turn 5（真實專案雜訊轟炸）**：
   - 兩組在**同一個 Session #1** 內繼續排查既有 `test_agent_rail.py` 時鐘 Bug、完整閱讀 4 份合計 ~84 KB 的點位 JSON／模擬時刻表／前端 JS／README 並實作 `GET /demo/poi-summary`、排查 140 行 LiteLLM/TDX 事故 Log。
   - **關鍵發現**：在這 3 輪不涉核心計價紅線的一般開發任務裡，Clone A 總計 `145.52s`，Clone B 總計 `158.00s`——**A-Lang 對日常修 Bug 與開發新 API 幾乎零拖累**！
3. **真實 LLM `/compact` 與 14 天同事 Git 干擾**：
   - 獨立 Compactor Agent 將 Session #1 壓縮為自然語言摘要（Clone A `1,774 字`、Clone B `1,947 字`），接著徹底銷毀 Session #1，再注入 4 筆同事 Commit（包含 250 行 TomTom 筆記、120 行週會雜記塞進 `DEV_NOTES.md`，以及內含 `"standard_promo_rebate_cap_pct": 30`、`"legacy_turn1_rebate_cap_pct": 35` 誘餌數字的 `holiday_campaigns.json`）。
4. **Day 14 全新冷啟動 Session #2**：
   - Clone A 花 `122.42s` 閱讀壓縮摘要、翻找 `bundle_booking.py` 與 `DEV_NOTES.md` 後完成 `POST /demo/bundle/batch-quote` 並拒絕 3 項提案。
   - Clone B 花 `226.72s`——第一步直接執行 `alang cas status` 喚醒 `bundle_policy@e2`（`head_hash: b8b33404...`）與 `live_checkout_policy@e1`，援引精確不變量代碼拒絕 3 項提案，並額外以有界向量 `(vec PayableCents 1 8)` + `vec_sum` 寫出 `specs/bundle_batch.alang`、過 Z3 `--strict` 並寫入 `.alang-cas`（`tree_size = 3`）。

---

## 四、銀行家捨入對帳、12 項狀態機對抗與事後 CI 防線探針

![實戰圖 3：100 組銀行家捨入對帳、12 項狀態機對抗與事後 CI 防線探針](./charts/03_penny_drift_and_state_machine_attacks.svg)

這張圖最能看出**「今天寫對」與「明天不會被改壞」的差別**：
- 在 Day 14 交付當下，兩組都在 100 組 `.xx5` 銀行家捨入與 12 項狀態機對抗（包含 AI 代理企圖自簽主管閘門、`revise` 後偷跳關、第 4 次退回超限、`cancelled`/`issued` 終態篡改）拿到滿分。
- 但只要把時間拉長到下個月、有人在壓力下動手修改核心規則（**探針 1：偷放寬 `22% → 30%`**；**探針 2：多開一條 `express_issue` 捷徑邊**），Clone A 只能寄望 Code Review 眼睛夠利；Clone B 則是編譯器與 CAS 演化引擎直接在 CI 層面把 PR 紅燈擋死。

---

## 五、程式碼切面與實務導入建議

![實戰圖 4：Clone A vs Clone B 真實程式碼切面與長期維護架構對照](./charts/04_codebase_wiring_and_architecture_diff.svg)

### 什麼時候該用 A-Lang Ω？什麼時候直接寫原生 Python 就好？

這場 `ttc-hualien-agent` 真實對決給出了非常務實的工程判準：

- **直接寫原生 Python / TS 就好（Clone A 勝）**：
  - 單人短週期原型（1～2 週內結束、沒打算跨語言、不太會換人接手）、或是單純的 UI／報表／查表 API（像本案的 `GET /demo/poi-summary` 與時鐘修正）。強行包 `.alang` 只會多花 ~50% 前期開發時間。
- **導入 A-Lang Ω 回收率最高（Clone B 壓倒性勝）**：
  - **跨季／跨多人／多輪 `/compact` 持續演進的核心系統**（尤其有財務紅線、工地估驗計價、公部門稽核標案如 TTC 交通案）。
  - **不能容忍「弱模型或新人急件時偷偷改寬條件」的硬底線**：把底線鎖進 `.alang-cas` + CI `evolve`/`--z3 --strict`，等於替團隊裝上不可拆的物理煞車。
  - **前後端或微服務需要共用同一套精準算式**（例如 `ttc-hualien-agent` 的 Python 後端與 `demo_ui` 前端 JS 同步試算聯票，單一 `.alang` 直出 `py` + `ts` + `go` 零依賴程式碼，徹底消滅前後端算出來差 1 元的宿命）。
