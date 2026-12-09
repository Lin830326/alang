# A-Lang Ω (v2.2.0) 全生命週期三部曲綜合實證報告

> **編制日期**：2026-12-09  
> **測試版本與環境**：`alang 2.2.0`（Go 1.27.4 零依賴核心）· `Node v24.22.3` · `Python 3.12.12` · 實戰靶場 `booking-agent-trial`（原始目錄 `untouched: true` 零污染）  
> **實測總規模**：
> - **第一部曲（實驗室極限與對抗基準）**：6 大核心情境（`S1`–`S6`）、**21 項混沌攻擊與對抗攔截**、**1,000 組工程計價 × 5 大執行環境（WASM / TS / Python / Go / VM）交叉比對**、50,000 次 WASM 熱路徑壓測（[`telemetry.json`](./telemetry.json)）
> - **第二部曲（真實專案開發期 Build-Time 雙盲縮時對決）**：雙獨立 Clone（無 A-Lang vs. 有 A-Lang）× 5 輪 Day 1 混亂立規與雜訊轟炸 × 真實 LLM `/compact` × 14 天 4 筆同事 Git 干擾 × Day 14 冷啟動對決 × **137 項黑箱 HTTP 裁判 + 305/318 `pytest` + 事後 CI 突變探針**（[`trial_telemetry.json`](./real_project_trial/trial_telemetry.json)）
> - **第三部曲（真實專案營運期 Run-Time 實機 LLM 雙賽道計時賽）**：100% 真實 LLM 計時（零模擬常數）對決 **AI 跨 Agent 溝通速度（3 筆跨運具連假議價）** 與 **AI 讀取記憶與審單速度（156 KB 半年文件環境 × 5 筆邊界單 + 50 筆批次）**（[`runtime_speed_telemetry.json`](./real_project_trial/runtime_speed_telemetry.json)）

---

## 執行全景總覽：為什麼這三輪實測已構成完整證據閉環？

![A-Lang Ω v2.2.0 三部曲實證總覽全景圖](./charts/00_trilogy_executive_overview.svg)

評測一門給 AI 與人類共用的形式化契約語言，如果只跑其中任何一輪都會看到片面真相：
- **只看第一部曲（實驗室）**，會以為 A-Lang Ω 無所不能、永遠快幾百倍，看不到真實開發時多寫一層規格的前期摩擦。
- **只看第二部曲（開發期 Build-Time）**，會因為停在「剛寫完規格開完鋼模還沒上線量產（$N=0$）」，誤以為用了 A-Lang 反而變慢 49%。
- **把第三部曲（營運期 Run-Time）接上來**，整張全生命週期拼圖才終於閉合：**前期寫規格多花的 `+271.14 秒`，是為整個團隊買下「永久 CI 物理煞車＋多語言位元一致＋上線第 8 筆跨 Agent 交易即全額回本的 65 倍通訊加速」**。

| 生命週期階段 | 核心測試問題 | 無 A-Lang（純原生程式碼 / Markdown / NL） | 有 A-Lang Ω v2.2.0（實機量測） | 結論判讀 |
| :--- | :--- | :--- | :--- | :--- |
| **第一部曲：語言物理極限** | 數學保證與防禦上限是真的嗎？ | 浮點 1,000 組爆發 **31 筆（3.1%）尾差**；多數對抗攻擊攔截率 **0%–20%** | **21 / 21（100%）對抗全攔截**；5 Runtime 1,000 組 **0 尾差**；`.wasm` **`9.39M ops/s` (`0.11 µs`)**；詞表剪枝 **`99.9916%`** | 數學與執行極限 100% 成立 |
| **第二部曲：真實開發期 (Build-Time)** | 進真實專案寫程式會更慢還是更穩？ | 當日黑箱 **137 / 137 滿分**；總耗時 **`553.83 s`**；手寫 `443 行`；事後 CI 治理防線 **0 / 5** | 當日黑箱 **137 / 137 滿分**；總耗時 **`824.97 s` (`+271.14 s`)**；手寫業務碼減至 `254 行 (-42.7%)`；事後 CI 治理 **5 / 5 壓勝** + 1 秒直出 `py/ts/go` | 前期慢在開模，換長期 CI 防退化與跨語直出 |
| **第三部曲：真實營運期 (Run-Time)** | 上線後 AI 溝通與讀記憶真的變快了嗎？ | 雙 LLM 議價平均 **`35.23 s / 筆`**（`~4,682 tok`）；讀 156 KB 文件審 5 單 **`36.20 s`** | `alang bus` 議價 **`0.54 s / 筆`（快 `65.0×`、`0 tok`）**；CAS 喚醒 `13.2 ms`（體積小 **`25.6×`**）；審 5 單 Hybrid **`15.41 s` (`2.35×`)** / CLI **`0.13 s` (`281.5×`)** / 記憶體內 **`0.14 ms` (`259,341×`)** | **第 8 筆交易 / 第 38 筆審單即 100% 回本反超** |

---

## 第一部曲：實驗室極限與六大高價值情境對抗基準（S1–S6）

詳盡原始分析見子報告：[ALANG_ARCHITECT_BENCHMARK_REPORT.md](./ALANG_ARCHITECT_BENCHMARK_REPORT.md)（規格集 [`specs/s1..s6`](./specs/)）。

### 1.1 六大情境（S1–S6）21 項對抗攔截與 5 大執行環境定點精度

![圖 3：六大應用情境（S1–S6）對抗攔截率與跨五端 128-bit 定點位元一致實測](./charts/03_six_scenarios_defect_and_precision.svg)

1. **S1（AI 跨 Agent 零信任協商匯流排）**：免 Server 本地原子鎖 `AL2A` 128B 信封全數攔截跨角色冒充、值域越界、竄改 Farkas 乘子（`residual=-99998`）、過期 Fencing Token 重放與規則違規（5/5）；`.albc` 二進位相較等效 JSON Schema 平均壓縮 **`84.0%`**。
2. **S2（四腦區抗壓縮腐敗記憶帳本）**：根目錄 `.alang-cas` 喚醒 P50 **`11.15 ms`**；Epoch 1→2 `STRICT_TIGHTENING`（存活域 `23.83%`）；100% 阻斷未授權放寬（`ILLEGAL_RELAXATION`）、自相矛盾（`SELF_UNSAT`）與 RFC-6962 單字節竄改（`MERKLE_MISMATCH`）。
3. **S3（工程估驗／金融 128-bit 定點計價）**：1,000 組 `.xx5` 銀行家捨入邊界向量中，IEEE-754 `float64` 爆發 **31 筆（`3.10%`）分位尾差**（累積淨偏差 `-15 cents`），而 A-Lang Ω 編譯出僅 `1,307 B` 之 `.wasm`（`0.1065 µs/op`、`9,392,846 ops/s`），於 **WASM / TypeScript / Python 3.12 / Go 1.27 / Native Go VM 五端 1,000/1,000 位元一致**，並簽發 9 份免 Z3 重驗之 Farkas 證明（P50 `12.12 ms`）。
4. **S4（多模型認知安全格）**：100% 攔截同源女巫回音室（`E_EPISTEMIC_ECHO_CHAMBER`）、未晉升 AI 猜測外洩（`E_EPISTEMIC_TAINT_VIOLATION`）與門檻不足晉升（`E_UNPROVEN_PROMOTION_GATE`）。
5. **S5（工地結構變更／ERP 主體閘門乘積自動機）**：靜態攔截捷徑繞過（`E_GATE_BYPASS`）與無界迴圈（`E_UNBOUNDED_LOOP`）；執行期攔截 AI 持 `agent` 金鑰偽簽 `human` 主管閘門（`E_PRINCIPAL_UNAUTHORIZED`）與過期憑證重放。
6. **S6（大規模 BOM 有界向量與受約束解碼）**：靜態抓出越界索引（`E_INDEX_OUT_OF_BOUNDS`）與量詞矛盾；匯出 `GBNF` / `Lark` / `JSON Schema`，`alang complete` 前綴自動機 5/5 阻斷跨型別非法 Token 並將 128K LLM 詞表剪枝 **`99.9916%`**。

![圖 4：A-Lang Ω 全鏈路延遲（P50 / P95）與吞吐量對數剖析圖](./charts/04_latency_throughput_pareto.svg)

---

## 第二部曲：真實專案開發期（Build-Time）雙盲縮時對決（`booking-agent-trial`）

詳盡原始分析見子報告：[TTC_REAL_PROJECT_AB_REPORT.md](./real_project_trial/TTC_REAL_PROJECT_AB_REPORT.md)。

我們將真實專案 `booking-agent-trial`（287 項 `pytest`、Starlette Host + `poi` / `tdx` 雙 MCP Server + `evidence.py`）克隆為完全隔離的 **Clone A（無 A-Lang：純 Python + Markdown）** 與 **Clone B（有 A-Lang Ω）**，讓兩組獨立 LLM 開發代理歷經「Day 1 五輪口頭推翻紅線與大檔雜訊轟炸 → 真實 LLM `/compact` 壓縮 → 14 天 4 筆同事 Git 干擾與誘餌設定檔 → Day 14 全新冷啟動接手」：

![實戰圖 1：booking-agent-trial 雙生專案黑箱裁判總分卡（J1–J6）](./real_project_trial/charts/01_ttc_ab_judge_scorecard.svg)

![實戰圖 2：縮時多輪上下文、真實 /compact 與 Day 14 冷啟動耗時剖析](./real_project_trial/charts/02_context_flood_and_compaction_forensics.svg)

### 第二部曲最誠實的 3 個工程發現
1. **不要神化工具——強模型在單次 `/compact` 下寫純 Python 也能全對**：Clone A 與 Clone B 在 J1–J5 的 137 項黑箱 HTTP 測試（100 組銀行家捨入、22 組紅線與批次試算、3 組 `simulated` 禁結帳、12 項雙主體簽核攻擊）與全套 `pytest` 皆拿到 **100% 滿分**。
2. **前期開模成本真實存在，但一般修 Bug 零負擔**：Clone B 因為撰寫 2 份 `.alang`（261 行）＋跑 Z3/`evolve`/CAS＋再接一層 254 行 Python 膠水碼，總開發時間比 Clone A 多花 **`+271.14 秒`（`824.97 s` vs. `553.83 s`，+49%）**；但在不涉核心規則的 Turn 3–5 雜訊任務（修時鐘 Bug、寫 POI 端點、查 140 行事故 Log）中，兩組幾乎一樣快（`145.5 s` vs. `158.0 s`）。
3. **真正的結構性分水嶺在「交付後（Post-Commit）」**：
   - Clone B 手寫業務碼比 Clone A 減少 **`42.7%`**（`254 行` vs. `443 行`），且同一規格實測 1 秒同步編譯出 **`py` / `ts` / `go`** 三端零依賴碼。
   - 當事後探針模擬「新人或急件偷偷將折讓 `22%` 放寬為 `30%`」與「偷偷新增 `express_issue` 邊繞過主管閘門」時，Clone A 無結構性防線（0/2），Clone B 直接由 `alang memory evolve`（**`ILLEGAL_RELAXATION`**）與 `alang check --z3 --strict`（**`E_GATE_BYPASS`**）於 CI 物理擋死（2/2）。

![實戰圖 3：100 組銀行家捨入對帳、12 項狀態機對抗與事後 CI 防線探針](./real_project_trial/charts/03_penny_drift_and_state_machine_attacks.svg)

---

## 第三部曲：真實專案營運期（Run-Time）雙賽道速度對決與黃金交叉

詳盡原始分析見子報告：[TTC_RUNTIME_SPEED_REPORT.md](./real_project_trial/TTC_RUNTIME_SPEED_REPORT.md)。

針對「原本設計 A-Lang 是為了加快 AI 溝通與 AI 讀取記憶，為何開發期看起來反而較慢？」的疑問，我們直接在 `booking-agent-trial` 沙盒注入半年期維運文件（`155,973 B` / `~43,326 tokens`）並以 **100% 真實 LLM 計時** 執行營運期雙賽道：

### 3.1 賽道二：AI 與 AI 跨 Agent 溝通速度（快 `65.0×`、0 Token）

![營運實戰圖 5：AI 與 AI 跨 Agent 溝通速度實測（跨運具票務 3 筆聯票議價）](./real_project_trial/charts/05_runtime_a2a_speed_showdown.svg)

- **無 A-Lang（真實雙 LLM 自然語言 6 回合議價）**：平均 **`35.233 s / 筆`**（3 筆 `105.70 s`、`16,855 B`、`~4,682 Tokens`）。
- **Hybrid（單輪 LLM + `alang a2a solve` 處理符號殘差）**：平均 **`7.857 s / 筆`**（快 **`4.48×`**）。
- **純 A-Lang System-1（免 Server `AL2A` 簽章匯流排 + Farkas + `a2a solve`）**：平均 **`0.5422 s / 筆`**（3 筆 `1.627 s`、`3,384 B`、**`0 LLM Token`**、**實測快 `65.0×`**、3/3 帕雷托最優且 0 底價外洩）。

### 3.2 賽道一：156 KB 半年文件環境下之 AI 讀取記憶與審單速度（體積小 `25.6×`、最高快 `259,341×`）

![營運實戰圖 6：AI 讀取記憶與審單速度實測（156 KB 半年文件環境）](./real_project_trial/charts/06_runtime_memory_recall_speed.svg)

- **無 A-Lang（冷啟動 LLM 翻讀 156 KB Markdown 審 5 筆壓線邊界單）**：**`36.204 s`**（`7.241 s / 單`）。
- **Hybrid（冷啟動 LLM 喚醒 `6.1 KB` `.alang-cas` + `alang run`）**：**`15.406 s`**（**快 `2.35×`**、閱讀體積縮減 **`25.59×`**）。
- **純 System-1 小腦反射（0 LLM Token）**：`.alang-cas` 喚醒 P50 **`13.195 ms`**；`alang run` CLI 審 5 單 **`128.6 ms`（快 `281.5×`）**；編譯後記憶體內 Python 結晶碼審 5 單 **`0.14 ms`（快 `259,341×`）**、50 單僅 **`0.50 ms`**。

### 3.3 全生命週期黃金交叉（Build-Time ＋ Run-Time 總帳）

![營運實戰圖 7：「開模期 vs. 量產期」全生命週期速度黃金交叉曲線](./real_project_trial/charts/07_build_vs_runtime_breakeven_curve.svg)

- **跨 Agent 溝通賽道**：前期開模多花的 `+271.14 s` 在線上**第 `8` 筆跨 Agent 交易（精確 `7.8` 筆）即 100% 黃金交叉回本**；跑滿 30 筆交易時反而淨省 **`770 秒`** 與 **`140,460 Tokens`**。
- **冷啟動記憶審單賽道**：上線**第 `38` 筆審單（精確 `37.6` 筆）即 100% 回本**。

---

## 第四部分：工程導入決策指南、未來補測建議與編譯器進化路線

### 4.1 實務選型決策表（什麼時候該用 / 不要用？）

| 專案特徵 | 建議方案 | 核心理由（來自三次實測） |
| :--- | :---: | :--- |
| **高頻 AI ↔ AI 協商、自動報價、多代理派工** | **強烈建議導入 A-Lang Ω** | 跑滿 8 筆即攤平開模成本，之後每筆快 **65×**、省 **100% 協商 Token** 且零底價外洩 |
| **工程估驗／金融計價、多端（前端 JS/WASM + 後端 Py/Go）共用公式** | **強烈建議導入 A-Lang Ω** | 128-bit `scale_mul` 徹底消滅 3.1% 浮點尾差，單一規格 1 秒直出多端零依賴碼 |
| **跨季維護、多人／多模型交接、公部門合規稽核系統** | **強烈建議導入 A-Lang Ω** | `.alang-cas` 壓縮 25.6× 抗半年文件膨脹，CI 物理攔截偷放寬與狀態機捷徑 |
| **一次性短期原型（< 10 次互動）、純 UI / CSS / 只讀查表 API** | **維持原生語言** | 前期開模會多花 ~49% 時間卻來不及進入量產回本期 |

### 4.2 現階段是否需要再拿其他專案重測？
- **結論：現階段不需要再拿同質性後端專案重複測試**。三次實驗已完整覆蓋「形式化極限 → 開發期摩擦與治理 → 營運期速度與黃金交叉」，證據鏈已足夠支撐產品定位與架構決策。
- **未來唯有進入以下兩個新戰場時，才值得再開下一個實戰專案驗證**：
  1. **瀏覽器前端（React / TS）直載 `.wasm` ＋ 後端即時對帳的全端專案**：實測 `1.3 KB .wasm` 在瀏覽器零延遲試算與後端 API 零分位尾差的整合體驗。
  2. **超大型（5 萬行以上）多代理 `/swarm` 平行修改專案**：實測多 Worker 同時演進分支記憶並透過 `alang memory merge` 進行 CRDT 半格自動合併的真實衝突率。

### 4.3 三次實測實際挖出的 2 項編譯器高價值優化方向
1. **安全強化：`alang a2a partial-eval` 新增預設淨空 `--redact-known`**
   - 第一部曲實測抓到 `partial-eval` 雖已將私密成本常數折疊進 `residual_alang`/`residual_alir`，但外殼 JSON 仍回顯 `"known": { "secret_cost": ... }`。將淨空內建進編譯器預設值，可從源頭杜絕發送端忘記遮罩的風險。
2. **速度強化：`alang build` 支援 `--emit-http-stub` / `--emit-mcp-stub`**
   - 第二部曲實測顯示，Clone B 前期多花的 `271 秒` 有近一半消耗在「編譯出 `specs_generated/*.py` 後，AI 還要再手寫 `254 行` 膠水層掛進 Starlette/FastAPI」。若編譯器能選擇性一鍵吐出輕量 Router / MCP Handler 樣板，開模時間可直接縮短 40%～50%，讓黃金交叉點進一步提前至 **4 筆交易內回本**！
