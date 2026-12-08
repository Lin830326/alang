---
name: alang-memory
description: 四腦區認知記憶與免 Server 蜂群協作 SOP（A-Lang Ω v2.2.0）：依真實神經科學分工「新皮質 .md（語意敘事與品味）」、「海馬迴 graphify/CodeGraph（空間拓撲與關聯索引）」、「前額葉＋前扣帶迴 Z3/Flow/MPST（衝突偵測與規則煞車）」與「小腦＋基底核 .alang-cas/.albc/.wasm（結晶化 System-1 肌肉反射）」。當進入含 .alang-cas/ 或 specs/*.alang 的專案、對話中剛拍板新的數字邊界／計價公式／簽核流程／踩坑教訓，或在 /swarm 中需要跨 Worker 簽章契約交接時使用。
---

# 四腦區認知記憶與無伺服器蜂群協作手冊（`alang-memory`）

這份技能依真實大腦認知結構設計，讓 AI 不只在 `/swarm` 蜂群模式有用，而是在**每一次日常 1-on-1 人機對話**裡，都能透過 `alang` 記住自己以前做過什麼、累積經過數學驗證的硬成果，杜絕長對話壓縮（`/compact`）後的記憶腐敗（Memory Rot）。

## 一、四腦區認知分工鐵律（對齊真實神經科學）

| 真實大腦結構 | 負責載體 | 存什麼內容 | 常用喚醒／執行方式 |
| :--- | :--- | :--- | :--- |
| **1. 大腦新皮質**<br>*(Neocortex，左右半球協作)* | **`.md`**（`GEMINI.md` / `SKILL.md` / `docs/*.md`） | 語言敘事、背景脈絡、溝通溫度、開放式設計品味 | 自然語言閱讀與更新 |
| **2. 海馬迴 ＋ 內嗅皮質**<br>*(Hippocampus)* | **知識圖譜**（`graphify` / CodeGraph） | 檔案依賴、函式呼叫鏈、系統空間拓撲地圖與事件索引 | `codegraph_explore` / `graphify` 查詢 |
| **3. 前額葉 ＋ 前扣帶迴**<br>*(PFC + ACC / System-2)* | **A-Lang 驗證與閘門**（`Z3` / `evolve` / `flow` / `protocol`） | 衝突警報（`unsat_core` 抓新舊記憶打架）、衝動煞車（不可自簽人間閘門）、多步邏輯推演 | `alang_check`（`z3:true, strict:true`）<br>`alang_memory{op:"evolve"}` |
| **4. 小腦 ＋ 基底核**<br>*(Cerebellum / System-1)* | **結晶帳本與執行碼**（`.alang-cas/` + `.albc` / `.wasm` 原生 VM） | 練熟硬化後的數值紅線（`memory` / `rule`）、精準定點計價（`transform`）、毫秒級零思考肌肉記憶反射 | 喚醒：`alang_cas{op:"status"}`<br>落盤：`alang_cas{op:"commit"}`<br>反射執行：`alang_run` / `.wasm` |

> **記憶固著生命週期**：新皮質與海馬迴在對話裡摸索踩坑 → 前額葉／前扣帶迴（Z3 + `evolve`）確認無矛盾並上鎖閘門 → 下沉結晶進小腦（`.alang-cas/` + `.wasm`），從此下次只要 25 毫秒零幻覺反射直出。

## 二、日常 1-on-1 對話閉環（讓 AI 懂自己以前在幹嘛）

1. **進場喚醒（< 15 ms）**：進入任何存在 `.alang-cas/` 的專案，或在 `/compact` 壓縮上下文之後，先呼叫 MCP 工具 `alang_cas`（`{"op": "status"}`，預設讀取 `.alang-cas`）或 CLI `alang cas status`。一秒讀回所有作用中的 `memory` Epoch、不變量、來源 `note` 與 RFC-6962 Merkle 完整性，不必回頭翻幾百行聊天紀錄。
2. **拍板即結晶（杜絕重蹈覆轍）**：當使用者在對話中確認新的業務紅線、計算公式或修正踩坑地雷時：
   - 寫入或更新專案 `specs/*.alang`（在 `invariant` / `require` 補上 `(note "日期與踩坑背景")`）。
   - 先過前額葉把關：`alang_check`（`z3: true, strict: true`）；若更新既有 `memory`，跑 `alang_memory`（`op: "evolve"`）證明單調收緊（`STRICT_TIGHTENING`）、等價重整（`EQUIVALENT`）或經人類授權放寬，絕不讓新舊記憶偷偷打架。
   - 通過後下沉小腦：執行 `alang_cas`（`op: "commit"`）原子寫入 `.alang-cas/`，並可視需要用 `alang_explain` 同步更新新皮質人類可讀摘要。
3. **執行期優先走小腦反射**：遇到已結晶的規則／公式計算，直接用 `alang_run`（或已編譯的 `.wasm` / TS / Go / Python）零幻覺算出精準結果，不再靠 LLM 心算。

## 三、`/swarm` 蜂群免 Server 本地匯流排模式

在同一個專案資料夾跑 `/swarm` 時，**不需要額外啟動背景 `alang serve` TCP 程序**：

1. **分流原則**：
   - 純無交集平行任務（各自改不同獨立檔案、文案潤飾）→ 直接用 `/swarm` 原生留言板即可，勿殺雞用牛刀。
   - 多角色契約交接、安全／數值把關（Author ↔ Verifier）、多方預算／排程協商 → 啟用 **Serverless Local Bus**。
2. **免 Server 零信任交接流程**（`alang_bus` 省略 `server` 即自動使用 `.alang-cas` 本地原子鎖）：
   - Coordinator：`alang_bus{op:"open", file:"specs/contract.alang", protocol_name:"...", require_signed_al2a:true}`（省略 `server`，預設 `store_dir: ".alang-cas"`）。
   - 各 Worker：透過 `alang_a2a{op:"keygen"}` 產生獨立金鑰 → `alang_bus{op:"join"}` 釘選角色公鑰 → `alang_bus{op:"send"}` 簽章送出型別化酬載、符號殘差或 Farkas 證明。
   - `/swarm` 留言板僅當零成本喚醒門鈴：只發 `@<peer> [AL2A:wake]`，不在共享板貼長篇自然語言或洩漏私有成本。
   - 接收端呼叫 `alang_bus{op:"inbox", role:"...", since_seq:N, wait_ms:5000}` 讀取已驗簽訊息；收工時呼叫 `alang_bus{op:"transcript"}` 取得 RFC-6962 `transcript_merkle_root` 稽核存證，零背景程序殘留。
