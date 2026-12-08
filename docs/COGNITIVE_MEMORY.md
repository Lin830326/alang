# A-Lang Ω 四腦區認知記憶總覽（COGNITIVE MEMORY ANCHOR）

> **目的**：這份檔案是本專案的「新皮質白話索引」，對齊小腦結晶帳本 [`.alang-cas/`](../.alang-cas/) 與正式規格 [`specs/alang_cognitive_architecture.alang`](../specs/alang_cognitive_architecture.alang)。  
> 不管經過多少次對話壓縮（`/compact`）或切到另一個新 Session，人類看這頁 10 秒、AI 呼叫一次原生 MCP `alang_cas{op:"status"}`（或 CLI `alang cas status`），就能立刻恢復整個系統的認知結構與歷次結晶成果。

---

## 1. 四腦區認知分工對照表（對齊真實神經科學）

> **記憶固著生命週期**：新皮質與海馬迴在對話裡摸索踩坑 → 前額葉／前扣帶迴（Z3 + `evolve`）抓矛盾並上鎖閘門 → 下沉結晶進小腦（`.alang-cas/` + `.wasm`），下次只要 25 毫秒、零幻覺反射直出。

| 真實大腦結構 | 大腦裡的真實職責 | 對應 AI 系統載體 | 一句話白話理解 |
| :--- | :--- | :--- | :--- |
| **1. 大腦新皮質**<br>*(Neocortex，左右半球協作)* | 語言敘事、背景脈絡、語氣溫度、設計品味 | **`.md`**（`GEMINI.md`、`SKILL.md`、`docs/*.md`） | **「講人話、顧氣氛」**：存沒辦法寫成死公式的直覺、脈絡與風格 |
| **2. 海馬迴 ＋ 內嗅皮質**<br>*(Hippocampus：位置／網格細胞)* | 空間拓撲地圖、模組相依與事件關聯索引 | **知識圖譜**（`graphify` / CodeGraph） | **「認路、查關聯」**：記哪個檔案呼叫誰、系統怎麼連 |
| **3. 前額葉 ＋ 前扣帶迴**<br>*(PFC + ACC / System-2)* | 衝突偵測（抓矛盾）、衝動煞車（規則抑制）、多步推理 | **A-Lang 驗證與閘門**（`Z3` / `evolve` / `flow` / `protocol`） | **「審圖、抓打架」**：寫入前先抓新舊記憶矛盾，沒簽核物理鎖死 |
| **4. 小腦 ＋ 基底核**<br>*(Cerebellum / System-1)* | 練熟後的程序性肌肉反射、毫秒級零思考精準執行 | **結晶帳本與執行碼**（`.alang-cas/` + `.albc` / `.wasm` 原生 VM） | **「變肌肉記憶」**：學過一次就硬化，下次 25ms 零幻覺直出 |

> 形式化路由已寫入 [`specs/alang_cognitive_architecture.alang`](../specs/alang_cognitive_architecture.alang) 的 `transform route_cognitive_task`：
> - 已結晶可直接反射執行 → **`cerebellum_cas_vm`**
> - 需驗證矛盾、數值邊界或簽核閘門 → **`pfc_acc_verifier`**
> - 查程式碼結構與呼叫路徑 → **`hippocampus_graph`**
> - 其餘語氣、策略與白話說明 → **`neocortex_md`**

---

## 2. 本專案已結晶之小腦記憶（`.alang-cas/` 實時狀態）

- **作用中記憶單元**：`alang_core_memory`（**Epoch 3**，透明稽核樹 `tree_size = 3`）
  - **Epoch 1（基線）**：`42dd3183295f12870b63d50541402c84c83635e9daf3743c01acc03d7db41db1`
  - **Epoch 2（`STRICT_TIGHTENING`，可行域存活率 `0.3123`）**：`097d9bf373bd2e3467e4fe20885ea70fd004f0a0a8e2bbcfc441c21942fdb0cf`
  - **Epoch 3（`EQUIVALENT_NOOP`，正名為四腦區架構並維持嚴格邊界不退化）**：`5caa285fc8b2bca3bc6bef0ccb0d703541a4afb14fdbc30ce3f180696aa6b7d9`
- **最新 RFC-6962 Merkle Root**：`d673ea8677f03b788e579c09f47c82ffd8bc28f9ca0d18eddf5fb1b9921bc322`（`integrity_ok: true`）

### 已上鎖的核心不變量（`alang_cas{op:"status"}` 一鍵喚醒）
1. **`[z3_rlimit_deterministic_500k]`**：`z3_rlimit <= 500000` — 前額葉／ACC（Z3 驗證池）確定性步數上限鎖定 500,000，避免 CPU 抖動導致驗證不穩。
2. **`[vec_unroll_max_32]`**：`vec_unroll_max <= 32` — 有界向量量詞展開上限鎖定 32，維持毫秒級 QF_LIA 驗證。
3. **`[decimal_scale_cap]`**：`decimal_scale <= 6` — 定點數精度鎖定 `1..6` 位，徹底避開 IEEE-754 浮點尾差。
4. **`[al2a_header_fixed_128b]`**：`al2a_header_bytes = 128` — `AL2A` 二進位信封標頭固定 128 bytes，含 Ed25519 簽章與協定雜湊。

---

## 3. 日常 1-on-1 與 `/swarm` 快速指令

```bash
# 1. 新開 Session 或 /compact 後，毫秒級喚醒小腦結晶記憶（MCP 對應：alang_cas {op: "status"}）
alang cas status --store .alang-cas

# 2. 經前額葉（Z3）驗證無矛盾後，原子提交下沉小腦結晶帳本
alang check specs/alang_cognitive_architecture.alang --z3 --strict
alang cas commit --store .alang-cas --file specs/alang_cognitive_architecture.alang --author wuhe

# 3. /swarm 蜂群免開背景 Server 本地零信任匯流排（省略 --server 自動走 .alang-cas 原子鎖）
alang bus open       --store .alang-cas --file specs/alang_cognitive_architecture.alang --protocol serverless_swarm_handoff --require-signed
alang bus join       --store .alang-cas --session <sid> --role coordinator_agent --key-file coord.key.json
alang bus send       --store .alang-cas --session <sid> --role coordinator_agent --performative PROPOSE --payload @task.json --key-file coord.key.json --fencing 1 --proto-hash <64-hex>
alang bus inbox      --store .alang-cas --session <sid> --role worker_agent --since 0 --wait-ms 5000
alang bus transcript --store .alang-cas --session <sid>
```
