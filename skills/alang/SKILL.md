---
name: alang
description: 使用 A-Lang Ω (v2.2.1) 撰寫並以 Z3 形式化驗證「業務檢核規則（rule）」、「資料轉換／128-bit 定點計價／認知晉升（transform）」、「結晶記憶帳本（memory）」、「主體綁定乘積自動機（flow）」、「多方會話協定（protocol）」、「DAG 模組匯入（import）」與「有界向量量詞（vec / forall_vec / exists_vec / vec_map_sum / at）」，通過後可直接以零 LLM 暫存器位元組碼 VM 執行（alang run），或編譯成零依賴 TypeScript、Python 3.12、Go（含一鍵 HTTP / MCP Stub 樣板）、純數值 WebAssembly（--target wasm）、.alir/.albc 與 Dual-Brain Agent Skill（--target skill），並支援零 Z3 信任 Farkas 證明憑證（alang cert）、受約束解碼文法（alang grammar/complete）、持久化 CAS Merkle-DAG 與左腦記憶摘要喚醒（alang cas status/commit/audit）、免 Server 本地或 TCP 零信任多 Agent 協商匯流排（alang bus / alang serve）與原生 LSP（alang lsp）。遇到金額／折扣／日期計算、向量批次驗證、AI 估價共識晉升、長期記憶不變量演化、權限把關、狀態流程、副作用閘門或跨 Agent 協商時優先觸發（可透過 `alang` CLI 或 `alang mcp` 13 支工具呼叫）。
---

# A-Lang Ω（alang v2.2.1）AI 操作手冊

當專案要新增或修改「業務檢核規則、有界向量批次驗證、精準定點計價、AI 推論可信度把關、長期結晶記憶不變量、人工／驗證器簽核狀態機、跨 Agent 協商協定或需零信任證明憑證與不可竄改稽核」時，**不要直接手寫自由度過高的判斷程式碼**；請撰寫 `.alang`（或 `.alir`）規格，經 `alang` 在毫秒內做 Z3 SMT、認知安全格、乘積自動機與 MPST 證明後，再編譯成 TS / Python / Go / WebAssembly / Dual-Brain Skill，或直接由原生 Go VM 執行。

## 0. 觸發邊界（什麼時候該用 / 不要用）

- **優先使用 A-Lang Ω**：
  - **業務規則、DAG 模組匯入與有界向量（`import` / `rule` / `vec`）**：共用型別匯入（SHA-256 釘選防篡改）、採購清單 `forall_vec` / `exists_vec` / `vec_map_sum` 與 Z3 越界證明 `at`
  - **精準定點計價、純數值 WASM 與 AI 共識晉升（`transform` / `--target wasm`）**：128-bit `scale_mul`（銀行家捨入）、主觀邏輯 `opinion` / `consensus`（防回音室）、`promote_quorum` / `promote_verified`、`ensures` 後置證明與直出 W3C WebAssembly MVP 二進位
  - **結晶記憶與 CAS 透明稽核（`memory` / `cas` / `cert`）**：4 態 Z3 不變量演化（防非法放寬）、半格合併、Farkas 零 Z3 信任證明憑證與 RFC-6962 Merkle 透明稽核儲存庫
  - **高風險副作用與主體簽核（`flow`）**：綁定 `human` / `verifier` / `agent` 主體閘門、Ed25519 Capability Token、Fencing Token、共享 `budget` 與 `clears_gates` / `clears_memories` 防繞過
  - **零信任多 Agent 協商匯流排與受約束解碼（`protocol` / `a2a` / `bus` / `grammar` / `complete` / `serve` / `lsp`）**：MPST 防死鎖協定、角色 Ed25519 公鑰釘選（`/join`）、128-byte AL2A 簽章封包＋型別化負載驗證＋Farkas 證明檢核＋長輪詢收件匣＋RFC-6962 Merkle 對話稽核、Symbolic Residual A2A（0 LLM Token）與 GBNF/Lark/JSON Schema 受約束文法匯出
- **不要使用 A-Lang Ω**：
  - UI 排版、CSS、前端元件互動狀態與動畫
  - 單純 CRUD 樣板、資料庫 Schema／Migration 或純查表顯示
  - 一次性資料清理腳本（將 A-Lang Ω 留給高風險核心邏輯、記憶不變量與跨主體邊界）

## 1. 五大鐵則（絕不妥協）

1. **三態同構、DAG 匯入、零語法糖**：`.alang` ↔ `.alir`（零括號 SSA DAG）↔ `.albc`（SHA-256 內容定址二進位）無損互轉；支援無環 `(import "path.alang" (sha256 "..."))`；無巨集、無 quote、無全域可變狀態。
2. **嚴格型別與精準範圍**：`int` / `decimal`（`scale` `1..6`） / `str` / `vec` / `record` 必寫範圍或欄位；嚴禁隱式轉換；`scale_mul` 分子分母與 `decay` 係數必為編譯期常數；`at` 索引必有 Z3 越界證明。
3. **五階認知安全格（Epistemic Security Lattice）**：`axiom < verified < grounded < claim < untrusted`。未經 `promote_quorum` 或 `promote_verified`（且 Z3 證明前置條件足夠）的 `claim`/`untrusted` 不可流入高可信輸出或記憶不變量；`consensus` 嚴格禁止共享證據祖先（`E_EPISTEMIC_ECHO_CHAMBER`）。
4. **強局部隔離與主體不可自簽**：`rule`/`transform`/`memory` 只讀自身 `inputs`；`flow` 內宣告為 `human` 或 `verifier` 的閘門**絕不可由 AI 自行蓋章**，執行期須由對應主體以 Ed25519 Capability Token ＋ 遞增 Fencing Token 授權。
5. **形式化閉環與零信任驗收**：任何修改一律先過 `alang check --z3 --strict`，讀取 `code` / `counterexample` / `unsat_core` / `fix_hint` 修正至 `ok: true`；高風險交付可簽發含 Farkas 引理代數 UNSAT 對偶證明的 Proof Certificate（`alang cert`）並提交至 CAS 儲存庫（`alang cas`）。

## 2. 語法速查（v2.2.1）

- **頂層形式**：`(module "名")`、`(import "路徑" (sha256 "...")?)`、`(skill "名" (when "觸發條件"))`、`(type 名 型別)`、`(rule ...)`、`(transform ...)`、`(memory ...)`、`(flow ...)`、`(protocol ...)`。
- **型別**：`(int min max)`、`(decimal min max scale)`、`(str min max)`、`bool`、`date`、`opinion`、`(enum "a" "b")`、`(record (f1 T1) ...)`、`(vec ElemT min max)`；欄位可標 `(epistemic axiom|verified|grounded|claim|untrusted)` 或 `(claim T)`。
- **運算子**：
  - 基礎：`= != < <= > >= + - len trim upper lower if and or not implies (date "YYYY-MM-DD") date_diff in min max abs`
  - 結構與 128-bit 縮放：`(get rec field)`、`(record_lit TypeName (f1 e1) ...)`、`(scale_mul val num denom round_floor|round_ceil|round_half_even)`
  - 有界向量（v2.0.0）：`(vec_lit ElemT e1 ...)`、`(at vec idx)`、`(vec_sum vec)`、`(vec_map_sum vec field)`、`(forall_vec x vec bool_expr)`、`(exists_vec x vec bool_expr)`
  - 主觀邏輯與認知晉升：`(opinion b d u a)`、`belief`、`disbelief`、`uncertainty`、`expected_prob`、`(consensus op1 op2)`、`(decay op factor_ppm)`、`(promote_quorum val op min_b max_u)`、`(promote_verified val guard)`
- **`memory` / `transform` / `flow` / `protocol`**：支援 `(invariant ...)` 與 `(ensures ...)`、`require_memory`/`requires_memory`/`clears_memories`、`(gates (g human|verifier|agent|any))` 與 `(choice (at Role) ...)` / `(loop_to step (uses_budget b))`。

## 3. 自動化閉環指令（CLI）

```bash
# 1. 驗證單檔或資料夾（支援 .alang / .alir / .albc 與跨檔 import；CI 建議加 --z3 --strict）
alang check examples/omega_v2_fleet.alang --z3 --strict

# 2. 編譯為零依賴 TS / Python 3.12 / Go / WebAssembly (.wasm) / Dual-Brain Skill / ALIR / ALBC（選配 --emit-http-stub[-dir] / --emit-mcp-stub[-dir]）
alang build examples/omega_v2_fleet.alang --out dist/fleet.wasm --target wasm --z3 --strict
alang build specs/ --out-dir src/generated --target ts --z3 --strict --emit-tests-dir src/generated --emit-http-stub-dir src/generated --emit-mcp-stub-dir src/generated
alang build specs/ --out-dir app/generated --target py --z3 --strict --emit-http-stub-dir app/generated --emit-mcp-stub-dir app/generated
alang build specs/ --out-dir internal/generated --target go --z3 --strict --emit-http-stub-dir internal/generated --emit-mcp-stub-dir internal/generated
alang build examples/omega_v2_fleet.alang --out-dir dist/skills --target skill --z3 --strict

# 3. 零 Z3 信任證明憑證（含 Farkas 對偶證明與 Ed25519 簽章）
alang cert issue  examples/omega_v2_fleet.alang --out fleet.cert.json [--priv <hex>]
alang cert verify examples/omega_v2_fleet.alang --cert fleet.cert.json

# 4. 受約束解碼文法匯出與 .alir 型別堆疊前綴自動機
alang grammar  --format gbnf --spec examples/omega_v2_fleet.alang --out fleet.gbnf
alang complete --prefix @partial.alir

# 5. 持久化 CAS Merkle-DAG、左腦記憶喚醒與 RFC-6962 透明稽核
alang cas status       --store .alang-cas
alang cas commit       --store .alang-cas --file examples/omega_supply_chain.alang --author cfo
alang cas audit        --store .alang-cas --index 0
alang cas verify-proof --proof proof.json

# 6. 零信任多 Agent 協商匯流排（v2.2.0：免 Server 本地原子鎖模式預設 .alang-cas，亦支援遠端 --server）
alang a2a keygen     > buyer.key.json
alang bus open       --store .alang-cas --file examples/a2a_live_arena.alang --protocol live_fleet_procurement --require-signed
alang bus join       --store .alang-cas --session <sid> --role buyer_agent --key-file buyer.key.json
alang bus send       --store .alang-cas --session <sid> --role buyer_agent --performative PROPOSE --payload '{"qty":10,"unit_price_cents":8250,"discount_bps":3500}' --key-file buyer.key.json --fencing 1 --proto-hash <64-hex>
alang bus inbox      --store .alang-cas --session <sid> --role seller_agent --since 0 --wait-ms 15000
alang bus transcript --store .alang-cas --session <sid> --out transcript.json
# （需要跨機／長駐 HTTP 時亦可啟動 alang serve --addr 127.0.0.1:18945 --store .alang-cas 並改傳 --server）

# 7. 原生 LSP、三態 IR、零 LLM 原生 VM、記憶引擎、A2A 與驗收單
alang lsp
alang ir      examples/omega_v2_fleet.alang --to alir --stats
alang run     examples/omega_v2_fleet.alang --unit wasm_net_pricing --input '{"gross_amount":200.00,"fleet_fee":20.00}'
alang memory  evolve|merge|query|synthesize ...
alang a2a     partial-eval|solve|keygen|sign-token ...   # partial-eval 與 bus send 預設淨空 known（可用 --keep-known 顯式保留）
alang explain examples/omega_v2_fleet.alang --z3 --strict --out fleet.explain.md
```

## 4. MCP 介面（13 支標準 stdio 工具）

啟動零依賴 MCP Server：`alang mcp`，暴露完整 **13 支工具**供桌面 Agent 與無終端機平台呼叫：

| 工具名稱 | 功能說明 |
| --- | --- |
| `alang_guide` | 取得 A-Lang Ω v2.2.1 精簡語法、認知安全格與 13 支工具閉環說明 |
| `alang_check` | 傳入 `source` 或 `path`（檔或資料夾）執行語法／import DAG／型別／向量／認知格／Z3／乘積自動機／MPST 驗證 |
| `alang_build` | 驗證並轉譯為 `ts` / `py` / `go` / `wasm` / `skill` / `alir` / `albc`（選配 `emit_tests`、`emit_http_stub`、`emit_mcp_stub` 與寫檔路徑） |
| `alang_explain` | 產出含記憶溯源、主體閘門、Z3 見證表與 Mermaid 狀態／時序圖的 Markdown 驗收說明書 |
| `alang_ir` | 執行 `.alang` ↔ `.alir` ↔ `.albc` 三態同構轉換，並回傳詞元精簡率、括號深度與 SHA-256 雜湊 |
| `alang_run` | 呼叫原生 Go VM 直接零 LLM 執行 `rule` / `memory` / `transform` 或 `flow` 單步轉移（支援 Capability Token 與 Fencing Token） |
| `alang_memory` | 執行結晶記憶操作：`evolve`（4 態 Z3 演化）、`merge`（半格合併與冗餘消去）、`query`（區間過濾）、`synthesize`（E-Graph 壓縮合成） |
| `alang_a2a` | 執行跨 Agent 協議操作：`partial_eval`（符號殘差部分求值，預設淨空 `known` 私密欄位，可傳 `keep_known` 覆寫）、`solve`（Z3 零 Token 最優解求解）、`keygen`（Ed25519 金鑰對）、`sign_token`（簽發主體 Capability Token） |
| `alang_grammar` | 匯出 `.alir` 受約束解碼文法（`gbnf` / `lark` / `json_schema`），可傳入 `source`/`path` 特化已宣告變數與型別 |
| `alang_complete` | 執行 `.alir` 型別堆疊前綴自動機，回傳部分前綴之合法性與嚴格型別過濾之 `allowed_tokens` |
| `alang_cert` | 簽發（`issue`）與零 Z3 獨立重驗（`verify`）含 Ed25519 簽章、VM 見證回放與 Farkas 引理代數 UNSAT 對偶證明的 Proof Certificate |
| `alang_cas` | 操作持久化 CAS 儲存庫與 RFC-6962 Merkle 透明稽核日誌：`status`（毫秒級喚醒左腦結晶記憶摘要）、`commit`、`audit`（含包含證明）與 `verify_proof` |
| `alang_bus` | 零信任多 Agent 協商匯流排客戶端（省略 `server` 自動走免 Server `.alang-cas` 本地原子鎖模式，亦支援遠端 `server`）：`open`、`join`、`send`（自動 AL2A Ed25519 簽章）、`inbox`（長輪詢）與 `transcript`（RFC-6962 Merkle 根） |
