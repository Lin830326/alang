# A-Lang Ω 語法手冊（v2.6.0 — 給 AI 讀的）

> 一頁讀完。你寫的是 **可證明規格**，不是自由度過高的程式碼。`alang` 在毫秒內完成靜態型別、DAG 命名空間匯入、有界向量越界（含 `>32` 大向量 Z3 Array Theory 符號證明）、認知安全格、Z3 SMT、乘積自動機與 MPST 協定證明，通過後可直接由零 LLM 暫存器位元組碼 VM 執行（`alang run`）、編譯為零依賴 TypeScript、Python 3.12、Go（含強型別 Flow `RuleInput`）、零外部 crate Rust（`--target rust`、`--rust-serde`、`.into_result()`）、純數值 WebAssembly（`--target wasm`，自動附帶 `.abi.json`/`.d.ts`/`.wasm.mjs`）與 Dual-Brain Agent Skill（`--target skill`），並簽發零 Z3 信任之 Farkas 證明憑證（`alang cert`）與寫入 RFC-6962 透明稽核 CAS 儲存庫（`alang cas`）。
> 失敗時會回傳 JSON 診斷（錯誤碼 / 位置 / 反例 / `unsat_core` / 修法），**照 `fix_hint` 修改後重跑，直到 `ok: true`**。

## 0. 鐵則

1. 只有括號、原子、`"字串"`、整數、固定精度定點小數（`(decimal 最小 最大 小數位數)`）。**沒有 quote（`'` `` ` `` `,`）、沒有巨集、沒有全域變數。**
2. **禁止隱式轉換**：`int`、`decimal`（不同 `scale` 亦同）、`str`、`date`、`bool`、`enum`、`record`、`vec`、`opinion` 互不相通；`and/or/not/implies` 只吃 `bool`。
3. **強局部隔離 + DAG 命名空間匯入**：`rule` / `transform` / `memory` 只能用自己 `(inputs ...)` 與 `(let ...)` 宣告的變數；跨檔共用型別／規則透過 `(import "path.alang")`、雜湊釘選 `(import "path.alang" (sha256 "<64hex>"))` 或命名空間隔離 `(import "path.alang" (as alias))`（以 `alias.Unit` / `alias.Type` 引用）匯入（嚴格 DAG 無環、自動菱形去重）。
4. `int` / `str` / `decimal` / `vec` / `record` 一定要寫範圍或欄位，不可裸寫。
5. 名稱一律小寫英數底線（`work_date`），型別名可用 PascalCase（`Money`、`LineItem`）。註解用 `;`。

## 1. 頂層形式（共九種）

```lisp
(module "名稱")                                                 ; 選填
(import "shared_types.alang" (as shared))                       ; 模組匯入（DAG 無環、可選 (sha256 "<64hex>") 與 (as alias) 命名空間隔離）
(skill "kebab-name" (when "觸發條件說明"))                      ; 選填，供 --target skill 生成 SKILL.md
(type 名稱 型別)                                                ; 型別別名（禁止循環引用 E_TYPE_CYCLE）
(rule 名稱 (inputs ...) (require ...) ...)                      ; 純業務檢核
(transform 名稱 (inputs ...) (outputs ...) (require ...)* (emit ...)+ (ensures ...)*) ; 純計價/ETL + 後置證明
(memory 名稱 (epoch N) (parent_hash "...") (evolution tighten|relax|invariant) (inputs ...) (invariant ...)+) ; 結晶記憶帳本
(flow 名稱 ...)                                                 ; 主體綁定乘積自動機（狀態機 + 安全閘門）
(protocol 名稱 ...)                                             ; 多方會話型別（MPST）跨 Agent 協商協定
```

## 2. 型別系統與認知安全格（Epistemic Security Lattice）

### 基本與結構型別
- `(int 最小 最大)`、`(decimal 最小 最大 小數位數)`（`scale` `1..6`，內部 128-bit 定點整數，上下界換算後限 `±10^10`）
- `(str 最小長 最大長)`、`bool`、`date`（`YYYY-MM-DD`）、`(enum "a" "b")`
- `opinion`：Jøsang 主觀邏輯意見元組 `(b, d, u, a)`，各分量為 `0..1000000` ppm 且滿足單純形公理 `b + d + u = 1000000`（`E_OPINION_SIMPLEX`）
- `(record (欄位1 型別1) (欄位2 型別2) ...)`：具名或內嵌不可變結構
- `(vec 元素型別 最小長 最大長)`：有界陣列（`0 <= 最小長 <= 最大長 <= 1024`；支援有限展開 Z3 量詞與安全索引證明）

### 五階認知安全格
- 等級順序：`axiom (0) < verified (1) < grounded (2, 預設) < claim (3) < untrusted (4)`。
- 標註方式（擇一）：欄位尾端 `(ai_est Money (epistemic claim))` 或型別包裝 `(ai_est (claim Money))`。
- 純運算輸出等級取所有輸入之 **Join（最大值，較不可信者）**。未晉升之 `claim` / `untrusted` 不可流入高可信 `outputs` 或 `memory` 的 `invariant`（觸發 `E_EPISTEMIC_TAINT_VIOLATION`）。
- 合法晉升算子（皆須有對應前置 `(require ...)` 讓 Z3 證明門檻恆成立，否則報 `E_UNPROVEN_PROMOTION_GATE`）：
  - `(promote_quorum val op min_belief max_uncertainty)` → 晉升至 `grounded`
  - `(promote_verified val guard_bool)` → 晉升至 `verified`

## 3. 完整運算子表

- **區域綁定、比較與邏輯**：`(let ((x e1) (y e2)) body)`（詞法區域綁定，跨全部 8 後端一致）、`= != < <= > >=`、`and`（2+）、`or`（2+）、`not`、`implies`、`if`、`in`（2+）
- **算術與 128-bit 定點縮放**：`+`（2+ 多元加法，`int` 或同 `scale` `decimal`）、`-`（嚴格二元）、`(mul_bounded a b)`（安全有界整數乘法，靜態驗證不溢位，跨 Z3 / VM / ALIR / TS / Py / Go / Rust / WASM）、`min`、`max`、`abs`
  - `(scale_mul val num denom round_floor|round_ceil|round_half_even)`：精準 128-bit 歐幾里得除法與銀行家捨入；`num` / `denom` **必為編譯期整數字面量**（`denom > 0`，`E_NONLINEAR_ARITH_FORBIDDEN`），於 Z3、VM、WASM、TS、Python、Go 與 Rust 100% 位元一致。
- **字串、日期與結構**：`len`（`str` 或 `vec`）、`trim`、`upper`、`lower`、`(date "YYYY-MM-DD")`、`(date_diff d1 d2)`、`(get rec 欄位名)`、`(record_lit 型別名 (欄位1 值1) ...)`。
- **有界向量（v2.0.0 / v2.4.0 大向量 Array Theory）**：
  - `(vec_lit 型別 e1 e2 ...)`：建立有界向量字面量
  - `(at vec idx)`：安全索引存取（須有前置條件由 Z3 證明 `0 <= idx < len(vec)`，產出 `index_in_bounds` 證明）
  - `(vec_sum vec)`：對 `int` / `decimal` 向量加總
  - `(vec_map_sum vec 欄位名)`：對 `record` 向量之指定數值欄位加總
  - `(forall_vec item vec <布林條件>)` / `(exists_vec item vec <布林條件>)`：有界全稱／存在量詞（`len <= 32` 採有限展開 QF_LIA；`32 < len <= 1024` 自動切換 Z3 Array Theory 符號證明）
- **主觀邏輯（Subjective Logic）**：
  - `(opinion b d u a)`、`belief`、`disbelief`、`uncertainty`、`expected_prob`、`(decay op factor_ppm)`
  - `(consensus op1 op2)`：Jøsang 累積共識，靜態＋執行期阻斷共享證據祖先之回音室（`E_EPISTEMIC_ECHO_CHAMBER`）。

## 4. 旗艦範例：`examples/omega_v2_fleet.alang`

```lisp
(module "omega_v2_fleet")
(import "omega_shared_types.alang")

(rule fleet_manifest_guard
  (inputs (items (vec LineItem 1 8)) (lead_idx (int 0 7)) (min_unit_price Money) (budget_cap Money))
  (require (< lead_idx (len items)) "lead_idx_in_bounds")
  (require (forall_vec item items (>= (get item unit_price) min_unit_price)) "item_below_floor")
  (require (exists_vec item items (>= (get item qty) 10)) "bulk_item_required")
  (require (<= (vec_map_sum items unit_price) budget_cap) "manifest_exceeds_budget")
  (require (>= (get (at items lead_idx) qty) 2) "lead_item_min_qty"))

(transform wasm_net_pricing
  (inputs (gross_amount Money) (fleet_fee Money))
  (outputs (discounted Money) (payable Money))
  (require (>= gross_amount 100.00) "gross_below_minimum")
  (require (<= fleet_fee gross_amount) "fee_exceeds_gross")
  (require (<= (+ gross_amount fleet_fee) 1000000.00) "total_within_money_cap")
  (emit discounted (scale_mul gross_amount 9250 10000 round_half_even))
  (emit payable (+ (scale_mul gross_amount 9250 10000 round_half_even) fleet_fee))
  (ensures (<= discounted gross_amount) "discount_non_increasing")
  (ensures (>= payable discounted) "payable_ge_discounted"))
```

- `wasm_net_pricing` 為純數值單元，可直接透過 `--target wasm` 編譯為 W3C WebAssembly MVP 二進位（匯出 `transform_wasm_net_pricing__ok`、`transform_wasm_net_pricing__discounted`、`transform_wasm_net_pricing__payable`），並透過 `alang cert issue` 產出 5 份零 Z3 信任之 Farkas 引理代數 UNSAT 對偶證明！

## 5. flow（乘積自動機）、protocol（MPST）與三態同構

- **`flow`**：位元向量乘積自動機 `S × 2^|G| × 2^|R|` 證明無 `E_GATE_BYPASS` / `E_RULE_BYPASS`；`human`/`verifier`/`agent` 主體閘門於執行期驗證 Ed25519 Capability Token ＋ 單調遞增 Fencing Token。
- **`protocol`**：驗證因果可實現性（`E_PROTOCOL_CAUSAL_GAP`）與有界迴圈（`E_PROTOCOL_UNBOUNDED_LOOP`），並可由常駐引擎 `alang serve` 即時協調多方會話。
- **三態同構**：`.alang`（人類 S-Expression）↔ `.alir`（零括號線性 SSA DAG）↔ `.albc`（44-byte 標頭 + SHA-256 校驗 + 16-byte 定寬二進位陣列）。

## 6. v2.0.0 / v2.1.0 新一代基礎設施

1. **純數值 WebAssembly（`--target wasm`）**：零依賴 W3C MVP 二進位編譯器，內建 128-bit `$scale_mul` 與純 `i64`/`i32` ABI，安全跳過含 `str`/`enum`/`vec` 的單元。
2. **零 Z3 信任證明憑證（`alang cert`）**：以精確 `big.Rat` Phase-I 單形法萃取 Farkas 對偶整數乘子（$\lambda \ge 0, \lambda^T A = 0, \lambda^T b < 0$），驗收端僅靠 `math/big`、Ed25519 與原生 VM 回放即可獨立重驗，完全不須信任或安裝 Z3。
3. **受約束解碼與型別堆疊前綴自動機（`alang grammar` / `alang complete`）**：將 `.alir` 匯出為 llama.cpp `gbnf`、vLLM/Outlines `lark` 或 `json_schema`（支援 `--spec` 符號特化）；前綴自動機即時計算嚴格型別遮罩 `allowed_tokens`。
4. **原生 LSP 語言伺服器（`alang lsp`）**：標準 JSON-RPC 2.0 Content-Length 封框，支援 `.alang`/`.alir` 即時 Z3 診斷、型別／認知格／溯源 Hover 與前綴自動機補全。
5. **持久化 CAS Merkle-DAG 與常駐協商引擎（`alang cas` / `alang serve`）**：不可變內容定址物件儲存庫 + RFC-6962 透明稽核日誌（含 Inclusion / Consistency 證明）+ 高併發 HTTP/AL2A/MPST 常駐服務。
6. **零信任多 Agent 協商匯流排（v2.1.0：`alang bus` / `alang_bus` / HTTP `/v1/a2a/session/*`）**：
   - **角色金鑰釘選**：透過 `POST /v1/a2a/session/open`（`require_signed_al2a`、`role_pub_keys`、`base_dir`）與 `POST /v1/a2a/session/join` 將每個角色綁定至唯一 Ed25519 公鑰，嚴格阻斷跨角色冒充（`E_PROTOCOL_ROLE_IMPERSONATION`）與金鑰重複綁定（`E_ROLE_ALREADY_BOUND` / `E_KEY_ALREADY_BOUND`）。
   - **端對端簽章與五種語用原語**：`alang bus send` / `alang_bus(op:"send")` 提供私鑰時自動封裝 `_al2a_bundle` 並簽署 128-byte `"AL2A"` 信封（綁定 `protocol_hash` 與獨立角色單調 `fencing_token`），同時驗證 `performative`（`PROPOSE`、`ASK_RESIDUAL`、`REFUTE_FARKAS`、`ACCEPT_WITNESS`、`COMMIT_RECEIPT`）、型別化 `payload`（`E_PROTOCOL_PAYLOAD_INVALID`）、必檢 `requires_rule` / `requires_memory`（`E_PROTOCOL_RULE_MISSING` / `E_PROTOCOL_RULE_VIOLATED`）與 `farkas_proof`（`E_INVALID_FARKAS_PROOF`）。
   - **長輪詢收件匣與透明稽核**：`GET /v1/a2a/session/inbox`（`alang bus inbox`）支援 `since_seq` 與最高 30s 長輪詢即時喚醒；`GET /v1/a2a/session/transcript`（`alang bus transcript`）輸出附帶 RFC-6962 `transcript_merkle_root` 的完整不可竄改對話紀錄。

## 7. 診斷錯誤碼速查

| 錯誤碼 | 意思 | 怎麼修 |
| --- | --- | --- |
| `E_IMPORT_NOT_FOUND` / `E_IMPORT_CYCLE` / `E_IMPORT_HASH_MISMATCH` | 匯入檔不存在、循環依賴或 SHA-256 釘選不符 | 修正路徑、抽離共用底層模組或更新 `(sha256 "...")` |
| `E_MACRO_FORBIDDEN` / `E_GLOBAL_STATE_FORBIDDEN` | 使用巨集、quote 或全域狀態 | 改為明確寫法與 `inputs` |
| `E_IMPLICIT_CAST_FORBIDDEN` / `E_DECIMAL_PRECISION` | 型別或 `decimal` `scale` 不符，或小數位超標 | 對齊型別與 `scale` |
| `E_NONLINEAR_ARITH_FORBIDDEN` | `scale_mul` 分子/分母或 `decay` 係數非常數 | 改為編譯期整數字面量 |
| `E_OPINION_SIMPLEX` / `E_EPISTEMIC_ECHO_CHAMBER` | `opinion` 不滿足 `b+d+u=1000000` 或 `consensus` 共享證據祖先 | 修正分量總和或確保獨立來源 |
| `E_EPISTEMIC_TAINT_VIOLATION` / `E_UNPROVEN_PROMOTION_GATE` | `claim`/`untrusted` 未晉升流入高可信欄位，或缺少 Z3 可證前置條件 | 補 `(require ...)` 與 `promote_quorum`/`promote_verified`；條件用到 `forall_vec`/`exists_vec` 的迴圈變數時無法事先證明，把晉升移到量詞外面 |
| `E_UNSAT_REQUIRE` / `E_RULE_CONTRADICTION` | 規則矛盾（附 `unsat_core`） | 修正衝突條件 |
| `E_OUTPUT_OUT_OF_RANGE` / `E_POSTCONDITION_VIOLATED` | 輸出越界或 `ensures` 不恆成立（附反例） | 修正 `emit` 或補前置 `require` |
| `W_DEAD_REQUIRE` / `W_TAUTOLOGY` / `W_OVERCONSTRAINED_COLLAPSE` | 死規則、永真條件、或記憶收緊過度（< 5% 存活域） | 刪除冗餘條件或調整約束邊界 |
| `E_GATE_BYPASS` / `E_RULE_BYPASS` / `E_UNBOUNDED_LOOP` | 可繞過閘門／規則／記憶觸發副作用或無界迴圈 | 補 `passes`/`requires_rule`/`uses_budget` |
| `E_PROTOCOL_CAUSAL_GAP` / `E_PROTOCOL_UNBOUNDED_LOOP` | `protocol` 因果斷裂或無預算迴圈 | 由前步參與角色發起、為 `loop_to` 加 `uses_budget` |
| `E_MEMORY_ILLEGAL_RELAXATION` / `E_ALBC_INTEGRITY_MISMATCH` | 未授權放寬記憶不變量，或 `.albc` 雜湊篡改 | 設 `(evolution relax)` 並獲人工授權，或重編 `.albc` |
| `E_MEMORY_SMT_UNSUPPORTED` | 新舊記憶無法比對：含 Z3 不支援的運算、巢狀超過 256 層，或文字含 U+2FFFF 以上的字元 | 依訊息裡的原因改寫條件；比不出來就不會放行 |
| `E_INVALID_PROOF_CERTIFICATE` / `E_INVALID_FARKAS_PROOF` | 憑證雜湊、Ed25519 簽章、見證回放或 Farkas 代數對偶驗證失敗，或憑證宣稱了無法重新證明的性質 | 以最新版規格與正確金鑰重新 `alang cert issue` |
| `E_PROTOCOL_ROLE_IMPERSONATION` / `E_PROTOCOL_HASH_MISMATCH` | AL2A 簽章公鑰與綁定角色不符、缺少簽章或 `protocol_hash` 不符 | 先透過 `alang bus join` 綁定角色公鑰，並以對應私鑰與正確 `--proto-hash` 送出 |
| `E_PROTOCOL_PAYLOAD_INVALID` / `E_PROTOCOL_RULE_MISSING` | 協定步驟 `payload` 不符宣告型別值域，或嚴格模式下漏附 `requires_rule` 輸入 | 依步驟宣告的 `RType` 修正 `payload` 並補齊 `--rule-inputs` |

## 8. 閉環 CLI 與 13 支 MCP 工具

```bash
# 1. 驗證（支援 .alang / .alir / .albc 與跨檔 import）
alang check examples/omega_v2_fleet.alang --z3 --strict

# 2. 編譯：TS / Python 3.12 / Go（含強型別 Flow Step<P>Typed） / Rust（--rust-serde 與 .into_result()） / WebAssembly（自動附帶 .abi.json/.d.ts/.wasm.mjs） / Dual-Brain Skill / ALIR / ALBC（TS/Py/Go/Rust 全目標支援 --emit-tests；TS/Py/Go 支援 HTTP/MCP Stub）
# （這行不加 --strict：WASM 只放得下純數值單元，而這個檔案還有文字與向量單元）
alang build examples/omega_v2_fleet.alang --out dist/fleet.wasm --target wasm --z3
alang build examples/omega_v2_fleet.alang --out-dir dist/ts --target ts --z3 --strict --emit-tests-dir dist/ts --emit-http-stub-dir dist/ts --emit-mcp-stub-dir dist/ts
alang build examples/omega_v2_fleet.alang --out-dir dist/py --target py --z3 --strict --emit-tests-dir dist/py --emit-http-stub-dir dist/py --emit-mcp-stub-dir dist/py
alang build examples/omega_v2_fleet.alang --out-dir dist/go --target go --z3 --strict --emit-tests-dir dist/go --emit-http-stub-dir dist/go --emit-mcp-stub-dir dist/go
alang build examples/omega_v2_fleet.alang --out-dir dist/rs --target rust --rust-serde --z3 --strict --emit-tests-dir dist/rs
alang build examples/omega_v2_fleet.alang --out-dir dist/skills --target skill --z3 --strict

# 3. 零 Z3 信任證明憑證（含 Farkas 引理對偶證明與 Ed25519 簽章）
alang cert issue  examples/omega_v2_fleet.alang --out fleet.cert.json [--priv <hex>]
alang cert verify examples/omega_v2_fleet.alang --cert fleet.cert.json
# issue 的回報若有 not_certified，代表那些性質 Z3 已證明、但憑證無法讓別人重驗，因此沒有寫進憑證

# 4. 受約束解碼文法匯出與型別堆疊前綴自動機補全
alang grammar  --format gbnf --spec examples/omega_v2_fleet.alang --out fleet.gbnf
alang complete --prefix @partial.alir

# 5. 持久化 CAS Merkle-DAG、左腦記憶喚醒摘要與 RFC-6962 透明稽核
alang cas status       --store .alang-cas
alang cas commit       --store .alang-cas --file examples/omega_supply_chain.alang --author cfo
alang cas audit        --store .alang-cas --index 0
alang cas verify-proof --proof proof.json

# 6. 零信任多 Agent 協商匯流排（支援 --bind-cas-memory 將已提交 CAS 記憶釘選入會話，省略 --server 自動走免 Server 本地原子鎖模式）、原生 LSP、三態 IR、原生 VM、記憶引擎、A2A 與驗收單
alang bus open       --store .alang-cas --file examples/a2a_live_arena.alang --protocol live_fleet_procurement --require-signed --bind-cas-memory
alang bus join       --store .alang-cas --session <sid> --role buyer_agent --key-file buyer.key.json
alang bus send       --store .alang-cas --session <sid> --role buyer_agent --performative PROPOSE --payload @offer.json --key-file buyer.key.json --fencing 1 --proto-hash <64-hex>
alang bus inbox      --store .alang-cas --session <sid> --role seller_agent --since 0 --wait-ms 15000
alang bus transcript --store .alang-cas --session <sid> --out transcript.json
# （遠端 HTTP 模式：alang serve --addr 127.0.0.1:18945 --store .alang-cas，並將 --store 改為 --server http://127.0.0.1:18945）
alang lsp
alang ir      examples/omega_v2_fleet.alang --to alir --stats
alang inspect --json examples/omega_v2_fleet.alang   # 列出每個單元需要的欄位、型別、範圍和錯誤碼，格式見 docs/INTEGRATION.md
alang diff    ../old/policy.alang policy.alang [--json]   # 改完規則後列出哪條變鬆，各附一筆舊版會拒絕的輸入；結束代碼 0 才是沒有變鬆，格式見 docs/INTEGRATION.md
alang run     examples/omega_v2_fleet.alang --unit wasm_net_pricing --input '{"gross_amount":200.00,"fleet_fee":20.00}'
alang eval    --stdio --allow-root rules   # 給其他程式長時間開著用的規則檢查，每行一個 JSON 要求，格式見 docs/INTEGRATION.md
alang memory  evolve|merge|query|synthesize ...
alang a2a     partial-eval <file> --known <json> [--redact-known | --keep-known]   # 預設自動淨空 known 私密輸入，防止底價外洩
alang a2a     solve|keygen|sign-token ...
alang explain examples/omega_v2_fleet.alang --z3 --strict --out fleet.explain.md
```

**`alang mcp`（stdio JSON-RPC 2.0，v2.6.0，支援 `--keyring <file.json>` / `ALANG_MCP_KEYRING` 零私鑰外洩 `key_ref`）暴露全部 13 支工具**：
`alang_guide`、`alang_check`、`alang_build`（含 `rust_serde`、WASM 伴隨檔與全目標 `emit_tests`）、`alang_explain`、`alang_ir`、`alang_run`、`alang_memory`、`alang_a2a`（含 `use_keyring` / `key_ref` / `list_keys` / `delete_key`）、`alang_grammar`、`alang_complete`、`alang_cert`（支援 `key_ref`）、`alang_cas`（含 `status` 喚醒摘要與 `key_ref`）、`alang_bus`（支援免 `server` 本地 `store_dir`、`bind_cas_memory` 與 `key_ref` / `role_key_refs`）。
