---
name: alang
description: 使用 A-Lang Ω 撰寫並驗證業務規則（rule）、定點計價（transform）、結晶記憶（memory）、不可自簽狀態機（flow）、多方協定（protocol）與非數值語意世界／跨 AI 接力契約（world / entity / lens / thread / handoff）。支援零摩擦語法（可省錯誤碼、相容 assert/parent/evo）、毫秒級 Z3 驗證、alang lens 導航卡與草稿稽核、cas status --compact 極簡喚醒、cas history 差異稽核、a2a solve --known、WASM/TS/Py/Go/Rust 編譯與免 Server 本地匯流排。
---

# A-Lang Ω AI 操作手冊（精簡版）

## 0. 觸發邊界
- **優先使用**：
  - 數值／規則／計價／閘門：`rule`、`transform`（`scale_mul`）、`memory`（跨代防放寬）、`flow`（`human`/`verifier` Ed25519 閘門）、`protocol`（MPST 協商）。
  - **非數值語意狀態與跨 AI 接力（寫書、長篇專案交接）**：`world`（`entity`/`fact`/`rel`/`lens` 視角盲區/`thread` 伏筆期限/`handoff` 下一棒禁令）＋ `alang lens --compact` / `--audit-doc`（不取代 `.md` 散文，而是當 `.md` 的防跑偏護欄）。
- **不要使用**：純 CSS／UI 排版、單純 CRUD 樣板或一次性臨時腳本。

## 1. 快速上手與零摩擦規則
- **查詢範例**：任何子指令加 `--help` 看專屬用法；執行 `alang guide <rule|memory|transform|flow|protocol|world|a2a|cas>` 或 `alang example <主題>` 直接拿最小可通過模板。
- **零摩擦語法**：`(require ...)` / `(invariant ...)` 可省略錯誤碼（自動推導）；`rule`/`memory` 相容 `assert`/`check`/`in`/`parent`/`evo`。變數乘常數用 `(scale_mul x 分子 分母 round_half_even)`，不可用 `(* a b)`；整數用 `(int min max)`，`decimal` 的 `scale` 為 `1..6`。
- **注意 `grammar`**：`alang grammar` 匯出的是零括號 `.alir` 文法，不是 `.alang` 文法。

## 2. 核心指令速查
```bash
# 1. 檢查與編譯
alang check spec.alang --z3 --strict
alang build spec.alang --out dist/spec.ts --target ts --z3 --strict   # ts|py|go|rust|wasm|skill|alir|albc

# 2. 非數值語意世界（寫書 / 多棒交接）
alang lens ch15.alang --actor lin_mo --compact          # 輸出 <250 token 交接導航卡
alang lens ch15.alang --audit-doc chapters/ch16.md      # 掃描 .md 草稿防吃書與視角穿幫
alang lens ch16.alang --evolve-from ch15.alang          # 檢查跨章連續性（防伏筆遺忘/吃書/穿幫）

# 3. 零 LLM 執行（--exit-zero 讓業務判定失敗仍回傳 exit 0）
alang run spec.alang --unit my_rule --input '{"x":10}' --exit-zero

# 4. CAS 極簡喚醒、歷史 Diff 與人類公鑰把關
alang cas status  --store .alang-cas --compact          # 比 Markdown 表更省 Token
alang cas commit  --store .alang-cas --file spec.alang --author cfo [--cap-token @tok.json]
alang cas history --store .alang-cas --compact          # 逐條列出新增/收緊/放寬/被拒嘗試
alang cas init-trust --store .alang-cas --pub <64-hex>  # 釘選人類公鑰後，放寬必驗 Ed25519 Token

# 5. A2A 協商（solve 支援 --known 代入私密預算與 --priority；注意 partial-eval 殘差會揭露門檻）
alang a2a partial-eval deal.alang --unit seller --known '{"cost_floor":9000}' --out resid.json
alang a2a solve --peer deal.alang --unit buyer --known '{"budget":10000}' --residual resid.json --objective '{"price":"minimize"}' --priority price,lead_days
```

## 3. MCP 13 支工具
`alang_guide`（支援 `topic`）、`alang_check`、`alang_build`、`alang_explain`、`alang_ir`、`alang_run`、`alang_memory`（含 `evolve`/`merge`/`query`/`synthesize` 與 `world_lens`/`world_evolve`/`world_audit_doc`）、`alang_a2a`（`solve` 支援 `known`/`priority`）、`alang_grammar`（`.alir` 文法）、`alang_complete`、`alang_cert`、`alang_cas`（`status` 支援 `compact:true`、`history`、`init_trust`、`commit` 支援 `cap_token`）、`alang_bus`（免 Server 本地匯流排）。
