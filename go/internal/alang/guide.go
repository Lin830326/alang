package alang

import "strings"

// AlangGuideTopic 回傳指定主題的精簡語法說明與最小可通過 `alang check` 的範例，
// 供 CLI (`alang guide [topic]` / `alang example [topic]`) 與 MCP (`alang_guide`) 共用。
func AlangGuideTopic(topic string) string {
	t := strings.ToLower(strings.TrimSpace(topic))
	switch t {
	case "", "all", "summary":
		return alangGuideSummary + "\n\n## 快速範例索引\n" +
			"- `alang example rule` / `memory` / `transform` / `flow` / `protocol` / `world` / `a2a` / `cas`\n" +
			"- 任何子指令加上 `--help` 均可查詢旗標與範例（例如 `alang check --help`、`alang cas --help`）。"

	case "rule":
		return `; A-Lang rule 最小範例（業務規則檢核）
(module "discount_policy")

(rule discount_limit
  (inputs
    (discount_pct (int 0 100))
    (vip bool))
  (require (implies (not vip) (<= discount_pct 25)) "E_NON_VIP_CAP"
    (note "一般客戶折扣不可超過 25%"))
  (require (<= discount_pct 40) "E_HARD_CAP"))

; 檢查：alang check policy.alang --z3 --strict
; 執行：alang run policy.alang --unit discount_limit --input '{"discount_pct":20,"vip":false}' --exit-zero`

	case "memory":
		return `; A-Lang memory 最小範例（結晶記憶與跨代演化）
(module "budget_memory")

(memory dept_budget
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs
    (single_cap (int 0 1000000))
    (discount_pct (int 0 100)))
  (invariant (<= single_cap 50000) "E_SINGLE_CAP"
    (note "2026-12-10 會議拍板：單筆上限 50,000"))
  (invariant (<= discount_pct 25) "E_DISCOUNT_CAP"
    (note "折扣上限 25%")))

; 備註：零摩擦模式亦相容省略錯誤碼、(parent "...")、(evo tighten) 與 (assert ...)
; 提交：alang cas commit --store .alang-cas --file budget.alang --author cfo
; 喚醒：alang cas status --store .alang-cas --compact
; 稽核：alang cas history --store .alang-cas --compact`

	case "transform":
		return `; A-Lang transform 最小範例（定點縮放計價與後置證明）
(module "pricing")

(transform calc_net
  (inputs
    (gross (decimal 0.00 100000.00 2)))
  (outputs
    (net (decimal 0.00 100000.00 2)))
  (require (>= gross 10.00) "E_MIN_GROSS")
  ; 注意：變數乘常數用 scale_mul，不可用 (* a b)
  (emit net (scale_mul gross 90 100 round_half_even))
  (ensures (<= net gross) "E_NET_LE_GROSS"))`

	case "flow":
		return `; A-Lang flow 最小範例（主體綁定不可自簽閘門）
(module "deploy_flow")

(rule precheck
  (inputs (tests_ok bool))
  (require tests_ok "E_TESTS_FAILED"))

(flow release
  (states draft tested deployed)
  (start draft)
  (ends deployed)
  (gates (human_approve human))
  (effects prod_deploy)
  (require_gate prod_deploy human_approve)
  (require_rule prod_deploy precheck)
  (edge draft tested (action "run_tests") (requires_rule precheck))
  (edge tested deployed (action "deploy") (passes human_approve) (effects prod_deploy)))`

	case "protocol":
		return `; A-Lang protocol 最小範例（MPST 多方協商協定）
(module "handoff_proto")

(type Offer (record (price (int 100 10000)) (lead_days (int 1 30))))

(protocol procurement
  (roles buyer seller)
  (budget max_turns 4)
  (deadline_ms 60000)
  (step s1 (from buyer) (to seller) (msg PROPOSE Offer))
  (step s2 (from seller) (to buyer) (msg ACCEPT Offer)))`

	case "world", "lens":
		return `; A-Lang world 最小範例（非數值語意狀態、視角盲區與伏筆交接）
(module "story_ch15")

(world chronicles
  (epoch 15)
  (parent "ch14")
  (entity lin_mo (kind Character)
    (attr physical_state "left_arm_fractured" (since "ch03"))
    (attr location "abandoned_kiln"))
  (entity elder_shen (kind Character)
    (attr role "mentor"))
  (fact master_is_villain "師父沈長老實為幕後黑手" (keywords "師父是幕後黑手,沈長老是主謀"))
  (rel MentorOf elder_shen lin_mo)
  (lens lin_mo
    (blind_to master_is_villain))
  (thread bronze_key_chip
    (status planted)
    (planted_at "ch04")
    (must_resolve_by 18)
    (note "進地下水道前必須交代銅鑰缺角來歷"))
  (handoff ch16_contract
    (target "chapters/ch16.md")
    (goal "窯場對峙並推進銅鑰伏筆，維持林默左手傷勢且不穿幫")
    (must_advance bronze_key_chip)
    (must_keep lin_mo.physical_state "left_arm_fractured")
    (forbid "林默不可用左手施力或雙手拉滿弓" "E_LEFT_ARM" (keywords "左手施力,雙手拉滿弓"))
    (forbid_leak lin_mo master_is_villain "E_EPISTEMIC_LEAK")))

; 檢查：alang check story_ch15.alang --strict
; 喚醒導航卡：alang lens story_ch15.alang --actor lin_mo --compact
; 稽核草稿：alang lens story_ch15.alang --audit-doc chapters/ch16.md`

	case "a2a":
		return `# A-Lang A2A 協商閉環速查
1. 賣方代入私有底線產生殘差（注意：符號殘差會揭露推導後的門檻不等式；若需零揭露請改由賣方用 alang run 驗證買方報價）：
   alang a2a partial-eval deal.alang --unit seller_rule --known '{"cost_floor":9000,"min_lead":7}' --out resid.json
2. 買方直接帶入自身私密預算 --known 與最佳化目標求解（--objective 同時支援 {"price":"minimize"} 或 {"minimize":"price"}，可用 --priority price,lead_days 指定順序）：
   alang a2a solve --peer deal.alang --unit buyer_rule --known '{"budget":10000,"max_lead":14}' --residual resid.json --objective '{"price":"minimize","lead_days":"minimize"}' --priority price,lead_days
3. 賣方零 LLM 驗證最終報價：
   alang run deal.alang --unit seller_rule --input '{"cost_floor":9000,"min_lead":7,"price":8650,"lead_days":7}' --exit-zero
4. 不可行時以公開約束＋對方殘差自動產生零私密洩漏之 Farkas 對偶反駁證明：
   alang a2a refute deal.alang --unit buyer_rule --residual resid.json --out farkas.json`

	case "cas":
		return `# A-Lang CAS 記憶庫與稽核速查
1. 毫秒極簡喚醒（Token 最小，比 MD 表更緊湊）：
   alang cas status --store .alang-cas --compact
2. 提交更新（自動跑 Z3 + 記憶/世界演化檢查；被拒嘗試會記入 audit/rejected.jsonl）：
   alang cas commit --store .alang-cas --file policy.alang --author cfo
3. 查看跨 Epoch 完整變更歷程與被拒放寬記錄：
   alang cas history --store .alang-cas --compact
4. 釘選人類公鑰（啟用後放寬記憶必須提供綁定目標規格雜湊的一次性 Ed25519 Capability Token，純旗標無效）：
   alang cas init-trust --store .alang-cas --pub <64-hex>
   alang cas authorize-relax --file policy_v2.alang --key-file human.key.json --out relax.token.json
   alang cas commit --store .alang-cas --file policy_v2.alang --cap-token @relax.token.json --author cfo
5. 以舊鑰簽章安全輪替人類信任根並寫入稽核日誌：
   alang cas rotate-trust --store .alang-cas --new-key-file human_v2.key.json --old-key-file human.key.json --author cfo`

	default:
		return "未知主題 \"" + topic + "\"。可用主題：all | rule | memory | transform | flow | protocol | world | a2a | cas"
	}
}

// AlangSubcommandHelp 回傳各子指令專屬的 `--help` 說明與可執行範例。
func AlangSubcommandHelp(sub string) string {
	switch strings.ToLower(strings.TrimSpace(sub)) {
	case "check":
		return `用法：alang check <file_or_dir> [--z3] [--strict] [--root <dir>]
說明：驗證 .alang / .alir / .albc 規格（語法、import DAG、型別、認知格、world 符號圖譜、Z3 證明、flow 與 protocol）。
旗標：
  --root <dir>  顯式指定專案根目錄，限定 (import ...) 不可逃逸至根目錄之外
範例：
  alang check specs/policy.alang --z3 --strict
  alang check specs/ --z3 --strict --root .`
	case "build":
		return `用法：alang build <file_or_dir> (--out <file> | --out-dir <dir>) [--target ts|py|go|rust|wasm|skill|alir|albc] [--z3] [--strict] [--root <dir>] [--emit-tests <f>] [--emit-http-stub <f>] [--emit-mcp-stub <f>] [--go-pkg <pkg>] [--rust-serde]
範例：
  alang build policy.alang --out dist/policy.ts --target ts --z3 --strict
  alang build policy.alang --out dist/policy.rs --target rust --z3 --strict
  alang build policy.alang --out dist/policy.wasm --target wasm --z3 --strict`
	case "run":
		return `用法：alang run <file> --unit <name> [--input <json|file>] [--action <act>] [--ctx <json|init>] [--rule-inputs <json>] [--token <cap_json>] [--exit-zero]
說明：零 LLM 原生 Go VM 執行 rule / memory / transform / flow。
旗標：
  --exit-zero  業務判定 ok=false 時仍回傳 exit code 0（便於腳本串接；語法/檔案錯誤仍為非 0）
範例：
  alang run policy.alang --unit discount_limit --input '{"discount_pct":20,"vip":false}' --exit-zero`
	case "eval":
		return `用法：alang eval --stdio --allow-root <dir>
說明：給其他程式長時間開著用的規則檢查。每行送一個 JSON 要求，依序各回一行；stdin 關閉就結束。
  - 只檢查 <dir> 裡編譯好的 .albc，只支援 rule 和 memory，不使用 Z3 和網路。
  - 檔案第一次用到時讀取，之後不再重讀；換了規則要重新啟動。
  - 符合規則才回 "ok":true。error.code 分得出規則不成立（E_RULE）和輸入的型別不對（E_INPUT_TYPE）。
範例：
  alang ir policy.alang --to albc --out rules/policy.albc
  alang eval --stdio --allow-root rules
  送出 {"v":1,"id":"1","op":"eval","input":{"path":"policy.albc","unit":"discount_limit","input":{"discount_pct":20,"vip":false}}}
  收到 {"v":1,"id":"1","ok":true,"result":{}}
完整格式：docs/INTEGRATION.md`
	case "memory":
		return `用法：
  alang memory evolve --old <f1> --new <f2> [--unit <name>] [--human-authorized] [--cap-token <json|@file>] [--trust-pub <64-hex>]
  alang memory merge  --a <f1> --b <f2> [--unit <name>] [--out <file>]
  alang memory query  <file> --obs <json>
  alang memory synthesize <file>
範例：
  alang memory evolve --old v1.alang --new v2.alang --unit dept_budget`
	case "a2a":
		return `用法：
  alang a2a partial-eval <file> [--unit <name>] --known <json|@file|file> [--redact-known | --keep-known] [--out <file>]
  alang a2a solve --peer <file> [--unit <name>] [--known <json|@file|file>] --residual <json|@file|file> [--objective <json>] [--priority v1,v2]
  alang a2a refute <file> [--unit <name>] --residual <json|@file|file> [--out <farkas.json>]
  alang a2a keygen [--out <key.json>]
  alang a2a sign-token --priv <128-hex> --principal <human|verifier|agent> --id <id> --gates <g1,g2> [--fencing <n>] [--spec-hash <h>] [--ttl-sec <sec>] [--out <token.json>]
說明：
  - --objective 格式為 '{"price":"minimize","lead_days":"minimize"}'（亦自動相容 '{"minimize":"price"}'），多目標可用 --priority price,lead_days 指定字典序。
  - solve 支援 --known '{"budget":10000}' 直接代入本方私密參數，免先手動 partial-eval。
  - --out 會以 0600 權限寫出無 BOM UTF-8 JSON（便於 Windows PowerShell 安全串接）。
  - 注意：partial-eval 的殘差條件會包含由私密值摺疊出的門檻不等式；若需零揭露，請改由賣方以 alang run 驗證報價。`
	case "cas":
		return `用法：
  alang cas status       [--store <dir>] [--compact]
  alang cas commit       [--store <dir>] --file <spec> [--author <name>] [--human-authorized] [--cap-token <json|@file>] [--priv <hex>]
  alang cas history      [--store <dir>] [--unit <name>] [--compact]
  alang cas audit        [--store <dir>] [--index <n>] [--diff]
  alang cas verify-proof --proof <json_or_file>
  alang cas init-trust      [--store <dir>] (--pub <64-hex> | --key-file <json>)   (僅限人類離線 CLI)
  alang cas rotate-trust    [--store <dir>] (--new-pub <64-hex> | --new-key-file <json>) (--old-sig <128-hex> | --old-priv <128-hex> | --old-key-file <json>) [--author <name>]
  alang cas authorize-relax (--file <spec> | --spec-hash <64-hex>) (--priv <128-hex> | --key-file <json>) [--gates <g1,g2>] [--id <id>] [--ttl-sec <sec>] [--out <token.json>]
說明：
  - status / history / audit 為純唯讀操作，目標儲存庫不存在時絕不會靜默建立 .alang-cas/ 目錄。
  - init-trust 僅供人類於本機終端機釘選信任公鑰，MCP 介面已停用該操作。
範例：
  alang cas status --store .alang-cas --compact
  alang cas history --store .alang-cas --compact`
	case "grammar":
		return `[注意] 本工具匯出的是零括號 .alir 線性 SSA 文法，非 S-Expression .alang 文法（寫 .alang 範例請用 alang guide / alang example）。
用法：alang grammar [--format gbnf|lark|json_schema] [--spec <file>] [--out <file>]
範例：
  alang grammar --format gbnf --spec policy.alang --out policy.gbnf`
	case "lens":
		return `用法：alang lens <file> [--world <name>] [--actor <entity_id>] [--compact] [--audit-doc <md_file>] [--audience internal|external] [--evolve-from <prev.alang>]
說明：輸出非數值 world 語意狀態的極簡交接導航卡（視角盲區 / 伏筆期限 / 交接禁令），並可稽核 .md 草稿是否穿幫或驗證跨章演化連續性。
旗標：
  --audience internal|external  搭配 --audit-doc 指定審稿受眾（內部工作草稿或對外發布稿）
範例：
  alang lens examples/novel_relay_ch15.alang --actor lin_mo --compact
  alang lens examples/novel_relay_ch15.alang --audit-doc ch16.md --audience external
  alang lens ch16.alang --evolve-from ch15.alang`
	case "guide", "example":
		return `用法：
  alang guide   [all|rule|memory|transform|flow|protocol|world|a2a|cas]
  alang example [rule|memory|transform|flow|protocol|world|a2a|cas] [--out <file>]
說明：
  - --out 會寫出無 BOM UTF-8；Windows PowerShell 的 > 可能存成 UTF-16，alang 讀不了。
範例：
  alang guide memory
  alang example rule --out policy.alang`
	case "explain":
		return `用法：alang explain <file> [--z3] [--strict] [--out <file.md>]
範例：alang explain policy.alang --z3 --out policy.explain.md`
	case "ir":
		return `用法：alang ir <file> [--to alir|alang|albc] [--out <file>] [--stats]
範例：alang ir policy.alang --to alir --stats`
	case "bus":
		return `用法：alang bus <open|join|send|inbox|transcript> [--store <dir> | --server <url>] ...
子命令：
  open       <spec.alang> [--store <dir>] [--protocol <name>] [--require-signed] [--bind-cas-memory[=u1,u2]] [--cas-memory <u1,u2>] [--role-key role=pubhex]...
  join       --session <id> --role <role> (--pub <64-hex> | --priv <128-hex> | --key-file <json>) [--pop-sig <128-hex>]
  send       --session <id> --role <role> [--step-id <id>] [--branch <name>] [--performative P] [--payload <json|@file|file>] [--rule-inputs <json|@file|file>] [--residual <json|@file|file>] [--farkas <json|@file|file>] (--key-file <json> | --priv <128-hex>) [--fencing N] [--proto-hash <64-hex>] [--kind <0..3>]
  inbox      --session <id> [--role <role>] [--since N] [--wait-ms N]
  transcript --session <id> [--out <file.json>]
說明：
  - 省略 --server 時自動使用本地原子鎖 .alang-cas 無伺服器匯流排（預設 --store .alang-cas）。
  - bus open 加上 --bind-cas-memory（或 --cas-memory u1,u2）可將 CAS 儲存庫已提交之結晶記憶與內容定址雜湊釘選綁入協商會話。
  - bus join 傳入含私鑰的 --key-file 或 --priv 時，會自動計算並附帶 Ed25519 Join PoP（pop_sig_hex）。`
	case "bus open":
		return `用法：alang bus open <spec.alang> [--store <dir> | --server <url>] [--protocol <name>] [--require-signed] [--bind-cas-memory[=u1,u2]] [--cas-memory <u1,u2>] [--role-key role=pubhex]...`
	case "bus join":
		return `用法：alang bus join --session <id> --role <role> (--pub <64-hex> | --priv <128-hex> | --key-file <json>) [--pop-sig <128-hex>] [--store <dir> | --server <url>]`
	case "bus send":
		return `用法：alang bus send --session <id> --role <role> [--step-id <id>] [--branch <name>] [--performative <PROPOSE|ASK_RESIDUAL|REFUTE_FARKAS|ACCEPT_WITNESS|COMMIT_RECEIPT>] [--payload <json|@file|file>] [--residual <json|@file|file>] [--farkas <json|@file|file>] [--rule-inputs <json|@file|file>] (--priv <128-hex> | --key-file <json>) [--fencing <uint64>] [--proto-hash <64-hex>] [--kind <0..3>] [--store <dir> | --server <url>]`
	case "bus inbox":
		return `用法：alang bus inbox --session <id> [--role <role>] [--since <n>] [--wait-ms <n>] [--store <dir> | --server <url>]`
	case "bus transcript":
		return `用法：alang bus transcript --session <id> [--out <file.json>] [--store <dir> | --server <url>]`
	case "cert":
		return `用法：
  alang cert issue  <spec_file> [--out <cert.json>] [--priv <128-hex>] [--allow-warnings]
  alang cert verify <spec_file> --cert <cert.json> [--require-sig] [--trust-pub <64-hex>] [--strict-complete]
說明：
  - cert issue 預設以嚴格模式（strict=true）驗證並簽發包含 rule / memory / transform / flow / protocol / world 之全量憑證；加上 --allow-warnings 可放寬警告。
  - cert verify 獨立回報 integrity_ok 與 signature_verified 布林狀態。`
	case "mcp":
		return `用法：alang mcp [--allow-root <dir>]... [--allow-write] [--keyring <file.json>]...
說明：啟動標準 stdio JSON-RPC 2.0 MCP 伺服器，內建多根工作區隔離、寫入邊界與 key_ref 鑰匙圈。
旗標與環境變數：
  --allow-root <dir>     可重複指定多個允許存取的工作區根目錄（亦支援環境變數 ALANG_ALLOWED_ROOTS 以系統路徑分隔符串接；若未指定則優先接受 MCP roots/list 動態根目錄）
  --allow-write          開啟受控根目錄內的檔案寫入能力（預設為唯讀；無論是否開啟均永遠禁止寫入 .git / .ssh / trust/）
  --keyring <file.json>  唯讀掛載 Ed25519 鑰匙圈檔案（亦支援 ALANG_MCP_KEYRING），供 key_ref 簽章與零私鑰外洩運作
範例：
  alang mcp --allow-root ./proj-a --allow-root ./proj-b
  alang mcp --allow-root ./proj-a --allow-write --keyring ./keys.json`
	case "inspect":
		return `用法：alang inspect --json <file> [--root <dir>]
說明：列出 .alang / .alir / .albc 裡的每個單元，和它需要的欄位、型別、範圍，以及每條條件的錯誤碼和說明。
  - 給要執行規則的程式用，不必自己解析規格。只列出內容，不證明規則；證明用 alang check --z3 --strict。
  - flow、protocol 和 world 沒有輸入欄位，只列名稱。
範例：
  alang inspect --json policy.alang
欄位的寫法：docs/INTEGRATION.md`
	case "diff":
		return `用法：alang diff <old> <new> [--json]
說明：比較兩份規格，列出哪條規則變鬆了，每一處附一筆新版收下、舊版拒絕的輸入。
  - 比較 rule 和 memory，需要 Z3；例子都用 alang 的直譯器跑過兩版確認。
  - transform、flow、protocol 和 world 只看內容有沒有改，改了就列為「看不出來」。
  - 兩個檔案都可以是 .alang、.alir 或 .albc。
結束代碼：0 沒有變鬆；1 有單元變鬆、被刪除，或看不出來；2 沒有比較（例如檔案有錯、找不到 Z3）。
範例：
  git worktree add --detach ../old HEAD    （取出上次提交的整份規格，包括引用的檔案）
  alang diff ../old/policy.alang policy.alang
--json 的格式：docs/INTEGRATION.md`
	case "complete":
		return `用法：alang complete --prefix <alir_text_or_@file>`
	case "serve":
		return `用法：alang serve [--addr 127.0.0.1:8080] [--store ./.alang-cas]`
	default:
		return `alang - A-Lang Ω 形式化驗證與 AI 原生語意狀態引擎
用法：
  alang check    <file_or_dir> [--z3] [--strict] [--root <dir>]
  alang build    <file_or_dir> (--out <file> | --out-dir <dir>) [--target ts|py|go|rust|wasm|skill|alir|albc] [--root <dir>]
  alang run      <file> --unit <name> [--input <json>] [--exit-zero]
  alang eval     --stdio --allow-root <dir>   (常駐行程，每行一個 JSON 要求)
  alang lens     <file> [--world <name>] [--actor <id>] [--compact] [--audit-doc <md>] [--audience internal|external] [--evolve-from <prev.alang>]
  alang guide    [topic]   /   alang example [topic]
  alang cas      <status|commit|history|audit|verify-proof|init-trust|rotate-trust|authorize-relax> [--store <dir>] [--compact]
  alang memory   <evolve|merge|query|synthesize> ...
  alang a2a      <partial-eval|solve|refute|keygen|sign-token> ...
  alang bus      <open|join|send|inbox|transcript> [--store <dir> | --server <url>] ...
  alang grammar  [--format gbnf|lark|json_schema] [--spec <file>]   (匯出 .alir 文法)
  alang complete --prefix <alir_or_@file>
  alang cert     <issue|verify> <spec_file> ...
  alang ir       <file> [--to alir|alang|albc] [--stats]
  alang inspect  --json <file> [--root <dir>]   (列出單元和它需要的欄位)
  alang diff     <old> <new> [--json]   (列出哪條規則變鬆，附例子)
  alang explain  <file> [--z3] [--strict] [--out <file.md>]
  alang mcp      [--allow-root <dir>]... [--allow-write] [--keyring <file.json>]...
  alang serve | lsp | version

提示：任何子指令加 --help 可查看專屬旗標與範例（例如 alang cas --help）。`
	}
}
