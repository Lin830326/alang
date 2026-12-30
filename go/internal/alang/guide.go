package alang

import "strings"

// AlangGuideTopic returns concise syntax documentation and a minimal example that passes `alang check`
// for the given topic, shared by CLI (`alang guide [topic]` / `alang example [topic]`) and MCP (`alang_guide`).
func AlangGuideTopic(topic string) string {
	t := strings.ToLower(strings.TrimSpace(topic))
	switch t {
	case "", "all", "summary":
		return alangGuideSummary + "\n\n## Quick Example Index\n" +
			"- `alang example rule` / `memory` / `transform` / `flow` / `protocol` / `world` / `a2a` / `cas`\n" +
			"- Append `--help` to any subcommand to view flags and examples (e.g., `alang check --help`, `alang cas --help`)."

	case "rule":
		return `; Minimal A-Lang rule example (business rule validation)
(module "discount_policy")

(rule discount_limit
  (inputs
    (discount_pct (int 0 100))
    (vip bool))
  (require (implies (not vip) (<= discount_pct 25)) "E_NON_VIP_CAP"
    (note "Standard customers cannot exceed a 25% discount"))
  (require (<= discount_pct 40) "E_HARD_CAP"))

; Check: alang check policy.alang --z3 --strict
; Run:   alang run policy.alang --unit discount_limit --input '{"discount_pct":20,"vip":false}' --exit-zero`

	case "memory":
		return `; Minimal A-Lang memory example (crystallized memory and cross-epoch evolution)
(module "budget_memory")

(memory dept_budget
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs
    (single_cap (int 0 1000000))
    (discount_pct (int 0 100)))
  (invariant (<= single_cap 50000) "E_SINGLE_CAP"
    (note "2026-12-10 meeting decision: single-item cap 50,000"))
  (invariant (<= discount_pct 25) "E_DISCOUNT_CAP"
    (note "Discount cap 25%")))

; Note: zero-friction mode also accepts omitting error codes, (parent "..."), (evo tighten), and (assert ...)
; Commit: alang cas commit --store .alang-cas --file budget.alang --author cfo
; Wakeup: alang cas status --store .alang-cas --compact
; Audit:  alang cas history --store .alang-cas --compact`

	case "transform":
		return `; Minimal A-Lang transform example (fixed-point scaled pricing and postcondition proof)
(module "pricing")

(transform calc_net
  (inputs
    (gross (decimal 0.00 100000.00 2)))
  (outputs
    (net (decimal 0.00 100000.00 2)))
  (require (>= gross 10.00) "E_MIN_GROSS")
  ; Note: use scale_mul to multiply a variable by a constant ratio; do not use (* a b)
  (emit net (scale_mul gross 90 100 round_half_even))
  (ensures (<= net gross) "E_NET_LE_GROSS"))`

	case "flow":
		return `; Minimal A-Lang flow example (principal-bound non-self-signable gate)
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
		return `; Minimal A-Lang protocol example (MPST multi-party negotiation protocol)
(module "handoff_proto")

(type Offer (record (price (int 100 10000)) (lead_days (int 1 30))))

(protocol procurement
  (roles buyer seller)
  (budget max_turns 4)
  (deadline_ms 60000)
  (step s1 (from buyer) (to seller) (msg PROPOSE Offer))
  (step s2 (from seller) (to buyer) (msg ACCEPT Offer)))`

	case "world", "lens":
		return `; Minimal A-Lang world example (non-numeric semantic state, epistemic blind spots, and thread handoff)
(module "story_ch15")

(world chronicles
  (epoch 15)
  (parent "ch14")
  (entity lin_mo (kind Character)
    (attr physical_state "left_arm_fractured" (since "ch03"))
    (attr location "abandoned_kiln"))
  (entity elder_shen (kind Character)
    (attr role "mentor"))
  (fact master_is_villain "Elder Shen is actually the mastermind behind the scenes" (keywords "mastermind,behind the scenes"))
  (rel MentorOf elder_shen lin_mo)
  (lens lin_mo
    (blind_to master_is_villain))
  (thread bronze_key_chip
    (status planted)
    (planted_at "ch04")
    (must_resolve_by 18)
    (note "Must explain the origin of the chipped bronze key before entering the underground sewer"))
  (handoff ch16_contract
    (target "chapters/ch16.md")
    (goal "Confrontation at the kiln advancing the bronze key thread while keeping Lin Mo's left arm injury consistent")
    (must_advance bronze_key_chip)
    (must_keep lin_mo.physical_state "left_arm_fractured")
    (forbid "Lin Mo must not exert force with his left arm or draw a full bow with both hands" "E_LEFT_ARM" (keywords "left arm force,draw a full bow"))
    (forbid_leak lin_mo master_is_villain "E_EPISTEMIC_LEAK")))

; Check:     alang check story_ch15.alang --strict
; Lens card: alang lens story_ch15.alang --actor lin_mo --compact
; Audit doc: alang lens story_ch15.alang --audit-doc chapters/ch16.md`

	case "a2a":
		return `# A-Lang A2A Negotiation Loop Quick Reference
1. Seller substitutes private floor to produce a residual (note: symbolic residuals reveal derived threshold inequalities; for zero disclosure, have the seller validate the buyer's quote with alang run instead):
   alang a2a partial-eval deal.alang --unit seller_rule --known '{"cost_floor":9000,"min_lead":7}' --out resid.json
2. Buyer passes its private budget via --known and optimizes with --objective (supports both {"price":"minimize"} and {"minimize":"price"}; use --priority price,lead_days for lexicographic order):
   alang a2a solve --peer deal.alang --unit buyer_rule --known '{"budget":10000,"max_lead":14}' --residual resid.json --objective '{"price":"minimize","lead_days":"minimize"}' --priority price,lead_days
3. Seller validates the final quote with zero LLM calls:
   alang run deal.alang --unit seller_rule --input '{"cost_floor":9000,"min_lead":7,"price":8650,"lead_days":7}' --exit-zero
4. When infeasible, generate a zero-secret-leakage Farkas dual refutation certificate from public constraints + peer residual:
   alang a2a refute deal.alang --unit buyer_rule --residual resid.json --out farkas.json`

	case "cas":
		return `# A-Lang CAS Memory Store & Audit Quick Reference
1. Sub-millisecond compact wakeup (minimal tokens, tighter than Markdown tables):
   alang cas status --store .alang-cas --compact
2. Commit an update (automatically runs Z3 + memory/world evolution checks; rejected attempts are logged to audit/rejected.jsonl):
   alang cas commit --store .alang-cas --file policy.alang --author cfo
3. View cross-epoch change history and rejected relaxation attempts:
   alang cas history --store .alang-cas --compact
4. Pin a human public key (once enabled, relaxing memory requires a one-time Ed25519 Capability Token bound to the target spec hash; plain flags are ignored):
   alang cas init-trust --store .alang-cas --pub <64-hex>
   alang cas authorize-relax --file policy_v2.alang --key-file human.key.json --out relax.token.json
   alang cas commit --store .alang-cas --file policy_v2.alang --cap-token @relax.token.json --author cfo
5. Safely rotate the human trust root using the old key's signature and record it in the audit log:
   alang cas rotate-trust --store .alang-cas --new-key-file human_v2.key.json --old-key-file human.key.json --author cfo`

	default:
		return "Unknown topic \"" + topic + "\". Available topics: all | rule | memory | transform | flow | protocol | world | a2a | cas"
	}
}

// AlangSubcommandHelp returns subcommand-specific `--help` text and runnable examples.
func AlangSubcommandHelp(sub string) string {
	switch strings.ToLower(strings.TrimSpace(sub)) {
	case "check":
		return `Usage: alang check <file_or_dir> [--z3] [--strict] [--root <dir>]
Description: Validate .alang / .alir / .albc specs (syntax, import DAG, types, epistemic lattice, world symbol graph, Z3 proofs, flow, and protocol).
Flags:
  --root <dir>  Explicitly specify the project root directory to prevent (import ...) from escaping outside the root
Examples:
  alang check specs/policy.alang --z3 --strict
  alang check specs/ --z3 --strict --root .`
	case "build":
		return `Usage: alang build <file_or_dir> (--out <file> | --out-dir <dir>) [--target ts|py|go|rust|wasm|skill|alir|albc] [--z3] [--strict] [--root <dir>] [--emit-tests <f>] [--emit-http-stub <f>] [--emit-mcp-stub <f>] [--go-pkg <pkg>] [--rust-serde]
Examples:
  alang build policy.alang --out dist/policy.ts --target ts --z3 --strict
  alang build policy.alang --out dist/policy.rs --target rust --z3 --strict
  alang build policy.alang --out dist/policy.wasm --target wasm --z3 --strict`
	case "run":
		return `Usage: alang run <file> --unit <name> [--input <json|file>] [--action <act>] [--ctx <json|init>] [--rule-inputs <json>] [--token <cap_json>] [--exit-zero]
Description: Execute rule / memory / transform / flow on the zero-LLM native Go VM.
Flags:
  --exit-zero  Return exit code 0 even when business evaluation returns ok=false (useful for scripting; syntax/file errors still exit non-zero)
Example:
  alang run policy.alang --unit discount_limit --input '{"discount_pct":20,"vip":false}' --exit-zero`
	case "eval":
		return `Usage: alang eval --stdio --allow-root <dir>
Description: Long-running rule evaluator for external programs. Reads one JSON request per line and writes one JSON response per line; exits when stdin closes.
  - Only evaluates compiled .albc files inside <dir>; supports rule and memory only; uses neither Z3 nor network.
  - Files are loaded on first use and cached thereafter; restart to pick up updated rules.
  - Returns "ok":true only when rules pass. error.code distinguishes rule violations (E_RULE) from input type mismatches (E_INPUT_TYPE).
Examples:
  alang ir policy.alang --to albc --out rules/policy.albc
  alang eval --stdio --allow-root rules
  Send:    {"v":1,"id":"1","op":"eval","input":{"path":"policy.albc","unit":"discount_limit","input":{"discount_pct":20,"vip":false}}}
  Receive: {"v":1,"id":"1","ok":true,"result":{}}
Full schema: docs/INTEGRATION.md`
	case "memory":
		return `Usage:
  alang memory evolve --old <f1> --new <f2> [--unit <name>] [--human-authorized] [--cap-token <json|@file>] [--trust-pub <64-hex>]
  alang memory merge  --a <f1> --b <f2> [--unit <name>] [--out <file>]
  alang memory query  <file> --obs <json>
  alang memory synthesize <file>
Example:
  alang memory evolve --old v1.alang --new v2.alang --unit dept_budget`
	case "a2a":
		return `Usage:
  alang a2a partial-eval <file> [--unit <name>] --known <json|@file|file> [--redact-known | --keep-known] [--out <file>]
  alang a2a solve --peer <file> [--unit <name>] [--known <json|@file|file>] --residual <json|@file|file> [--objective <json>] [--priority v1,v2]
  alang a2a refute <file> [--unit <name>] --residual <json|@file|file> [--out <farkas.json>]
  alang a2a keygen [--out <key.json>]
  alang a2a sign-token --priv <128-hex> --principal <human|verifier|agent> --id <id> --gates <g1,g2> [--fencing <n>] [--spec-hash <h>] [--ttl-sec <sec>] [--out <token.json>]
Notes:
  - --objective accepts '{"price":"minimize","lead_days":"minimize"}' (and also '{"minimize":"price"}'); use --priority price,lead_days for lexicographic multi-objective ordering.
  - solve accepts --known '{"budget":10000}' to substitute your own private parameters directly without a separate partial-eval step.
  - --out writes BOM-free UTF-8 JSON with 0600 permissions (safe for Windows PowerShell pipelines).
  - Note: partial-eval residuals contain threshold inequalities folded from private values; for zero disclosure, have the seller validate quotes via alang run.`
	case "cas":
		return `Usage:
  alang cas status       [--store <dir>] [--compact]
  alang cas commit       [--store <dir>] --file <spec> [--author <name>] [--human-authorized] [--cap-token <json|@file>] [--priv <hex>]
  alang cas history      [--store <dir>] [--unit <name>] [--compact]
  alang cas audit        [--store <dir>] [--index <n>] [--diff]
  alang cas verify-proof --proof <json_or_file>
  alang cas init-trust      [--store <dir>] (--pub <64-hex> | --key-file <json>)   (offline human CLI only)
  alang cas rotate-trust    [--store <dir>] (--new-pub <64-hex> | --new-key-file <json>) (--old-sig <128-hex> | --old-priv <128-hex> | --old-key-file <json>) [--author <name>]
  alang cas authorize-relax (--file <spec> | --spec-hash <64-hex>) (--priv <128-hex> | --key-file <json>) [--gates <g1,g2>] [--id <id>] [--ttl-sec <sec>] [--out <token.json>]
Notes:
  - status / history / audit are strictly read-only and never silently create .alang-cas/ when the target store does not exist.
  - init-trust is restricted to local human CLI execution and is disabled in the MCP interface.
Examples:
  alang cas status --store .alang-cas --compact
  alang cas history --store .alang-cas --compact`
	case "grammar":
		return `[Note] This command exports the parenthesis-free .alir linear SSA grammar, not S-Expression .alang syntax (use alang guide / alang example for .alang examples).
Usage: alang grammar [--format gbnf|lark|json_schema] [--spec <file>] [--out <file>]
Example:
  alang grammar --format gbnf --spec policy.alang --out policy.gbnf`
	case "lens":
		return `Usage: alang lens <file> [--world <name>] [--actor <entity_id>] [--compact] [--audit-doc <md_file>] [--audience internal|external] [--evolve-from <prev.alang>]
Description: Emit a compact handoff navigation card for non-numeric world semantic state (epistemic blind spots / thread deadlines / handoff prohibitions), audit .md drafts for leaks, or verify cross-chapter evolution continuity.
Flags:
  --audience internal|external  Specify review audience when used with --audit-doc (internal draft or external publication)
Examples:
  alang lens examples/novel_relay_ch15.alang --actor lin_mo --compact
  alang lens examples/novel_relay_ch15.alang --audit-doc ch16.md --audience external
  alang lens ch16.alang --evolve-from ch15.alang`
	case "guide", "example":
		return `Usage:
  alang guide   [all|rule|memory|transform|flow|protocol|world|a2a|cas]
  alang example [rule|memory|transform|flow|protocol|world|a2a|cas] [--out <file>]
Notes:
  - --out writes BOM-free UTF-8; Windows PowerShell's > redirection may write UTF-16, which alang cannot read.
Examples:
  alang guide memory
  alang example rule --out policy.alang`
	case "explain":
		return `Usage: alang explain <file> [--z3] [--strict] [--out <file.md>]
Example: alang explain policy.alang --z3 --out policy.explain.md`
	case "ir":
		return `Usage: alang ir <file> [--to alir|alang|albc] [--out <file>] [--stats]
Example: alang ir policy.alang --to alir --stats`
	case "bus":
		return `Usage: alang bus <open|join|send|inbox|transcript> [--store <dir> | --server <url>] ...
Subcommands:
  open       <spec.alang> [--store <dir>] [--protocol <name>] [--require-signed] [--bind-cas-memory[=u1,u2]] [--cas-memory <u1,u2>] [--role-key role=pubhex]...
  join       --session <id> --role <role> (--pub <64-hex> | --priv <128-hex> | --key-file <json>) [--pop-sig <128-hex>]
  send       --session <id> --role <role> [--step-id <id>] [--branch <name>] [--performative P] [--payload <json|@file|file>] [--rule-inputs <json|@file|file>] [--residual <json|@file|file>] [--farkas <json|@file|file>] (--key-file <json> | --priv <128-hex>) [--fencing N] [--proto-hash <64-hex>] [--kind <0..3>]
  inbox      --session <id> [--role <role>] [--since N] [--wait-ms N]
  transcript --session <id> [--out <file.json>]
Notes:
  - Omitting --server automatically uses the local atomic-lock .alang-cas serverless bus (default --store .alang-cas).
  - Adding --bind-cas-memory (or --cas-memory u1,u2) to bus open pins committed crystallized memories and their content-addressed hashes from the CAS store into the negotiation session.
  - Passing --key-file (with private key) or --priv to bus join automatically computes and attaches the Ed25519 Join PoP (pop_sig_hex).`
	case "bus open":
		return `Usage: alang bus open <spec.alang> [--store <dir> | --server <url>] [--protocol <name>] [--require-signed] [--bind-cas-memory[=u1,u2]] [--cas-memory <u1,u2>] [--role-key role=pubhex]...`
	case "bus join":
		return `Usage: alang bus join --session <id> --role <role> (--pub <64-hex> | --priv <128-hex> | --key-file <json>) [--pop-sig <128-hex>] [--store <dir> | --server <url>]`
	case "bus send":
		return `Usage: alang bus send --session <id> --role <role> [--step-id <id>] [--branch <name>] [--performative <PROPOSE|ASK_RESIDUAL|REFUTE_FARKAS|ACCEPT_WITNESS|COMMIT_RECEIPT>] [--payload <json|@file|file>] [--residual <json|@file|file>] [--farkas <json|@file|file>] [--rule-inputs <json|@file|file>] (--priv <128-hex> | --key-file <json>) [--fencing <uint64>] [--proto-hash <64-hex>] [--kind <0..3>] [--store <dir> | --server <url>]`
	case "bus inbox":
		return `Usage: alang bus inbox --session <id> [--role <role>] [--since <n>] [--wait-ms <n>] [--store <dir> | --server <url>]`
	case "bus transcript":
		return `Usage: alang bus transcript --session <id> [--out <file.json>] [--store <dir> | --server <url>]`
	case "cert":
		return `Usage:
  alang cert issue  <spec_file> [--out <cert.json>] [--priv <128-hex>] [--allow-warnings]
  alang cert verify <spec_file> --cert <cert.json> [--require-sig] [--trust-pub <64-hex>] [--strict-complete]
Notes:
  - cert issue defaults to strict mode (strict=true) and issues a complete certificate covering rule / memory / transform / flow / protocol / world; pass --allow-warnings to permit warnings.
  - cert verify independently reports integrity_ok and signature_verified boolean statuses.`
	case "mcp":
		return `Usage: alang mcp [--allow-root <dir>]... [--allow-write] [--keyring <file.json>]...
Description: Start a standard stdio JSON-RPC 2.0 MCP server with multi-root workspace isolation, write boundaries, and a key_ref keyring.
Flags & Environment Variables:
  --allow-root <dir>     Repeatable allowed workspace root directories (also supports ALANG_ALLOWED_ROOTS joined by the OS path list separator; if omitted, dynamically accepts MCP roots/list)
  --allow-write          Enable file writes within allowed roots (read-only by default; writes to .git / .ssh / trust/ are always forbidden)
  --keyring <file.json>  Mount a read-only Ed25519 keyring file (also supports ALANG_MCP_KEYRING) for key_ref signing without exposing private keys
Examples:
  alang mcp --allow-root ./proj-a --allow-root ./proj-b
  alang mcp --allow-root ./proj-a --allow-write --keyring ./keys.json`
	case "inspect":
		return `Usage: alang inspect --json <file> [--root <dir>]
Description: List every unit in .alang / .alir / .albc along with its required fields, types, ranges, and each condition's error code and note.
  - Intended for host programs that execute rules without parsing specs themselves. Lists structure only without proving rules; use alang check --z3 --strict for proofs.
  - flow, protocol, and world have no input fields and only list their names.
Example:
  alang inspect --json policy.alang
Field schema: docs/INTEGRATION.md`
	case "diff":
		return `Usage: alang diff <old> <new> [--json]
Description: Compare two specs and list which rules became looser, attaching a concrete input accepted by the new version and rejected by the old version for each loosening.
  - Compares rule and memory using Z3; every counterexample is confirmed by running both versions through the alang interpreter.
  - transform, flow, protocol, and world are only checked for content changes; any change is reported as "unknown".
  - Either file may be .alang, .alir, or .albc.
Exit codes: 0 if no loosening; 1 if any unit became looser, was removed, or is unknown; 2 if comparison could not run (e.g., invalid file or Z3 unavailable).
Examples:
  git worktree add --detach ../old HEAD    (check out the full previous spec including imported files)
  alang diff ../old/policy.alang policy.alang
JSON format: docs/INTEGRATION.md`
	case "complete":
		return `Usage: alang complete --prefix <alir_text_or_@file>`
	case "serve":
		return `Usage: alang serve [--addr 127.0.0.1:8080] [--store ./.alang-cas]`
	default:
		return `alang - A-Lang Ω formal verification & AI-native semantic state engine
Usage:
  alang check    <file_or_dir> [--z3] [--strict] [--root <dir>]
  alang build    <file_or_dir> (--out <file> | --out-dir <dir>) [--target ts|py|go|rust|wasm|skill|alir|albc] [--root <dir>]
  alang run      <file> --unit <name> [--input <json>] [--exit-zero]
  alang eval     --stdio --allow-root <dir>   (long-running process, one JSON request per line)
  alang lens     <file> [--world <name>] [--actor <id>] [--compact] [--audit-doc <md>] [--audience internal|external] [--evolve-from <prev.alang>]
  alang guide    [topic]   /   alang example [topic]
  alang cas      <status|commit|history|audit|verify-proof|init-trust|rotate-trust|authorize-relax> [--store <dir>] [--compact]
  alang memory   <evolve|merge|query|synthesize> ...
  alang a2a      <partial-eval|solve|refute|keygen|sign-token> ...
  alang bus      <open|join|send|inbox|transcript> [--store <dir> | --server <url>] ...
  alang grammar  [--format gbnf|lark|json_schema] [--spec <file>]   (export .alir grammar)
  alang complete --prefix <alir_or_@file>
  alang cert     <issue|verify> <spec_file> ...
  alang ir       <file> [--to alir|alang|albc] [--stats]
  alang inspect  --json <file> [--root <dir>]   (list units and their required fields)
  alang diff     <old> <new> [--json]   (list loosened rules with counterexamples)
  alang explain  <file> [--z3] [--strict] [--out <file.md>]
  alang mcp      [--allow-root <dir>]... [--allow-write] [--keyring <file.json>]...
  alang serve | lsp | version

Tip: Append --help to any subcommand for its flags and examples (e.g., alang cas --help).`
	}
}
