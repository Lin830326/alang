<p align="center"><img src="docs/assets/alang-wordmark.svg" width="268" alt="A-Lang Ω"></p>

<p align="center"><strong>Unit tests can't stop AI agents from silently loosening your rules.<br>A-Lang proves policies &amp; approval flows with Z3 and compiles to zero-dep WASM, TS, Python, Go &amp; Rust.</strong></p>

<p align="center">
  <a href="https://github.com/Lin830326/alang/actions/workflows/ci.yml"><img src="https://github.com/Lin830326/alang/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/Lin830326/alang/releases/latest"><img src="https://img.shields.io/github/v/release/Lin830326/alang?color=0b7285" alt="Latest Release"></a>
  <a href="https://lin830326.github.io/alang/quickstart.html"><img src="docs/assets/badges/quickstart.svg" alt="guide: 10-min quickstart"></a>
  <a href="go/"><img src="docs/assets/badges/engine.svg" alt="engine: Go 1.27 · 0 deps"></a>
  <a href="go/internal/alang/mcp.go"><img src="docs/assets/badges/mcp.svg" alt="MCP: 13 built-in tools"></a>
  <a href="go/internal/alang/"><img src="docs/assets/badges/targets.svg" alt="targets: WASM · TS · Py · Go · Rust"></a>
  <a href="#license"><img src="docs/assets/badges/license.svg" alt="license: MIT / Apache-2.0"></a>
</p>

<p align="center"><a href="https://glama.ai/mcp/servers/Lin830326/alang/schema"><strong>All 13 MCP tools earned an A</strong></a> · <a href="https://glama.ai/mcp/servers/Lin830326/alang">Glama Tool Definition Quality Score: A (4.2/5)</a> · 15 Dec 2026</p>

<p align="center">
  <a href="#get-started-in-30-seconds"><b>Quickstart</b></a> ·
  <a href="#measured-results">Measured results</a> ·
  <a href="#where-it-fits">Where it fits</a> ·
  <a href="#crystallized-memory-architecture">Crystallized memory</a> ·
  <a href="#see-it-in-action">Example spec</a> ·
  <a href="#formal-guarantees-at-a-glance">Guarantees</a> ·
  <a href="#status-and-limitations">Status &amp; limitations</a> ·
  <a href="https://lin830326.github.io/alang/extensions/verifiable-contract/v1">A2A Extension v1</a> ·
  <a href="llms.txt"><code>llms.txt</code></a> ·
  <a href="AGENTS.md"><code>AGENTS.md</code></a>
</p>

<div align="center">

**English** · [繁體中文](docs/translations/README.zh-TW.md)

</div>

---

https://github.com/user-attachments/assets/88c50e99-89dc-4ffe-b84c-877e339bcc4d

> **100% local · Zero telemetry · Zero external runtime dependencies.** Pure Go single binary (+ Node >= 24 mirror) with 13 built-in stdio MCP tools, native LSP, and Compiler Output Exception (emitted code/WASM is yours with zero copyleft).

**Give this to your coding agent** (Claude Code, Cursor, Codex, Antigravity, Gemini CLI):

> Clone `https://github.com/Lin830326/alang`, run `go test ./...` in `go/` (pure Go 1.27, zero runtime deps), then run `alang check examples/omega_v2_fleet.alang --z3 --strict` or mount `alang mcp` as a stdio MCP server.

**Stop AI agents from quietly loosening limits, rounding money wrong, or bypassing human approval gates.**

**A-Lang Ω (`alang`)** is a formal policy and state-machine language (`.alang`) built for AI-assisted codebases. Write your critical business rules, 128-bit fixed-point pricing, and human-approval flows once — **Microsoft Z3 mathematically proves every invariant in milliseconds before code runs**, then `alang` compiles them into zero-dependency **WebAssembly, TypeScript, Python 3.12, Go, or Rust** (no Z3 needed at runtime).

*Real-world proof:* **[State-Loop](https://github.com/Lin830326/state-loop)** (our single-binary Rust AI agent engine) compiles its core access and lifecycle gates (`gates.rs` & `gates.mjs`) directly from Z3-proven `.alang` specs. *(Advanced modules—crystallized Merkle memory `.alang-cas`, non-numeric semantic worlds, and zero-trust A2A negotiation—are documented below.)*

### Why developers clone it — caught in milliseconds before code runs

```lisp
(module "refund_guard")
(type Money (decimal 0.00 100000.00 2))

(rule refund_cap
  (inputs (amount Money) (discount_pct (int 0 100)))
  (require (<= discount_pct 30) "E_DISCOUNT_CAP")
  (require (<= amount 5000.00) "E_REFUND_CAP"))

(flow refund_flow
  (states draft approved paid) (start draft) (ends paid)
  (effects send_refund) (gates (manager_sign human))
  (require_gate send_refund manager_sign)
  (edge draft    approved (action "approve") (passes manager_sign))
  (edge approved paid     (action "pay")     (effects send_refund)))
```

```text
$ alang check refund_guard.alang --z3 --strict
✔ ok (15 ms) · Z3 proved all_requires_satisfiable + no_dead_requires + 0 gate bypasses

# If an agent tries to sneak in: (edge draft paid (action "fast_track") (effects send_refund))
✘ E_GATE_BYPASS (0.5 ms) · bypass_path: ["draft", "paid"] · missing_gate: "manager_sign"

$ alang build refund_guard.alang --out-dir dist/ts --target ts --z3 --strict
✔ Emitted zero-dependency TypeScript validator (also supports: wasm · py · go · rust)
```

| Agent failure mode | What A-Lang Ω enforces | Measured result |
| --- | --- | --- |
| **Silent math drift & rule contradictions** | Bounded `int`, 128-bit fixed-point `decimal` (`scale_mul`), `vec` bounds, Z3 `unsat_core` & epistemic taint check (`E_EPISTEMIC_TAINT_VIOLATION`) | **`0 / 100`** penny drift · **`100%`** CI bypass block |
| **`/compact` amnesia & threshold loosening** | Three-layer crystallized memory (`.md` + Z3 `evolve` + RFC-6962 `.alang-cas` Merkle ledger) | **`25.6×`** smaller context (`156 KB → 6.1 KB`), **`13 ms`** recall |
| **Multi-chapter / cross-shift narrative drift** | Non-numeric semantic worlds (`world` / `alang lens`), `knows`/`blind_to` leak checks (`--audit-doc`) | **`< 250`**-token wakeup cards, deterministic leak audit |
| **Multi-agent handoffs & secret leaks** | Serverless local atomic bus (`alang bus`), Ed25519 role pinning, `AL2A` envelopes, `partial-eval` & Farkas `alang cert` | **`65×`** faster deals (`37.05 s → 0.57 s`), **`0`** deal tokens |

<p align="center">
  <img src="docs/assets/alang-workflow.svg" width="100%" alt="From one specification to formal proof and zero-drift execution">
</p>

---

<a id="measured-results"></a>

## Measured results

We ran a dual-clone blind trial on a real booking backend (`booking-agent-trial`) alongside a 6-month `156 KB` documentation recall stress test and live multi-agent negotiation benchmarks in the same runtime environment:

<p align="center">
  <img src="docs/assets/alang-benchmark.svg" width="100%" alt="Real-project measurements: plain LLM workflow vs. A-Lang Ω">
</p>

| Benchmark scenario | Plain LLM / hand-coded baseline | With A-Lang Ω | Measured delta |
| --- | --- | --- | --- |
| **Multi-agent price negotiation** (per deal, secret floor) | `37.05 s` · `4,682 tokens` | **`0.57 s`** · **`0` deal tokens** | **`65×` faster**, zero secret leak |
| **Cold-start memory recall** (156 KB 6-month corpus) | `156.0 KB` read · `36.20 s` | **`6.1 KB`** ledger · **`15.41 s`** (`0.14 ms` compiled) | **`25.6×` smaller context**, `13.2 ms` recall |
| **Pricing precision & drift prevention** | `3.1%` float rounding drift · `0%` auto-blocked | **`0 / 100`** penny drift · **`100%`** CI blocked | Stops silent threshold loosening & bypasses |
| **Build + live breakeven** (full lifecycle) | Faster upfront, linear token burn per deal | `+271 s` upfront spec, **breaks even at deal `8`** | Net **`770 s`** & `140k tokens` saved at 30 deals |

**Honest adoption guide:**
- **Use A-Lang Ω** for recurring multi-agent handoffs, shared pricing math across frontend WASM and backend services, multi-quarter repos surviving `/compact`, or approval rules where silent loosening is unacceptable (`--emit-http-stub` / `--emit-mcp-stub` in v2.2.3 further cuts upfront wiring time).
- **Stick to plain code** for throwaway prototypes (`< 10` runs), pure UI/CSS work, or simple read-only CRUD.

Full scripts, telemetry JSONs, and all 13 detailed charts live in [ALANG_MASTER_EVALUATION_REPORT.md](docs/benchmarks/ALANG_MASTER_EVALUATION_REPORT.md) and [BENCH_REPORT.md](BENCH_REPORT.md).

---

<a id="crystallized-memory-architecture"></a>

## Three-Layer Crystallized Memory (`.md` · `Z3` · `.alang`)

| Memory layer | Carrier in your repo | Responsibility | Recall / Execution |
| --- | --- | --- | --- |
| **1. Liquid Notes** | `.md` (`docs/`, `SKILL.md`) | Narrative context, rationale, and fluid project notes | Agent & human reading |
| **2. Mathematical & Continuity Gate** | `Z3` + `world` (`alang check` / `evolve` / `lens --evolve-from`) | Conflict detection (`unsat_core`), anti-regression locks, epistemic leak guards, and non-bypassable gates | `alang check --z3 --strict` |
| **3. Crystallized Core** | `.alang` + `.alang-cas/` + `.albc` / `.wasm` / Native VM | Hardened numeric invariants, semantic worlds (`world`/`lens`), A2A contracts & zero-drift reflexes (`< 25 ms`) | `alang cas status --compact` / `alang lens --compact` / `alang run` |

See [docs/COGNITIVE_MEMORY.md](docs/COGNITIVE_MEMORY.md), [specs/alang_cognitive_architecture.alang](specs/alang_cognitive_architecture.alang), and [skills/alang-memory/SKILL.md](skills/alang-memory/SKILL.md) for the live dogfooded setup in this repository.

---

<a id="long-term-memory-and-ci-guardrails"></a>

## Why it matters for long-term memory & CI

### 1. Long-term AI memory without `/compact` amnesia or silent rot

Relying solely on `CLAUDE.md`, `GEMINI.md`, or sprawling Markdown notes works on day one, but multi-quarter repositories quickly bloat past `150+ KB`. After `/compact` summarization or a fresh session, numeric bounds get diluted and newer instructions quietly contradict older postmortems.

A-Lang Ω separates settled invariants from prose and crystallizes them into verifiable state:

- **`25.6×` smaller context & `13 ms` cold-start recall**: Proven numeric bounds, fixed-point formulas, and approval invariants live in `.alang-cas` (an RFC-6962 Merkle transparency ledger). After `/compact` or a new session, one call to `alang cas status --store .alang-cas` (or MCP `alang_cas{op:"status"}`) wakes up every active invariant in `13 ms` (shrinking a 6-month `156.0 KB` corpus to `6.1 KB` in our benchmark).
- **Z3 anti-regression evolution (no silent threshold loosening)**: When rules evolve months later, `alang memory evolve` / `alang cas commit` compares old and new feasible regions in Z3. Strict tightening (`STRICT_TIGHTENING`) and equivalent refactors (`EQUIVALENT_NOOP`) pass automatically; any attempt by an agent or human to **loosen a locked historical bound** is rejected unless explicit `--human-authorized` sign-off is supplied.
- **Zero-token `0.14 ms` muscle reflexes**: Once crystallized into `.wasm` or native emitted code, recurring pricing and boundary checks execute deterministically with `0` LLM tokens and `0` floating-point penny drift.

### 2. Mathematical CI guardrails that catch what unit tests miss

Traditional CI unit tests only probe the handful of sample cases someone remembered to write. When an AI coding agent tries to make tests green under pressure, it can quietly widen a discount cap, hand-edit generated business logic, or add a shortcut state transition that bypasses manager approval—and standard tests often stay green.

Adding `alang` to GitHub Actions gives every Pull Request a **sub-second mathematical gate across the entire input domain**:

- **Full-domain SMT proof (not just sample inputs)**: `alang check specs --z3 --strict` proves absence of rule contradictions (`unsat_core`), fixed-point overflows, vector out-of-bounds reads, and dead clauses across all possible inputs.
- **Static bypass blocking & ledger integrity audit**: The product automaton rejects any execution path reaching a side effect without clearing `(gates (manager_sign human))` (`E_GATE_BYPASS`), while `alang cas status --store .alang-cas` verifies Merkle ledger integrity (`integrity_ok: true`).
- **Single-source-of-truth enforcement (`git diff --exit-code`)**: CI regenerates code via `alang build ... --z3 --strict` and fails the PR immediately if anyone or any agent hand-edited generated files outside `.alang` (`100%` block rate in our blind drift & bypass trial).

Drop-in GitHub Actions step (`.github/workflows/alang-guard.yml`):

```yaml
- name: Formal proof, memory audit & single-source-of-truth check
  run: |
    alang cas status --store .alang-cas
    alang check specs --z3 --strict
    alang build specs --out-dir src/specs_generated --target ts --z3 --strict
    git diff --exit-code src/specs_generated
```

See [docs/INTEGRATION.md](docs/INTEGRATION.md) for cross-project integration patterns.

---

<a id="where-it-fits"></a>

## Where A-Lang Ω fits

Verified general-purpose systems languages (such as Anthropic's experimental **Rattle**, **Verus**, **Lean**, or **Dafny**) and **A-Lang Ω** share the same thesis — *when AI writes code faster than humans can review it, specifications must be mathematically checked* — but they operate at **different layers of the stack**:

| Layer | Examples | Primary job | Adoption path |
| --- | --- | --- | --- |
| **Verified systems languages** | Rattle *(research preview)*, Verus, Lean, Dafny | Prove memory safety, algorithmic correctness, and compiled machine code for **new systems software** | Author or rewrite system components in the target language |
| **Policy & agent-governance DSL** | **A-Lang Ω** | Enforce **business invariants, 128-bit fixed-point math, human-gated flows, anti-regression memory (`.alang-cas`), and zero-trust A2A contracts** across existing apps | Keep your existing **TS / Python / Go / Rust / WASM** codebase; embed zero-dep compiled rules & CI gates today |
| **Runtime execution kernel** | [State-Loop](https://github.com/Lin830326/state-loop), [Phycord](https://github.com/Lin830326/phycord) | Draft / verify / commit / rollback live application state and tool boundaries under A-Lang guards | Drop into existing agent runtimes via SDK or MCP |

**Complementary, not competing:** A-Lang Ω does not try to replace Rust, TypeScript, Python, or Go. Even when lower-level code is proven to match its spec, teams still need to prevent AI agents from *quietly loosening the spec itself* across sessions, drifting after `/compact`, or bypassing human approval gates — that upper governance layer is where A-Lang Ω lives.

---

<a id="get-started-in-30-seconds"></a>

## Get started in 30 seconds

Prefer a guided walkthrough? Open the interactive **[10-minute A-Lang Quickstart](https://lin830326.github.io/alang/quickstart.html)** (or feed [`site/llms.txt`](site/llms.txt) directly to your AI coding assistant).

### 1. Install (`macOS` / `Linux` / `Windows`)

**Option A — One-line prebuilt binary install (fastest, SHA-256 verified, no Go required):**

```sh
# macOS (arm64 / amd64) & Linux (amd64)
curl -fsSL https://raw.githubusercontent.com/Lin830326/alang/main/install.sh | sh
```

```powershell
# Windows (x64 PowerShell)
irm https://raw.githubusercontent.com/Lin830326/alang/main/install.ps1 | iex
```

**Connect MCP in one click (13 built-in tools):**
- [Install in Cursor](https://cursor.com/en/install-mcp?name=alang&config=eyJjb21tYW5kIjoiYWxhbmciLCJhcmdzIjpbIm1jcCJdfQ%3D%3D) · [Install in VS Code](https://insiders.vscode.dev/redirect/mcp/install?name=alang&config=%7B%22command%22%3A%22alang%22%2C%22args%22%3A%5B%22mcp%22%5D%7D)
- **Claude Code:** `claude mcp add alang -- alang mcp`

**Option B — Build from source (CLI + Dual Skills + Global 13-Tool MCP):**

```powershell
# Windows (PowerShell 5.1+)
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/install.ps1
```

```bash
# macOS / Linux
bash scripts/install.sh
```

The installer builds the zero-dependency Go binary, syncs both `alang` and `alang-memory` skills to Antigravity / Claude Code / Codex, and registers the built-in **13-tool stdio MCP server** (`alang mcp`). *(To enable `--z3` proofs, install Z3 via `brew install z3`, `apt install z3`, or `winget install Microsoft.Z3`.)*

[View A-Lang on Glama](https://glama.ai/mcp/servers/Lin830326/alang)

Btw, if A-Lang Ω looks useful, mind dropping a star? [![Star on GitHub](https://img.shields.io/github/stars/Lin830326/alang?style=social)](https://github.com/Lin830326/alang)

### 2. Core v2.6.0 workflow

```bash
# Wake up crystallized memory ledger (13 ms, RFC-6962 verified)
alang cas status --store .alang-cas

# Formally verify a spec with Z3 (namespaced imports, large-vec Array Theory, let/mul_bounded, fixed-point, flow, protocol)
alang check examples/omega_v2_fleet.alang --z3 --strict

# Compile to WASM (+ .abi.json / .d.ts / .wasm.mjs), TS, Python 3.12, Go (typed Flow RuleInput), Rust (+ --rust-serde), or Skill — with multi-target --emit-tests & HTTP/MCP stubs
# (no --strict: WASM holds numeric units only, and this file also has text and vector units)
alang build examples/omega_v2_fleet.alang --out dist/fleet.wasm --target wasm --z3
alang build examples/omega_v2_fleet.alang --out-dir dist/py --target py --z3 --strict --emit-tests-dir dist/py --emit-http-stub-dir dist/py --emit-mcp-stub-dir dist/py
alang build examples/omega_v2_fleet.alang --out-dir dist/ts --target ts --z3 --strict --emit-tests-dir dist/ts --emit-http-stub-dir dist/ts
alang build examples/omega_v2_fleet.alang --out-dir dist/go --target go --z3 --strict --emit-tests-dir dist/go --emit-http-stub-dir dist/go --emit-mcp-stub-dir dist/go
alang build examples/omega_v2_fleet.alang --out-dir dist/rs --target rust --rust-serde --z3 --strict --emit-tests-dir dist/rs
alang build examples/omega_v2_fleet.alang --out-dir dist/skills --target skill --z3 --strict

# Issue & verify zero-Z3-trust Proof Certificates (Ed25519 + algebraic Farkas dual proofs + VM replay)
alang cert issue  examples/omega_v2_fleet.alang --out fleet.cert.json
alang cert verify examples/omega_v2_fleet.alang --cert fleet.cert.json

# Secret-redacted symbolic residual partial-eval & zero-LLM native VM execution
alang a2a partial-eval examples/omega_supply_chain.alang --unit procurement_invariants --known '{"cost":6900}'
alang run     examples/omega_v2_fleet.alang --unit wasm_net_pricing --input '{"gross_amount":200.00,"fleet_fee":20.00}'
alang inspect --json examples/omega_v2_fleet.alang   # list every unit with its input fields, types, ranges, and error codes
alang diff    ../old/policy.alang policy.alang       # list the rules that became looser, each with an input the old version refuses
alang explain examples/omega_v2_fleet.alang --z3 --strict --out fleet.explain.md

# Serverless Zero-Trust Multi-Agent Bus (bind committed CAS memories into negotiation sessions)
alang bus open       --store .alang-cas --file specs/alang_cognitive_architecture.alang --protocol serverless_swarm_handoff --require-signed --bind-cas-memory
alang bus join       --store .alang-cas --session <sid> --role coordinator_agent --key-file coord.key.json
alang bus send       --store .alang-cas --session <sid> --role coordinator_agent --performative PROPOSE --payload @task.json --key-file coord.key.json --fencing 1 --proto-hash <64-hex>
alang bus inbox      --store .alang-cas --session <sid> --role worker_agent --since 0 --wait-ms 5000
alang bus transcript --store .alang-cas --session <sid>

# Launch 13-tool stdio MCP server (with optional zero-leak key_ref keyring), native LSP, or HTTP/AL2A daemon
alang mcp --keyring keyring.json
alang lsp
alang serve --addr 127.0.0.1:8080 --store .alang-cas

# Check rules from your own Node / Python / .NET program: one long-running process, one JSON request per line (docs/INTEGRATION.md)
alang eval --stdio --allow-root rules
```

---

<a id="see-it-in-action"></a>

## See it in action

One concise `.alang` file defines exact fixed-point pricing with a Z3-proven postcondition and a human-gated workflow that AI cannot self-sign:

```lisp
(module "quote_guard")

(type Money (decimal 0.00 10000000.00 2))

(rule quote_margin
  (inputs (cost Money) (price Money) (discount_pct (int 0 50)))
  (require (>= price cost) "price_below_cost")
  (require (<= discount_pct 30) "discount_too_high"))

(transform net_quote
  (inputs (gross Money) (service_fee Money))
  (outputs (discounted Money) (payable Money))
  (require (>= gross 100.00) "gross_below_minimum")
  (require (<= (+ gross service_fee) 10000000.00) "total_within_cap")
  (emit discounted (scale_mul gross 9250 10000 round_half_even))
  (emit payable (+ (scale_mul gross 9250 10000 round_half_even) service_fee))
  (ensures (<= discounted gross) "discount_non_increasing")
  (ensures (>= payable discounted) "payable_ge_discounted"))

(flow quote_workflow
  (states draft review approved issued rejected)
  (start draft)
  (ends issued rejected)
  (effects issue_contract)
  (gates (manager_sign human))
  (require_gate issue_contract manager_sign)
  (require_rule issue_contract quote_margin)
  (edge draft    review   (action "submit")  (requires_rule quote_margin))
  (edge review   approved (action "approve") (passes manager_sign))
  (edge review   draft    (action "revise")  (max_loops 3))
  (edge review   rejected (action "reject"))
  (edge approved issued   (action "issue")   (effects issue_contract)))
```

Explore full flagship specifications in:
- [`examples/omega_v2_fleet.alang`](examples/omega_v2_fleet.alang) & [`examples/omega_shared_types.alang`](examples/omega_shared_types.alang) — modular DAG imports, bounded vector quantifiers (`forall_vec`, `exists_vec`, `at`), and 1.1 KB `.wasm` pricing.
- [`specs/alang_cognitive_architecture.alang`](specs/alang_cognitive_architecture.alang) — Crystallized memory spec (`alang_core_memory` Epoch 3) & serverless swarm handoff protocol.
- [`examples/a2a_live_arena.alang`](examples/a2a_live_arena.alang) — 3-agent zero-trust procurement negotiation (`docs/A2A_LIVE_TRIAL.md`).

---

<a id="formal-guarantees-at-a-glance"></a>

## Formal guarantees at a glance

| Pillar | Guarantee enforced by A-Lang Ω v2.6.0 |
| --- | --- |
| **Modular DAG, Namespaces & Bounded Vectors** | Acyclic `(import "path" [(sha256 "...")] (as alias))`, `(let ...)` local bindings, variadic `+`, `(mul_bounded ...)`, Z3 finite-unrolled (`<= 32`) + **Array Theory (`> 32` up to `1024`)** `forall_vec` / `exists_vec` / `at` bounds safety. |
| **128-bit Fixed-Point, Rust & WASM Companions** | Bit-exact `scale_mul`, Z3-proven `(ensures ...)`, zero-dep W3C WASM MVP with sibling **`.abi.json` / `.d.ts` / `.wasm.mjs`**, pure-`std` Rust 2021 (**`--rust-serde`**, **`.into_result()`**), and **strongly typed Go Flow `RuleInput`**. |
| **Epistemic Security Lattice** | 5-level taint lattice (`axiom < verified < grounded < claim < untrusted`), Jøsang `opinion` simplex checks, anti-echo-chamber `consensus`, and Z3-proven promotion gates. |
| **Crystallized Memory & CAS Log** | 4-state Z3 evolution (`STRICT_TIGHTENING`, `EQUIVALENT_NOOP`, `CONTROLLED_RELAXATION`, `SELF_UNSAT`), RFC-6962 Merkle transparency log, `13 ms` recall (`alang cas status`), and `--bind-cas-memory` bus pinning. |
| **Zero-Z3-Trust Proof Certificates** | Phase-I Simplex Farkas dual multipliers ($\lambda \ge 0, \lambda^T A = 0, \lambda^T b < 0$) + Ed25519 signature + VM witness replay (`alang cert`), verifiable purely with `math/big`. |
| **Principal-Bound Flow, A2A Bus & Keyring** | Bit-vector product automaton `flow` (`E_GATE_BYPASS`), MPST causal realizability (`protocol`), Ed25519 role pinning + PoP, default-redacted symbolic residuals, serverless atomic bus, and **MCP `key_ref` zero-leak keyring**. |
| **Multi-Target Tests, Stubs, LSP & MCP** | **`--emit-tests` for TS / Python / Go / Rust**, `--emit-http-stub` / `--emit-mcp-stub` (TS / Python / Go), `alang grammar` (GBNF / Lark / JSON Schema), prefix automaton (`alang complete`), JSON-RPC 2.0 `alang lsp`, and **13 built-in MCP tools**. |

---

## Repository layout

```text
alang/
├── go/                        Pure Go 1.27 compiler, flat-register VM, Z3 pool, WASM/Stub/Farkas/CAS/Bus/LSP & 13-tool MCP
│   ├── cmd/alang/             CLI (check, build, ir, run, eval, inspect, diff, memory, a2a, bus, grammar, complete, cert, cas, serve, lsp, explain, mcp)
│   └── internal/alang/        Parser, DAG imports, checker, Z3 verifiers, emitters (TS/Py/Go/Rust/WASM/Skill/HTTP+MCP Stub), Farkas, CAS & Bus
├── src/                       Node >= 24 pure-TS compiler (0 deps) + automatic Go binary delegation for v2.6.0 commands
├── site/                      Quickstart & Manual documentation site (0 deps, bilingual, llms.txt + .md mirrors)
├── specs/                     Dogfooded crystallized memory spec (alang_cognitive_architecture.alang)
├── .alang-cas/                Live RFC-6962 Merkle-verified crystallized memory ledger (alang_core_memory Epoch 3)
├── skills/                    Cross-agent skills: skills/alang/SKILL.md & skills/alang-memory/SKILL.md
├── scripts/                   One-command installers + global MCP/Skill sync (install.ps1, install.sh)
├── docs/                      COGNITIVE_MEMORY.md, A2A_LIVE_TRIAL.md, INTEGRATION.md, benchmarks/, assets/, translations/
├── examples/                  omega_v2_fleet.alang, omega_supply_chain.alang, a2a_live_arena.alang, quote_dual_approval.alang
├── tests/                     Node unit, Z3 & TS/Python parity test suite
├── AI_GUIDE.md                One-page A-Lang Ω v2.6.0 reference manual for AI coding agents
└── CHANGELOG.md               Full release history through v2.6.0
```

---

<a id="status-and-limitations"></a>

## Status, trust boundary & honest limitations

- **Audit status**: A-Lang Ω (`v2.6.x`) is actively developed and **has not yet undergone an independent third-party security or formal-methods audit**. Treat it as a CI/development guardrail and a defense-in-depth layer — do not rely on it as the sole security boundary for high-stakes financial, medical, or regulated production systems without independent verification.
- **Trusted Computing Base (TCB)**: Proofs check internal consistency and invariants of the `.alang` specification. End-to-end safety still depends on the correctness of the A-Lang compiler and emitters, the underlying Z3 solver (except where independently checked by the pure-Go Farkas verifier via `alang cert`), and the host application actually invoking the generated guards rather than bypassing them.
- **Stability**: Core policy units (`rule`, `transform`, `flow`) and multi-target emitters (`ts`, `py`, `go`, `rust`, `wasm`) are the most stable surface; newer modules (`world`/`lens`, `.albc` bytecode format, and `a2a` extensions) are still evolving and may adjust across minor releases.
- **WASM subset**: Pure-numeric WebAssembly (`--target wasm`) exports scalar/numeric units (`int`, `decimal`, `bool`, `date`, `opinion`, numeric `record`); units containing `str`, `enum`, or `vec` are safely skipped during `.wasm` emission while remaining fully supported in TS, Python 3.12, Go, Rust, and the native VM.
- **Z3 conservative skips**: String transforms (`trim`, `upper`, `lower`), non-linear `consensus`, and `record_lit` clauses are conservatively skipped on the Z3 SMT side for that specific clause while keeping full static checking, runtime parity, and proofs on all remaining clauses.
- **Farkas scope**: Farkas dual proofs apply to straight-line linear arithmetic constraints (`QF_LRA`/`QF_LIA` relaxations); units with branching or vector quantifiers still carry Ed25519-signed ALIR digests and VM-replayed positive/negative witnesses in their Proof Certificates. A certificate lists only properties that can be proven again without Z3; `alang cert issue` reports the others under `not_certified`, and `alang cert verify --strict-complete` refuses a unit that has any.

---

## Ecosystem

| Project | Role |
| --- | --- |
| **[State-Loop](https://github.com/Lin830326/state-loop)** | **Flagship AI execution & governance engine** — single-binary Rust engine + Python/Node/.NET SDKs, MCP, HTTP entry, and Approval Web UI whose core security gates (`gates.rs` & `gates.mjs`) are proven by Z3 and compiled from A-Lang specs. |
| **A-Lang Ω** *(this repo)* | Formal specification language (`.alang`), Z3 verification engine, crystallized Merkle memory (`.alang-cas`), and multi-target compiler (`WASM` / `TS` / `Py` / `Go` / `Rust`). |
| **[Phycord](https://github.com/Lin830326/phycord)** | Turnkey single-binary Go guardrail & 15-tool MCP server built on A-Lang Ω — adds stage-sliced memory, Ed25519 human approval gates, and biomimetic spatial navigation for multi-window ops workflows. |
| **[A2A Verifiable Contract](https://github.com/Lin830326/a2a-alang-contract)** | Official `a2aproject/a2a-go/v2` Extension (`v1`) — binds A-Lang Ω `partial-eval` secret-redacted negotiation and pure-Go `math/big.Rat` Farkas proof certificates onto A2A JSON-RPC agent handoffs. |
| **[AGY Doctor](https://github.com/Lin830326/agy-doctor)** | Zero-dependency single-binary Go diagnostic toolkit, CLI, and embedded SEP-1865 MCP App side pane for auditing and safely auto-fixing Antigravity customizations under Z3 `doctor_gate`. |
| **[UI Geometry Audit](https://github.com/Lin830326/ui-geometry-audit)** | Zero-dep, screenshot-free Chrome CDP DOM geometry & causal functional auditor (`14` invariants + HTTP 500 fault injection) with optional `specs/*.alang` Z3 business rule gates. |
| **[Architect Skill](https://github.com/Lin830326/architect-skill)** | Multi-agent `SKILL.md` for adversarial architecture & security reviews (`41.4% → 0.0%` bypass rate) with optional A-Lang Ω Z3 proof offloading. |
| **[gemcast](https://github.com/Lin830326/gemcast)** | Unleash coding-agent quota via isolated local Chrome CDP + Fail-Closed DLP & A-Lang Z3 guards (`0` browser tokens). |
| **[Eng Toolkit](https://github.com/Lin830326/eng-toolkit)** | Unit-checked, reproducible multi-domain engineering calculation MCP server. |

---

## Learn more

- **Docs & Standards**: [A-Lang Quickstart & Manual](https://lin830326.github.io/alang/quickstart.html) · [Language Manual](https://lin830326.github.io/alang/manual.html) · [A2A v1.0 Verifiable Contract Extension Spec](https://lin830326.github.io/alang/extensions/verifiable-contract/v1) · [`llms.txt`](llms.txt) · [`AGENTS.md`](AGENTS.md)
- **Guides**: [AI_GUIDE.md](AI_GUIDE.md) · [docs/COGNITIVE_MEMORY.md](docs/COGNITIVE_MEMORY.md) · [docs/A2A_LIVE_TRIAL.md](docs/A2A_LIVE_TRIAL.md) · [docs/INTEGRATION.md](docs/INTEGRATION.md)
- **Changelog & Benchmarks**: [CHANGELOG.md](CHANGELOG.md) · [ALANG_MASTER_EVALUATION_REPORT.md](docs/benchmarks/ALANG_MASTER_EVALUATION_REPORT.md) · [BENCH_REPORT.md](BENCH_REPORT.md)
- **Languages**: [English](README.md) · [繁體中文](docs/translations/README.zh-TW.md)

## License

Dual-licensed under your choice of [MIT License](LICENSE) ([`LICENSE-MIT`](LICENSE-MIT)) or [Apache License, Version 2.0](LICENSE-APACHE). See [`LICENSE-EXCEPTION`](LICENSE-EXCEPTION) (and [`NOTICE`](NOTICE)) for the Compiler Output Exception — generated code, `.wasm`, `.albc`, and stubs are not derivative works and require no attribution.

For vulnerability disclosures, conduct, and contribution guidelines, see [SECURITY.md](SECURITY.md), [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md), and [CONTRIBUTING.md](CONTRIBUTING.md).
