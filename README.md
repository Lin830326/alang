<div align="center">

<p>
  <img src="docs/assets/alang-banner.svg" alt="A-Lang Omega Logo Banner" width="860"/>
</p>

<h1>A-Lang Ω (<code>alang</code>)</h1>

<p><b>Mathematical guardrails, crystallized muscle memory, and zero-trust contracts for AI agents — verified by Z3 in milliseconds, compiled to WebAssembly, TypeScript, Python 3.12, and Go.</b></p>

<p>
  <a href="https://lin830326.github.io/alang/quickstart.html"><b>Quickstart &amp; Manual</b></a>
  ·
  <a href="site/llms.txt"><code>llms.txt</code></a>
  ·
  <a href="README.md">English</a>
  ·
  <a href="docs/translations/README.zh-TW.md">繁體中文</a>
</p>

<p>
  <a href="CHANGELOG.md"><img src="https://img.shields.io/badge/version-2.2.1%20(%CE%A9)-0b7285" alt="Version 2.2.1 (Omega)"/></a>
  <a href="https://lin830326.github.io/alang/quickstart.html"><img src="https://img.shields.io/badge/Docs-Quickstart%20%26%20Manual-0b7285" alt="Quickstart and Manual"/></a>
  <a href="go/"><img src="https://img.shields.io/badge/Go-1.27%20(0%20external%20deps)-00ADD8?logo=go&logoColor=white" alt="Go 1.27"/></a>
  <a href="go/internal/alang/mcp.go"><img src="https://img.shields.io/badge/MCP-13%20Built--in%20Tools-1f2937" alt="MCP 13 Built-in Tools"/></a>
  <a href="go/internal/alang/"><img src="https://img.shields.io/badge/Targets-WASM%20%C2%B7%20TS%20%C2%B7%20Py%203.12%20%C2%B7%20Go%20%C2%B7%20Skill-118d4f" alt="Targets"/></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT-blue" alt="License: MIT"/></a>
</p>

</div>

---

AI agents are great at writing prose and exploring codebases, yet they still drift after `/compact`, make silent floating-point rounding mistakes, and occasionally skip a mandatory approval check.

**A-Lang Ω** gives humans and agents one concise, bracketed specification language (`.alang`) that **Z3 proves before code runs**. Write your business rules, fixed-point pricing formulas, memory invariants, approval state machines, and multi-agent contracts once — verify them in milliseconds, freeze proven invariants into a Merkle-transparent ledger (`.alang-cas`), and emit zero-dependency code for any runtime.

### Why teams & agents use A-Lang Ω

- **Stop LLM drift & silent math bugs.** Every `int`, fixed-point `decimal` (`1..6` places with 128-bit banker's rounding `scale_mul`), and bounded `vec` carries explicit bounds. Z3 catches rule contradictions (`unsat_core`), dead checks, output overflows, vector out-of-bounds (`at`), and untrusted AI claims leaking into verified outputs (`E_EPISTEMIC_TAINT_VIOLATION`).
- **Four-Brain Cognitive Memory (`alang-memory`).** Pairs human-readable Markdown (Neocortex) and code graphs (Hippocampus) with Z3 conflict braking (Prefrontal/ACC) and a Merkle-verified `.alang-cas` + `.wasm`/VM reflex ledger (Cerebellum). After `/compact` or a fresh session, `alang cas status` wakes up active invariants in `< 15 ms` with zero memory rot.
- **Serverless Zero-Trust Agent Handoffs (`alang bus`).** Coordinate multi-agent negotiations (`protocol`) with Ed25519 role pinning, 128-byte signed `AL2A` envelopes, zero-Z3-trust algebraic Farkas proofs (`alang cert`), and a crash-safe local atomic bus — zero background daemons required.

<p align="center">
  <img src="docs/assets/alang-pipeline.svg" alt="How A-Lang Omega Works: Write Once, Prove in Z3, Emit and Crystallize" width="880"/>
</p>

---

## Four-Brain Cognitive Architecture

| Cognitive layer | Carrier in your repo | Responsibility | Recall / Execution |
|---|---|---|---|
| **1. Neocortex** | `.md` (`docs/`, `SKILL.md`) | Narrative context, tone, architectural taste | Human & LLM reading |
| **2. Hippocampus** | CodeGraph / `graphify` | File dependencies, call graphs, spatial topology | Graph query |
| **3. Prefrontal + ACC** | A-Lang `Z3` / `evolve` / `flow` / `protocol` | Conflict detection (`unsat_core`), non-self-signable human gates | `alang check --z3 --strict` |
| **4. Cerebellum + Basal Ganglia** | `.alang-cas/` + `.albc` / `.wasm` / Native VM | Crystallized invariants & exact pricing reflexes (`< 25 ms`) | `alang cas status` / `alang run` |

See [docs/COGNITIVE_MEMORY.md](docs/COGNITIVE_MEMORY.md), [specs/alang_cognitive_architecture.alang](specs/alang_cognitive_architecture.alang), and [skills/alang-memory/SKILL.md](skills/alang-memory/SKILL.md) for the live dogfooded setup in this repository.

---

## Get started in 30 seconds

> Prefer a guided walkthrough? Open the interactive **[10-minute A-Lang Quickstart](https://lin830326.github.io/alang/quickstart.html)** (or feed [`site/llms.txt`](site/llms.txt) directly to your AI coding assistant).

### 1. One-command install (CLI + Dual Skills + Global 13-Tool MCP)

```powershell
# Windows (PowerShell 5.1+)
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/install.ps1
```

```bash
# macOS / Linux
bash scripts/install.sh
```

The installer builds the zero-dependency Go binary, syncs both `alang` and `alang-memory` skills to Antigravity / Claude Code / Codex, and registers the built-in **13-tool stdio MCP server** (`alang mcp`).

### 2. Core v2.2.1 workflow

```bash
# Wake up crystallized memory ledger (< 15 ms, RFC-6962 verified)
alang cas status --store .alang-cas

# Formally verify a spec with Z3 (modular imports, vec quantifiers, fixed-point, flow, protocol)
alang check examples/omega_v2_fleet.alang --z3 --strict

# Compile to WebAssembly (.wasm), TypeScript, Python 3.12, Go, or a Dual-Brain Agent Skill
alang build examples/omega_v2_fleet.alang --out dist/fleet.wasm --target wasm --z3 --strict
alang build examples/omega_v2_fleet.alang --out-dir dist/ts --target ts --z3 --strict --emit-tests-dir dist/ts
alang build examples/omega_v2_fleet.alang --out-dir dist/py --target py --z3 --strict
alang build examples/omega_v2_fleet.alang --out-dir dist/go --target go --z3 --strict
alang build examples/omega_v2_fleet.alang --out-dir dist/skills --target skill --z3 --strict

# Issue & verify zero-Z3-trust Proof Certificates (Ed25519 + algebraic Farkas dual proofs + VM replay)
alang cert issue  examples/omega_v2_fleet.alang --out fleet.cert.json
alang cert verify examples/omega_v2_fleet.alang --cert fleet.cert.json

# Run zero-LLM native register VM or emit a deterministic Markdown acceptance doc + Mermaid diagram
alang run     examples/omega_v2_fleet.alang --unit wasm_net_pricing --input '{"gross_amount":200.00,"fleet_fee":20.00}'
alang explain examples/omega_v2_fleet.alang --z3 --strict --out fleet.explain.md

# Serverless Zero-Trust Multi-Agent Bus (omit --server to use .alang-cas atomic locks, zero daemon)
alang bus open       --store .alang-cas --file specs/alang_cognitive_architecture.alang --protocol serverless_swarm_handoff --require-signed
alang bus join       --store .alang-cas --session <sid> --role coordinator_agent --key-file coord.key.json
alang bus send       --store .alang-cas --session <sid> --role coordinator_agent --performative PROPOSE --payload @task.json --key-file coord.key.json --fencing 1 --proto-hash <64-hex>
alang bus inbox      --store .alang-cas --session <sid> --role worker_agent --since 0 --wait-ms 5000
alang bus transcript --store .alang-cas --session <sid>

# Launch 13-tool stdio MCP server, native LSP, or HTTP/AL2A daemon
alang mcp
alang lsp
alang serve --addr 127.0.0.1:8080 --store .alang-cas
```

---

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
- [`specs/alang_cognitive_architecture.alang`](specs/alang_cognitive_architecture.alang) — Four-Brain Cognitive Memory (`alang_core_memory` Epoch 3) & serverless swarm handoff protocol.
- [`examples/a2a_live_arena.alang`](examples/a2a_live_arena.alang) — 3-agent zero-trust procurement negotiation (`docs/A2A_LIVE_TRIAL.md`).

---

## Formal guarantees at a glance

| Pillar | Guarantee enforced by A-Lang Ω v2.2.1 |
|---|---|
| **Modular DAG & Bounded Vectors** | Acyclic `(import "path" (sha256 "..."))`, Z3 finite-unrolled `forall_vec` / `exists_vec` / `vec_map_sum`, and static `at` bounds safety (`index_in_bounds`). |
| **128-bit Fixed-Point & WASM** | Bit-exact `scale_mul` (`round_floor` / `round_ceil` / `round_half_even`), Z3-proven `(ensures ...)` postconditions, and zero-dependency W3C WebAssembly MVP emitter (`--target wasm`). |
| **Epistemic Security Lattice** | 5-level taint lattice (`axiom < verified < grounded < claim < untrusted`), Jøsang `opinion` simplex checks, anti-echo-chamber `consensus`, and Z3-proven promotion gates. |
| **Crystallized Memory & CAS Log** | 4-state Z3 evolution (`STRICT_TIGHTENING`, `EQUIVALENT_NOOP`, `CONTROLLED_RELAXATION`, `SELF_UNSAT`), RFC-6962 Merkle transparency log, and `< 15 ms` recall (`alang cas status`). |
| **Zero-Z3-Trust Proof Certificates** | Phase-I Simplex Farkas dual multipliers ($\lambda \ge 0, \lambda^T A = 0, \lambda^T b < 0$) + Ed25519 signature + VM witness replay (`alang cert`), verifiable purely with `math/big`. |
| **Principal-Bound Flow & A2A Bus** | Bit-vector product automaton `flow` (`E_GATE_BYPASS`), MPST causal realizability (`protocol`), Ed25519 role pinning, 128-byte `AL2A` signed envelopes, and serverless local atomic bus (`alang bus`). |
| **Constrained Decoding, LSP & MCP** | `alang grammar` (GBNF / Lark / JSON Schema), Type-Stack Prefix Automaton (`alang complete`), JSON-RPC 2.0 `alang lsp`, and **13 built-in MCP tools** (`alang mcp`). |

---

## Repository layout

```text
alang/
├── go/                        Pure Go 1.27 compiler, flat-register VM, Z3 pool, WASM/Farkas/CAS/Bus/LSP & 13-tool MCP
│   ├── cmd/alang/             CLI (check, build, ir, run, memory, a2a, bus, grammar, complete, cert, cas, serve, lsp, explain, mcp)
│   └── internal/alang/        Parser, DAG imports, checker, Z3 verifiers, emitters (TS/Py/Go/WASM/Skill), Farkas, CAS & Bus
├── src/                       Node >= 24 pure-TS compiler (0 deps) + automatic Go binary delegation for v2.2.1 commands
├── site/                      Mojo-style Quickstart & Manual documentation site (0 deps, bilingual, llms.txt + .md mirrors)
├── specs/                     Dogfooded Four-Brain cognitive spec (alang_cognitive_architecture.alang)
├── .alang-cas/                Live RFC-6962 Merkle-verified crystallized memory ledger (alang_core_memory Epoch 3)
├── skills/                    Cross-agent skills: skills/alang/SKILL.md & skills/alang-memory/SKILL.md
├── scripts/                   One-command installers + global MCP/Skill sync (install.ps1, install.sh)
├── docs/                      COGNITIVE_MEMORY.md, A2A_LIVE_TRIAL.md, INTEGRATION.md, translations/README.zh-TW.md
├── examples/                  omega_v2_fleet.alang, omega_supply_chain.alang, a2a_live_arena.alang, quote_dual_approval.alang
├── tests/                     Node unit, Z3 & TS/Python parity test suite
├── AI_GUIDE.md                One-page A-Lang Ω v2.2.1 reference manual for AI coding agents
└── CHANGELOG.md               Full release history through v2.2.1
```

---

## Honest limitations

- Pure-numeric WebAssembly (`--target wasm`) exports scalar/numeric units (`int`, `decimal`, `bool`, `date`, `opinion`, numeric `record`); units containing `str`, `enum`, or `vec` are safely skipped during `.wasm` emission while remaining fully supported in TS, Python 3.12, Go, and the native VM.
- String transforms (`trim`, `upper`, `lower`), non-linear `consensus`, and `record_lit` clauses are conservatively skipped on the Z3 SMT side for that specific clause while keeping full static checking, runtime parity, and proofs on all remaining clauses.
- Farkas dual proofs apply to straight-line linear arithmetic constraints (`QF_LRA`/`QF_LIA` relaxations); units with branching or vector quantifiers still carry Ed25519-signed ALIR digests and VM-replayed positive/negative witnesses in their Proof Certificates.

---

## Learn more

- **Docs & Quickstart**: [A-Lang Quickstart & Manual](https://lin830326.github.io/alang/quickstart.html) · [Language Manual](https://lin830326.github.io/alang/manual.html) · [`llms.txt`](site/llms.txt)
- **Guides**: [AI_GUIDE.md](AI_GUIDE.md) · [docs/COGNITIVE_MEMORY.md](docs/COGNITIVE_MEMORY.md) · [docs/A2A_LIVE_TRIAL.md](docs/A2A_LIVE_TRIAL.md) · [docs/INTEGRATION.md](docs/INTEGRATION.md)
- **Changelog & Benchmarks**: [CHANGELOG.md](CHANGELOG.md) · [BENCH_REPORT.md](BENCH_REPORT.md) · [ALANG_MASTER_EVALUATION_REPORT.md](docs/benchmarks/ALANG_MASTER_EVALUATION_REPORT.md)
- **Languages**: [English](README.md) · [繁體中文](docs/translations/README.zh-TW.md)

## License

Licensed under the [MIT License](LICENSE).
