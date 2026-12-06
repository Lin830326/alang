<div align="center">

<h1>A-Lang (<code>alang</code>)</h1>

<p><b>Minimal S-expression specification language for AI coding agents — formally verified with Z3, compiled to zero-dependency TypeScript, Python, and Go.</b></p>

<div align="center">
<details><summary><b>Read this in other languages</b></summary>

<a href="README.md">English</a> | <a href="docs/translations/README.zh-TW.md">繁體中文</a>

</details>
</div>

<p>
  <a href="CHANGELOG.md"><img src="https://img.shields.io/badge/version-0.6.1-0b7285" alt="Version 0.6.1"/></a>
  <a href="go/"><img src="https://img.shields.io/badge/Go-1.27%20(3.60%20MB%20single%20bin)-00ADD8?logo=go&logoColor=white" alt="Go 1.27"/></a>
  <a href="package.json"><img src="https://img.shields.io/badge/Node-%3E%3D24%20(0%20deps)-339933?logo=node.js&logoColor=white" alt="Node >= 24"/></a>
  <a href="go/internal/alang/"><img src="https://img.shields.io/badge/Targets-TS%20%C2%B7%20Python%203.12%20%C2%B7%20Go-118d4f" alt="Targets: TS, Python, Go"/></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT-blue" alt="License: MIT"/></a>
</p>

<p><b>Shared, mathematically proven business logic for agents and humans.</b><br/>
Write business rules (<code>rule</code>), data/pricing transforms (<code>transform</code>), and approval/effect state machines (<code>flow</code>) in one concise S-expression file — prove them free of contradictions and gate bypasses in milliseconds, then emit pure target code.</p>

</div>

---

Write your invariant rules and approval flows once in `.alang`, verify them statically and with **Z3 SMT proofs**, and compile them down to readable, standalone TypeScript, Python 3.12, or Go with **zero runtime dependencies**.

- **Built for AI precision, readable by humans.** Only parentheses, atoms, strings, integers, and fixed-point `decimal` (no syntactic sugar, no macros, no globals). The entire grammar fits on one page ([AI_GUIDE.md](AI_GUIDE.md)), and `alang explain` turns any verified spec into a plain-language Markdown acceptance document with concrete Z3 witnesses and Mermaid state diagrams.
- **Formally verified before codegen.** Catches rule contradictions (`unsat_core`), dead requires (`W_DEAD_REQUIRE`), arithmetic/decimal output overflows, unreachable states, unbounded loops, and any side-effect path that bypasses a required gate or rule (`E_GATE_BYPASS` / `E_RULE_BYPASS`).
- **Two zero-dependency toolchains, 10–14 ms cold start.** Ships both a **single 3.60 MB pure-Go `alang` binary** (`go/`, ~10–14 ms startup) and a **zero-`node_modules` Node >= 24 CLI** (`src/cli.ts`), plus cross-agent installation for Antigravity, Claude Code, and Codex.

> [!NOTE]
> **Built-in MCP & Cross-Agent Skill Support:** The Go binary includes a zero-dependency stdio JSON-RPC 2.0 MCP server (`alang mcp` exposing `alang_guide`, `alang_check`, `alang_build`, `alang_explain`), alongside one-command installers ([scripts/install.ps1](scripts/install.ps1) / [scripts/install.sh](scripts/install.sh)) that sync [skills/alang/SKILL.md](skills/alang/SKILL.md) to Antigravity, Claude Code, and Codex. See [docs/INTEGRATION.md](docs/INTEGRATION.md).

---

## Get started (30 seconds)

### One-command install (CLI + global Skill sync)

```powershell
# Windows (PowerShell 5.1+)
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/install.ps1
```

```bash
# macOS / Linux
bash scripts/install.sh
```

Or run directly with **Go** or **Node >= 24**:

```bash
# 1. Verify specs with Z3 formal proofs
alang check bench --z3 --strict

# 2. Generate a deterministic Markdown acceptance spec + Mermaid diagram
alang explain examples/quote_dual_approval.alang --z3 --strict

# 3. Compile to zero-dependency TypeScript, Python 3.12, or Go
alang build bench --out-dir dist/batch_ts --target ts --z3 --strict --emit-tests-dir dist/batch_ts
alang build bench --out-dir dist/batch_py --target py --z3 --strict
alang build bench --out-dir dist/batch_go --target go --z3 --strict

# Or use Node 24 directly (ts | py) without compiling
node src/cli.ts check bench --z3 --strict
```

To rebuild `alang.exe` from source:

```bash
cd go && go build -trimpath -ldflags="-s -w" -o ../dist/alang.exe ./cmd/alang
```

To launch the stdio MCP server for agent platforms without shell access:

```bash
alang mcp
```

---

## See it in action

Example from [`examples/quote_dual_approval.alang`](examples/quote_dual_approval.alang): a dual-approval quote workflow where sending a quote (`send_quote`) must pass `quote_math` and both `sales_approve` + `prod_approve` gates, with bounded rejection loops (`max_loops 3`):

```lisp
(module "quote_dual_approval")

(rule quote_math
  (inputs
    (cost (int 1 10000000))
    (price (int 1 10000000))
    (discount_pct (int 0 50)))
  (require (>= price cost) "price_below_cost")
  (require (<= discount_pct 30) "discount_too_high"))

(flow quote_approval
  (states draft sales_pending prod_pending approved sent rejected)
  (start draft)
  (ends sent rejected)
  (effects send_quote)
  (gates sales_approve prod_approve)
  (require_gate send_quote sales_approve)
  (require_gate send_quote prod_approve)
  (require_rule send_quote quote_math)

  (edge draft         sales_pending (action "submit")       (requires_rule quote_math))
  (edge sales_pending prod_pending  (action "sales_ok")     (passes sales_approve))
  (edge sales_pending draft         (action "sales_back")   (max_loops 3))
  (edge sales_pending rejected      (action "sales_reject"))
  (edge prod_pending  approved      (action "prod_ok")      (passes prod_approve))
  (edge prod_pending  draft         (action "prod_back")    (max_loops 3))
  (edge prod_pending  rejected      (action "prod_reject"))
  (edge approved      sent          (action "send")         (effects send_quote)))
```

If any edge tries to trigger `(effects send_quote)` without clearing `sales_approve`, `prod_approve`, and `quote_math` along every reachable path — or forgets to clear gates cleanly when `(clears_gates ...)` / `(clears_rules ...)` rewinds a step — `alang check` rejects it at compile time before a single line of application code runs.

---

## Design principles & guarantees

| Principle | How A-Lang enforces it |
|---|---|
| **One-page AI syntax** | Only parentheses, atoms, strings, `int`, and fixed-point `decimal` (scale `1..6`); no sugar ([AI_GUIDE.md](AI_GUIDE.md)) |
| **No implicit casts** | `int`, `decimal` (including differing scales), `str`, `bool`, `date`, and `enum` never coerce (`E_IMPLICIT_CAST_FORBIDDEN`); Python output enforces `type(v) is int` to reject `bool` |
| **No macros** | Rejects `defmacro` and quote forms (`'`, `` ` ``, `,`) (`E_MACRO_FORBIDDEN`) |
| **No global state** | Rejects `var` / `set!` / `global` (`E_GLOBAL_STATE_FORBIDDEN`) |
| **Strict local isolation** | `rule` / `transform` can only touch declared `inputs`; `flow` declares its own states, gates, budgets, and effects (`E_ISOLATION_VIOLATION`) |
| **Static + Z3 formal proofs** | `unsat_core` contradiction localization, dead-rule detection, output-bound proofs, counterexamples & witnesses; reachability, no deadlocks/unbounded loops (`budget`), and zero gate/rule bypass proofs |
| **Zero-dependency targets** | Pure-Go `3.60 MB` compiler binary; generated TypeScript, Python 3.12, and Go code carry zero external runtime dependencies |

---

## When to reach for A-Lang

| Situation | What to write in `.alang` |
|---|---|
| Pricing, discounts, tax/date diffs, or fixed-point math | `(transform ...)` with `(decimal min max scale)` + Z3 output-bound proofs |
| Multi-condition validation gates (permissions, bounds, invariants) | `(rule ...)` verifying consistency (`unsat_core`) and boundary witnesses |
| Multi-stage approvals, retries, or high-risk side effects | `(flow ...)` with `(gates ...)`, `(require_gate ...)`, `(require_rule ...)`, `(clears_gates ...)`, and shared `(budget ...)` |
| Reviewing specs with non-engineering stakeholders | Run `alang explain spec.alang --z3 --strict` to emit concrete witness tables & Mermaid state graphs |

---

## Repository layout

```text
alang/
├── go/                  Pure Go 1.27 compiler (zero external deps, builds 3.60 MB alang.exe)
│   ├── cmd/alang/       CLI entry (`check`, `build`, `explain`, `mcp`, `version`, `--target ts|py|go`)
│   └── internal/alang/  Parser, type/isolation checker, Z3 verifier, flow prover, TS/Py/Go/test emitters
├── src/                 Node >= 24 native TS compiler (`--target ts|py`, zero node_modules)
├── skills/alang/        Cross-agent Skill definition (`SKILL.md`)
├── scripts/             One-command install + AGY/Claude/Codex sync (`install.ps1`, `install.sh`)
├── docs/INTEGRATION.md  Cross-project integration, MCP setup & publishing guide
├── examples/            Valid & intentionally broken specs (`bad_*.alang`, `quote_dual_approval.alang`, etc.)
├── bench/               Milestone 2 blind-test business specs
├── tests/alang.test.ts  Unit, cross-language parity & batch CLI test suite
├── AI_GUIDE.md          One-page grammar specification for AI agents
├── BENCH_REPORT.md      Milestone 2 AI blind-test report
└── CHANGELOG.md         Release notes through v0.6.1
```

---

## Honest limitations

- String transforms (`trim`, `upper`, `lower`) are conservatively skipped on the Z3 SMT side for that specific clause without affecting other rules or numeric/decimal bound proofs.
- `--target go` is provided by the Go compiler (`go/`); the Node CLI (`src/cli.ts`) targets `--target ts|py`.
- `--emit-tests` generates `node:test` TypeScript test suites; Python and Go targets are cross-verified by the repository test suite.
- No `import` or cross-file references — intentionally excluded to preserve strict local isolation and a minimal grammar.

---

## Learn more & translations

- [AI_GUIDE.md](AI_GUIDE.md) — complete one-page language reference
- [docs/INTEGRATION.md](docs/INTEGRATION.md) — global installation & MCP wiring guide
- [BENCH_REPORT.md](BENCH_REPORT.md) & [CHANGELOG.md](CHANGELOG.md)
- Languages: [English](README.md) | [繁體中文](docs/translations/README.zh-TW.md)

---

## License

Licensed under the [MIT License](LICENSE).
