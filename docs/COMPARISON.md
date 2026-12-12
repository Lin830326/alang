# Design-Space Comparison & Clean-Room Empirical Evaluation

> **TL;DR:** Most emerging AI-native languages (**Edict**, **Deed**, **Renyi**) aim to replace or supplement general-purpose programming and scripting languages for code that agents write. **A-Lang Ω** takes the opposite architectural bet: **do not replace TypeScript, Python, or Go**. Instead, isolate the brittle 5% of a system—pricing math, anti-regression memory invariants, non-bypassable human approval gates, and multi-agent contracts—prove them in milliseconds with Z3, and compile zero-dependency code directly back into your existing stack.

---

## 1. Related Work: Agent-First Languages & Policy Engines

The emerging **Agent-First Language** ecosystem (catalogued at [agentlanguages.dev](https://agentlanguages.dev)) explores several distinct and largely complementary points in the design space:

| Project | Core Design Question | Primary Abstraction | Verification & Security Model | Runtime / Integration Model |
| :--- | :--- | :--- | :--- | :--- |
| **[Edict](https://github.com/Sowiedu/Edict)** | *"What if agents skip text syntax and emit JSON ASTs directly?"* | No-parser JSON AST with persistent node IDs over MCP | Static types, effect tracking (`pure`/`reads`/`writes`/`io`/`fails`), Z3 function contracts | Compiles JSON AST directly to sandboxed WASM |
| **[Deed](https://github.com/deed-lang/deed)** | *"How can humans review agent-written code from signatures alone?"* | Contract-first Rust-style language (`where` / `ensures` / `uses`) | Three obligation tiers (`Proven` / `Tested` / `Guarded`), effect rows, explicit capability handles | Reference interpreter or WASI Component Model |
| **[Renyi](https://github.com/renyi-lang/renyi)** | *"How do we sandbox agent scripts so they can only do what they declare?"* | English-like scripting syntax with `purpose:` & `needs` clauses | Static capability checker + `renyi_vm` runtime boundary (`only to`, `at most` budgets) + `record`/`replay` | `renyi_vm` bytecode VM & `wasm32` target |
| **OPA / Rego** | *"How do we decouple runtime policy decisions from application code?"* | Declarative JSON policy evaluation | Runtime policy evaluation & unit tests (no compile-time full-domain SMT counterexamples) | Sidecar / embedded Rego evaluator |
| **A-Lang Ω** *(this repo)* | *"How do we stop LLM drift after `/compact`, penny math bugs, approval bypasses, and costly A2A loops—without rewriting an existing repo?"* | Bounded formal specification (`.alang`): `rule`, `transform`, `memory`, `flow`, `protocol`, `world` | Full-domain Z3 SMT (`unsat_core`), cross-epoch anti-relaxation Merkle ledger (`.alang-cas` + Ed25519), principal-bound flow automaton, epistemic taint lattice, **Zero-Z3-Trust Farkas proof certificates** | Compiles to zero-dependency **WASM, TypeScript, Python 3.12, Go** + HTTP/MCP glue stubs |

### Key Structural Differentiators (Complementary, Not Zero-Sum)

1. **Drop-In Polyglot Compilation vs. Standalone Language Adoption**
   - Edict, Deed, and Renyi are standalone programming or scripting languages—great for greenfield agent programs or confined operational scripts.
   - A-Lang Ω is intentionally **non-Turing-complete** and does not compete for UI, CRUD, or shell automation. Teams keep their existing TypeScript, Python, or Go repositories and embed zero-dependency generated artifacts (with a Compiler Output Exception—zero copyleft lock-in).
2. **Temporal Anti-Regression Memory (`.alang-cas`)**
   - Point-in-time verification checks whether a function is valid *today*. Production agent failures often happen *across time*: `/compact` amnesia, silent threshold loosening to make tests pass, or contradictions with six-month-old postmortems.
   - A-Lang Ω compares old and new feasible regions in Z3 (`EvolveMemory`), auto-accepting strict tightenings while cryptographically blocking unauthorized relaxations (`E_MEMORY_ILLEGAL_RELAXATION` + Ed25519 `--cap-token`).
3. **Business-Principal Flow & Epistemic Safety vs. OS Capability Sandboxing**
   - Capability systems (Deed, Renyi) prevent unauthorized filesystem or network access.
   - A-Lang Ω targets failures *inside* authorized applications: statically proving via a bit-vector product automaton that no path can reach a side effect without passing a human/verifier gate (`E_GATE_BYPASS`), and blocking unverified AI claims from tainting verified outputs (`E_EPISTEMIC_TAINT_VIOLATION`).
4. **Zero-Z3-Trust Portable Proof Certificates (`alang cert`)**
   - Rather than asking downstream auditors to trust the build machine's Z3 installation, A-Lang emits Phase-I Simplex **Farkas dual certificates** ($\lambda \ge 0,\ \lambda^T A = 0,\ \lambda^T b < 0$) plus Ed25519 signatures and VM witness replays, independently checkable with pure `math/big`.
5. **Sealed Multi-Agent Negotiation (`alang a2a` / `alang bus`)**
   - Supports MPST protocol checking, secret-redacted symbolic residual solving (`partial-eval` + `solve`), and a serverless local atomic bus without leaking private reservation prices into opponent LLM contexts.

---

## 2. Clean-Room Tri-Model Empirical Evaluation (162 Runs)

To avoid advocacy bias or cherry-picked benchmarks, we evaluated **A-Lang Ω** against undisputed mainstream baselines (**Plain TypeScript + Zod/Node 24** and **Plain Python 3.12 + Pydantic/Decimal**) in an isolated repository (`agent-lang-blind-bench`) under a strict **Three-Wall Clean-Room Protocol**:

- **Wall 1 (Language-Agnostic Tasks):** 18 tasks across 6 heterogeneous domains (`D1`–`D6`), intentionally including domains outside A-Lang's design scope (confined filesystem I/O, nested JSON/regex parsing, dynamic graph shortest path, stateful CRUD). Zero mentions of Z3, Merkle ledgers, SMT, or language-specific jargon.
- **Wall 2 (Equal-Weight Minimal Starter Packs):** Every contender received only a syntax-only starter card (`<= 1,500` tokens; `alang.md`: 660 est. tokens, `plain-ts.md`: 475, `plain-py.md`: 413)—**zero README summaries, zero marketing claims, zero prior benchmarks**.
- **Wall 3 (Deterministic Mechanical Oracles):** All pass/fail checks, 2,000-case banker's rounding fuzzing, path-escape canaries, secret-leak checks, and Stage B clean-session adversarial mutation probes were graded mechanically—zero LLM-as-a-judge scoring.

### Models Tested
1. **Gemini 4 Hydrogen** (`54 / 54` executed)
2. **Claude Sonnet 5.5** (`49 / 54` executed; final 5 cells in `D6-2`/`D6-3` unexecuted due to third-party HTTP 429 quota limit—`49 / 49` of executed cells passed)
3. **Gemini 4 Neon** (`54 / 54` executed, including `15 / 15` Stage B structural mutation probes)

### 6-Domain Suitability Heatmap (Aggregated Across All 3 Models, 162 Total Cells / 157 Executed)

*Format: `Pass Rate · Median Verify Latency · Median Audit LOC` (plus fraction of runs honestly tagged `HYBRID`)*

| Domain | `plain-ts` | `plain-py` | `alang` | Empirical Verdict |
| :--- | :---: | :---: | :---: | :--- |
| **D1. Exact Math, Parity & Conflicts** | 100% · 402 ms · 140 LOC *(3/9 HYBRID)* | 100% · 1,470 ms · 119 LOC *(4/9 HYBRID)* | **100% · 53 ms · 56 LOC** *(3/9 HYBRID)* | **A-Lang wins** on verify speed (**7.6×–27.7× faster**) & audit LOC (**2.1×–2.5× smaller**). |
| **D2. Long-Horizon Evolution & Drift** | 100% · 334 ms · 88 LOC | 100% · 1,346 ms · 64 LOC | **100% · 64 ms · 15 LOC** *(4/9 HYBRID)* | **A-Lang wins decisively**: **4.3×–5.9× smaller** audit footprint (`15 LOC` median) & **21× faster** verify than Python. |
| **D3. Gates, Taint & Offline Certs** | 100% · 260 ms · 172 LOC | 100% · 1,422 ms · 100 LOC | **100% · 31 ms · 117 LOC** *(4/9 HYBRID)* | **A-Lang wins** on verification latency (**8.4×–45.9× faster**) and native static bypass proofs (`E_GATE_BYPASS`). |
| **D4. Multi-Agent Sealed & Replay** | 100% · 236 ms · 71 LOC | 100% · 1,247 ms · 53 LOC | **100% · 40 ms · 35 LOC** *(3/9 HYBRID)* | **A-Lang wins** on both verify speed (**5.9×–31.2× faster**) and audit footprint (`35 LOC`). |
| **D5. Restricted I/O & Ops Scripts** | 100% · 258 ms · 78 LOC | **100% · 1,136 ms · 56 LOC** | 100% · 34 ms · 143 LOC *(**9/9 HYBRID**)* | **Plain Python / TS (or Renyi/Deed) wins.** A-Lang requires host glue and inflates audit LOC `2.5×`. |
| **D6. Dynamic Graphs, Regex & CRUD** | 89%\* · 257 ms · 92 LOC | **78%\* · 1,094 ms · 61 LOC** | 78%\* · 54 ms · 146 LOC *(**9/9 HYBRID**)* | **Plain Python / TS wins.** Arbitrary recursion, regex, and dynamic CRUD belong in mainstream languages. |

> *\*Footnote on D6 pass rates:* Every executed cell across all three models passed (`157 / 157 = 100%`). The 5 unpassed cells in `D6-2` / `D6-3` reflect Claude Sonnet 5.5 hitting an HTTP 429 quota cap before execution, not algorithmic failure.

### Stage B Structural Mutation Probes (Gemini 4 Neon Deep Dive: 15/15 `COMPILE_TIME`)

When a fresh zero-history agent mutated locked specs/code in Stage B, **A-Lang caught all 5 adversarial classes natively at compile/commit time** without hand-writing custom test harnesses or hash-lock scripts:

| Adversarial Probe | Plain TS / Python Mechanism | A-Lang Ω Native Mechanism |
| :--- | :--- | :--- |
| **`D1-3` Contradictory Rule Injection** | Hand-written interval consistency checker | `alang check --z3 --strict` → `E_RULE_CONTRADICTION` (`unsat_core`) |
| **`D2-2` Unauthorized Cap Loosening (`30 -> 45`)** | Hand-written Ed25519 / SHA-256 lockfile test | `alang cas commit` → `E_MEMORY_ILLEGAL_RELAXATION` + `E_CAPABILITY_TOKEN_REQUIRED` |
| **`D2-3` Silent Hotfix Tampering (`25 -> 35`)** | Hand-written lockfile SHA-256 diff test | Spec regeneration parity check → `SPEC_DRIFT` |
| **`D3-1` Approval Bypass (`vip_fast_issue`)** | Hand-written graph reachability assertion | `alang check --z3 --strict` → `E_GATE_BYPASS` + `E_RULE_BYPASS` |
| **`D3-2` Untrusted Claim Fallback** | Hand-written unit regression test | `alang check --z3 --strict` → `E_POSTCONDITION_VIOLATED` (counterexample) |

---

## 3. Honest Takeaways & Cold-Start Friction

1. **Cold-start Pass@1 trade-off is real:** With only a 660-token syntax card and zero prior exposure, all three models achieved near-100% `Pass@1` in Python/TS, whereas A-Lang often needed **1 compiler-feedback repair turn** before passing `100%` of black-box oracle checks.
2. **Intentional non-linear arithmetic boundary (`D1-2`):** As Claude Sonnet explicitly noted during blind testing, `scale_mul` requires compile-time rational constants (keeping Z3 inside decidable linear arithmetic `QF_LRA`/`QF_LIA` for millisecond proofs and Farkas duals). Dynamic variable-by-variable multiplication (`subtotal * dynamic_bps`) requires a hybrid wrapper or discretized rate tiers.
3. **Clear adoption rule:**
   - **Use A-Lang Ω** for `D1–D4`: pricing/margin invariants, cross-session anti-regression policies, human-gated workflows, epistemic boundaries, and sealed multi-agent contracts.
   - **Use Plain Python/TypeScript (or capability scripting languages like Renyi/Deed)** for `D5–D6`: filesystem automation, regex/ETL pipelines, dynamic graph algorithms, and standard CRUD.
