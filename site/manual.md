> For the complete A-Lang Ω documentation index, see [llms.txt](llms.txt).
> Interactive HTML version: [manual.html](manual.html)

# A-Lang Ω v2.2.0 Language Manual

## 1. Types, Bounded Vectors & 5-Level Epistemic Lattice

- `(int min max)`: Bounded signed integer; overflows and out-of-range outputs caught by Z3.
- `(decimal min max scale)`: 128-bit fixed-point decimal (`scale` `1..6`); zero IEEE-754 drift.
- `(str min max)`, `bool`, `date` (`YYYY-MM-DD`), `(enum "a" "b")`, `(record (f1 T1) ...)`.
- `(vec ElemT min max)`: Bounded vector supporting `vec_lit`, `vec_sum`, `vec_map_sum`, `forall_vec`, `exists_vec`, and Z3 bounds-proven `(at vec idx)` (`index_in_bounds`).
- `opinion` & `consensus`: Jøsang subjective logic `(b, d, u, a)` in ppm (`b + d + u = 1000000`) with anti-echo-chamber ancestry checks (`E_EPISTEMIC_ECHO_CHAMBER`).
- Epistemic security lattice: `axiom (0) < verified (1) < grounded (2) < claim (3) < untrusted (4)`. Promoting `claim`/`untrusted` values requires Z3-proven `promote_quorum` or `promote_verified`.
- Modular DAG imports: `(import "path.alang" (sha256 "<64hex>"))` with cycle detection (`E_IMPORT_CYCLE`) and diamond deduplication.

## 2. Rules, 128-bit Pricing, WASM & Zero-Z3-Trust Farkas Certificates

- `scale_mul val num denom round_floor|round_ceil|round_half_even` compiles to bit-exact 128-bit math across Z3, Native VM, WebAssembly (`--target wasm`), TypeScript BigInt, Python 3.12, and Go.
- `(ensures <bool> "code")` proves transform postconditions across the entire declared input domain.
- `alang cert issue|verify` extracts minimal integer Phase-I Simplex Farkas multipliers (`lambda >= 0`, `lambda^T A = 0`, `lambda^T b < 0`) + Ed25519 signature + VM witness replay so verifiers need **zero Z3 trust**.

## 3. Four-Brain Cognitive Memory & RFC-6962 CAS Store

1. **Neocortex (`.md`)**: Narrative context, tone, and architectural taste.
2. **Hippocampus (CodeGraph / `graphify`)**: Spatial topology and call graphs.
3. **Prefrontal + ACC (`Z3` / `evolve` / `flow` / `protocol`)**: Conflict detection and non-self-signable human gates.
4. **Cerebellum + Basal Ganglia (`.alang-cas/` + `.albc` / `.wasm` / Native VM)**: Crystallized invariants & `< 25 ms` deterministic reflexes.

Memory evolution (`alang memory evolve` / `alang cas commit`) classifies transitions into `SELF_UNSAT`, `EQUIVALENT_NOOP`, `STRICT_TIGHTENING`, and `CONTROLLED_RELAXATION` (`E_MEMORY_ILLEGAL_RELAXATION` unless authorized). Recall active epochs in `< 15 ms` via `alang cas status --store .alang-cas`.

## 4. Approval Flows & Serverless Zero-Trust A2A Bus

- `flow`: Bit-vector product automaton `S x 2^|G| x 2^|R|` verifying `require_gate`, `require_rule`, `require_memory`, `clears_gates`, `clears_memories`, and shared loop `budget`.
- `protocol` + `alang bus`: Causal realizability, Ed25519 role public-key pinning (`join`), typed payload validation, 128-byte signed `AL2A` envelopes, real-time Farkas verification, long-poll role inbox, and RFC-6962 `transcript_merkle_root`.
- Omitting `--server` / `server` uses `.alang-cas` atomic directory locks (Serverless Local Bus) with zero background daemon.

## 5. 13 Built-in MCP Tools (`alang mcp`)

`alang_guide`, `alang_check`, `alang_build`, `alang_explain`, `alang_ir`, `alang_run`, `alang_memory`, `alang_a2a`, `alang_grammar`, `alang_complete`, `alang_cert`, `alang_cas`, `alang_bus`.

> **Global MCP tip**: Always pass the workspace's absolute path in `store_dir` when calling `alang_cas` or `alang_bus` via a globally registered MCP daemon.
