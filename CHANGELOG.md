# Changelog

## 2.6.0 (See Which Rule Became Looser)
- **See Which Rule Became Looser (`go/internal/alang/diff.go`)**:
  - Add `alang diff <old> <new>`. It compares every `rule` and `memory` of two specifications and lists each condition and field that became looser, with an input that the new version accepts and the old one refuses. The built-in VM confirms every such input. It also lists what became stricter and which units were added or removed. It needs Z3.
  - What it cannot decide is listed as `unknown` and never counts as unchanged. A changed `transform`, `flow`, `protocol` or `world` is listed that way too, because only rules are compared.
  - It ends with 1 when a unit became looser, was removed or could not be decided, so a build can stop there. `--json` is for programs; `docs/INTEGRATION.md` describes the format.

## 2.5.0 (Check Rules From Any Program)
- **Check Rules From Any Language With One Long-Running Process (`go/internal/alang/eval.go`)**:
  - Add `alang eval --stdio --allow-root <dir>`. It reads one JSON request per line, checks the input against a `rule` or `memory` in a compiled `.albc` file, and answers with one JSON line. It uses no Z3 and no network and reads nothing outside `<dir>`, not even through links.
  - Only an input that passes gets `"ok":true`. `E_RULE` lists the conditions that failed with their notes, and `E_INPUT_TYPE` lists each wrong field as a path such as `["lines",1,"qty"]` with a reason. The error texts of `alang run` do not keep the two apart when a rule has a code like `qty:not_integer`.
  - Each file is read and compiled once, on first use, and stays the same until the process restarts.
  - `docs/INTEGRATION.md` describes the format and has a short Python client.
- **JSON Numbers Are Read as Written (`go/internal/alang/vm.go`)**:
  - Commands that take JSON input, such as `alang run` and `alang mcp`, read some numbers through floating point, which changed them before the rule saw them: `0.99999999999999999999` counted as the integer 1, `9007199254740993.0` as 9007199254740992, and `-9223372036854775809` as the smallest int64. Now `1`, `1.0` and `1e0` are still the integer 1, and a number that is not exactly an integer, has more decimals than declared or is out of range is refused. This can refuse data that used to pass: a tiny remainder such as `5.551115123125783e-17` in a decimal field counted as 0 and is now `bad_precision`. Written without the exponent, it was already refused.
- **Lists of the Wrong Length (`go/internal/alang/vm.go`)**:
  - Report a list that is longer or shorter than declared as `bad_length` only, and do not check its items as well. Generated code already did this. A 4 MB list of empty records took 1.4 GB of memory in `alang run`; it now takes about 160 MB.
- **List the Fields a Rule Needs (`go/internal/alang/inspect.go`)**:
  - Add `alang inspect --json <file>`. It lists every unit in an `.alang`, `.alir` or `.albc` file with its input fields, their types and ranges, and the code and note of each condition, so programs no longer have to take them from `.alir` text. A `transform` also lists its outputs. A `flow`, `protocol` or `world` has no input fields and is listed by name.
  - `docs/INTEGRATION.md` describes the format.
- **Texts Survive Compiling (`go/internal/alang/alir.go`)**:
  - Compiled files with `<`, `>`, `&` or a control character in a text could not be used. A rule with the note `amount > 100 needs approval` passed `alang check`, but `alang run` refused its `.albc` file with a syntax error, and `alang a2a solve` refused a packet made from it as `E_RESIDUAL_MISMATCH`. When such a file also had imports, the memory store took the first commit and refused the next one as `E_CAS_SOURCE_TAMPERED`. The texts are now written back as they were. The hashes of `.alir` and `.albc` files stay the same. A store that already took such a commit still refuses the next one and has to be created again.
  - Notes and authors on the conditions of a `transform` are no longer lost when a compiled file is read back.
- **Generated Go Code Keeps Its Order (`go/internal/alang/emitter_go.go`)**:
  - When more than one effect of a `flow` needed a gate or a rule, the Go code listed them in a different order on each build. They are now sorted by name, as in the other languages. The code behaves the same.

## 2.4.3 (Proofs, Rule Comparison & WebAssembly Match the Interpreter)
- **Old/New Rule Comparison and Proofs Match the Interpreter (`go/internal/alang/memory_engine.go`, `verifier_rule.go`, `smt_encode.go`)**:
  - Some looser rules could be reported as unchanged. `alang memory evolve`, `alang cas commit` and `check --z3` now read a rule the way `alang run` does, for dates outside 2000–2099, text outside ASCII, names used again in a `let`, `forall_vec` or `exists_vec`, lists inside lists, and `scale_mul` when the two versions have different numbers of decimals. Compare rules again if you accepted a change to one of these with 2.4.2 or earlier.
  - Count an input as refused when a calculation in the rule fails, such as an integer overflow, an index out of range or an invalid `opinion`. The interpreter refuses it too.
  - Check a `promote_*` gate in `ensures` with the output it names, not with an input of the same name. A gate that depends on the loop variable of `forall_vec` or `exists_vec` was accepted as proven and is now refused with `E_UNPROVEN_PROMOTION_GATE`; index and overflow checks of that kind are left to the runtime check with a warning.
  - Keep two `consensus` results apart when they depend on a `let` or on the loop variable of a long vector. `check --z3` treated them as one value and could prove them equal.
  - Leave `expected_prob` to the runtime check when the base rate of the opinion is not a constant. `check --z3` could use a wrong base rate or crash.
  - Compare versions with very wide integer ranges, more than half of int64, without running forever.
  - Finish the comparison of more large tables, such as a limit on a rounded amount in 32 rows of 8 values, which stopped with `z3 evolution check inconclusive`. The solver limit is still 500,000 steps. Harder tables can still stop that way, and the change is then refused.
  - Estimate `domain_survival_ratio` for tables in seconds. The estimate could take far longer than the comparison itself, for example 40 seconds for 4 rows of 8 values. A value that Z3 cannot decide no longer counts as refused, which could make the ratio wrong.
  - Leave list items outside their declared range out of `domain_survival_ratio`.
  - Compare versions with different numbers of decimals when a rule reads the number from a list item, a long list or a record chosen with `if`, or multiplies it with `mul_bounded`. A tighter or unchanged rule could be reported as looser. A wider range with fewer decimals could be reported as tighter when it was in a list of more than 32 items that each hold another such list.
  - For an input with more decimals than the old version allows, read the old rule with the larger number of decimals of the two versions. The extra decimals alone are no change, and a higher limit is looser. A rule that rounds with `scale_mul` can still become tighter or looser, because it now rounds to more decimals.
  - Stop with an error when an expression cannot be translated for Z3, instead of comparing something else. `memory` reports `E_MEMORY_SMT_UNSUPPORTED` with the reason, for example nesting deeper than 256 levels or characters above U+2FFFF; `rule` and `transform` leave the condition to the runtime check and no longer list it as proven.
  - List `all_requires_satisfiable` and `no_dead_requires` only when Z3 checked every `require`, and `output_within_bounds:<field>` only when it checked every branch that sets the field.
  - Use the same date range everywhere: 0001-01-01 to 9999-12-31. Date limits outside 2000–2099 no longer cause `W_TAUTOLOGY` or `W_OVERCONSTRAINED_COLLAPSE`, and `a2a solve` without a limit on a date can now answer with a date before 2000 or after 2099. Examples in generated `SKILL.md` files may show different dates.
  - A spec that only held for dates in 2000–2099 now fails `check --z3` and `build --z3`, for example with `E_OUTPUT_OUT_OF_RANGE` when `date_diff` goes to an output of `(int -36524 36524)`. Such inputs were already accepted and failed when the rule ran. Limit the dates with a `require`, or widen the output.
- **TypeScript Engine (`src/verifier_rule.ts`, `src/checker.ts`)**:
  - Apply the same date range and text encoding.
- **`trim`, `upper` & `lower` Match the Built-in VM (`go/internal/alang/case_table.go`, `emitter_ts.go`, `emitter_py.go`, `emitter_rust.go`, `src/case_table.ts`)**:
  - Generated TypeScript, skill guard, and Python code now trims exactly the Unicode `White_Space` characters, and TypeScript, skill guard, Python, and Rust code maps case one character to one character like the VM (`ß` stays `ß`, `İ` becomes `i`, a final `Σ` becomes `σ`). Previously each language used its own rules and its own Unicode version. The case table (about 1.5 KB per direction) is emitted only when a spec uses `upper` or `lower`.
- **WASM Wrapper Decimals (`go/internal/alang/wasm_emitter.go`)**:
  - `.wasm.mjs` rejects decimals with more places than declared instead of rounding them, so `5.004` no longer passes a limit of `5.00`. Floating-point noise such as `0.1 + 0.2` is still accepted. Decimal strings follow the VM: `"5.000"` is accepted at scale 2, while surrounding spaces and values beyond 64 bits are rejected.
- **WASM Wrapper Dates (`go/internal/alang/wasm_emitter.go`)**:
  - `.wasm.mjs` counts days from 2000-01-01 like the `.wasm` module itself. It counted from 1970-01-01, so a rule that compares an input date with a fixed date could give the wrong answer, and dates after 2069 were refused. Rebuild WASM output made with 2.4.2 or earlier, and check decisions that were made with it.
  - Day integers keep the module's meaning, now stated in the generated `.d.ts`. Dates with surrounding spaces are rejected.
  - The `.wasm` module and its wrapper now accept dates from 0001-01-01 to 9999-12-31 like the VM. The module used to reject everything outside 2000 to 2099.
- **WASM Rejects Evidence Counted Twice (`go/internal/alang/wasm_emitter.go`)**:
  - `consensus` of two opinions that share a source now fails in WebAssembly like in the VM. `.wasm.mjs` passes each input's `ancestry` to the module through a new export, `alang_set_ancestry(slot, mask)`, which only modules that use `consensus` have. Existing exports keep their names and parameters.
  - Programs that call the `.wasm` exports directly get the same results as before until they call `alang_set_ancestry` ahead of each call. Outputs still do not carry `ancestry`.
- **Every Backend Is Compiled, Run & Compared (`go/internal/alang/backend_parity_test.go`)**:
  - Add a test that generates the same random inputs for every rule, memory, and transform in the repository plus a corpus covering all types and operators, runs them through ALIR/ALBC, TypeScript, the skill guard, WebAssembly, Python, Go, and Rust, and compares each result with the built-in VM. In CI a missing toolchain fails the test instead of skipping it.
  - Run the inputs on which backends used to differ, and every Unicode character through `trim`, `upper`, and `lower`, in `TestBackendsMatchVMOnEdgeInputs`.
- **ALIR Is Read Exactly or Rejected (`go/internal/alang/alir.go`)**:
  - Reject every `.alir` line the parser cannot read in full with `E_SYNTAX` and its line number. Skipped or repeated node numbers, forward or missing references, misspelled keywords (`REQUIRE`), extra or missing operands (`add @0 @1 @2`), malformed `int` / `bool` literals, unknown rounding modes and gate principals, and missing `ENDUNIT` / `ENDFLOW` / `ENDPROTO` were previously ignored or replaced by a default, so a rule could change or disappear and still pass `--z3 --strict`.
  - Files written by `alang` are unaffected. Hand-written files that relied on the old behaviour now fail to compile.
- **Hard Arithmetic Proofs Are Retried One Question at a Time (`go/internal/alang/verifier_rule.go`)**:
  - When the batched Z3 script returns `unknown` or times out, ask each unanswered question on its own, with the same `rlimit`. Correct specs with several `scale_mul` steps no longer fail with `E_Z3_UNKNOWN` / `E_Z3_ERROR`; questions that stay unanswered are still rejected.
- **Examples You Can Save and Check (`go/internal/alang/guide.go`, `go/cmd/alang/main.go`)**:
  - `alang example <topic>` starts with an A-Lang comment (`;`) instead of `#`, so the saved output passes `alang check`. This covers `rule`, `memory`, `transform`, `flow`, `protocol`, and `world`.
  - Add `alang example <topic> --out <file>`, which writes UTF-8. In Windows PowerShell, `>` can write UTF-16, which `alang` cannot read.
- **Certificates Verify Again (`go/internal/alang/farkas_checker.go`, `go/internal/alang/proof_cert.go`)**:
  - Since 2.4.0, `alang cert verify` rejected the certificate of a `transform` that uses the same `scale_mul` expression more than once, including `examples/omega_v2_fleet.alang`. The proof treated each use as a separate rounded value. It now adds that equal expressions are equal. Verification is as strict as before. Issue these certificates again. Other certificates from earlier releases still verify, except where the proof uses the date range, as for a `date` output, or where a listed property cannot be proven again (see the next entry): issue those again too.
  - `alang cert issue` and `alang_cert` check every certificate before they return it. A property that Z3 proved but the certificate cannot prove without Z3 is left out and listed under `not_certified`.
- **Certificates Cannot Claim What Is Not Proven (`go/internal/alang/farkas_checker.go`, `go/internal/alang/proof_cert.go`)**:
  - `alang cert verify` accepted every listed property that it could not write as a linear proof: a postcondition that compares an `enum`, the range of an output computed with `if`, `index_in_bounds`, even a name that does not exist. A wrong or forged certificate could pass, also with `--strict-complete`. Every property in `proven_properties` is now proven again from the specification, and the certificate is refused with `E_INVALID_FARKAS_PROOF` if that fails. Verify certificates again if you accepted them from someone else with 2.4.2 or earlier.
  - `no_dead_requires` now needs, for each `require`, a counterexample that breaks only that one. A certificate of a `protocol` or `world` must list exactly the properties that the specification gives.
  - The verifier can now prove `index_in_bounds`, the range of a number computed with `if`, `let`, `min`, `max` or a product, and a `promote_verified` gate whose condition is part of a `require`. What it still cannot prove is left out of new certificates and listed under `not_certified`: for example, a postcondition on a text, `enum` or `bool` value or on an output computed with `if`, and a range that depends on how two values are related, such as a price minus a discount computed from that price.
  - `--strict-complete` refuses a unit when one of its obligations cannot be proven again, claimed or not. It used to skip the obligations it could not write as a linear proof. This includes integer overflow in `scale_mul` and `mul_bounded`, and a `require` that is never the only one to refuse an input. Output ranges that Z3 leaves to the runtime check do not count, as in `check --z3 --strict`.
- **README Commands (`README.md`, `docs/translations/README.zh-TW.md`, `AI_GUIDE.md`)**:
  - Drop `--strict` from the WASM build of `omega_v2_fleet.alang`: WASM holds numeric units only, and strict mode refuses a partial export.
  - The `alang a2a partial-eval` command named a unit that does not exist. It now uses `procurement_invariants`.
  - New test `readme_commands_test.go` runs the documented commands that use files in `examples/`.

## 2.4.2 (Rust String, Enum & Date Equality Fix)
- **Rust String Equality Fix (`go/internal/alang/emitter_rust.go`)**:
  - Emit `==` instead of the A-Lang operator `=` when comparing `str`, `enum`, or `date` values, so `--target rust` output no longer fails to compile with `E0308: mismatched types`. Backed by `rust_string_equality_test.go`, which compiles and runs the generated code with `rustc`.

## 2.4.1 (Strict CLI Flag Validation, Proof Property Deduplication & PowerShell 5.1 Installer Fix)
- **Strict CLI Flag Validation & Typo Suggestions (`go/cmd/alang/main.go`, `go/internal/alang/guide.go`, `ce260fd`)**:
  - Replace silent unknown-flag skipping on `check`, `build`, `smt`, `mermaid`, `explain`, and `mcp` with per-command flag whitelists (`parseStrictArgs`), rejecting misspelled/unsupported flags (e.g. `--go-package` instead of `--go-pkg`), boolean flags given `=value`, missing flag values, and unexpected extra positional arguments with exit code `2` and structured JSON (`unknown_flag`, `flag_takes_no_value`, `missing_flag_value`, `unexpected_arguments`).
  - Add Levenshtein + prefix-aware `did_you_mean` suggestions (e.g. `--go-package` -> `--go-pkg`, `--allow-roots` -> `--allow-root`) and `allowed_flags` in CLI error responses so mistyped flags never silently fall back to defaults such as `package alangspec`.
  - Document `--rust-serde` in `alang build --help` (`guide.go`).
- **Deduplicated & Branch-Complete `proven_properties` (`go/internal/alang/verifier_rule.go`, `ce260fd`)**:
  - Aggregate multi-branch `(if ...)` emit range checks per output field before emitting `output_within_bounds:<field>` so nested conditional emits no longer produce duplicate entries in `proofs[].proven_properties`, and partial failures or sibling `runtime_enforced:emit:<field>` branches never falsely claim a field as proven.
  - Apply the same deduplication and branch-completeness guard to `postcondition_proven:<code>`, `epistemic_promotion_proven:<kind>`, and `index_in_bounds`, backed by new regression suite `v240_fixes_test.go`.
- **Windows PowerShell 5.1 Installer Fix (`scripts/install.ps1`, `b3b4deb`)**:
  - Pass `[NullString]::Value` instead of `$null` to `[System.IO.File]::Replace(...)` so Windows PowerShell 5.1 no longer coerces `null` to `""` and throws `The path is not of a legal form.` on re-installs.
  - Safely replace an active in-use `alang.exe` (e.g., running MCP server process) via same-directory NTFS rename fallback and best-effort cleanup of stale `alang.exe.old.*` files.

## 2.4.0 (Rust 2021 Emitter, Phase A/B Security Hardening & Phase C Ergonomics, Array Theory & Keyring)
- **Zero-Dependency Rust 2021 Target (`--target rust`, `--rust-serde`, `.into_result()`, `emitter_rust.go`, `pipeline.go`, `main.go`, `mcp.go`)**:
  - Add pure-`std` Rust 2021 code generator (`EmitRust` / `EmitRustWithOptions`) emitting zero-crate `.rs` modules for `rule`, `memory`, `transform`, `flow`, `record` (named & hoisted anonymous), `vec`, `date`, `enum`, and Jøsang `opinion` / `consensus`, with native `i128` Euclidean fixed-point `alang_scale_mul`, echo-chamber guard (`E_EPISTEMIC_ECHO_CHAMBER`), keyword escaping (`r#...`), and deterministic output ordering.
  - Add `--rust-serde` (and MCP `rust_serde`) attaching `#[derive(::serde::Serialize, ::serde::Deserialize)]`, `#[serde(rename = "...")]` for escaped fields, and `#[serde(default)]` on `AlangOpinion.ancestry`.
  - Add idiomatic `.into_result()` on `RuleResult`, `<Transform>Result`, and `<Flow>StepResult` for ergonomic `?`-operator error propagation.
- **Language Expressiveness Across All 8 Backends (`Phase C1`, `b6dedaf`)**:
  - Add `(let ((x e1) ...) body)` local bindings with lexical scoping, variadic addition `(+ a b c ...)`, and safe bounded multiplication `(mul_bounded a b)` with full static range proofs and parity across Z3, VM, ALIR/ALBC, TypeScript, Python 3.12, Go, Rust, and WebAssembly.
- **Large Vector Z3 Array Theory Proofs & Namespaced Imports (`Phase C2`, `1221c06`)**:
  - Extend Z3 rule and memory evolution verifiers to encode large vectors (`len > 32`, up to `1024`) with Z3 Array Theory (`select` + quantified `forall`/`exists`) so bounds checks, record/opinion elements, counterexample VM replay, and memory evolution are formally proved rather than downgraded.
  - Add namespaced module imports `(import "path.alang" [(sha256 "...")] (as alias))` isolating conflicting symbols across modules with cross-backend identifier sanitization (`a.item_ok` -> `a__item_ok`) and `E_IMPORT_SYMBOL_NOT_FOUND` diagnostics.
- **WASM Companion Artifacts, Multi-Target `--emit-tests` & Go Typed Flow Inputs (`Phase C3`, `a0c9ed8`)**:
  - Emit sibling `.abi.json`, `.d.ts`, and zero-dependency `.wasm.mjs` runtime wrappers alongside every `.wasm` build (CLI & MCP), handling BigInt `i64` flattening, fixed-point decimal scaling, ISO dates, nested records, and 4-component `opinion` reconstruction.
  - Extend `--emit-tests` / `--emit-tests-dir` and MCP `emit_tests` / `out_tests` beyond TypeScript to Python (`unittest`), Go (`go test`), and Rust (`rustc --test`).
  - Add compile-time strongly typed Go Flow APIs (`<Flow>RuleInput` sealed interface, `<Flow>RuleInputs` struct, `Step<Flow>Typed`, `Step<Flow>TypedWithPrincipal`, `Step<Flow>Map`) while keeping `Step<Flow>(..., map[string]any)` backwards-compatible.
- **CAS-Bound Bus Sessions & MCP `key_ref` Keyring (`Phase C4`, `c73b102`)**:
  - Add `alang bus open --bind-cas-memory[=u1,u2]` (and MCP `bind_cas_memory` / `bind_cas_units`) to verify and bind committed `.alang-cas` memories (SHA-256 + ALBC) into MPST negotiation sessions with fail-closed tamper checks (`E_CAS_SOURCE_TAMPERED`) on local bus reload.
  - Add MCP zero-leak Ed25519 keyring (`alang mcp --keyring <file.json>` / `ALANG_MCP_KEYRING`, `key_ref`, `role_key_refs`, `list_keys`, `delete_key`) across `alang_a2a`, `alang_cert`, `alang_cas`, and `alang_bus`, eliminating raw private keys from LLM tool context (`E_AMBIGUOUS_KEY_SOURCE` on mixed key sources).
- **Phase A (`910f5ab`) & Phase B (`1ba6c73`) Comprehensive Security & Reliability Hardening (R1–R21)**:
  - Resolve 84 security findings and 25 field defects across parser, SMT encoding (`os.OpenRoot`, fail-closed Z3, SMT namespace hygiene), crypto/CAS/Farkas (`trust` rotation, sound Farkas verification, read-only CAS queries, CJK & audience doc auditing), emitters (ULP decimals, V8 parity, checked int64, safe `at`, principal-bound gates), and CLI/MCP/LSP surfaces (multi-root isolation, strict Go binary delegation from `src/cli.ts`, authoritative `alang_run` sessions, `bus join` PoP, strict cert schema).

## 2.3.1 (Parser/Emitter, Import Confinement, Proof Cert & Daemon Auth Hardening)
- **Security Hardening (`main.go`, `alir.go`, `cas_store.go`, `checker.go`, `daemon.go`, `emitter_*.go`, `farkas_checker.go`, `imports.go`, `mcp.go`, `memory_engine.go`, `proof_cert.go`, `verifier_rule.go`, `world_engine.go`)**:
  - Harden parser/emitter comment escaping across Go, Python, TypeScript, Skill, and stub emitters to prevent code/comment injection.
  - Enforce strict `(import ...)` path confinement (`E_IMPORT_NOT_FOUND`), stricter Z3 verification guards, proof certificate integrity checks, and Farkas/memory evolution enforcement (`E_CAPABILITY_TOKEN_REQUIRED`, `E_MEMORY_ILLEGAL_RELAXATION`, `E_MEMORY_ILLEGAL_DELETION`, `E_MEMORY_SELF_UNSAT`).
  - Add optional HTTP daemon bearer / header authentication (`ALANG_DAEMON_TOKEN`, `Authorization`, `X-Alang-Token`, `E_UNAUTHORIZED`) and comprehensive security hardening regression suite (`security_hardening_test.go`).
- **Docs & Packaging**:
  - Add "Where A-Lang Ω fits" architecture comparison and State-Loop ecosystem links in `README.md` / `docs/translations/README.zh-TW.md`, and synchronize CLI/README/`AI_GUIDE.md` version markers to `v2.3.1`.

## 2.3.0 (Security Hardening, Cross-Boundary AncestryMask & World/Protocol Certs)
- **AL2A Bus & Farkas Security Hardening (`daemon.go`, `farkas_checker.go`, `cas_store.go`, `world_engine.go`)**:
  - Enforce Payload-wins merge when both signed AL2A `payload` and `rule_inputs` are supplied, preventing payload/rule bait-and-switch (V3).
  - Enforce conditional `performative` parity on reserved A2A speech-act step names (`E_INVALID_PERFORMATIVE`) and atomic `max_turns` budget deduction/blocking (`E_PROTOCOL_BUDGET_EXCEEDED`) (V6, V7).
  - Bind `VerifyFarkasProof` to step-derived linear constraint whitelists (`validateFarkasProofContext`, `ValidateFarkasConstraintsAgainstStep`) to block unrelated or fabricated constraints (V9, V9b).
  - Enforce CAS/evolution anti-renaming and anti-deletion guards for `memory` and `world` redlines (`E_MEMORY_ILLEGAL_DELETION`, `E_WORLD_FORBID_DROPPED`, `E_WORLD_DEADLINE_POSTPONED`).
- **Cross-Boundary `AncestryMask` & `world` Audit Normalization (`alir_vm.go`, `vm.go`, `a2a.go`, `world_engine.go`, `proof_cert.go`)**:
  - Propagate and auto-assign disjoint `OpinionVal.Ancestry` bitmasks across VM transforms and AL2A `header[92:100]` (`AncestryMask`) so cross-transform/cross-step Sybil fusion triggers `E_EPISTEMIC_ECHO_CHAMBER` (V8 / P3-2).
  - Add zero-LLM deterministic fullwidth, thousand-separator, and Chinese numeral normalization (`normalizeAuditDocText`) in `AuditDocAgainstWorld`, plus Ed25519 structural proof certificates (`IssueAllProofCertificates` / `VerifyProofCertificate`) for `protocol` and `world` units (V11 / P3-3).
- **Syntax & Diagnostic Polish (`parser.go`, `checker.go`, `guide.go`, `wasm_emitter.go`)**:
  - Add symmetric `in`/`out`/`assert`/`ensure` aliases on `transform` and clearer `fix_hint` diagnostics for dot access, `decimal` casts, `scale_mul`, and `flow` clauses.

## 2.2.3 (MCP tool selection and side effects)
- Clarify when to use each of the 13 MCP tools, how to combine inputs, and what to expect on success or failure. Document file overwrites, persistent state, and handling of sensitive inputs.
- Refine 18 parameter descriptions without changing the call interface or execution behavior.

## 2.2.2 (English MCP tool descriptions)
- All 13 tools and 123 input parameters now have English descriptions in `tools/list`. Tool names, input types, required fields, and defaults are unchanged.

## 2.2.1 (Default A2A Secret Redaction, HTTP/MCP Glue-Code Stub Emitters & Trilogy Evaluation)
- **安全強化：`partial-eval` 與 `bus send` 預設淨空私密 `known` 並阻斷 `world_hash` 離線反推（`a2a.go`、`main.go`、`mcp.go`）**：
  - `PartialEvalResidual` 預設清空輸出封包外殼中的 `known`（`{}`），並以淨空後的 `outKnown` 計算 `world_hash`，從源頭杜絕私密底價（如 `secret_cost_cents`）隨殘差封包外洩或被小範圍雜湊字典反推。
  - 新增 `PartialEvalOptions` / `PartialEvalResidualWithOptions`、`--redact-known` / `--keep-known` CLI 旗標，以及 MCP `alang_a2a` / `alang_bus` 的 `redact_known` / `keep_known` 參數（採 fail-closed：`redact_known: true` 優先）。
  - 新增 `SanitizeResidualKnownAny` 作為 `alang bus send` 與 MCP `alang_bus(op:"send")` 的縱深防禦，封裝與簽署 `_al2a_bundle` 前自動清除殘差封包內未淨空的 `known`。
- **速度強化：`alang build` 一鍵產出零依賴 HTTP 與 MCP 膠水層 Stub（`emitter_stubs.go`、`emitter_go.go`、`pipeline.go`、`main.go`、`cli.ts`、`mcp.go`）**：
  - 新增 `--emit-http-stub` / `--emit-http-stub-dir` 與 `--emit-mcp-stub` / `--emit-mcp-stub-dir`（及 MCP `alang_build` 對應參數），支援 `--target ts`、`--target py` 與 `--target go`。
  - **HTTP Stub**：自動串接所有 `rule`、`memory`、`transform`、`flow` 與 `GET /manifest`，內建 `flow` 工作階段狀態與 `GatePrincipals` 主體閘門防偽把關（未授權回 `403 principal_forbidden`），並附 Starlette 路由、FastAPI Router、Web Fetch Handler、Node `node:http` Listener 與 Go `net/http` `ServeMux` 轉接器；`emitter_go.go` 同步補齊 `snake_case` JSON struct tags，且 Go Stub 所有符號加上模組前綴以支援多檔同套件零衝突編譯。
  - **MCP Stub**：自動將 `.alang` 精確型別範圍投影為標準 JSON Schema `inputSchema`，產出零外部依賴的 `call_mcp_tool` 派發器與 JSON-RPC 2.0 Stdio Server。
  - `src/cli.ts` 針對含 `--emit-http-stub*` / `--emit-mcp-stub*` / `--go-pkg` 旗標的建置自動委派純 Go 核心引擎。
- **三部曲實證評測套件與品牌視覺資產（`docs/benchmarks/`、`docs/assets/`、`site/favicon.svg`）**：
  - 收錄完整 3 部曲評測總報告 [docs/benchmarks/ALANG_MASTER_EVALUATION_REPORT.md](docs/benchmarks/ALANG_MASTER_EVALUATION_REPORT.md)、6 情境形式化極限測試、真實專案建置期與營運期雙賽道實測腳本、遙測數據與 13 張 SVG 圖表，並更新雙語 README 管線圖與站點圖示。

## 2.2.0 (Three-Brain Memory Recall, Serverless Local Bus & Global MCP Wiring)
- **免 Server 本地零信任匯流排（Serverless Local Bus）與崩潰復原會話持久化（`daemon.go`、`capability.go`、`main.go`、`mcp.go`）**：
  - 所有 MPST 會話與 FencingToken 狀態於 `open` / `join` / `step` 時原子落盤至 `<store>/bus/sessions/<session_id>.json`；`NewOmegaDaemon` 啟動時自動依不可變收件匣重放重建狀態機堆疊，使 `alang serve` 支援崩潰復原。
  - 新增 `ExecuteLocalBus`：透過跨進程目錄鎖（`<store>/bus/.lock` + 逾期鎖自動回收）與無鎖檔案異動監聽長輪詢，讓 `alang bus` CLI 與 MCP `alang_bus` 省略 `--server` / `server` 時自動改走本地原子匯流排（預設 `--store .alang-cas`），`/swarm` 多代理協作免開背景 Daemon、零殘留進程。
- **左腦結晶記憶毫秒級喚醒摘要（`CASStore.Status`、`alang cas status`、`alang_cas{op:"status"}`）**：
  - 單次呼叫即驗證 RFC-6962 Merkle 日誌完整性並輸出所有作用中 `memory` 之 Epoch、不變量、來源 `note` 與最新模組單元清單，解決 1-on-1 長對話壓縮（`/compact`）後的記憶斷層。
- **GUI / MCP 環境 Z3 執行檔自動探測（`ResolveZ3Executable`）**：
  - 依序探測 `ALANG_Z3_PATH`、`PATH`、`alang` 執行檔同目錄與 `~/.local/bin/z3(.exe)`，確保由 Antigravity / Claude Desktop 等精簡 `PATH` GUI 宿主啟動 `alang mcp` 時穩定載入 Z3。
- **四腦區認知技能（`skills/alang-memory/SKILL.md`）與一鍵全域 MCP 安裝（`scripts/install.ps1` / `install.sh`）**：
  - 安裝腳本自動同步 `alang` 與 `alang-memory` 雙技能，並以無 BOM UTF-8 冪等寫入 `~/.gemini/config/mcp_config.json` 註冊 `alang mcp`。
  - 依真實認知神經科學正名為「四腦區認知架構（新皮質 `.md` ／ 海馬迴知識圖譜 ／ 前額葉＋前扣帶迴 `Z3` 驗證閘門 ／ 小腦＋基底核 `.alang-cas` 與原生 VM 結晶反射）」，並於本倉落實 [specs/alang_cognitive_architecture.alang](specs/alang_cognitive_architecture.alang)、`.alang-cas/` 多輪結晶帳本與 [docs/COGNITIVE_MEMORY.md](docs/COGNITIVE_MEMORY.md) 實機 Dogfooding。

## 2.1.0 (Zero-Trust A2A Bus)
- **零信任多 Agent 協商匯流排強化（6 大 Daemon 安全與信箱修補，`a2a.go`、`daemon.go`）**：
  - **1. 角色 Ed25519 公鑰釘選（`POST /v1/a2a/session/join` & `open` `role_pub_keys`）**：每個 MPST 角色在會話內僅能綁定單一 32-byte Ed25519 公鑰（同鑰重連冪等），嚴格攔截跨角色冒充（`E_PROTOCOL_ROLE_IMPERSONATION`）、搶註角色（`E_ROLE_ALREADY_BOUND`）與重複公鑰（`E_KEY_ALREADY_BOUND`）。
  - **2. 協定雜湊釘選與角色獨立單調 Fencing Token**：新增 `ComputeProtocolHash`，強制將 128-byte `"AL2A"` 信封標頭之 `ProtocolHash` 綁定至會話協定（防跨會話重放 `E_PROTOCOL_HASH_MISMATCH`），並以 `session_id:role` 隔離各角色獨立 Fencing Token 序列，且從已簽章 `_al2a_bundle` 擷取權威負載覆寫未簽章欄位。
  - **3. 型別化負載線材驗證（`ValidatePayloadValue`）**：針對協定步驟宣告之 `ResolvedPayload` 遞迴檢核 `int` / `decimal` / `str` / `bool` / `date` / `enum` / `record` / `vec` / `opinion` 值域與結構，違規回傳 HTTP 422 `E_PROTOCOL_PAYLOAD_INVALID` 且不汙染會話狀態。
  - **4. 強制 `requires_rule` / `requires_memory` 與五種協商語用原語**：支援並驗證 `PROPOSE`、`ASK_RESIDUAL`、`REFUTE_FARKAS`、`ACCEPT_WITNESS`、`COMMIT_RECEIPT`（`E_INVALID_PERFORMATIVE`）；在嚴格簽章模式下禁止略過步驟必檢規則／記憶（`E_PROTOCOL_RULE_MISSING` / `E_PROTOCOL_RULE_VIOLATED`），並支援以 `base_dir` 載入跨檔 `import` 協定規格。
  - **5. 即時 Farkas 引理代數證明檢核**：若步驟附帶 `farkas_proof`，Daemon 於推進狀態前即以零 Z3 `VerifyFarkasProof` 獨立重驗，篡改證明立即拒絕（HTTP 422 `E_INVALID_FARKAS_PROOF`）。
  - **6. 長輪詢角色收件匣與 RFC-6962 Merkle 對話稽核**：新增 `GET /v1/a2a/session/inbox`（支援 `role`、`since_seq` 與最高 30s 長輪詢即時喚醒）與 `GET /v1/a2a/session/transcript`（輸出全回合線材雜湊、位元組計數與 RFC-6962 `transcript_merkle_root`）。
- **新增 `alang bus` CLI 子命令（`go/cmd/alang/main.go`）**：
  - 提供 `alang bus open|join|send|inbox|transcript --server <url>`，支援 `--role-key role=hex`、`--key-file <json>`（相容 `alang a2a keygen` 輸出）、`@file` 負載載入與自動 Ed25519 `_al2a_bundle` AL2A 二進位封包簽章。
- **擴充 `alang mcp` 至完整 13 支工具（`go/internal/alang/mcp.go`）**：
  - 新增第 13 支工具 `alang_bus`（支援 `open` / `join` / `send` / `inbox` / `transcript` 與自動 AL2A 簽章封包），並同步升級 CLI、MCP Server 與操作指南至 `2.1.0`。
- **3-Agent 零信任現場試煉架構（Live 3-Agent Trial Architecture）**：
  - 支援三方獨立角色（如採購方、供應方與審計／法務仲裁方）各自持有獨立 Ed25519 金鑰，透過 `alang serve` + `alang bus` / `alang_bus` 進行有界多輪協商、符號殘差交換、Farkas 證明反駁與 RFC-6962 對話 Merkle 根獨立稽核。

## 2.0.0 (A-Lang Ω)
- **支柱一：模組化 DAG 匯入（`imports.go`）**：
  - 新增頂層 `(import "<path>" [(sha256 "<64hex>")])` 語法與遞迴解析器 `ResolveImports`，支援 `.alang`/`.alir` 跨檔匯入共用型別、規則、轉換與記憶。
  - 強制有向無環圖（DAG）循環偵測（`E_IMPORT_CYCLE`）、SHA-256 內容雜湊釘選防篡改（`E_IMPORT_HASH_MISMATCH`）與菱形匯入去重，維持各單元嚴格局部隔離。
- **支柱二：有界向量量詞與越界證明**：
  - 新增 `(vec_lit ...)`、`(at vec idx)`、`(vec_sum vec)`、`(vec_map_sum vec field)`、`(forall_vec x vec pred)` 與 `(exists_vec x vec pred)`。
  - Z3 驗證器以有限展開編碼進 QF_LIA，靜態證明 `at` 索引恆在 `[0, len(vec))` 範圍內（`index_in_bounds`），並於 VM、TypeScript、Python 3.12 與 Go 達成一致執行語意。
- **支柱三：零依賴純數值 WebAssembly 編譯器（`wasm_emitter.go`、`--target wasm`）**：
  - 直接編譯純數值／標量單元為合法 W3C WebAssembly MVP（`.wasm`）二進位，內建 128-bit 歐幾里得除法與銀行家捨入 `$scale_mul`，匯出 `check_*`、`transform_*__ok` 與 `transform_*__*` 標量 ABI。
- **支柱四：零 Z3 信任證明憑證與 Farkas 引理對偶證明（`farkas_checker.go`、`proof_cert.go`、`alang cert`）**：
  - 以精確 `big.Rat` Phase-I 單形法（Bland 反循環規則）萃取最小正整數 Farkas 對偶乘子（$\lambda \ge 0, \lambda^T A = 0, \lambda^T b < 0$），驗收端僅以 `math/big` 即可獨立驗證（`E_INVALID_FARKAS_PROOF`），完全零 Z3 信任。
  - 新增 `alang cert issue|verify` CLI 與 `alang_cert` MCP 工具，結合 ALIR 雜湊、Ed25519 數位簽章、Farkas 對偶證明與 VM 正反例回放。
- **支柱五：平面暫存器位元組碼 VM 與常駐 Z3 求解器池（`alir_vm.go`、`solver_pool.go`）**：
  - 實作非裝箱平面暫存器 SSA 位元組碼執行引擎與常駐 Z3 進程池，加速重複驗證與零 LLM 執行。
- **支柱六：受約束解碼文法、型別堆疊前綴自動機與原生 LSP（`constrained_decoder.go`、`lsp.go`）**：
  - 新增 `alang grammar [--format gbnf|lark|json_schema] [--spec <file>]` 與 `alang_grammar` MCP 工具，輸出 llama.cpp GBNF、vLLM/Outlines Lark CFG 或 JSON Schema，支援依規格特化已宣告變數與型別。
  - 新增 `alang complete --prefix <alir_or_@file>` 與 `alang_complete` MCP 工具，由有狀態型別堆疊前綴自動機回傳嚴格型別過濾的 `allowed_tokens`。
  - 新增原生 JSON-RPC 2.0 語言伺服器 `alang lsp`（即時 Z3 診斷發布、型別／認知安全格／溯源 Hover 與前綴自動機自動補全）。
- **支柱七：持久化 CAS Merkle-DAG 透明稽核儲存庫與高併發常駐 Daemon（`cas_store.go`、`daemon.go`）**：
  - 新增 `alang cas commit|audit|verify-proof` 與 `alang_cas` MCP 工具，提供內容定址不可變儲存庫、結晶記憶演化把關與 RFC-6962 Certificate Transparency Merkle 透明稽核日誌（含 Inclusion 與 Consistency 證明）。
  - 新增 `alang serve --addr <addr> --store <dir>`，提供高併發 HTTP + 二進位 AL2A 與即時 MPST 多方會話協調常駐引擎。
- **12 支 MCP 工具、Node CLI 無縫委派與 v2.0 旗艦規格**：
  - `alang mcp` 升級至 `2.0.0`，工具擴充至完整 **12 支**（新增 `alang_grammar`、`alang_complete`、`alang_cert`、`alang_cas`，並擴充 `alang_build` 支援 `target: "wasm"`）。
  - `src/cli.ts` 維持 100% 舊版純 TS 相容性，並針對 v2 子命令、目標與語法自動委派至純 Go 執行檔。
  - 新增跨檔旗艦範例 [examples/omega_shared_types.alang](examples/omega_shared_types.alang) 與 [examples/omega_v2_fleet.alang](examples/omega_v2_fleet.alang)，並全面更新 [AI_GUIDE.md](AI_GUIDE.md)、[skills/alang/SKILL.md](skills/alang/SKILL.md)、[README.md](README.md) 與 [docs/translations/README.zh-TW.md](docs/translations/README.zh-TW.md)。

## 1.0.0 (A-Lang Ω)
- **三態同構編譯架構（Tri-Modal Isomorphism）**：
  - 實作 `.alang`（人類審閱 S-Expression）↔ `.alir`（零括號、固定元數線性拓撲 SSA DAG，具備 Hash-Consing 與交換律 AC-Canonicalization）↔ `.albc`（44-byte `"ALBC"` 標頭 ＋ SHA-256 校驗 ＋ 16-byte 定寬節點二進位格式，任何 1-bit 篡改即報 `E_ALBC_INTEGRITY_MISMATCH`）無損雙向轉換。
  - 新增 `alang ir <file> [--to alir|alang|albc] [--out <file>] [--stats]` 與 `--target alir|albc`，量化回報詞元精簡率、括號堆疊深度與正規化 SHA-256 雜湊。
- **五階認知安全格與主觀邏輯（Epistemic Security Lattice & Subjective Logic）**：
  - 新增五階安全格 `axiom < verified < grounded < claim < untrusted`，靜態追蹤污點傳播（`E_EPISTEMIC_TAINT_VIOLATION`）。
  - 新增 Jøsang 主觀邏輯 `opinion` 型別 `(b, d, u, a)`（定點 ppm，強制單純形公理 `E_OPINION_SIMPLEX`）與 `belief`、`disbelief`、`uncertainty`、`expected_prob`、`decay`、`consensus`（靜態＋執行期防女巫回音室 `E_EPISTEMIC_ECHO_CHAMBER`）。
  - 新增 `promote_quorum` 與 `promote_verified` 晉升原語，由 Z3 證明前置 `(require ...)` 足夠保證晉升門檻（否則報 `E_UNPROVEN_PROMOTION_GATE`）。
- **結構型別、128-bit 精準定點算術與後置條件證明**：
  - 新增 `(record ...)`（`get`、`record_lit`）與有界 `(vec ElemT min max)`（`len` 支援）。
  - 新增 128-bit 精準縮放 `(scale_mul val num denom round_floor|round_ceil|round_half_even)`，強制編譯期常數有理因子以維持 QF_LIA 可判定性（`E_NONLINEAR_ARITH_FORBIDDEN`），於 Z3、原生 VM、TypeScript BigInt、Python `divmod` 與 Go `math/big` 保持 100% 位元一致。
  - `transform` 新增 `(ensures <bool> "code")` 後置條件，由 Z3 證明於所有合法輸入下恆成立（否則報 `E_POSTCONDITION_VIOLATED` 並附反例）。
- **結晶記憶帳本 `(memory ...)` 與 4 態 Z3 演化引擎**：
  - 新增 `(memory ...)` 頂層原語（含 `epoch`、`parent_hash`、`evolution tighten|relax|invariant` 與 `(note ...)` / `(author ...)` 溯源），支援於 `flow` 與 `protocol` 中以 `require_memory` / `requires_memory` / `clears_memories` 綁定。
  - 新增 `alang memory evolve`（4 態 Z3 演化：`SELF_UNSAT`、`EQUIVALENT_NOOP`、`STRICT_TIGHTENING` 含 `W_OVERCONSTRAINED_COLLAPSE`、`CONTROLLED_RELAXATION` 含 `E_MEMORY_ILLEGAL_RELAXATION`）、`alang memory merge`（半格合併＋冗餘不變量消去）、`alang memory query`（O(1) 區間／列舉查詢）與 `alang memory synthesize`（有界 E-Graph 同餘閉包壓縮＋跨單元 MDL 原語合成）。
- **主體綁定乘積自動機 `flow`、Ed25519 能力憑證與零 LLM 原生 VM**：
  - 升級 `flow` 驗證器為位元向量乘積自動機 `S × 2^|G| × 2^|R|`，精確捕獲多閘門交錯 `passes` / `clears_gates` / `clears_memories` 繞過漏洞；支援 `(gates (name human|verifier|agent|any))` 主體綁定。
  - 新增純 Go 原生 VM（`alang run`）、Ed25519 Capability Token（簽發、衰減、驗證：`E_PRINCIPAL_UNAUTHORIZED`、`E_INVALID_CAPABILITY_SIG`、`E_EXPIRED_CAPABILITY`）、單調 Fencing Token（`E_STALE_FENCING_TOKEN`）與可驗證 Proof Certificate（`E_INVALID_PROOF_CERTIFICATE`）。
- **MPST 多方會話協定 `protocol` 與符號殘差 A2A（0 LLM Token 協商）**：
  - 新增 `(protocol ...)` 頂層原語，驗證因果可實現性（`E_PROTOCOL_CAUSAL_GAP`）與有界協商迴圈（`E_PROTOCOL_UNBOUNDED_LOOP`），並於 `alang explain` 產出 Mermaid `sequenceDiagram`。
  - 新增 128-byte `"AL2A"` Ed25519 簽章封包（`E_INVALID_A2A_SIGNATURE`）與 `alang a2a partial-eval|solve|keygen|sign-token`，以符號部分求值與 Z3 最優化達成零 LLM Token 跨 Agent 求解。
- **Dual-Brain Skill 編譯器與完整 8 支 MCP 工具**：
  - 新增 `(skill "name" (when "..."))` 頂層原語與 `alang build --target skill`，一鍵生成 `SKILL.md`、`memory.alang`、`memory.alir`、`memory.albc` 與零依賴 Node ESM `scripts/guard.mjs`。
  - 擴充 `alang mcp` 為完整 8 支工具：`alang_guide`、`alang_check`、`alang_build`、`alang_explain`、`alang_ir`、`alang_run`、`alang_memory`、`alang_a2a`。
  - 新增端對端旗艦範例 [examples/omega_supply_chain.alang](examples/omega_supply_chain.alang) 並同步更新 [AI_GUIDE.md](AI_GUIDE.md)、[skills/alang/SKILL.md](skills/alang/SKILL.md)、[README.md](README.md) 與 [docs/translations/README.zh-TW.md](docs/translations/README.zh-TW.md)。

## 0.6.1
- 新增 **零依賴內建 MCP Server（`alang mcp`）**：於純 Go 執行檔直接提供標準 stdio JSON-RPC 2.0 MCP 介面，暴露 `alang_guide`、`alang_check`、`alang_build`、`alang_explain` 四個工具，讓不開終端機的桌面 Agent 或自建 MiniMax／OpenAI-compatible 平台直接呼叫。
- 新增 **一鍵跨平台安裝與全域常駐同步腳本**：`scripts/install.ps1`（Windows PowerShell 5.1+）與 `scripts/install.sh`（macOS / Linux），自動編譯安裝 `alang`、設定 `PATH`、並將 [skills/alang/SKILL.md](skills/alang/SKILL.md) 同步到 Antigravity（`~/.gemini/config/skills/alang`）、Claude Code（`~/.claude/skills/alang`）與 Codex（`~/.codex/skills/alang`）。
- 更新 [skills/alang/SKILL.md](skills/alang/SKILL.md)，補齊「觸發邊界（何時該用／不要用）」與 MCP 工具用法。

## 0.6.0
- 新增 **`flow` 重試／清除憑證原語 `(clears_gates ...)` 與 `(clears_rules ...)`**：支援退回／重開啟邊在轉移時清除先前的閘門與規則通過紀錄（先清後記再檢核 `effects`），同時由圖論驗證器證明清除後不存在未經重過關就觸發副作用的繞過路徑（`E_GATE_BYPASS` / `E_RULE_BYPASS`）。
- 新增 **跨邊共享迴圈預算 `(budget <名> N)` 與 `(uses_budget <名> ...)`**：允許多條退回／修正邊共用同一個迴圈次數上限（記於 `loopCounts['budget:<名>']`），圖論檢查承認其有界性並在超過總次數時回傳 `loop_limit_exceeded`。
- 新增 **定點數型別 `(decimal min max scale)`**（`scale` 為 `1..6`，內部一律以定點整數儲存，避免 IEEE-754 浮點誤差）：
  - 支援小數字面量自動對齊目標 `scale`、混用 `int` 或不同 `scale` 報 `E_IMPLICIT_CAST_FORBIDDEN`、小數位數超標報 `E_DECIMAL_PRECISION`。
  - Bellman-Ford 差值證明、Z3 SMT-LIB2 證明、輸出越界證明（`E_OUTPUT_OUT_OF_RANGE`）、TS / Python 3.12 / Go 三目標轉譯器（含執行期 `bad_precision` 檢查）、`--emit-tests` 與 `explain` 全數支援，TS 與 Go 編譯器同步升版至 `0.6.0`。

## 0.5.0
- 新增 **`alang explain <file.alang> [--z3] [--strict] [--out <file.md>]`**：從通過驗證的 AST 與 Z3 證明（`witness` 與 `require_counterexamples`）確定性產出人類可讀的 Markdown 規格驗收說明書（零 LLM、含業務人話規則、Z3 實例驗收表、flow 安全鐵律與 Mermaid 狀態圖）。
- 新增 **`transform` 的 `enum` 條件輸出**：支援在 `(emit enum_field (if ... "a" (if ... "b" "c")))` 遞迴驗證所有葉節點皆為目標 `enum` 的合法成員（否則報 `E_ENUM_MEMBER`）。
- 新增 5 個純 SMT 可驗證內建函式（TS / Python / Go + Z3 verifier 全數支援）：
  - `(date_diff d1 d2)`：計算兩日期相減之整數天數。
  - `(in x v1 v2 ...)`：多選一等值檢查（對 `enum` 會檢查成員合法性）。
  - `(min a b)` / `(max a b)` / `(abs a)`：純整數極值與絕對值運算。
- Node CLI 新增 `alang version`（與 Go 版對齊並同步升版至 `0.5.0`）。

## 0.4.0 (Milestone 4)
- 新增 **純 Go（1.27，零外部依賴）完整編譯器實作**（`go/`），可編出 **3.60 MB 單一執行檔 `alang.exe`**（無 Z3 平均 14 ms、10 倍快於 Node CLI 啟動）。
- 新增第三轉譯目標 **`--target go`**（`go/internal/alang/emitter_go.go`），支援產出零依賴 Go struct 與純函式（`Check*`、`Transform*`、`Step*`），並通過 TS / Python 3.12 / Go 三語言端對端驗證。
- 更新 GitHub CI（`.github/workflows/ci.yml`），同時驗證 Node 版與 Go 版編譯器。

## 0.3.0 (Milestone 3)
- 新增零依賴 Python 3.12 轉譯後端（`src/emitter_py.ts`），支援 `--target ts|py`，嚴格以 `type(v) is int` 杜絕 `bool` 隱式轉整數，並通過 TS/Python 跨語言等價測試。
- 升級 CLI（`src/cli.ts`）與管線（`src/pipeline.ts`）：支援資料夾遞迴批次檢查／編譯（`--out-dir`、`--emit-tests-dir`）與 `--strict`（任何 warning 視為失敗）。
- 封裝獨立 GitHub CI（`.github/workflows/ci.yml`）、標準 Agent Skill（`skills/alang/SKILL.md`）、整合指南（`docs/INTEGRATION.md`）與 MIT 授權。

## 0.2.0 (Milestone 1 & 2)
- 新增 `transform`（ETL 純轉換）、`trim`/`upper`/`lower`/`if` 運算子，以及 `flow` 綁定規則檢核（`require_rule` / `requires_rule`）。
- 升級單次進程 Z3 5.4.2 驗證引擎：支援 `unsat_core`、死規則偵測（`W_DEAD_REQUIRE`）、`transform` 輸出邊界證明（`E_OUTPUT_OUT_OF_RANGE`）、合法日期編碼，以及自動生成 `*.test.ts`（`src/emitter_test.ts`）。
- 完成 3 個真實業務場景 AI 盲測（皆 1 輪通過）並調校 `AI_GUIDE.md` 與診斷 `fix_hint`（見 `BENCH_REPORT.md`）。

## 0.1.0
- 初始版本：極簡 S-expression 解析器、靜態型別與局部隔離檢查、Bellman-Ford 差值證明、狀態機圖論檢查與純 TypeScript 轉譯器。
