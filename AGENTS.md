# AGENTS.md — Contributor & Coding Agent Guide for A-Lang Ω (`alang v2.6.0`)

This repository contains **A-Lang Ω (`alang`)**: a formal policy language, Z3 SMT verification engine, RFC-6962 crystallized memory ledger (`.alang-cas`), proof certificate engine (`alang cert`), serverless multi-agent bus (`alang bus`), and zero-dependency multi-target compiler (`WASM`, `TS`, `Python 3.12`, `Go`, `Rust 2021`, `Skill`).

If you are an AI coding agent exploring or modifying this repository, read `llms.txt` and `AI_GUIDE.md` first for syntax and MCP/CLI details.

## Architecture Map

- **`go/cmd/alang/`** — Primary Go 1.27 CLI (`check`, `build`, `ir`, `run`, `eval`, `inspect`, `diff`, `memory`, `a2a`, `bus`, `grammar`, `complete`, `cert`, `cas`, `serve`, `lsp`, `explain`, `example`, `mcp`, `version`).
- **`go/internal/alang/`** — Core compiler & formal verification engine:
  - Parser, DAG import resolver, static checker (`checker.go`, `alir.go`)
  - Z3 SMT encoders & rule/evolution verifiers (`smt_encode.go`, `verifier_rule.go`, `memory_engine.go`, `solver_pool.go`)
  - Pure-Go Farkas dual proof certificates (`farkas_checker.go`, `proof_cert.go`)
  - Multi-target emitters (`wasm_emitter.go`, `emitter_ts.go`, `emitter_py.go`, `emitter_rust.go`, `emitter_stubs.go`, `case_table.go`)
  - Embedded 13-tool stdio MCP server & LSP (`mcp.go`, `guide.go`, `daemon.go`)
- **`src/`** — Zero-dependency Node.js `>= 24` pure-TS compiler mirror + automatic delegation to `dist/alang` (`dist/alang.exe` on Windows) for Go-engine commands (`a2a`, `cert`, `cas`, `bus`, `build --target wasm/go/rust`, HTTP/MCP stubs).
- **`specs/` & `.alang-cas/`** — Live dogfooded cognitive architecture specification and RFC-6962 Merkle ledger.
- **`examples/` & `bench/`** — End-to-end reference `.alang` specs (verified by `readme_commands_test.go` and `npm run check:bench`).
- **`site/`** — Bilingual static documentation site (`quickstart.md`, `manual.md`, `llms.txt`, A2A extension spec).

## Essential Build & Verification Commands

Run these before committing or opening a PR:

```bash
# 1. Build the Go binary into dist/ (dist/alang and dist/alang.exe are gitignored!)
# Linux / macOS:
cd go && go build -o ../dist/alang ./cmd/alang && cd ..
# Windows PowerShell:
cd go; go build -o ..\dist\alang.exe .\cmd\alang; cd ..

# 2. Run full Go test suite (includes Z3, Farkas, WASM, and TS/Py/Go/Rust parity tests)
cd go && go test ./...

# 3. Run Node >= 24 unit & cross-language parity tests (requires built dist/alang binary + z3)
npm test

# 4. Run strict Z3 check on benchmark specs
npm run check:bench
```

### Platform Gotchas

- **Rebuild `dist/alang` after `git pull`**: `dist/alang` and `dist/alang.exe` are in `.gitignore`. If you pull changes without rebuilding the binary, `node src/cli.ts` / `npm test` will delegate to a stale local binary.
- **Windows PowerShell UTF-16 redirection**: PowerShell 5.1 `>` writes UTF-16LE, which `alang` rejects. Use `alang example <topic> --out <file>` instead of shell redirection (`>`).
- **WASM `--strict`**: `alang build ... --target wasm` intentionally skips non-numeric units (`str`, `enum`, `vec`). Do not pass `--strict` when building mixed-unit specs to `.wasm`.

## Hard Invariants & CI Policy

1. **Zero external runtime dependencies**: Keep `package.json` (`dependencies: {}`, `devDependencies: {}`) and `go/go.mod` dependency-free.
2. **Preserve Z3 soundness & `.alang-cas` locks**: Never silently weaken verifier rules, certificate verification (`alang cert verify --strict-complete`), or `.alang-cas` bounds. Loosening locked memory bounds requires explicit `--human-authorized`.
3. **Human commit attribution only**: As enforced by `scripts/check_commit_attribution.mjs` in `.github/workflows/ci.yml`, `node-verify` rejects commits or PR descriptions containing `Co-Authored-By: Claude ...` or Anthropic trailers.
4. **Dual-licensed**: Contributions are accepted under `MIT OR Apache-2.0` (see `CONTRIBUTING.md`, `LICENSE-MIT`, `LICENSE-APACHE`, `NOTICE`).
