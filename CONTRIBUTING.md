# Contributing to A-Lang Ω

Thank you for your interest in contributing to A-Lang Ω!

## Development Setup

To run the full test and verification suite locally, you will need:

- **Node.js** `>= 24`
- **Go** `1.27` (for the Go engine & 3-target E2E tests)
- **Python** `3.12` (for Python parity tests)
- **Z3** (`z3` available in `PATH`)

## Running Tests & Checks

Before opening a pull request, please make sure the CI checks pass:

```bash
# Node unit tests, Z3 verification, and TS/Python parity
npm test

# Strict Z3 check on benchmark specs
npm run check:bench

# Go engine tests (including TS/Python/Go 3-target E2E)
cd go && go test -v ./...
```

## Pull Request Guidelines

1. Keep changes focused and include tests for new language rules, emitters, or bug fixes. When you add a type or operator, also use it in `go/internal/alang/testdata/backend_parity/corpus.alang`, so that every backend is compiled, run, and compared.
2. Preserve existing Z3 soundness guarantees — never silently loosen verification checks or `.alang-cas` bounds without explicit tests and justification.
3. Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in A-Lang Ω is dual-licensed under **MIT OR Apache-2.0** (matching the project's `LICENSE-MIT` and `LICENSE-APACHE`), without any additional terms or conditions.
4. **Human commit attribution only (no Claude/Anthropic co-author trailers)**: Do not include AI assistant attribution such as `Co-Authored-By: Claude ... <noreply@anthropic.com>` in commit messages or PR descriptions. The required `node-verify` CI check automatically rejects commits or PR descriptions carrying Claude/Anthropic author or trailer attribution so the repository's GitHub Contributors list remains human-only.
