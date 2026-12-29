# Security Policy

## Supported Versions

| Version | Supported          |
| ------- | ------------------ |
| 2.4.x   | :white_check_mark: |
| < 2.4   | :x:                |

## Audit Status & Trust Boundary

A-Lang Ω has **not yet undergone an independent third-party security or formal-methods audit**. Use it as a CI/development guardrail and a defense-in-depth layer rather than the sole security boundary for high-stakes financial, medical, or regulated systems.

Formal proofs cover internal consistency of `.alang` specifications; end-to-end enforcement also relies on the A-Lang compiler/emitters, the Z3 solver (unless independently verified via `alang cert`'s pure-Go Farkas checker), and the host application invoking the generated guards.

## Reporting a Vulnerability

Because A-Lang Ω provides formal verification guarantees, Merkle-transparent memory ledgers (`.alang-cas`), and signed multi-agent envelopes (`AL2A` / `alang bus`), we take security and soundness bugs seriously.

**Please do not report security vulnerabilities through public GitHub issues.**

Instead, please report them privately via **GitHub Private Vulnerability Reporting** (under the repository's **Security** tab -> **Report a vulnerability**).

In your report, please include:
1. A minimal `.alang` specification or command that reproduces the issue.
2. Whether the issue affects the Z3 verifier soundness (e.g., false `VALID` / gate bypass), `.alang-cas` integrity, `AL2A` signature/redaction, or emitted code (TS / Python / Go / Wasm).
3. The A-Lang version (`alang version`) and Z3 version.

We will acknowledge receipt within 72 hours and work with you on a coordinated fix and disclosure.
