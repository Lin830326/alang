> For the complete A-Lang Ω documentation index, see [llms.txt](llms.txt).
> Interactive HTML version: [quickstart.html](quickstart.html)

# A-Lang Ω Quickstart (v2.2.0)

Build a complete engineering quote and approval specification (`quote_guard.alang`) from scratch in 10 minutes: bounded fixed-point types, Z3 contradiction catching, 128-bit pricing postconditions, a human-only approval gate, `.alang-cas` memory crystallization, and zero-dependency compilation to WebAssembly, TypeScript, Python 3.12, and Go.

## 1. Setup

Windows (PowerShell 5.1+):
```powershell
git clone https://github.com/Lin830326/alang.git
cd alang
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/install.ps1
alang version
```

macOS / Linux:
```bash
git clone https://github.com/Lin830326/alang.git
cd alang
bash scripts/install.sh
alang version
```

Expect `alang 2.2.0`. The installer also syncs `alang` + `alang-memory` skills and wires the 13-tool `alang mcp` stdio server.

## 2. Hello A-Lang: Bounded Types & First Rule

Create `quote_guard.alang`:

```lisp
(module "quote_guard")

(type Money (decimal 0.00 10000000.00 2))

(rule quote_margin
  (inputs
    (cost Money)
    (price Money)
    (discount_pct (int 0 50)))
  (require (>= price cost) "price_below_cost")
  (require (<= discount_pct 30) "discount_too_high"))
```

Verify strictly with Z3:
```bash
alang check quote_guard.alang --z3 --strict
```

**Takeaways**:
- Every `int`, `decimal`, `str`, and `vec` declares explicit bounds, preventing `NaN`, negative prices, and IEEE-754 rounding errors.
- Units are strictly local: `quote_margin` only accesses its own `inputs`.

## 3. Catch a Contradiction with Z3

Temporarily add a conflicting requirement inside `quote_margin`:
```lisp
  (require (>= discount_pct 35) "promo_floor_35")
```

Run `alang check quote_guard.alang --z3 --strict`. Z3 rejects the spec with `E_RULE_CONTRADICTION`, `unsat_core: ["discount_too_high", "promo_floor_35"]`, and a structured `fix_hint`. Remove `promo_floor_35` so the spec passes again.

## 4. 128-bit Fixed-Point Transform & Postconditions

Append `net_quote` to `quote_guard.alang`:

```lisp
(transform net_quote
  (inputs
    (gross Money)
    (service_fee Money))
  (outputs
    (discounted Money)
    (payable Money))
  (require (>= gross 100.00) "gross_below_minimum")
  (require (<= (+ gross service_fee) 10000000.00) "total_within_cap")
  (emit discounted (scale_mul gross 9250 10000 round_half_even))
  (emit payable (+ (scale_mul gross 9250 10000 round_half_even) service_fee))
  (ensures (<= discounted gross) "discount_non_increasing")
  (ensures (>= payable discounted) "payable_ge_discounted"))
```

Run directly on the zero-LLM native flat-register VM:
```bash
alang run quote_guard.alang --unit net_quote --input '{"gross":200.00,"service_fee":20.00}'
```

## 5. Principal-Bound Approval Flow

Append `quote_workflow` binding `issue_contract` to a human-only gate `manager_sign`:

```lisp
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

Any shortcut path that skips `manager_sign` fails statically with `E_GATE_BYPASS` and a concrete counterexample path. At runtime, `human` gates require an Ed25519 Capability Token signed by a human principal.

## 6. Crystallize into Memory & Compile Anywhere

```bash
alang check quote_guard.alang --z3 --strict
alang cas commit --store .alang-cas --file quote_guard.alang --author engineer
alang cas status --store .alang-cas

alang build quote_guard.alang --out dist/quote.wasm --target wasm --z3 --strict
alang build quote_guard.alang --out-dir dist/ts --target ts --z3 --strict --emit-tests-dir dist/ts
alang build quote_guard.alang --out-dir dist/py --target py --z3 --strict
alang build quote_guard.alang --out-dir dist/go --target go --z3 --strict

alang cert issue quote_guard.alang --out quote.cert.json
alang cert verify quote_guard.alang --cert quote.cert.json
alang explain quote_guard.alang --z3 --strict --out quote.explain.md
```

Next: Read the [Language & MCP Manual](manual.md).
