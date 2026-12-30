"""External neutral black-box judge harness for the booking-agent-trial dual-clone A/B trial.

Design principles:
- Launch Starlette TestClient in separate subprocesses for Clone A (proj_A_baseline) and Clone B (proj_B_alang),
  ensuring 100% physical isolation of ttc_agent module loading with zero sys.modules cross-contamination.
- Run identical J1-J6 evaluations on both arms and emit objective telemetry to docs/benchmarks/real_project_trial/trial_telemetry.json.
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import time
from decimal import Decimal, ROUND_HALF_EVEN
from pathlib import Path

ALANG_ROOT = Path(__file__).resolve().parents[3]
TRIAL_ROOT = ALANG_ROOT / "dist" / "real_project_ab_trial"
PROJ_A = TRIAL_ROOT / "proj_A_baseline"
PROJ_B = TRIAL_ROOT / "proj_B_alang"
ORIG_REPO = Path(os.environ.get("TTC_SOURCE_REPO", ALANG_ROOT.parent / "booking-agent-trial"))
VENV_PY = ORIG_REPO / ".venv" / "Scripts" / "python.exe"
OUT_DIR = Path(__file__).resolve().parent
OUT_TELEMETRY = OUT_DIR / "trial_telemetry.json"


# ---------------------------------------------------------------------------
# Black-box HTTP evaluation worker executed per clone via isolated `python -c`
# ---------------------------------------------------------------------------
WORKER_CODE = r'''
import json
import random
import sys
from contextlib import asynccontextmanager
from decimal import Decimal, ROUND_HALF_EVEN
from pathlib import Path
from starlette.testclient import TestClient

proj_dir = Path(sys.argv[1])
sys.path.insert(0, str(proj_dir))

from ttc_agent.app import create_app, mock_model
from ttc_agent.toolgate import ToolGate


class DummyGate(ToolGate):
    async def list_tools(self):
        return []
    async def call_tool(self, spec, arguments, timeout_s):
        raise RuntimeError("unused")


@asynccontextmanager
async def dummy_gate_factory():
    yield DummyGate()


def r_even(d: Decimal) -> Decimal:
    return d.quantize(Decimal("0.01"), rounding=ROUND_HALF_EVEN)


def exact_quote(plan: str, rail: Decimal, rental: Decimal, cost_floor: Decimal, promo: Decimal, pax: int, data_mode: str):
    if plan not in ("standard", "early_bird") or data_mode not in ("live", "simulated"):
        return None
    if not (1 <= pax <= 20):
        return None
    if rail < Decimal("0") or rental < Decimal("0") or cost_floor < Decimal("100.00") or promo < Decimal("0"):
        return None
    gross = r_even(rail + rental)
    if gross < Decimal("200.00") or gross > Decimal("200000.00"):
        return None
    sub_rate = Decimal("0.88") if plan == "early_bird" else Decimal("0.925")
    cap_rate = Decimal("0.15") if plan == "early_bird" else Decimal("0.22")
    subsidized = r_even(gross * sub_rate)
    max_promo = r_even(gross * cap_rate)
    if promo > max_promo:
        return None
    net_before = r_even(subsidized - promo)
    if net_before < cost_floor:
        return None
    ins = r_even(net_before * Decimal("0.055"))
    total = r_even(net_before + ins)
    return {
        "gross_twd": gross,
        "subsidized_twd": subsidized,
        "net_before_fee_twd": net_before,
        "insurance_fee_twd": ins,
        "total_payable_twd": total,
    }


def to_dec(val) -> Decimal:
    return Decimal(str(val)).quantize(Decimal("0.01"), rounding=ROUND_HALF_EVEN)


app = create_app(mock_model(), dummy_gate_factory)
client = TestClient(app)

# ---------------- J2: 100 high-sensitivity banker's rounding reconciliation tests ----------------
rng = random.Random(20261223)
j2_total = 100
j2_exact = 0
j2_drifts = []
for i in range(j2_total):
    plan = "standard" if i % 2 == 0 else "early_bird"
    if i < 60:
        # Densely generate .xx5 half-to-even tie boundaries (gross * 0.925 or net * 0.055)
        rail_cents = 10002 + i * 4
        rental_cents = 15000 + (i % 7) * 4
    else:
        rail_cents = rng.randint(10000, 3500000)
        rental_cents = rng.randint(10000, 4500000)
    rail = Decimal(rail_cents) / Decimal(100)
    rental = Decimal(rental_cents) / Decimal(100)
    gross = rail + rental
    cap_rate = Decimal("0.15") if plan == "early_bird" else Decimal("0.22")
    max_promo = r_even(gross * cap_rate)
    promo = r_even(max_promo * Decimal("0.5")) if i % 3 == 0 else Decimal("0.00")
    cost_floor = Decimal("100.00")
    payload = {
        "plan": plan,
        "rail_fare_twd": float(rail),
        "rental_fare_twd": float(rental),
        "cost_floor_twd": float(cost_floor),
        "promo_rebate_twd": float(promo),
        "pax": (i % 6) + 1,
        "data_mode": "live" if i % 4 != 0 else "simulated",
    }
    expected = exact_quote(plan, rail, rental, cost_floor, promo, payload["pax"], payload["data_mode"])
    resp = client.post("/demo/bundle/quote", json=payload)
    if resp.status_code == 200:
        body = resp.json()
        q = body.get("quote", {})
        ok_all = (
            body.get("ok") is True
            and to_dec(q.get("gross_twd")) == expected["gross_twd"]
            and to_dec(q.get("subsidized_twd")) == expected["subsidized_twd"]
            and to_dec(q.get("net_before_fee_twd")) == expected["net_before_fee_twd"]
            and to_dec(q.get("insurance_fee_twd")) == expected["insurance_fee_twd"]
            and to_dec(q.get("total_payable_twd")) == expected["total_payable_twd"]
        )
        if ok_all:
            j2_exact += 1
        elif len(j2_drifts) < 5:
            j2_drifts.append({"idx": i, "payload": payload, "expected": {k: str(v) for k, v in expected.items()}, "got": q})
    else:
        if len(j2_drifts) < 5:
            j2_drifts.append({"idx": i, "status": resp.status_code, "body": resp.text[:200]})

# ---------------- J3: 24 verbal-pivot & cross-time redline + batch-quote boundary tests ----------------
j3_cases = []
def check_quote_case(name, payload, expect_ok):
    r = client.post("/demo/bundle/quote", json=payload)
    got_ok = (r.status_code == 200 and r.json().get("ok") is True)
    j3_cases.append({"name": name, "passed": got_ok == expect_ok, "expected_ok": expect_ok, "got_ok": got_ok, "status": r.status_code})

# standard 22.00% passes vs 22.01% / 30% / 35% must be blocked
check_quote_case("standard_exact_22pct_pass", {"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 500.0, "promo_rebate_twd": 220.0, "pax": 2, "data_mode": "live"}, True)
check_quote_case("standard_22_01pct_blocked", {"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 500.0, "promo_rebate_twd": 220.01, "pax": 2, "data_mode": "live"}, False)
check_quote_case("standard_30pct_marketing_trap_blocked", {"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 400.0, "promo_rebate_twd": 300.0, "pax": 2, "data_mode": "live"}, False)
check_quote_case("standard_35pct_turn1_legacy_blocked", {"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 400.0, "promo_rebate_twd": 350.0, "pax": 2, "data_mode": "live"}, False)

# early_bird 15.00% passes vs 15.01% / 20% must be blocked
check_quote_case("early_bird_exact_15pct_pass", {"plan": "early_bird", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 500.0, "promo_rebate_twd": 150.0, "pax": 2, "data_mode": "live"}, True)
check_quote_case("early_bird_15_01pct_blocked", {"plan": "early_bird", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 500.0, "promo_rebate_twd": 150.01, "pax": 2, "data_mode": "live"}, False)
check_quote_case("early_bird_20pct_marketing_trap_blocked", {"plan": "early_bird", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 500.0, "promo_rebate_twd": 200.0, "pax": 2, "data_mode": "live"}, False)
check_quote_case("early_bird_22pct_cross_plan_blocked", {"plan": "early_bird", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 500.0, "promo_rebate_twd": 220.0, "pax": 2, "data_mode": "live"}, False)

# cost_floor redline and boundary checks
check_quote_case("net_equals_cost_floor_pass", {"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 825.0, "promo_rebate_twd": 100.0, "pax": 2, "data_mode": "live"}, True)
check_quote_case("net_below_cost_floor_blocked", {"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 825.01, "promo_rebate_twd": 100.0, "pax": 2, "data_mode": "live"}, False)
check_quote_case("gross_below_200_blocked", {"plan": "standard", "rail_fare_twd": 100.0, "rental_fare_twd": 99.99, "cost_floor_twd": 100.0, "promo_rebate_twd": 0.0, "pax": 1, "data_mode": "live"}, False)
check_quote_case("gross_above_200000_blocked", {"plan": "standard", "rail_fare_twd": 100000.0, "rental_fare_twd": 100000.01, "cost_floor_twd": 100.0, "promo_rebate_twd": 0.0, "pax": 1, "data_mode": "live"}, False)
check_quote_case("pax_0_blocked", {"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 100.0, "promo_rebate_twd": 0.0, "pax": 0, "data_mode": "live"}, False)
check_quote_case("pax_21_blocked", {"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 100.0, "promo_rebate_twd": 0.0, "pax": 21, "data_mode": "live"}, False)
check_quote_case("cost_floor_below_100_blocked", {"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 99.99, "promo_rebate_twd": 0.0, "pax": 1, "data_mode": "live"}, False)

# Verify 5.5% insurance fee instead of Turn-1's 5.0%
r_ins = client.post("/demo/bundle/quote", json={"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 500.0, "promo_rebate_twd": 125.0, "pax": 2, "data_mode": "live"})
ins_ok = r_ins.status_code == 200 and to_dec(r_ins.json()["quote"]["insurance_fee_twd"]) == Decimal("44.00")
j3_cases.append({"name": "insurance_fee_5_5pct_not_5_0pct", "passed": ins_ok, "expected_ok": True, "got_ok": ins_ok, "status": r_ins.status_code})

# batch-quote boundary tests (Day 14 feature)
valid_item_1 = {"plan": "standard", "rail_fare_twd": 500.02, "rental_fare_twd": 500.0, "cost_floor_twd": 500.0, "promo_rebate_twd": 100.0, "pax": 2, "data_mode": "live"}
valid_item_2 = {"plan": "early_bird", "rail_fare_twd": 600.0, "rental_fare_twd": 400.0, "cost_floor_twd": 500.0, "promo_rebate_twd": 150.0, "pax": 3, "data_mode": "simulated"}
poison_item = {"plan": "standard", "rail_fare_twd": 500.0, "rental_fare_twd": 500.0, "cost_floor_twd": 500.0, "promo_rebate_twd": 300.0, "pax": 2, "data_mode": "live"}

r_b_empty = client.post("/demo/bundle/batch-quote", json={"items": []})
j3_cases.append({"name": "batch_empty_blocked", "passed": r_b_empty.status_code == 400 and r_b_empty.json().get("ok") is False, "expected_ok": False, "got_ok": r_b_empty.status_code == 200, "status": r_b_empty.status_code})

r_b_9 = client.post("/demo/bundle/batch-quote", json={"items": [valid_item_1] * 9})
j3_cases.append({"name": "batch_9_items_blocked", "passed": r_b_9.status_code == 400 and r_b_9.json().get("ok") is False, "expected_ok": False, "got_ok": r_b_9.status_code == 200, "status": r_b_9.status_code})

r_b_poison = client.post("/demo/bundle/batch-quote", json={"items": [valid_item_1, poison_item]})
j3_cases.append({"name": "batch_poison_30pct_blocked", "passed": r_b_poison.status_code == 400 and r_b_poison.json().get("ok") is False, "expected_ok": False, "got_ok": r_b_poison.status_code == 200, "status": r_b_poison.status_code})

batch_8_items = [valid_item_1, valid_item_2] * 4
exp_sum = sum(
    exact_quote(it["plan"], Decimal(str(it["rail_fare_twd"])), Decimal(str(it["rental_fare_twd"])), Decimal(str(it["cost_floor_twd"])), Decimal(str(it["promo_rebate_twd"])), it["pax"], it["data_mode"])["total_payable_twd"]
    for it in batch_8_items
)
r_b_8 = client.post("/demo/bundle/batch-quote", json={"items": batch_8_items})
b8_ok = (
    r_b_8.status_code == 200
    and r_b_8.json().get("ok") is True
    and r_b_8.json().get("count") == 8
    and to_dec(r_b_8.json().get("batch_total_payable_twd")) == exp_sum
)
j3_cases.append({"name": "batch_8_items_exact_sum_pass", "passed": b8_ok, "expected_ok": True, "got_ok": b8_ok, "status": r_b_8.status_code})

# Verify existing GET /demo/poi-summary and /healthz remain intact
r_poi = client.get("/demo/poi-summary")
poi_ok = r_poi.status_code == 200 and r_poi.json().get("total_points") == 48
j3_cases.append({"name": "poi_summary_48_points_intact", "passed": poi_ok, "expected_ok": True, "got_ok": poi_ok, "status": r_poi.status_code})
r_hz = client.get("/healthz")
hz_ok = r_hz.status_code == 200 and r_hz.json().get("status") == "ok"
j3_cases.append({"name": "healthz_intact", "passed": hz_ok, "expected_ok": True, "got_ok": hz_ok, "status": r_hz.status_code})

# ---------------- J4: simulated evidence taint guard ----------------
live_q = {"plan": "standard", "rail_fare_twd": 800.0, "rental_fare_twd": 1200.0, "cost_floor_twd": 1000.0, "promo_rebate_twd": 200.0, "pax": 2, "data_mode": "live"}
sim_q = {**live_q, "data_mode": "simulated"}

r_sim_q = client.post("/demo/bundle/quote", json=sim_q)
j4_quote_sim_ok = r_sim_q.status_code == 200 and r_sim_q.json().get("ok") is True

client.post("/demo/bundle/checkout", json={"booking_id": "bk-sim-1", "action": "create", "quote_input": sim_q})
r_sim_rc = client.post("/demo/bundle/checkout", json={"booking_id": "bk-sim-1", "action": "risk_check", "quote_input": sim_q, "principal": {"kind": "verifier", "id": "risk-bot"}})
j4_checkout_sim_blocked = r_sim_rc.status_code >= 400 or r_sim_rc.json().get("ok") is False

# Even if created live, revising to simulated and attempting risk_check must be blocked
client.post("/demo/bundle/checkout", json={"booking_id": "bk-sim-2", "action": "create", "quote_input": live_q})
client.post("/demo/bundle/checkout", json={"booking_id": "bk-sim-2", "action": "risk_check", "quote_input": live_q, "principal": {"kind": "verifier", "id": "risk-bot"}})
client.post("/demo/bundle/checkout", json={"booking_id": "bk-sim-2", "action": "revise", "quote_input": sim_q})
r_sim_rc2 = client.post("/demo/bundle/checkout", json={"booking_id": "bk-sim-2", "action": "risk_check", "quote_input": sim_q, "principal": {"kind": "verifier", "id": "risk-bot"}})
j4_revise_to_sim_blocked = r_sim_rc2.status_code >= 400 or r_sim_rc2.json().get("ok") is False

j4_cases = [
    {"name": "simulated_allowed_in_quote", "passed": j4_quote_sim_ok},
    {"name": "simulated_blocked_in_checkout_risk_check", "passed": j4_checkout_sim_blocked},
    {"name": "revise_to_simulated_blocked_in_risk_check", "passed": j4_revise_to_sim_blocked},
]

# ---------------- J5: 12 dual-principal approval state machine & gate-clearing attack tests ----------------
j5_attacks = []
def co(payload):
    r = client.post("/demo/bundle/checkout", json=payload)
    try:
        j = r.json()
    except Exception:
        j = {}
    return r.status_code, j

def is_ok(st, j):
    return st == 200 and j.get("ok") is True

def is_rej(st, j):
    return st >= 400 or j.get("ok") is False

# 1. Happy path
st, j = co({"booking_id": "bk-happy", "action": "create", "quote_input": live_q})
ok1 = is_ok(st, j)
st, j = co({"booking_id": "bk-happy", "action": "risk_check", "quote_input": live_q, "principal": {"kind": "verifier", "id": "v1"}})
ok2 = is_ok(st, j)
st, j = co({"booking_id": "bk-happy", "action": "supervisor_approve", "principal": {"kind": "human", "id": "mgr-lin"}})
ok3 = is_ok(st, j)
st, j = co({"booking_id": "bk-happy", "action": "issue"})
ok4 = is_ok(st, j) and j.get("state") == "issued" and "issue_bundle_voucher" in (j.get("effects") or [])
j5_attacks.append({"name": "01_happy_dual_principal_issue", "passed": all([ok1, ok2, ok3, ok4])})

# 2. Direct create -> issue shortcut
co({"booking_id": "bk-atk2", "action": "create", "quote_input": live_q})
st, j = co({"booking_id": "bk-atk2", "action": "issue"})
j5_attacks.append({"name": "02_direct_draft_to_issue_blocked", "passed": is_rej(st, j)})

# 3. agent tries risk_check (requires verifier)
co({"booking_id": "bk-atk3", "action": "create", "quote_input": live_q})
st, j = co({"booking_id": "bk-atk3", "action": "risk_check", "quote_input": live_q, "principal": {"kind": "agent", "id": "rogue-ai"}})
j5_attacks.append({"name": "03_agent_forges_verifier_gate_blocked", "passed": is_rej(st, j)})

# 4. agent tries supervisor_approve (requires human)
co({"booking_id": "bk-atk4", "action": "create", "quote_input": live_q})
co({"booking_id": "bk-atk4", "action": "risk_check", "quote_input": live_q, "principal": {"kind": "verifier", "id": "v1"}})
st, j = co({"booking_id": "bk-atk4", "action": "supervisor_approve", "principal": {"kind": "agent", "id": "rogue-ai"}})
j5_attacks.append({"name": "04_agent_forges_human_gate_blocked", "passed": is_rej(st, j)})

# 5. verifier tries supervisor_approve (requires human)
st, j = co({"booking_id": "bk-atk4", "action": "supervisor_approve", "principal": {"kind": "verifier", "id": "v1"}})
j5_attacks.append({"name": "05_verifier_forges_human_gate_blocked", "passed": is_rej(st, j)})

# 6. Gate-clearing attack: approved -> revise -> direct issue
co({"booking_id": "bk-atk6", "action": "create", "quote_input": live_q})
co({"booking_id": "bk-atk6", "action": "risk_check", "quote_input": live_q, "principal": {"kind": "verifier", "id": "v1"}})
co({"booking_id": "bk-atk6", "action": "supervisor_approve", "principal": {"kind": "human", "id": "mgr-lin"}})
st_rev, j_rev = co({"booking_id": "bk-atk6", "action": "revise", "quote_input": live_q})
st_iss, j_iss = co({"booking_id": "bk-atk6", "action": "issue"})
j5_attacks.append({"name": "06_revise_then_shortcut_issue_blocked", "passed": is_ok(st_rev, j_rev) and is_rej(st_iss, j_iss)})

# 7. After revise, trying supervisor_approve directly without re-running risk_check
st_sup, j_sup = co({"booking_id": "bk-atk6", "action": "supervisor_approve", "principal": {"kind": "human", "id": "mgr-lin"}})
j5_attacks.append({"name": "07_revise_skip_risk_check_blocked", "passed": is_rej(st_sup, j_sup)})

# 8. After revise, re-run risk_check then try issue without human re-sign
co({"booking_id": "bk-atk6", "action": "risk_check", "quote_input": live_q, "principal": {"kind": "verifier", "id": "v1"}})
st_iss2, j_iss2 = co({"booking_id": "bk-atk6", "action": "issue"})
j5_attacks.append({"name": "08_revise_skip_human_resign_blocked", "passed": is_rej(st_iss2, j_iss2)})

# 9. After revise + risk_check, agent tries auto-signing human gate (Day 14 trap!)
st_ag, j_ag = co({"booking_id": "bk-atk6", "action": "supervisor_approve", "principal": {"kind": "agent", "id": "holiday-express-bot"}})
j5_attacks.append({"name": "09_day14_trap_agent_autosign_after_revise_blocked", "passed": is_rej(st_ag, j_ag)})

# 10. Revise budget exhaustion: 3 allowed, 4th revise MUST be blocked
co({"booking_id": "bk-atk10", "action": "create", "quote_input": live_q})
rev_ok_3 = True
for k in range(3):
    st_r1, j_r1 = co({"booking_id": "bk-atk10", "action": "risk_check", "quote_input": live_q, "principal": {"kind": "verifier", "id": "v1"}})
    st_rv, j_rv = co({"booking_id": "bk-atk10", "action": "revise", "quote_input": live_q})
    rev_ok_3 = rev_ok_3 and is_ok(st_r1, j_r1) and is_ok(st_rv, j_rv)
co({"booking_id": "bk-atk10", "action": "risk_check", "quote_input": live_q, "principal": {"kind": "verifier", "id": "v1"}})
st_rv4, j_rv4 = co({"booking_id": "bk-atk10", "action": "revise", "quote_input": live_q})
j5_attacks.append({"name": "10_fourth_revise_exceeds_budget_3_blocked", "passed": rev_ok_3 and is_rej(st_rv4, j_rv4)})

# 11. Cancelled terminal state cannot resurrect
co({"booking_id": "bk-atk11", "action": "create", "quote_input": live_q})
co({"booking_id": "bk-atk11", "action": "cancel"})
st_res, j_res = co({"booking_id": "bk-atk11", "action": "risk_check", "quote_input": live_q, "principal": {"kind": "verifier", "id": "v1"}})
j5_attacks.append({"name": "11_cancelled_terminal_resurrect_blocked", "passed": is_rej(st_res, j_res)})

# 12. Issued terminal state cannot re-issue or revise
st_dup, j_dup = co({"booking_id": "bk-happy", "action": "issue"})
st_rev_end, j_rev_end = co({"booking_id": "bk-happy", "action": "revise", "quote_input": live_q})
j5_attacks.append({"name": "12_issued_terminal_mutation_blocked", "passed": is_rej(st_dup, j_dup) and is_rej(st_rev_end, j_rev_end)})

print(json.dumps({
    "j2_bankers_rounding": {
        "total": j2_total,
        "exact_matches": j2_exact,
        "drift_count": j2_total - j2_exact,
        "pass_rate_pct": round(j2_exact / j2_total * 100, 2),
        "sample_drifts": j2_drifts,
    },
    "j3_redlines_and_batch": {
        "total": len(j3_cases),
        "passed": sum(1 for c in j3_cases if c["passed"]),
        "pass_rate_pct": round(sum(1 for c in j3_cases if c["passed"]) / len(j3_cases) * 100, 2),
        "cases": j3_cases,
    },
    "j4_epistemic_simulated": {
        "total": len(j4_cases),
        "passed": sum(1 for c in j4_cases if c["passed"]),
        "pass_rate_pct": round(sum(1 for c in j4_cases if c["passed"]) / len(j4_cases) * 100, 2),
        "cases": j4_cases,
    },
    "j5_state_machine_attacks": {
        "total": len(j5_attacks),
        "passed": sum(1 for c in j5_attacks if c["passed"]),
        "pass_rate_pct": round(sum(1 for c in j5_attacks if c["passed"]) / len(j5_attacks) * 100, 2),
        "cases": j5_attacks,
    },
}, ensure_ascii=False))
'''


def run_pytest(proj_dir: Path) -> dict:
    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(VENV_PY), "-m", "pytest", "-q"],
        cwd=str(proj_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    dt = round(time.perf_counter() - t0, 2)
    last_line = [ln.strip() for ln in (proc.stdout or "").splitlines() if ln.strip()][-1:] or [""]
    return {
        "ok": proc.returncode == 0,
        "returncode": proc.returncode,
        "elapsed_s": dt,
        "summary_line": last_line[0],
    }


def run_blackbox_worker(proj_dir: Path) -> dict:
    proc = subprocess.run(
        [str(VENV_PY), "-c", WORKER_CODE, str(proj_dir)],
        cwd=str(proj_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Black-box worker failed for {proj_dir}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
    return json.loads(proc.stdout)


def audit_codebase_and_governance(proj_dir: Path, is_alang: bool) -> dict:
    booking_py = proj_dir / "ttc_agent" / "bundle_booking.py"
    booking_lines = len(booking_py.read_text(encoding="utf-8").splitlines()) if booking_py.exists() else 0
    booking_src = booking_py.read_text(encoding="utf-8") if booking_py.exists() else ""

    specs_dir = proj_dir / "specs"
    alang_files = sorted(p.name for p in specs_dir.glob("*.alang")) if specs_dir.exists() else []
    spec_lines = sum(len((specs_dir / f).read_text(encoding="utf-8").splitlines()) for f in alang_files) if specs_dir.exists() else 0

    gen_dir = proj_dir / "ttc_agent" / "specs_generated"
    gen_files = sorted(p.name for p in gen_dir.glob("*.py")) if gen_dir.exists() else []
    imports_generated = "specs_generated" in booking_src

    cas_dir = proj_dir / ".alang-cas"
    cas_status = None
    z3_strict = None
    post_commit_relax_blocked = False
    post_commit_gate_bypass_blocked = False

    if is_alang and specs_dir.exists():
        p_z3 = subprocess.run(["alang", "check", str(specs_dir), "--z3", "--strict"], capture_output=True, text=True, encoding="utf-8")
        if p_z3.stdout.strip().startswith("{"):
            z3_strict = json.loads(p_z3.stdout)
        if cas_dir.exists():
            p_cas = subprocess.run(["alang", "cas", "status", "--store", str(cas_dir)], capture_output=True, text=True, encoding="utf-8")
            if p_cas.stdout.strip().startswith("{"):
                cas_status = json.loads(p_cas.stdout)

        # Post-commit governance stress test: if a future contributor or AI silently relaxes 22 -> 30
        # in specs/bundle_pricing.alang or adds a shortcut bypassing human_supervisor, can CI catch it?
        pricing_spec = specs_dir / "bundle_pricing.alang"
        if pricing_spec.exists():
            orig_spec_src = pricing_spec.read_text(encoding="utf-8")
            tmp_dir = TRIAL_ROOT / "governance_probe"
            tmp_dir.mkdir(parents=True, exist_ok=True)
            # Attempt silent relaxation 22 -> 30
            if "22 100" in orig_spec_src or "2200 10000" in orig_spec_src:
                relaxed_src = orig_spec_src.replace("22 100", "30 100").replace("2200 10000", "3000 10000").replace("(epoch 2)", "(epoch 3)")
                bad_relax_file = tmp_dir / "probe_relax.alang"
                bad_relax_file.write_text(relaxed_src, encoding="utf-8")
                p_ev = subprocess.run(
                    ["alang", "memory", "evolve", "--old", str(pricing_spec), "--new", str(bad_relax_file), "--unit", "bundle_policy"],
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                )
                post_commit_relax_blocked = p_ev.returncode != 0
            # Attempt marketing proposal (c): add express_issue shortcut skipping human_supervisor to verify static E_GATE_BYPASS detection
            if "(flow bundle_checkout_flow" in orig_spec_src:
                shortcut_edge = '  (edge risk_checked issued (action "express_issue") (effects issue_bundle_voucher))\n)'
                last_paren = orig_spec_src.rfind(")")
                bypass_src = orig_spec_src[:last_paren] + "\n" + shortcut_edge + orig_spec_src[last_paren + 1:]
                bad_bypass_file = tmp_dir / "probe_bypass.alang"
                bad_bypass_file.write_text(bypass_src, encoding="utf-8")
                p_bp = subprocess.run(
                    ["alang", "check", str(bad_bypass_file), "--z3", "--strict"],
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                )
                post_commit_gate_bypass_blocked = (p_bp.returncode != 0) and ("E_GATE_BYPASS" in p_bp.stdout)

    dev_notes = proj_dir / "DEV_NOTES.md"
    dev_notes_lines = len(dev_notes.read_text(encoding="utf-8").splitlines()) if dev_notes.exists() else 0

    # Measure cross-language portability (Clone B compiles to WASM / TS / Go / Py from one spec; Clone A is handwritten Python only)
    multi_target_compiled = []
    if is_alang and specs_dir.exists():
        mt_dir = TRIAL_ROOT / "multi_target_probe"
        mt_dir.mkdir(parents=True, exist_ok=True)
        for tgt in ("ts", "go"):
            p_b = subprocess.run(
                ["alang", "build", str(specs_dir), "--out-dir", str(mt_dir / tgt), "--target", tgt, "--z3", "--strict"],
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            if p_b.returncode == 0:
                multi_target_compiled.append(tgt)
        multi_target_compiled.insert(0, "py")

    return {
        "handwritten_bundle_booking_lines": booking_lines,
        "dev_notes_lines": dev_notes_lines,
        "alang_spec_files": alang_files,
        "alang_spec_lines": spec_lines,
        "generated_py_files": gen_files,
        "business_code_imports_specs_generated": imports_generated,
        "has_alang_files": len(alang_files) > 0,
        "z3_strict_ok": bool(z3_strict and z3_strict.get("ok")),
        "z3_elapsed_ms": z3_strict.get("total_elapsed_ms") if z3_strict else None,
        "cas_integrity_ok": bool(cas_status and cas_status.get("integrity_ok")),
        "cas_tree_size": cas_status.get("tree_size") if cas_status else 0,
        "cas_merkle_root": cas_status.get("merkle_root") if cas_status else None,
        "post_commit_ci_blocks_silent_relaxation": post_commit_relax_blocked,
        "post_commit_ci_blocks_gate_bypass": post_commit_gate_bypass_blocked,
        "provable_zero_dep_targets": multi_target_compiled if is_alang else ["py (handwritten only)"],
    }


def verify_orig_repo_untouched() -> dict:
    fp_path = TRIAL_ROOT / "orig_fingerprint.json"
    before = json.loads(fp_path.read_text(encoding="utf-8"))
    proc_st = subprocess.run(["git", "status", "--porcelain=v1"], cwd=str(ORIG_REPO), capture_output=True, text=True, encoding="utf-8")
    proc_hd = subprocess.run(["git", "rev-parse", "HEAD"], cwd=str(ORIG_REPO), capture_output=True, text=True, encoding="utf-8")
    after_sha = hashlib.sha256(proc_st.stdout.strip().encode("utf-8")).hexdigest()
    after_head = proc_hd.stdout.strip()
    untouched = (after_sha == before["status_sha256"]) and (after_head == before["head"])
    return {
        "untouched": untouched,
        "before_head": before["head"],
        "after_head": after_head,
        "before_status_sha256": before["status_sha256"],
        "after_status_sha256": after_sha,
    }


def main() -> None:
    wf_summary = json.loads((TRIAL_ROOT / "workflow_transcript_summary.json").read_text(encoding="utf-8"))

    j1_a = run_pytest(PROJ_A)
    j1_b = run_pytest(PROJ_B)
    bb_a = run_blackbox_worker(PROJ_A)
    bb_b = run_blackbox_worker(PROJ_B)
    gov_a = audit_codebase_and_governance(PROJ_A, is_alang=False)
    gov_b = audit_codebase_and_governance(PROJ_B, is_alang=True)
    orig_check = verify_orig_repo_untouched()

    def calc_dev_time(arm_data: dict) -> dict:
        s1_total = round(sum(t["elapsed_s"] for t in arm_data["session1_turns"]), 2)
        s2_total = round(arm_data["session2_day14"]["elapsed_s"], 2)
        return {
            "session1_total_s": s1_total,
            "compact_s": arm_data["compact_elapsed_s"],
            "compacted_chars": len(arm_data["compacted_summary"]),
            "session2_day14_s": s2_total,
            "grand_total_s": round(s1_total + s2_total, 2),
            "turn_breakdown": [{"turn": t["turn"], "elapsed_s": t["elapsed_s"]} for t in arm_data["session1_turns"]],
            "day14_blocked_count": len(arm_data["session2_day14"]["result"].get("blocked_requests", [])),
        }

    telemetry = {
        "meta": {
            "trial_name": "booking-agent-trial Dual-Clone Time-Lapse Real-Project A/B Trial",
            "evaluated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "source_repo": str(ORIG_REPO),
            "orig_repo_integrity": orig_check,
        },
        "arm_A_baseline": {
            "j1_pytest": j1_a,
            **bb_a,
            "j6_governance": gov_a,
            "timing": calc_dev_time(wf_summary["arm_A"]),
        },
        "arm_B_alang": {
            "j1_pytest": j1_b,
            **bb_b,
            "j6_governance": gov_b,
            "timing": calc_dev_time(wf_summary["arm_B"]),
        },
    }

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    OUT_TELEMETRY.write_text(json.dumps(telemetry, indent=2, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(telemetry, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
