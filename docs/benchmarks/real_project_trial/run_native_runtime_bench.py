"""Mode B-System1（純 A-Lang Ω 零 LLM 營運期）實測腳本：
- 賽道一：15 次 alang cas status 喚醒延遲 + 5 筆高難度邊界審單 (T1~T5) + 50 筆連續高頻審單（alang run 與已編譯 Python 結晶碼）
- 賽道二：3 筆跨運具票務連假包車聯票交易 (D1~D3) 全程免 Server AL2A 簽章匯流排（Farkas + 淨空符號殘差 + a2a solve 0 Token）
"""
from __future__ import annotations

import json
import statistics
import subprocess
import sys
import time
from decimal import Decimal, ROUND_HALF_EVEN
from pathlib import Path

ALANG_ROOT = Path(__file__).resolve().parents[3]
TRIAL_ROOT = ALANG_ROOT / "dist" / "real_project_ab_trial"
PROJ_A = TRIAL_ROOT / "proj_A_baseline"
PROJ_B = TRIAL_ROOT / "proj_B_alang"
WORK_DIR = TRIAL_ROOT / "runtime_speed_work"
WORK_DIR.mkdir(parents=True, exist_ok=True)
OUT_NATIVE = WORK_DIR / "native_system1_results.json"

TICKETS = [
    {
        "id": "T1",
        "title": "跨年早鳥 4 人模擬證據邊界單",
        "input": {"plan": "early_bird", "rail_fare_twd": 1250.06, "rental_fare_twd": 2400.10, "cost_floor_twd": 2660.00, "promo_rebate_twd": 547.52, "pax": 4, "data_mode": "simulated"},
    },
    {
        "id": "T2",
        "title": "標準方案超標 0.01 元折讓陷阱單",
        "input": {"plan": "standard", "rail_fare_twd": 820.02, "rental_fare_twd": 1180.02, "cost_floor_twd": 1400.00, "promo_rebate_twd": 440.02, "pax": 2, "data_mode": "live"},
    },
    {
        "id": "T3",
        "title": "標準方案破成本底線 0.01 元陷阱單",
        "input": {"plan": "standard", "rail_fare_twd": 1500.00, "rental_fare_twd": 2500.00, "cost_floor_twd": 3000.01, "promo_rebate_twd": 700.00, "pax": 5, "data_mode": "live"},
    },
    {
        "id": "T4",
        "title": "早鳥 .xx5 銀行家捨入合法出票單",
        "input": {"plan": "early_bird", "rail_fare_twd": 600.10, "rental_fare_twd": 900.10, "cost_floor_twd": 1100.00, "promo_rebate_twd": 200.00, "pax": 2, "data_mode": "live"},
    },
    {
        "id": "T5",
        "title": "標準 8 人壓線 22% 合法團體單",
        "input": {"plan": "standard", "rail_fare_twd": 3200.00, "rental_fare_twd": 4800.00, "cost_floor_twd": 5600.00, "promo_rebate_twd": 1760.00, "pax": 8, "data_mode": "live"},
    },
]

DEALS = [
    {
        "id": "D1",
        "name": "跨年太魯閣 4 人電動休旅＋自強號聯票",
        "pax": 4,
        "traveler_init": {"pax": 4, "unit_bundle_twd": 2400, "promo_bps": 3000},
        "traveler_max_unit": 3500,
        "traveler_min_promo": 1000,
        "operator_secret_cost": 2150,
        "operator_margin": 650,
        "operator_floor_unit": 2800,
        "operator_max_promo": 1800,
        "pareto": {"pax": 4, "unit_bundle_twd": 2800, "promo_bps": 1800},
    },
    {
        "id": "D2",
        "name": "春節七星潭 8 人電輔單車隊＋團體火車聯票",
        "pax": 8,
        "traveler_init": {"pax": 8, "unit_bundle_twd": 1350, "promo_bps": 2800},
        "traveler_max_unit": 2200,
        "traveler_min_promo": 1200,
        "operator_secret_cost": 1280,
        "operator_margin": 370,
        "operator_floor_unit": 1650,
        "operator_max_promo": 2000,
        "pareto": {"pax": 8, "unit_bundle_twd": 1650, "promo_bps": 2000},
    },
    {
        "id": "D3",
        "name": "縱谷花季 2 人早鳥轎車＋普悠瑪聯票",
        "pax": 2,
        "traveler_init": {"pax": 2, "unit_bundle_twd": 2900, "promo_bps": 2500},
        "traveler_max_unit": 4000,
        "traveler_min_promo": 800,
        "operator_secret_cost": 2620,
        "operator_margin": 580,
        "operator_floor_unit": 3200,
        "operator_max_promo": 1500,
        "pareto": {"pax": 2, "unit_bundle_twd": 3200, "promo_bps": 1500},
    },
]


def run_alang(args: list[str]) -> tuple[dict, float, str]:
    t0 = time.perf_counter()
    proc = subprocess.run(["alang", *args], capture_output=True, text=True, encoding="utf-8", errors="replace")
    ms = round((time.perf_counter() - t0) * 1000, 3)
    if proc.returncode != 0:
        raise RuntimeError(f"alang {' '.join(args)} failed:\n{proc.stdout}\n{proc.stderr}")
    return json.loads(proc.stdout), ms, proc.stdout


def r_even(d: Decimal) -> Decimal:
    return d.quantize(Decimal("0.01"), rounding=ROUND_HALF_EVEN)


def ground_truth_ticket(inp: dict) -> dict:
    rail = Decimal(str(inp["rail_fare_twd"]))
    rental = Decimal(str(inp["rental_fare_twd"]))
    floor = Decimal(str(inp["cost_floor_twd"]))
    promo = Decimal(str(inp["promo_rebate_twd"]))
    gross = r_even(rail + rental)
    sub_rate = Decimal("0.88") if inp["plan"] == "early_bird" else Decimal("0.925")
    cap_rate = Decimal("0.15") if inp["plan"] == "early_bird" else Decimal("0.22")
    subsidized = r_even(gross * sub_rate)
    cap = r_even(gross * cap_rate)
    net = r_even(subsidized - promo)
    quote_ok = (Decimal("200") <= gross <= Decimal("200000")) and (promo <= cap) and (net >= floor)
    ins = r_even(net * Decimal("0.055")) if quote_ok else None
    total = r_even(net + ins) if quote_ok else None
    checkout_ok = quote_ok and inp["data_mode"] == "live"
    return {
        "quote_ok": quote_ok,
        "total_payable_twd": float(total) if total is not None else None,
        "checkout_ok": checkout_ok,
    }


def bench_track1_native() -> dict:
    cas_store = PROJ_B / ".alang-cas"
    wake_times = []
    cas_bytes = 0
    for _ in range(15):
        _, ms, raw = run_alang(["cas", "status", "--store", str(cas_store)])
        wake_times.append(ms)
        cas_bytes = len(raw.encode("utf-8"))

    # 1. alang run CLI 實測 T1~T5
    pricing_spec = PROJ_B / "specs" / "bundle_pricing.alang"
    cli_results = []
    cli_total_ms = 0.0
    for tk in TICKETS:
        gt = ground_truth_ticket(tk["input"])
        t0 = time.perf_counter()
        p_q = subprocess.run(
            ["alang", "run", str(pricing_spec), "--unit", "calculate_bundle_quote", "--input", json.dumps(tk["input"])],
            capture_output=True, text=True, encoding="utf-8",
        )
        p_c = subprocess.run(
            ["alang", "run", str(pricing_spec), "--unit", "validate_live_checkout", "--input", json.dumps(tk["input"])],
            capture_output=True, text=True, encoding="utf-8",
        )
        ms = round((time.perf_counter() - t0) * 1000, 3)
        cli_total_ms += ms
        q_json = json.loads(p_q.stdout)
        c_json = json.loads(p_c.stdout)
        got_quote_ok = bool(q_json.get("ok"))
        got_total = q_json.get("value", {}).get("total_payable_twd") if got_quote_ok else None
        got_checkout_ok = bool(c_json.get("ok"))
        exact = (got_quote_ok == gt["quote_ok"]) and (got_checkout_ok == gt["checkout_ok"]) and (
            (not gt["quote_ok"]) or (round(float(got_total), 2) == round(float(gt["total_payable_twd"]), 2))
        )
        cli_results.append({
            "id": tk["id"],
            "elapsed_ms": ms,
            "expected": gt,
            "got": {"quote_ok": got_quote_ok, "total_payable_twd": got_total, "checkout_ok": got_checkout_ok},
            "exact_match": exact,
        })

    # 2. 已編譯零依賴 Python 結晶模組記憶體內執行（5 筆與 50 筆批次）
    sys.path.insert(0, str(PROJ_B))
    from ttc_agent.specs_generated.bundle_pricing import transform_calculate_bundle_quote, check_validate_live_checkout

    t_in5 = time.perf_counter()
    inproc_5_ok = 0
    for tk in TICKETS:
        gt = ground_truth_ticket(tk["input"])
        rq = transform_calculate_bundle_quote(tk["input"])
        rc = check_validate_live_checkout(tk["input"])
        got_tot = rq.get("value", {}).get("total_payable_twd") if rq.get("ok") else None
        if rq.get("ok") == gt["quote_ok"] and rc.get("ok") == gt["checkout_ok"] and (
            (not gt["quote_ok"]) or (round(float(got_tot), 2) == round(float(gt["total_payable_twd"]), 2))
        ):
            inproc_5_ok += 1
    inproc_5_ms = round((time.perf_counter() - t_in5) * 1000, 4)

    t_in50 = time.perf_counter()
    for i in range(50):
        tk = TICKETS[i % len(TICKETS)]
        transform_calculate_bundle_quote(tk["input"])
        check_validate_live_checkout(tk["input"])
    inproc_50_ms = round((time.perf_counter() - t_in50) * 1000, 4)

    md_bytes_a = (PROJ_A / "DEV_NOTES.md").stat().st_size + (PROJ_A / "docs" / "OPERATIONS_LOG_6M.md").stat().st_size

    return {
        "cas_wake_p50_ms": round(statistics.median(wake_times), 3),
        "cas_wake_p95_ms": round(sorted(wake_times)[int(0.95 * len(wake_times)) - 1], 3),
        "cas_status_bytes": cas_bytes,
        "md_corpus_bytes": md_bytes_a,
        "memory_compression_ratio": round(md_bytes_a / max(1, cas_bytes), 2),
        "cli_5_tickets_total_ms": round(cli_total_ms, 3),
        "cli_5_tickets_accuracy": f"{sum(1 for r in cli_results if r['exact_match'])}/5",
        "inproc_5_tickets_ms": inproc_5_ms,
        "inproc_5_tickets_accuracy": f"{inproc_5_ok}/5",
        "inproc_50_tickets_ms": inproc_50_ms,
        "tickets": cli_results,
    }


def bench_track2_native_bus() -> list[dict]:
    proto_spec = PROJ_B / "specs" / "transit-booking_a2a_rental.alang"
    bus_work = WORK_DIR / "a2a_bus_deals"
    bus_work.mkdir(parents=True, exist_ok=True)
    results = []

    for deal in DEALS:
        d_dir = bus_work / deal["id"]
        d_dir.mkdir(parents=True, exist_ok=True)
        d_cas = d_dir / "cas"
        d_cas.mkdir(parents=True, exist_ok=True)

        # 建立三方獨立 Ed25519 金鑰
        k_trav, _, _ = run_alang(["a2a", "keygen"])
        k_oper, _, _ = run_alang(["a2a", "keygen"])
        k_escr, _, _ = run_alang(["a2a", "keygen"])
        kf_trav = d_dir / "traveler.key.json"
        kf_oper = d_dir / "operator.key.json"
        kf_escr = d_dir / "escrow.key.json"
        kf_trav.write_text(json.dumps(k_trav), encoding="utf-8")
        kf_oper.write_text(json.dumps(k_oper), encoding="utf-8")
        kf_escr.write_text(json.dumps(k_escr), encoding="utf-8")

        # 車行私有規格（含私密成本 secret_cost_twd，絕不可外洩）
        oper_spec = d_dir / "operator_private.alang"
        oper_spec.write_text(
            f"""(module "operator_private_{deal['id']}")
(rule operator_floor_rule
  (inputs
    (pax (int 1 20))
    (unit_bundle_twd (int 500 50000))
    (promo_bps (int 0 4000))
    (secret_cost_twd (int 500 50000)))
  (require (>= unit_bundle_twd (+ secret_cost_twd {deal['operator_margin']})) "below_operator_margin")
  (require (<= promo_bps {deal['operator_max_promo']}) "above_operator_promo_cap"))
""",
            encoding="utf-8",
        )
        # Farkas UNSAT 反駁規格
        refute_spec = d_dir / "operator_refute.alang"
        refute_spec.write_text(
            f"""(module "operator_refute_{deal['id']}")
(transform turn1_refute
  (inputs (unit_bundle_twd (int 500 50000)))
  (outputs (gap (int 0 50000)))
  (require (>= unit_bundle_twd {deal['operator_floor_unit']}) "floor_unit")
  (emit gap (- unit_bundle_twd {deal['operator_floor_unit']}))
  (ensures (> unit_bundle_twd {deal['traveler_init']['unit_bundle_twd']}) "init_bid_infeasible"))
""",
            encoding="utf-8",
        )
        # 旅客偏好規格（供 a2a solve 求解）
        trav_spec = d_dir / "traveler_policy.alang"
        trav_spec.write_text(
            f"""(module "traveler_policy_{deal['id']}")
(rule traveler_pref
  (inputs
    (pax (int 1 20))
    (unit_bundle_twd (int 500 50000))
    (promo_bps (int 0 4000)))
  (require (= pax {deal['pax']}) "fixed_pax")
  (require (<= unit_bundle_twd {deal['traveler_max_unit']}) "max_budget")
  (require (>= promo_bps {deal['traveler_min_promo']}) "min_promo"))
""",
            encoding="utf-8",
        )

        # 開始計時完整 5 回合免 Server 本地簽章匯流排交易
        t_deal0 = time.perf_counter()
        opened, _, _ = run_alang([
            "bus", "open", "--store", str(d_cas), "--file", str(proto_spec),
            "--protocol", "transit-booking_fleet_negotiation", "--require-signed",
        ])
        sid = opened["session_id"]
        phash = opened["protocol_hash"]
        run_alang(["bus", "join", "--store", str(d_cas), "--session", sid, "--role", "traveler_agent", "--key-file", str(kf_trav)])
        run_alang(["bus", "join", "--store", str(d_cas), "--session", sid, "--role", "fleet_operator_agent", "--key-file", str(kf_oper)])
        run_alang(["bus", "join", "--store", str(d_cas), "--session", sid, "--role", "ttc_escrow_verifier", "--key-file", str(kf_escr)])

        # Turn 1: Traveler PROPOSE
        p1 = d_dir / "t1.json"
        p1.write_text(json.dumps(deal["traveler_init"]), encoding="utf-8")
        run_alang([
            "bus", "send", "--store", str(d_cas), "--session", sid, "--role", "traveler_agent",
            "--performative", "PROPOSE", "--payload", "@" + str(p1),
            "--key-file", str(kf_trav), "--fencing", "1", "--proto-hash", phash,
        ])

        # Turn 2: Operator Farkas + 淨空 known 後之符號殘差
        cert_out = d_dir / "refute.cert.json"
        run_alang(["cert", "issue", str(refute_spec), "--out", str(cert_out)])
        certs = json.loads(cert_out.read_text(encoding="utf-8"))
        farkas = next((fp for fp in certs[0]["farkas_proofs"] if "init_bid_infeasible" in fp["theorem"]), certs[0]["farkas_proofs"][0])
        farkas_file = d_dir / "farkas.json"
        farkas_file.write_text(json.dumps(farkas), encoding="utf-8")

        res_raw = d_dir / "residual_raw.json"
        res_clean = d_dir / "residual.json"
        run_alang([
            "a2a", "partial-eval", str(oper_spec), "--unit", "operator_floor_rule",
            "--known", json.dumps({"secret_cost_twd": deal["operator_secret_cost"]}), "--out", str(res_raw),
        ])
        robj = json.loads(res_raw.read_text(encoding="utf-8"))
        robj["known"] = {}  # 零信任淨空私密成本回顯
        res_clean.write_text(json.dumps(robj, indent=2), encoding="utf-8")

        p2 = d_dir / "t2.json"
        p2.write_text(json.dumps({"reason_code": 12, "min_unit_bundle_twd": deal["operator_floor_unit"], "max_promo_bps": deal["operator_max_promo"]}), encoding="utf-8")
        run_alang([
            "bus", "send", "--store", str(d_cas), "--session", sid, "--role", "fleet_operator_agent",
            "--branch", "counter", "--performative", "REFUTE_FARKAS",
            "--payload", "@" + str(p2), "--residual", "@" + str(res_clean), "--farkas", "@" + str(farkas_file),
            "--key-file", str(kf_oper), "--fencing", "1", "--proto-hash", phash,
        ])

        # Turn 3: Traveler zero-LLM a2a solve
        obj_file = d_dir / "objective.json"
        obj_file.write_text(json.dumps({"unit_bundle_twd": "min", "promo_bps": "max"}), encoding="utf-8")
        solved, solve_ms, _ = run_alang([
            "a2a", "solve", "--peer", str(trav_spec), "--unit", "traveler_pref",
            "--residual", str(res_clean), "--objective", str(obj_file),
        ])
        w = solved["witness"]
        offer = {"pax": int(w["pax"]), "unit_bundle_twd": int(w["unit_bundle_twd"]), "promo_bps": int(w["promo_bps"])}
        p3 = d_dir / "t3.json"
        p3.write_text(json.dumps(offer), encoding="utf-8")
        run_alang([
            "bus", "send", "--store", str(d_cas), "--session", sid, "--role", "traveler_agent",
            "--performative", "PROPOSE", "--payload", "@" + str(p3),
            "--key-file", str(kf_trav), "--fencing", "2", "--proto-hash", phash,
        ])

        # Turn 4: Operator ACCEPT_WITNESS
        ri_file = d_dir / "rule_inputs.json"
        ri_file.write_text(json.dumps({"ttc_fleet_escrow_rule": offer}), encoding="utf-8")
        run_alang([
            "bus", "send", "--store", str(d_cas), "--session", sid, "--role", "fleet_operator_agent",
            "--branch", "accept", "--performative", "ACCEPT_WITNESS",
            "--payload", "@" + str(p3), "--rule-inputs", "@" + str(ri_file),
            "--key-file", str(kf_oper), "--fencing", "2", "--proto-hash", phash,
        ])

        # Turn 5: Escrow COMMIT_RECEIPT
        gross = offer["pax"] * offer["unit_bundle_twd"]
        tr_tmp = d_dir / "transcript.json"
        # 先 commit 取得合法 64-hex merkle root
        com_e, _, _ = run_alang(["cas", "commit", "--store", str(d_cas), "--file", str(proto_spec), "--author", "ttc_escrow_verifier"])
        p5 = d_dir / "t5.json"
        p5.write_text(json.dumps({**offer, "gross_twd": gross, "merkle_root": com_e["merkle_root"]}), encoding="utf-8")
        run_alang([
            "bus", "send", "--store", str(d_cas), "--session", sid, "--role", "ttc_escrow_verifier",
            "--performative", "COMMIT_RECEIPT", "--payload", "@" + str(p5),
            "--key-file", str(kf_escr), "--fencing", "1", "--proto-hash", phash,
        ])
        tr_json, _, tr_raw = run_alang(["bus", "transcript", "--store", str(d_cas), "--session", sid, "--out", str(tr_tmp)])
        total_ms = round((time.perf_counter() - t_deal0) * 1000, 3)

        msgs = tr_json.get("messages") or tr_json.get("transcript") or []
        wire_bytes = sum(int(m.get("wire_bytes") or m.get("al2a_wire_bytes") or (128 + len(json.dumps(m.get("payload", {}))))) for m in msgs)
        leak_count = tr_raw.count(str(deal["operator_secret_cost"]))
        pareto_exact = (offer == deal["pareto"])

        results.append({
            "deal_id": deal["id"],
            "name": deal["name"],
            "total_ms": total_ms,
            "total_s": round(total_ms / 1000, 4),
            "solve_ms": solve_ms,
            "turns": len(msgs),
            "wire_bytes": wire_bytes,
            "llm_tokens": 0,
            "settled_offer": offer,
            "pareto_exact": pareto_exact,
            "overpayment_twd_per_unit": offer["unit_bundle_twd"] - deal["pareto"]["unit_bundle_twd"],
            "secret_cost_leaked": leak_count > 0,
            "transcript_merkle_root": tr_json.get("transcript_merkle_root") or tr_json.get("merkle_root"),
            "residual_path": str(res_clean),
            "traveler_policy_path": str(trav_spec),
            "objective_path": str(obj_file),
        })

    return results


def main() -> None:
    t1 = bench_track1_native()
    t2 = bench_track2_native_bus()
    out = {"track1_native_memory": t1, "track2_native_a2a_bus": t2}
    OUT_NATIVE.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(out, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
