"""Prepare the booking-agent-trial Runtime dual-track speed benchmark environment:
1. Inject ~120 KB of realistic 6-month operational history docs (DEV_NOTES.md + docs/OPERATIONS_LOG_6M.md) into both proj_A_baseline and proj_B_alang.
2. Create a 3-party zero-trust transit-booking rental negotiation protocol in proj_B_alang/specs/transit-booking_a2a_rental.alang, verify with Z3 --strict, and commit to proj_B_alang/.alang-cas.
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

ALANG_ROOT = Path(__file__).resolve().parents[3]
TRIAL_ROOT = ALANG_ROOT / "dist" / "real_project_ab_trial"
PROJ_A = TRIAL_ROOT / "proj_A_baseline"
PROJ_B = TRIAL_ROOT / "proj_B_alang"

TRANSIT_BOOKING_A2A_SPEC = """(module "transit-booking_a2a_rental")

(skill "transit-booking-a2a-rental"
  (when "Trigger when the transit-booking travel system runs zero-trust signed negotiation and Farkas refutation across traveler, fleet operator, and TTC escrow verifier agents"))

(type FleetBid
  (record
    (pax (int 1 20))
    (unit_bundle_twd (int 500 50000))
    (promo_bps (int 0 4000))))

(type FleetCounter
  (record
    (reason_code (int 1 99))
    (min_unit_bundle_twd (int 500 50000))
    (max_promo_bps (int 0 4000))))

(type EscrowVoucher
  (record
    (pax (int 1 20))
    (unit_bundle_twd (int 500 50000))
    (promo_bps (int 0 4000))
    (gross_twd (int 500 1000000))
    (merkle_root (str 64 64))))

(memory ttc_fleet_escrow_memory
  (epoch 1)
  (parent_hash "genesis")
  (evolution tighten)
  (inputs
    (pax (int 0 40))
    (unit_bundle_twd (int 500 50000))
    (promo_bps (int 0 4000)))
  (invariant (>= pax 1) "escrow_pax_min"
    (note "Minimum passenger count for transit-booking escrow bundle is 1")
    (author "principal:human:ttc_director"))
  (invariant (<= pax 20) "escrow_pax_max"
    (note "Maximum group passenger count for transit-booking escrow bundle is 20")
    (author "principal:human:ttc_director"))
  (invariant (>= unit_bundle_twd 1200) "escrow_unit_floor"
    (note "Anti-dumping unit price floor for rail+rental bundle is 1200 TWD")
    (author "principal:human:ttc_director"))
  (invariant (<= promo_bps 2200) "escrow_promo_cap"
    (note "Maximum promotional rebate cap for transit-booking bundle is 2200 bps (22%)")
    (author "principal:human:ttc_director")))

(rule ttc_fleet_escrow_rule
  (inputs
    (pax (int 0 40))
    (unit_bundle_twd (int 500 50000))
    (promo_bps (int 0 4000)))
  (require (>= pax 1) "pax_below_min")
  (require (<= pax 20) "pax_above_max")
  (require (>= unit_bundle_twd 1200) "unit_below_escrow_floor")
  (require (<= promo_bps 2200) "promo_above_22pct_cap"))

(protocol transit-booking_fleet_negotiation
  (roles traveler_agent fleet_operator_agent ttc_escrow_verifier)
  (budget max_turns 6)
  (deadline_ms 120000)
  (step s1 (from traveler_agent) (to fleet_operator_agent) (msg ProposeFleetBid FleetBid))
  (choice (at fleet_operator_agent)
    (branch accept
      (step s2 (from fleet_operator_agent) (to ttc_escrow_verifier) (msg LockFleetDeal FleetBid) (requires_rule ttc_fleet_escrow_rule))
      (step s3 (from ttc_escrow_verifier) (to traveler_agent) (msg IssueVoucher EscrowVoucher)))
    (branch counter
      (step s_counter (from fleet_operator_agent) (to traveler_agent) (msg RefuteWithResidual FleetCounter))
      (loop_to s1 (uses_budget max_turns)))
    (branch abort
      (step s_abort (from fleet_operator_agent) (to traveler_agent) (msg AbortNegotiation FleetCounter)))))
"""


def build_six_month_ops_bloat() -> tuple[str, str]:
    """Generate ~120 KB of realistic 6-month project operations and meeting notes (with distractor discussions that do not alter core invariants but heavily increase reading overhead)."""
    dev_append = ["\n\n## 2027-01 to 2027-06 Six-Month Operations, Station Rollout & Marketing Notes (Historical Archive)\n"]
    for week in range(1, 27):
        dev_append.append(
            f"### 2027 W{week:02d} Transit Ops Weekly Sync (Central / Shoufeng / Ruisui / Yuli Stations)\n"
            f"- [TDX Sync] Simulated timetable snapshot check passed for 33 express trains, avg gateway latency {180 + (week * 17) % 90} ms.\n"
            f"- [POI Ops] Moovo e-bike battery swap rate {91 + (week % 8)}%, iRent station-front lot inspection {12 + (week % 6)} bays.\n"
            f"- [Marketing Brainstorm - Unapproved Draft] Sales verbally asked whether W{week:02d} holiday could trial a {26 + (week % 9)}% rebate or temporarily lower travel insurance to {4.0 + (week % 3) * 0.5:.1f}%; returned pending finance review, NOT approved.\n"
            f"- [Frontend Display] Leaflet map marker cluster radius tuned to {35 + (week % 5) * 5}px; mobile timetable scrollbar and dark-mode contrast updated.\n"
        )

    ops_lines = [
        "# Transit-Booking System Six-Month Operational Event Ledger (2026-12 to 2027-06)",
        "",
        "> This file records six months of gateway alerts, fleet dispatch logs, marketing proposals, and UI tweaks for manual reference.",
        "",
    ]
    for idx in range(1, 321):
        month = ((idx - 1) // 55) + 1
        day = ((idx - 1) % 28) + 1
        ops_lines.append(
            f"- [OPS-2027-{month:02d}-{day:02d} #{idx:03d}] "
            f"Station HL-ST-{(idx % 48) + 1:02d} | Local and Express(3000) transfer monitoring normal; "
            f"historical note: discussed temporary VIP rebate {25 + (idx % 11)}% and peak simulated fallback (all unapproved drafts; active permanent redlines remain per CFO final sign-off); "
            f"gateway cache hit rate {84 + (idx % 15)}%, LiteLLM pool cap 32, Postgres RSS {140 + (idx % 60)} MB."
        )
    return "\n".join(dev_append) + "\n", "\n".join(ops_lines) + "\n"


def main() -> None:
    dev_extra, ops_log = build_six_month_ops_bloat()

    doc_sizes = {}
    for label, repo in [("proj_A_baseline", PROJ_A), ("proj_B_alang", PROJ_B)]:
        dev_path = repo / "DEV_NOTES.md"
        if dev_path.exists():
            cur = dev_path.read_text(encoding="utf-8")
            if "2027-01 to 2027-06 Six-Month Operations" not in cur:
                dev_path.write_text(cur + dev_extra, encoding="utf-8")
        else:
            dev_path.write_text("# Development & Operations Notes\n" + dev_extra, encoding="utf-8")

        docs_dir = repo / "docs"
        docs_dir.mkdir(parents=True, exist_ok=True)
        ops_path = docs_dir / "OPERATIONS_LOG_6M.md"
        ops_path.write_text(ops_log, encoding="utf-8")

        total_md_bytes = dev_path.stat().st_size + ops_path.stat().st_size
        doc_sizes[label] = {
            "dev_notes_bytes": dev_path.stat().st_size,
            "ops_log_6m_bytes": ops_path.stat().st_size,
            "total_md_memory_bytes": total_md_bytes,
            "estimated_md_tokens": round(total_md_bytes / 3.6),
        }

    # Create cross-agent transit-booking rental negotiation protocol in proj_B_alang, verify, and commit to CAS
    spec_path = PROJ_B / "specs" / "transit-booking_a2a_rental.alang"
    spec_path.write_text(TRANSIT_BOOKING_A2A_SPEC, encoding="utf-8")

    p_chk = subprocess.run(
        ["alang", "check", str(PROJ_B / "specs"), "--z3", "--strict"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if p_chk.returncode != 0:
        raise RuntimeError(f"alang check failed:\n{p_chk.stdout}\n{p_chk.stderr}")

    cas_store = PROJ_B / ".alang-cas"
    p_com = subprocess.run(
        ["alang", "cas", "commit", "--store", str(cas_store), "--file", str(spec_path), "--author", "ttc_director"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if p_com.returncode != 0:
        raise RuntimeError(f"alang cas commit failed:\n{p_com.stdout}\n{p_com.stderr}")

    p_st = subprocess.run(
        ["alang", "cas", "status", "--store", str(cas_store)],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    cas_status = json.loads(p_st.stdout)

    print(
        json.dumps(
            {
                "ok": True,
                "doc_sizes": doc_sizes,
                "specs_z3_strict_ok": json.loads(p_chk.stdout)["ok"],
                "specs_checked": json.loads(p_chk.stdout)["files_checked"],
                "cas_tree_size": cas_status["tree_size"],
                "cas_integrity_ok": cas_status["integrity_ok"],
                "cas_status_bytes": len(p_st.stdout.encode("utf-8")),
                "cas_estimated_tokens": round(len(p_st.stdout.encode("utf-8")) / 3.6),
            },
            indent=2,
            ensure_ascii=False,
        )
    )


if __name__ == "__main__":
    main()
