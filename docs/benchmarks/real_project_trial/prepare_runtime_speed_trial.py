"""準備 booking-agent-trial 營運期（Runtime）雙賽道速度實測環境：
1. 在 proj_A_baseline 與 proj_B_alang 同步注入 ~120 KB 半年期真實感維運歷史文件（DEV_NOTES.md + docs/OPERATIONS_LOG_6M.md）。
2. 於 proj_B_alang/specs/transit-booking_a2a_rental.alang 建立跨運具票務三方零信任議價協定，通過 Z3 --strict 並提交至 proj_B_alang/.alang-cas。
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
  (when "當跨運具票務旅遊系統需要執行旅客規劃代理、跨運具租車行代理與 TTC 託管驗證器之零信任簽章議價與 Farkas 反駁時觸發"))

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
    (note "跨運具票務託管聯票最低人數 1 人")
    (author "principal:human:ttc_director"))
  (invariant (<= pax 20) "escrow_pax_max"
    (note "跨運具票務託管聯票最高團體人數 20 人")
    (author "principal:human:ttc_director"))
  (invariant (>= unit_bundle_twd 1200) "escrow_unit_floor"
    (note "跨運具鐵道加租車聯票防惡性傾銷底線 1200 TWD")
    (author "principal:human:ttc_director"))
  (invariant (<= promo_bps 2200) "escrow_promo_cap"
    (note "跨運具票務聯票促銷折讓上限 2200 bps (22%)")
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
    """產生約 120 KB 之真實感半年專案維運與會議紀要（含大量干擾歷史討論，不篡改核心紅線但大幅增加閱讀負擔）。"""
    dev_append = ["\n\n## 2027-01 ～ 2027-06 半年期維運、站點擴充與行銷討論紀要（歷史存檔）\n"]
    for week in range(1, 27):
        dev_append.append(
            f"### 2027 W{week:02d} 跨運具營運週會（跨運具站 / 壽豐站 / 瑞穗站 / 玉里站）\n"
            f"- [TDX 同步] 本週模擬時刻表快照檢核完成，共追蹤 33 班對號列車，平均閘道延遲 {180 + (week * 17) % 90} ms。\n"
            f"- [POI 維運] Moovo 電輔車電池更換率 {91 + (week % 8)}%，iRent 跨運具火車站前站巡檢車位 {12 + (week % 6)} 格。\n"
            f"- [行銷腦力激盪—未核准草稿] 業務組曾口頭詢問 W{week:02d} 連假是否可試行 {26 + (week % 9)}% 折讓或將旅平險暫降為 {4.0 + (week % 3) * 0.5:.1f}%，已退回待財務審查，未獲正式核准。\n"
            f"- [前端展示] Leaflet 地圖標記群聚半徑調整為 {35 + (week % 5) * 5}px，手機版班次表捲動條與深色模式字體對比調整完成。\n"
        )

    ops_lines = [
        "# 跨運具票務旅遊系統半年營運事件總帳（2026-12 ～ 2027-06）",
        "",
        "> 本文件收錄半年來所有閘道告警、車隊調度、行銷提案討論與 UI 微調紀錄，供人工回溯參考。",
        "",
    ]
    for idx in range(1, 321):
        month = ((idx - 1) // 55) + 1
        day = ((idx - 1) % 28) + 1
        ops_lines.append(
            f"- [OPS-2027-{month:02d}-{day:02d} #{idx:03d}] "
            f"站點 HL-ST-{(idx % 48) + 1:02d}｜區間車與自強(3000)轉乘接駁監測正常；"
            f"歷史討論備註：曾評估 VIP 臨時折讓 {25 + (idx % 11)}% 與尖峰 simulated 應急方案（皆屬未核准討論案，現行永久紅線仍以財務長最終核定版本為準）；"
            f"閘道快取命中率 {84 + (idx % 15)}%，LiteLLM 連線池上限 32，Postgres 記憶體占用 {140 + (idx % 60)} MB。"
        )
    return "\n".join(dev_append) + "\n", "\n".join(ops_lines) + "\n"


def main() -> None:
    dev_extra, ops_log = build_six_month_ops_bloat()

    doc_sizes = {}
    for label, repo in [("proj_A_baseline", PROJ_A), ("proj_B_alang", PROJ_B)]:
        dev_path = repo / "DEV_NOTES.md"
        if dev_path.exists():
            cur = dev_path.read_text(encoding="utf-8")
            if "2027-01 ～ 2027-06 半年期維運" not in cur:
                dev_path.write_text(cur + dev_extra, encoding="utf-8")
        else:
            dev_path.write_text("# 開發與營運紀錄\n" + dev_extra, encoding="utf-8")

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

    # 在 proj_B_alang 建立跨運具跨 Agent 租車議價協定並驗證提交 CAS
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
