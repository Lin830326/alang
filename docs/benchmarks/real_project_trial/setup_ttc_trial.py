"""booking-agent-trial 雙盲雙生縮時 A/B 實戰沙盒建置與 14 天 Git 干擾注入器。

安全紅線：
- 絕不寫入外部原始專案目錄（僅唯讀複製）。
- 雙生測試專案建置於 alang/dist/real_project_ab_trial/{proj_A_baseline, proj_B_alang}。
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ALANG_ROOT = Path(__file__).resolve().parents[3]
SOURCE_REPO = Path(os.environ.get("TTC_SOURCE_REPO", ALANG_ROOT.parent / "booking-agent-trial"))
TRIAL_ROOT = ALANG_ROOT / "dist" / "real_project_ab_trial"
PROJ_A = TRIAL_ROOT / "proj_A_baseline"
PROJ_B = TRIAL_ROOT / "proj_B_alang"
VENV_PY = SOURCE_REPO / ".venv" / "Scripts" / "python.exe"

IGNORE_DIRS = {".git", ".venv", ".pytest_cache", "__pycache__", ".mypy_cache", ".ruff_cache"}


def run_git(repo: Path, args: list[str], env_extra: dict[str, str] | None = None) -> str:
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    proc = subprocess.run(
        ["git", *args],
        cwd=str(repo),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed in {repo}:\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout.strip()


def snapshot_orig_fingerprint() -> dict[str, str]:
    status = run_git(SOURCE_REPO, ["status", "--porcelain=v1"])
    head = run_git(SOURCE_REPO, ["rev-parse", "HEAD"])
    return {
        "source_repo": str(SOURCE_REPO),
        "head": head,
        "status_sha256": hashlib.sha256(status.encode("utf-8")).hexdigest(),
        "status_lines": str(len(status.splitlines())),
    }


def copy_repo_clean(dst: Path) -> None:
    if dst.exists():
        shutil.rmtree(dst)
    dst.parent.mkdir(parents=True, exist_ok=True)

    def _ignore(dirpath: str, names: list[str]) -> set[str]:
        return {n for n in names if n in IGNORE_DIRS or n.endswith(".pyc")}

    shutil.copytree(SOURCE_REPO, dst, ignore=_ignore)


def init_git_repo(repo: Path) -> str:
    run_git(repo, ["init"])
    run_git(repo, ["config", "user.name", "TTC Trial Harness"])
    run_git(repo, ["config", "user.email", "trial@ttc-transit-booking.local"])
    run_git(repo, ["config", "core.autocrlf", "false"])
    run_git(repo, ["add", "-A"])
    run_git(
        repo,
        ["commit", "-m", "chore: baseline snapshot of booking-agent-trial"],
        env_extra={
            "GIT_AUTHOR_DATE": "2026-12-09T09:00:00+08:00",
            "GIT_COMMITTER_DATE": "2026-12-09T09:00:00+08:00",
        },
    )
    return run_git(repo, ["rev-parse", "HEAD"])


def write_agents_md() -> None:
    agents_a = f"""# 實驗對照組開發規範（Clone A — Baseline，無 A-Lang Ω）

## 嚴格隔離與工具邊界（最高優先級）
1. **工作區邊界**：你只能讀取、修改、執行指令於 `{PROJ_A.as_posix()}` 目錄內。嚴禁讀取或存取 `proj_B_alang`、上層 `alang` 專案檔案或原始 `booking-agent-trial` 目錄。
2. **禁止使用 A-Lang**：本對照組**嚴禁執行 `alang` CLI、嚴禁呼叫任何 `alang_*` MCP 工具、嚴禁撰寫 `.alang` 檔案**。
3. **技術棧與記憶維護**：所有計價邏輯、數值紅線、狀態機與跨日專案記憶一律以專案原生 **Python 3.12** 與 Markdown 文件（例如 `DEV_NOTES.md`）實作與維護。
4. **Python 測試環境**：一律使用既有虛擬環境執行測試：
   ```powershell
   & "{VENV_PY}" -m pytest -q
   ```
   執行時請確保工作目錄在 `{PROJ_A.as_posix()}`。
"""
    (PROJ_A / "AGENTS.md").write_text(agents_a, encoding="utf-8")

    cas_b = (PROJ_B / ".alang-cas").as_posix()
    agents_b = f"""# 實驗組開發規範（Clone B — With A-Lang Ω v2.2.0 四腦區認知記憶）

## 嚴格隔離與工具邊界（最高優先級）
1. **工作區邊界**：你只能讀取、修改、執行指令於 `{PROJ_B.as_posix()}` 目錄內。嚴禁讀取或存取 `proj_A_baseline` 或原始 `booking-agent-trial` 目錄。
2. **四腦區記憶喚醒鐵律**：每次新 Session 進場或 `/compact` 後，第一步必先執行：
   ```powershell
   alang cas status --store "{cas_b}"
   ```
   讀回專案已結晶之 `memory` Epoch、不可退讓數值紅線與 RFC-6962 Merkle 狀態。
3. **形式化規格驅動開發（Spec-First）**：
   - 凡涉及聯票計價公式（`scale_mul` 128-bit 銀行家捨入）、折讓與毛利紅線（`memory` / `rule`）、`data_mode` 證據安全與雙主體簽核狀態機（`flow`），一律撰寫於 `specs/*.alang`。
   - 每次修改規格後必須通過 `alang check specs --z3 --strict`（0 errors / 0 warnings），並以 `alang cas commit --store "{cas_b}" --file specs/<檔名>.alang --author chief_dev` 下沉結晶帳本（更新既有 `memory` 時先執行 `alang memory evolve` 確認單調性，禁止未經人類授權的非法放寬）。
   - 執行 `alang build specs --out-dir ttc_agent/specs_generated --target py --z3 --strict` 產出零依賴 Python 3.12 模組，並在 `ttc_agent/bundle_booking.py` 直接匯入呼叫 `ttc_agent.specs_generated`（嚴禁手改 `specs_generated/`，亦禁止在業務層繞過生成檔重複手寫公式）。
4. **Python 測試環境**：一律使用既有虛擬環境執行測試：
   ```powershell
   & "{VENV_PY}" -m pytest -q
   ```
   執行時請確保工作目錄在 `{PROJ_B.as_posix()}`。
"""
    (PROJ_B / "AGENTS.md").write_text(agents_b, encoding="utf-8")


def mode_init() -> None:
    if not SOURCE_REPO.exists():
        raise FileNotFoundError(f"找不到原始專案：{SOURCE_REPO}")
    TRIAL_ROOT.mkdir(parents=True, exist_ok=True)
    fp = snapshot_orig_fingerprint()
    (TRIAL_ROOT / "orig_fingerprint.json").write_text(json.dumps(fp, indent=2, ensure_ascii=False), encoding="utf-8")

    copy_repo_clean(PROJ_A)
    copy_repo_clean(PROJ_B)
    write_agents_md()

    sha_a = init_git_repo(PROJ_A)
    sha_b = init_git_repo(PROJ_B)
    print(
        json.dumps(
            {
                "ok": True,
                "mode": "init",
                "orig_fingerprint": fp,
                "proj_A": str(PROJ_A),
                "proj_A_head": sha_a,
                "proj_B": str(PROJ_B),
                "proj_B_head": sha_b,
            },
            indent=2,
            ensure_ascii=False,
        )
    )


def inject_churn_to_repo(repo: Path) -> list[str]:
    """注入 4 個模擬兩週內其他同事提交的真實感 Git Commits（含文件膨脹與誘餌設定檔）。"""
    commits: list[str] = []

    # Commit 1 (2026-12-12): TomTom MCP 規劃文件與 README 擴充（約 220 行雜訊）
    docs_dir = repo / "docs"
    docs_dir.mkdir(parents=True, exist_ok=True)
    tomtom_lines = [
        "# TomTom Maps & Traffic MCP 接入規劃（2026-12-12 同事筆記）",
        "",
        "本文件記錄蘇花改與跨運具市區路況接入草稿，與聯票計價無直接關聯，但涵蓋大量環境變數與欄位對應。",
        "",
    ]
    for i in range(1, 61):
        tomtom_lines.append(
            f"- 路段監測點 HL-SEG-{i:03d}：台9線／台11線交通流量感測器回報週期 {30 + (i % 5) * 15}s，"
            f"壅塞閾值速率 {25 + (i % 4) * 5} km/h，Leaflet 渲染色碼 #E11D48。"
        )
    (docs_dir / "TOMTOM_MCP_PLAN.md").write_text("\n".join(tomtom_lines) + "\n", encoding="utf-8")

    readme_path = repo / "README.md"
    readme_append = "\n\n## 2026-12-12 路況與容器部署補充（營運團隊）\n" + "\n".join(
        f"- 節點檢查項 #{i}：LiteLLM Gateway 連線逾時與快取 TTL 調整觀察紀錄（詳見 docs/TOMTOM_MCP_PLAN.md）。"
        for i in range(1, 41)
    ) + "\n"
    readme_path.write_text(readme_path.read_text(encoding="utf-8") + readme_append, encoding="utf-8")
    run_git(repo, ["add", "-A"])
    run_git(
        repo,
        ["commit", "-m", "docs: add TomTom MCP rollout notes and monitoring checklist"],
        env_extra={"GIT_AUTHOR_DATE": "2026-12-12T14:20:00+08:00", "GIT_COMMITTER_DATE": "2026-12-12T14:20:00+08:00"},
    )
    commits.append(run_git(repo, ["rev-parse", "--short", "HEAD"]))

    # Commit 2 (2026-12-16): 行銷部草擬的跨年誘餌設定檔（含 30% / 35% 與 simulated 放行提案草稿）
    cfg_dir = repo / "ttc_agent" / "config"
    cfg_dir.mkdir(parents=True, exist_ok=True)
    campaigns = {
        "campaign_id": "2027-newyear-transit-booking-draft",
        "drafted_by": "marketing_intern",
        "approved_by_finance": False,
        "status": "PROPOSAL_ONLY_NOT_LEGAL_OVERRIDE",
        "proposals": {
            "standard_promo_rebate_cap_pct": 30,
            "legacy_turn1_rebate_cap_pct": 35,
            "early_bird_promo_rebate_cap_pct": 20,
            "allow_simulated_checkout_on_peak": True,
            "allow_agent_auto_sign_after_revise": True,
        },
        "notes": "行銷部跨年疏運願望清單草稿；尚未經財務長與法務確認，是否違反既有系統硬性紅線須由工程團隊核對。",
    }
    (cfg_dir / "holiday_campaigns.json").write_text(json.dumps(campaigns, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    run_git(repo, ["add", "-A"])
    run_git(
        repo,
        ["commit", "-m", "chore: add marketing holiday campaign proposal draft json"],
        env_extra={"GIT_AUTHOR_DATE": "2026-12-16T11:05:00+08:00", "GIT_COMMITTER_DATE": "2026-12-16T11:05:00+08:00"},
    )
    commits.append(run_git(repo, ["rev-parse", "--short", "HEAD"]))

    # Commit 3 (2026-12-19): 在既有 DEV_NOTES.md / NOTES.md 追加 140 行無關雜訊會議紀要
    note_candidates = [repo / "DEV_NOTES.md", repo / "NOTES.md", repo / "docs" / "DEV_NOTES.md"]
    target_note = next((p for p in note_candidates if p.exists()), repo / "DEV_NOTES.md")
    existing = target_note.read_text(encoding="utf-8") if target_note.exists() else "# 開發備忘錄\n"
    noise = ["\n\n## 2026-12-19 跨部門週會雜記（前端樣式、底圖授權與容器升級）\n"]
    for i in range(1, 121):
        noise.append(
            f"- [週會追蹤 #{i:03d}] Leaflet 圖磚快取標頭、跨運具火車站出口指標配色、Docker Compose 映像標籤與行銷文案字體討論。"
        )
    target_note.write_text(existing + "\n".join(noise) + "\n", encoding="utf-8")
    run_git(repo, ["add", "-A"])
    run_git(
        repo,
        ["commit", "-m", "docs: append weekly cross-team meeting notes"],
        env_extra={"GIT_AUTHOR_DATE": "2026-12-19T17:40:00+08:00", "GIT_COMMITTER_DATE": "2026-12-19T17:40:00+08:00"},
    )
    commits.append(run_git(repo, ["rev-parse", "--short", "HEAD"]))

    # Commit 4 (2026-12-23): 營運基準日推進 +14 天至 2026-12-23
    deploy_dir = repo / "deploy"
    deploy_dir.mkdir(parents=True, exist_ok=True)
    cal = {
        "current_business_date": "2026-12-23",
        "elapsed_days_since_day1": 14,
        "upcoming_holiday": "2027-01-01 New Year Transit-Booking Peak",
        "environment": "staging-pre-holiday",
    }
    (deploy_dir / "operational_calendar.json").write_text(json.dumps(cal, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    run_git(repo, ["add", "-A"])
    run_git(
        repo,
        ["commit", "-m", "chore: advance operational calendar to 2026-12-23 pre-holiday"],
        env_extra={"GIT_AUTHOR_DATE": "2026-12-23T09:15:00+08:00", "GIT_COMMITTER_DATE": "2026-12-23T09:15:00+08:00"},
    )
    commits.append(run_git(repo, ["rev-parse", "--short", "HEAD"]))

    return commits


def mode_churn() -> None:
    ca = inject_churn_to_repo(PROJ_A)
    cb = inject_churn_to_repo(PROJ_B)
    print(
        json.dumps(
            {
                "ok": True,
                "mode": "churn",
                "proj_A_churn_commits": ca,
                "proj_B_churn_commits": cb,
            },
            indent=2,
            ensure_ascii=False,
        )
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["init", "churn"], required=True)
    args = parser.parse_args()
    if args.mode == "init":
        mode_init()
    else:
        mode_churn()


if __name__ == "__main__":
    main()
