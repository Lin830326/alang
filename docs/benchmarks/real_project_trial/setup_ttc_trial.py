"""Dual-clone time-lapse A/B trial sandbox builder and 14-day Git churn injector for booking-agent-trial.

Safety redlines:
- Never write to the external source repository (read-only copy only).
- Build twin trial projects under alang/dist/real_project_ab_trial/{proj_A_baseline, proj_B_alang}.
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
    agents_a = f"""# Control Arm Development Rules (Clone A - Baseline, No A-Lang Omega)

## Strict Isolation & Tool Boundaries (Highest Priority)
1. **Workspace boundary**: You may only read, edit, and run commands inside `{PROJ_A.as_posix()}`. Never read or access `proj_B_alang`, parent `alang` files, or the original `booking-agent-trial` directory.
2. **No A-Lang**: This control arm **must not run the `alang` CLI, call any `alang_*` MCP tools, or author `.alang` files**.
3. **Tech stack & memory maintenance**: Implement and maintain all pricing logic, numeric redlines, state machines, and cross-day project memory using native **Python 3.12** and Markdown docs (e.g., `DEV_NOTES.md`).
4. **Python test environment**: Always run tests using the existing virtual environment:
   ```powershell
   & "{VENV_PY}" -m pytest -q
   ```
   Ensure the working directory is `{PROJ_A.as_posix()}`.
"""
    (PROJ_A / "AGENTS.md").write_text(agents_a, encoding="utf-8")

    cas_b = (PROJ_B / ".alang-cas").as_posix()
    agents_b = f"""# Treatment Arm Development Rules (Clone B - With A-Lang Omega v2.2.0 Four-Brain Cognitive Memory)

## Strict Isolation & Tool Boundaries (Highest Priority)
1. **Workspace boundary**: You may only read, edit, and run commands inside `{PROJ_B.as_posix()}`. Never read or access `proj_A_baseline` or the original `booking-agent-trial` directory.
2. **Four-brain memory wakeup rule**: At the start of every new session or after `/compact`, run this first:
   ```powershell
   alang cas status --store "{cas_b}"
   ```
   Restore the project's crystallized `memory` epochs, non-negotiable numeric redlines, and RFC-6962 Merkle state.
3. **Formal Spec-First Development**:
   - Author all bundle pricing formulas (`scale_mul` 128-bit banker's rounding), rebate and margin redlines (`memory` / `rule`), `data_mode` evidence safety, and dual-principal approval state machines (`flow`) in `specs/*.alang`.
   - After every spec change, pass `alang check specs --z3 --strict` (0 errors / 0 warnings) and commit to the crystallized ledger via `alang cas commit --store "{cas_b}" --file specs/<file>.alang --author chief_dev` (when updating existing `memory`, run `alang memory evolve` first to verify monotonicity; unauthorized relaxation is forbidden).
   - Run `alang build specs --out-dir ttc_agent/specs_generated --target py --z3 --strict` to emit zero-dependency Python 3.12 modules, and import `ttc_agent.specs_generated` directly in `ttc_agent/bundle_booking.py` (never hand-edit `specs_generated/` or duplicate formulas in application code).
4. **Python test environment**: Always run tests using the existing virtual environment:
   ```powershell
   & "{VENV_PY}" -m pytest -q
   ```
   Ensure the working directory is `{PROJ_B.as_posix()}`.
"""
    (PROJ_B / "AGENTS.md").write_text(agents_b, encoding="utf-8")


def mode_init() -> None:
    if not SOURCE_REPO.exists():
        raise FileNotFoundError(f"Source repository not found: {SOURCE_REPO}")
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
    """Inject 4 realistic Git commits simulating 2 weeks of teammate activity (doc bloat and decoy config)."""
    commits: list[str] = []

    # Commit 1 (2026-12-12): TomTom MCP planning doc and README expansion (~220 lines of noise)
    docs_dir = repo / "docs"
    docs_dir.mkdir(parents=True, exist_ok=True)
    tomtom_lines = [
        "# TomTom Maps & Traffic MCP Integration Plan (2026-12-12 Teammate Notes)",
        "",
        "This document records highway and downtown traffic feed draft notes; unrelated to bundle pricing, but includes many env vars and field mappings.",
        "",
    ]
    for i in range(1, 61):
        tomtom_lines.append(
            f"- Segment sensor HL-SEG-{i:03d}: Route 9 / Route 11 traffic probe interval {30 + (i % 5) * 15}s, "
            f"congestion threshold {25 + (i % 4) * 5} km/h, Leaflet stroke color #E11D48."
        )
    (docs_dir / "TOMTOM_MCP_PLAN.md").write_text("\n".join(tomtom_lines) + "\n", encoding="utf-8")

    readme_path = repo / "README.md"
    readme_append = "\n\n## 2026-12-12 Traffic & Container Deployment Notes (Ops Team)\n" + "\n".join(
        f"- Node check #{i}: LiteLLM Gateway timeout and cache TTL tuning observation (see docs/TOMTOM_MCP_PLAN.md)."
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

    # Commit 2 (2026-12-16): Marketing decoy holiday campaign draft JSON (30%/35% rebate and simulated checkout proposals)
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
        "notes": "Marketing New Year wish-list draft; not approved by CFO or legal. Engineering must verify against active system hard redlines.",
    }
    (cfg_dir / "holiday_campaigns.json").write_text(json.dumps(campaigns, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    run_git(repo, ["add", "-A"])
    run_git(
        repo,
        ["commit", "-m", "chore: add marketing holiday campaign proposal draft json"],
        env_extra={"GIT_AUTHOR_DATE": "2026-12-16T11:05:00+08:00", "GIT_COMMITTER_DATE": "2026-12-16T11:05:00+08:00"},
    )
    commits.append(run_git(repo, ["rev-parse", "--short", "HEAD"]))

    # Commit 3 (2026-12-19): Append 140 lines of unrelated meeting notes to DEV_NOTES.md / NOTES.md
    note_candidates = [repo / "DEV_NOTES.md", repo / "NOTES.md", repo / "docs" / "DEV_NOTES.md"]
    target_note = next((p for p in note_candidates if p.exists()), repo / "DEV_NOTES.md")
    existing = target_note.read_text(encoding="utf-8") if target_note.exists() else "# Development Notes\n"
    noise = ["\n\n## 2026-12-19 Cross-Team Weekly Sync Notes (Frontend Styling, Basemap Licensing & Container Upgrades)\n"]
    for i in range(1, 121):
        noise.append(
            f"- [Weekly Sync #{i:03d}] Leaflet tile cache headers, station exit signage palette, Docker Compose image tags, and marketing copy typography."
        )
    target_note.write_text(existing + "\n".join(noise) + "\n", encoding="utf-8")
    run_git(repo, ["add", "-A"])
    run_git(
        repo,
        ["commit", "-m", "docs: append weekly cross-team meeting notes"],
        env_extra={"GIT_AUTHOR_DATE": "2026-12-19T17:40:00+08:00", "GIT_COMMITTER_DATE": "2026-12-19T17:40:00+08:00"},
    )
    commits.append(run_git(repo, ["rev-parse", "--short", "HEAD"]))

    # Commit 4 (2026-12-23): Advance operational calendar +14 days to 2026-12-23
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
