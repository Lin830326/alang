#!/usr/bin/env bash
set -euo pipefail

BIN_DIR="${ALANG_BIN_DIR:-$HOME/.local/bin}"
SKIP_BUILD=0
TARGETS=()

while [[ $# -gt 0 ]]; do
  case "$1" in
    --bin-dir)
      BIN_DIR="$2"
      shift 2
      ;;
    --target)
      TARGETS+=("$2")
      shift 2
      ;;
    --skip-build)
      SKIP_BUILD=1
      shift
      ;;
    *)
      echo "Usage: $0 [--bin-dir <dir>] [--target agy|claude|codex]... [--skip-build]" >&2
      exit 2
      ;;
  esac
done

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SKILL_SRC="$REPO_ROOT/skills/alang/SKILL.md"
MEMORY_SKILL_SRC="$REPO_ROOT/skills/alang-memory/SKILL.md"
EXE_PATH="$BIN_DIR/alang"

if [[ ! -f "$SKILL_SRC" || ! -f "$MEMORY_SKILL_SRC" ]]; then
  echo "ERROR: SKILL.md not found under $REPO_ROOT/skills/" >&2
  exit 1
fi

mkdir -p "$BIN_DIR"

if [[ "$SKIP_BUILD" -eq 0 ]]; then
  if command -v go >/dev/null 2>&1 && [[ -f "$REPO_ROOT/go/cmd/alang/main.go" ]]; then
    echo "Building alang -> $EXE_PATH ..."
    (cd "$REPO_ROOT/go" && go build -trimpath -ldflags="-s -w" -o "$EXE_PATH" ./cmd/alang)
    chmod +x "$EXE_PATH"
  else
    echo "WARN: Go toolchain not found; skipping binary build." >&2
  fi
fi

EXPLICIT=1
if [[ "${#TARGETS[@]}" -eq 0 ]]; then
  EXPLICIT=0
  TARGETS=("agy" "claude" "codex")
fi

SYNCED=()
for t in "${TARGETS[@]}"; do
  case "$t" in
    agy)
      detect="$HOME/.gemini"
      skill_root="$HOME/.gemini/config/skills"
      ;;
    claude)
      detect="$HOME/.claude"
      skill_root="$HOME/.claude/skills"
      ;;
    codex)
      detect="$HOME/.codex"
      skill_root="$HOME/.codex/skills"
      ;;
    *)
      echo "WARN: unknown target '$t' (expected agy|claude|codex)" >&2
      continue
      ;;
  esac
  if [[ "$EXPLICIT" -eq 1 || -d "$detect" ]]; then
    mkdir -p "$skill_root/alang" "$skill_root/alang-memory"
    cp "$SKILL_SRC" "$skill_root/alang/SKILL.md"
    cp "$MEMORY_SKILL_SRC" "$skill_root/alang-memory/SKILL.md"
    SYNCED+=("$skill_root/alang/SKILL.md" "$skill_root/alang-memory/SKILL.md")
  fi
done

echo ""
echo "=== A-Lang install summary ==="
if [[ -x "$EXE_PATH" ]]; then
  echo "Binary  : $EXE_PATH ($("$EXE_PATH" version))"
else
  echo "Binary  : NOT INSTALLED ($EXE_PATH)"
fi
if command -v z3 >/dev/null 2>&1; then
  echo "Z3      : $(command -v z3)"
else
  echo "Z3      : not found in PATH (optional for --z3 proofs)"
fi
echo "Skills  :"
for s in "${SYNCED[@]:-}"; do
  [[ -n "$s" ]] && echo "  - $s"
done
echo ""
echo 'MCP config: command="alang", args=["mcp"]'
