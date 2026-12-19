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

assert_not_symlink() {
  local target="$1"
  if [[ -L "$target" ]]; then
    echo "ERROR: refusing to operate on symlink: $target" >&2
    exit 1
  fi
}

safe_copy_atomic() {
  local src="$1"
  local dst="$2"
  local parent
  parent="$(dirname "$dst")"
  assert_not_symlink "$parent"
  assert_not_symlink "$dst"
  mkdir -p "$parent"
  local tmp="${dst}.tmp.$$"
  cp "$src" "$tmp"
  mv -f "$tmp" "$dst"
}

assert_not_symlink "$BIN_DIR"
mkdir -p "$BIN_DIR"
assert_not_symlink "$EXE_PATH"

if [[ "$SKIP_BUILD" -eq 0 ]]; then
  if ! command -v go >/dev/null 2>&1; then
    echo "ERROR: Go toolchain not found. Install Go 1.24+ or pass --skip-build to use an explicit prebuilt binary." >&2
    exit 1
  fi
  if [[ ! -f "$REPO_ROOT/go/cmd/alang/main.go" ]]; then
    echo "ERROR: Go source entry not found at $REPO_ROOT/go/cmd/alang/main.go" >&2
    exit 1
  fi
  echo "Building alang -> $EXE_PATH ..."
  TMP_EXE="${EXE_PATH}.tmp.$$"
  trap 'rm -f "$TMP_EXE"' EXIT
  (cd "$REPO_ROOT/go" && go build -trimpath -ldflags="-s -w" -o "$TMP_EXE" ./cmd/alang)
  chmod +x "$TMP_EXE"
  assert_not_symlink "$EXE_PATH"
  mv -f "$TMP_EXE" "$EXE_PATH"
  trap - EXIT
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
    assert_not_symlink "$skill_root"
    assert_not_symlink "$skill_root/alang"
    assert_not_symlink "$skill_root/alang-memory"
    mkdir -p "$skill_root/alang" "$skill_root/alang-memory"
    safe_copy_atomic "$SKILL_SRC" "$skill_root/alang/SKILL.md"
    safe_copy_atomic "$MEMORY_SKILL_SRC" "$skill_root/alang-memory/SKILL.md"
    SYNCED+=("$skill_root/alang/SKILL.md" "$skill_root/alang-memory/SKILL.md")
  fi
done

echo ""
echo "=== A-Lang install summary ==="
if [[ -x "$EXE_PATH" && ! -L "$EXE_PATH" ]]; then
  echo "Binary  : $EXE_PATH ($("$EXE_PATH" version))"
elif [[ -L "$EXE_PATH" ]]; then
  echo "ERROR: refusing to execute symlink binary at $EXE_PATH" >&2
  exit 1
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
