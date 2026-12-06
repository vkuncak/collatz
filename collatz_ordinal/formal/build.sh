#!/usr/bin/env bash
set -euo pipefail

# Usage: ./build.sh /path/to/jech-formal /path/to/lake
# The repository must be checked out at the pinned revision. Lean 4.36.0
# is selected by that repository's lean-toolchain file.
COLLATZ_FORMAL_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
COLLATZ_JECH_REPO="${1:-$COLLATZ_FORMAL_DIR/jech-formal}"
COLLATZ_LAKE="${2:-$COLLATZ_FORMAL_DIR/lean-4.36.0-linux/bin/lake}"
COLLATZ_PIN=d1e620e5f5ba43c73579f1689542a2fde6886944

test "$(git -C "$COLLATZ_JECH_REPO" rev-parse HEAD)" = "$COLLATZ_PIN"
cd -- "$COLLATZ_JECH_REPO"
"$COLLATZ_LAKE" build > "$COLLATZ_FORMAL_DIR/upstream_build.log" 2>&1

for COLLATZ_MODULE in CollatzFirstDescent CollatzArithmetic CollatzCalibration; do
  "$COLLATZ_LAKE" env bash -c '
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    shift
    exec lean "$@"
  ' _ "$COLLATZ_FORMAL_DIR" -R "$COLLATZ_FORMAL_DIR" \
    -o "$COLLATZ_FORMAL_DIR/$COLLATZ_MODULE.olean" \
    "$COLLATZ_FORMAL_DIR/$COLLATZ_MODULE.lean" \
    > "$COLLATZ_FORMAL_DIR/$COLLATZ_MODULE.build.log" 2>&1
done

"$COLLATZ_LAKE" env bash -c '
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  shift
  exec lean "$@"
' _ "$COLLATZ_FORMAL_DIR" -R "$COLLATZ_FORMAL_DIR" \
  "$COLLATZ_FORMAL_DIR/CollatzAudit.lean" \
  > "$COLLATZ_FORMAL_DIR/axiom_audit.log" 2>&1

"$COLLATZ_LAKE" env lean --version > "$COLLATZ_FORMAL_DIR/lean_version.txt"
"$COLLATZ_LAKE" --version > "$COLLATZ_FORMAL_DIR/lake_version.txt"
python3 "$COLLATZ_FORMAL_DIR/receipt.py"
