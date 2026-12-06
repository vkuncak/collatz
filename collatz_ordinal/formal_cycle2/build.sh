#!/usr/bin/env bash
set -euo pipefail

# Usage: bash build.sh /path/to/jech-formal /path/to/lake /path/to/cycle1/formal
COLLATZ_CYCLE2_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
COLLATZ_PREVIOUS_DIR="${3:-$COLLATZ_CYCLE2_DIR/../formal}"
COLLATZ_JECH_REPO="${1:-$COLLATZ_PREVIOUS_DIR/jech-formal}"
COLLATZ_LAKE="${2:-$COLLATZ_PREVIOUS_DIR/lean-4.36.0-linux/bin/lake}"
COLLATZ_PIN=d1e620e5f5ba43c73579f1689542a2fde6886944

test "$(git -C "$COLLATZ_JECH_REPO" rev-parse HEAD)" = "$COLLATZ_PIN"
cd -- "$COLLATZ_JECH_REPO"
"$COLLATZ_LAKE" build > "$COLLATZ_CYCLE2_DIR/upstream_build.log" 2>&1

# Rebuild dependencies into the cycle2 directory.  Prior source files,
# compiled files, and verification logs are never modified.
for COLLATZ_MODULE in CollatzFirstDescent CollatzArithmetic CollatzCalibration; do
  "$COLLATZ_LAKE" env bash -c '
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    shift
    exec lean "$@"
  ' _ "$COLLATZ_CYCLE2_DIR" -R "$COLLATZ_PREVIOUS_DIR" \
    -o "$COLLATZ_CYCLE2_DIR/$COLLATZ_MODULE.olean" \
    "$COLLATZ_PREVIOUS_DIR/$COLLATZ_MODULE.lean" \
    > "$COLLATZ_CYCLE2_DIR/dependency.$COLLATZ_MODULE.build.log" 2>&1
done

for COLLATZ_MODULE in CollatzBasinRank CollatzCheckpoints; do
  "$COLLATZ_LAKE" env bash -c '
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    shift
    exec lean "$@"
  ' _ "$COLLATZ_CYCLE2_DIR" -R "$COLLATZ_CYCLE2_DIR" \
    -o "$COLLATZ_CYCLE2_DIR/$COLLATZ_MODULE.olean" \
    "$COLLATZ_CYCLE2_DIR/$COLLATZ_MODULE.lean" \
    > "$COLLATZ_CYCLE2_DIR/$COLLATZ_MODULE.build.log" 2>&1
done

"$COLLATZ_LAKE" env bash -c '
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  shift
  exec lean "$@"
' _ "$COLLATZ_CYCLE2_DIR" -R "$COLLATZ_CYCLE2_DIR" \
  "$COLLATZ_CYCLE2_DIR/CollatzCycle2Audit.lean" \
  > "$COLLATZ_CYCLE2_DIR/axiom_audit.log" 2>&1

"$COLLATZ_LAKE" env lean --version > "$COLLATZ_CYCLE2_DIR/lean_version.txt"
"$COLLATZ_LAKE" --version > "$COLLATZ_CYCLE2_DIR/lake_version.txt"
python3 "$COLLATZ_CYCLE2_DIR/receipt.py" "$COLLATZ_PREVIOUS_DIR"
