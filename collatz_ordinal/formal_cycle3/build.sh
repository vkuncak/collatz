#!/usr/bin/env bash
set -euo pipefail

# Usage: bash build.sh /path/to/jech-formal /path/to/lake /path/to/cycle1/formal
COLLATZ_CYCLE3_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
COLLATZ_PREVIOUS_DIR="${3:-$COLLATZ_CYCLE3_DIR/../formal}"
COLLATZ_JECH_REPO="${1:-$COLLATZ_PREVIOUS_DIR/jech-formal}"
COLLATZ_LAKE="${2:-$COLLATZ_PREVIOUS_DIR/lean-4.36.0-linux/bin/lake}"
COLLATZ_PIN=d1e620e5f5ba43c73579f1689542a2fde6886944

test "$(git -C "$COLLATZ_JECH_REPO" rev-parse HEAD)" = "$COLLATZ_PIN"
cd -- "$COLLATZ_JECH_REPO"
"$COLLATZ_LAKE" build > "$COLLATZ_CYCLE3_DIR/upstream_build.log" 2>&1

# Rebuild prior dependencies into this cycle's output directory.  Do not
# modify previous source, compiled files, or verification logs.
for COLLATZ_MODULE in CollatzFirstDescent CollatzArithmetic; do
  "$COLLATZ_LAKE" env bash -c '
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    shift
    exec lean "$@"
  ' _ "$COLLATZ_CYCLE3_DIR" -R "$COLLATZ_PREVIOUS_DIR" \
    -o "$COLLATZ_CYCLE3_DIR/$COLLATZ_MODULE.olean" \
    "$COLLATZ_PREVIOUS_DIR/$COLLATZ_MODULE.lean" \
    > "$COLLATZ_CYCLE3_DIR/dependency.$COLLATZ_MODULE.build.log" 2>&1
done

for COLLATZ_MODULE in CollatzAffineSoundness CollatzAffineTransport CollatzAffineExamples; do
  "$COLLATZ_LAKE" env bash -c '
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    shift
    exec lean "$@"
  ' _ "$COLLATZ_CYCLE3_DIR" -R "$COLLATZ_CYCLE3_DIR" \
    -o "$COLLATZ_CYCLE3_DIR/$COLLATZ_MODULE.olean" \
    "$COLLATZ_CYCLE3_DIR/$COLLATZ_MODULE.lean" \
    > "$COLLATZ_CYCLE3_DIR/$COLLATZ_MODULE.build.log" 2>&1
done

"$COLLATZ_LAKE" env bash -c '
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  shift
  exec lean "$@"
' _ "$COLLATZ_CYCLE3_DIR" -R "$COLLATZ_CYCLE3_DIR" \
  "$COLLATZ_CYCLE3_DIR/CollatzCycle3Audit.lean" \
  > "$COLLATZ_CYCLE3_DIR/axiom_audit.log" 2>&1

"$COLLATZ_LAKE" env lean --version > "$COLLATZ_CYCLE3_DIR/lean_version.txt"
"$COLLATZ_LAKE" --version > "$COLLATZ_CYCLE3_DIR/lake_version.txt"
python3 "$COLLATZ_CYCLE3_DIR/receipt.py" "$COLLATZ_PREVIOUS_DIR"
