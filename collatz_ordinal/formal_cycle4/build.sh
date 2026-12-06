#!/usr/bin/env bash
set -euo pipefail

# Usage: bash build.sh /path/to/jech-formal /path/to/lake /path/to/collatz_ordinal
COLLATZ_CYCLE4_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
COLLATZ_PROJECT_DIR="${3:-$COLLATZ_CYCLE4_DIR/..}"
COLLATZ_JECH_REPO="${1:-$COLLATZ_PROJECT_DIR/formal/jech-formal}"
COLLATZ_LAKE="${2:-$COLLATZ_PROJECT_DIR/formal/lean-4.36.0-linux/bin/lake}"
COLLATZ_PIN=d1e620e5f5ba43c73579f1689542a2fde6886944

test "$(git -C "$COLLATZ_JECH_REPO" rev-parse HEAD)" = "$COLLATZ_PIN"
cd -- "$COLLATZ_JECH_REPO"
"$COLLATZ_LAKE" build > "$COLLATZ_CYCLE4_DIR/upstream_build.log" 2>&1

# Every prior dependency is rebuilt into this new directory.  Source,
# compiled files, and verification logs from earlier cycles stay intact.
for COLLATZ_MODULE in CollatzFirstDescent CollatzArithmetic; do
  "$COLLATZ_LAKE" env bash -c '
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    shift
    exec lean "$@"
  ' _ "$COLLATZ_CYCLE4_DIR" -R "$COLLATZ_PROJECT_DIR/formal" \
    -o "$COLLATZ_CYCLE4_DIR/$COLLATZ_MODULE.olean" \
    "$COLLATZ_PROJECT_DIR/formal/$COLLATZ_MODULE.lean" \
    > "$COLLATZ_CYCLE4_DIR/dependency.$COLLATZ_MODULE.build.log" 2>&1
done

for COLLATZ_MODULE in CollatzAffineSoundness CollatzAffineTransport CollatzAffineExamples; do
  "$COLLATZ_LAKE" env bash -c '
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    shift
    exec lean "$@"
  ' _ "$COLLATZ_CYCLE4_DIR" -R "$COLLATZ_PROJECT_DIR/formal_cycle3" \
    -o "$COLLATZ_CYCLE4_DIR/$COLLATZ_MODULE.olean" \
    "$COLLATZ_PROJECT_DIR/formal_cycle3/$COLLATZ_MODULE.lean" \
    > "$COLLATZ_CYCLE4_DIR/dependency.$COLLATZ_MODULE.build.log" 2>&1
done

for COLLATZ_MODULE in CollatzParityEvaluator CollatzRecursiveDependencies; do
  "$COLLATZ_LAKE" env bash -c '
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    shift
    exec lean "$@"
  ' _ "$COLLATZ_CYCLE4_DIR" -R "$COLLATZ_CYCLE4_DIR" \
    -o "$COLLATZ_CYCLE4_DIR/$COLLATZ_MODULE.olean" \
    "$COLLATZ_CYCLE4_DIR/$COLLATZ_MODULE.lean" \
    > "$COLLATZ_CYCLE4_DIR/$COLLATZ_MODULE.build.log" 2>&1
done

"$COLLATZ_LAKE" env bash -c '
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  shift
  exec lean "$@"
' _ "$COLLATZ_CYCLE4_DIR" -R "$COLLATZ_CYCLE4_DIR" \
  "$COLLATZ_CYCLE4_DIR/CollatzCycle4Audit.lean" \
  > "$COLLATZ_CYCLE4_DIR/axiom_audit.log" 2>&1

"$COLLATZ_LAKE" env lean --version > "$COLLATZ_CYCLE4_DIR/lean_version.txt"
"$COLLATZ_LAKE" --version > "$COLLATZ_CYCLE4_DIR/lake_version.txt"
python3 "$COLLATZ_CYCLE4_DIR/receipt.py" "$COLLATZ_PROJECT_DIR"
