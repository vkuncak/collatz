#!/usr/bin/env bash
set -euo pipefail

# Usage: bash build.sh /path/to/jech-formal /path/to/lake /path/to/collatz_ordinal
COLLATZ_CYCLE7_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
COLLATZ_PROJECT_DIR="${3:-$COLLATZ_CYCLE7_DIR/..}"
COLLATZ_JECH_REPO="${1:-$COLLATZ_PROJECT_DIR/formal/jech-formal}"
COLLATZ_LAKE="${2:-$COLLATZ_PROJECT_DIR/formal/lean-4.36.0-linux/bin/lake}"
COLLATZ_PIN=d1e620e5f5ba43c73579f1689542a2fde6886944

test "$(git -C "$COLLATZ_JECH_REPO" rev-parse HEAD)" = "$COLLATZ_PIN"
cd -- "$COLLATZ_JECH_REPO"
"$COLLATZ_LAKE" build > "$COLLATZ_CYCLE7_DIR/upstream_build.log" 2>&1

# Rebuild eight earlier modules into this new directory only.
for COLLATZ_RELATIVE in \
  formal/CollatzFirstDescent \
  formal/CollatzArithmetic \
  formal_cycle3/CollatzAffineSoundness \
  formal_cycle3/CollatzAffineTransport \
  formal_cycle3/CollatzAffineExamples \
  formal_cycle4/CollatzParityEvaluator \
  formal_cycle5/CollatzDyadicArithmetic \
  formal_cycle5/CollatzDyadicProgressions; do
  COLLATZ_MODULE="${COLLATZ_RELATIVE##*/}"
  COLLATZ_SOURCE_DIR="$COLLATZ_PROJECT_DIR/${COLLATZ_RELATIVE%/*}"
  "$COLLATZ_LAKE" env bash -c '
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    shift
    exec lean "$@"
  ' _ "$COLLATZ_CYCLE7_DIR" -R "$COLLATZ_SOURCE_DIR" \
    -o "$COLLATZ_CYCLE7_DIR/$COLLATZ_MODULE.olean" \
    "$COLLATZ_SOURCE_DIR/$COLLATZ_MODULE.lean" \
    > "$COLLATZ_CYCLE7_DIR/dependency.$COLLATZ_MODULE.build.log" 2>&1
done

for COLLATZ_MODULE in CollatzResidues CollatzResidueCertificates CollatzExactCutoff; do
  "$COLLATZ_LAKE" env bash -c '
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    shift
    exec lean "$@"
  ' _ "$COLLATZ_CYCLE7_DIR" -R "$COLLATZ_CYCLE7_DIR" \
    -o "$COLLATZ_CYCLE7_DIR/$COLLATZ_MODULE.olean" \
    "$COLLATZ_CYCLE7_DIR/$COLLATZ_MODULE.lean" \
    > "$COLLATZ_CYCLE7_DIR/$COLLATZ_MODULE.build.log" 2>&1
done

"$COLLATZ_LAKE" env bash -c '
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  shift
  exec lean "$@"
' _ "$COLLATZ_CYCLE7_DIR" -R "$COLLATZ_CYCLE7_DIR" \
  "$COLLATZ_CYCLE7_DIR/CollatzCycle7Audit.lean" \
  > "$COLLATZ_CYCLE7_DIR/axiom_audit.log" 2>&1

"$COLLATZ_LAKE" env lean --version > "$COLLATZ_CYCLE7_DIR/lean_version.txt"
"$COLLATZ_LAKE" --version > "$COLLATZ_CYCLE7_DIR/lake_version.txt"
python3 "$COLLATZ_CYCLE7_DIR/receipt.py" "$COLLATZ_PROJECT_DIR"
