# Residual proof review and verification scope

Date: 8 December 2026. The bound theorem set is accepted with the
stated hypotheses and the explicit remaining coverage gap.

| Component | Primary controls | Independent controls | Review bindings |
|---|---:|---:|---:|
| Arithmetic inverse family and depth barrier | 1,266 | 462 | 7 |
| Descending exit refinements and length bound | 18,188 | 215 | 9 |
| Combined scope and root synthesis | — | 137 | 15 |
| Total | 19,454 | 814 | 31 |

The uniform claims have ordinary proofs in the two authored notes.
Finite controls are not substitutes for those proofs. The three
independent internal reviews do not replay or recount the authored
controls, and none claims external peer review or Lean verification.

The [arithmetic review](review/ARITHMETIC_REVIEW.md) independently
reconstructs reversed forward affine words, derives the source
congruences, checks complete progression guards and strict size,
and retains the r=8 failure and two-arm scope controls.

The [dynamics review](review/DYNAMICS_REVIEW.md) uses independent
one-bit parity lifting. It checks exact ceiling boundaries, whole
progressions, same-set returns, the one-refinement count and the
common remainder. In particular, an h=14 example descends on its
fifth exit halving; the uniform no-descent prefix is asserted only
for h>=15.

The [combined review](review/global_review.md) checks the logical
distinction between direct ancestors and general mergers, the
location of a common checkpoint relative to the expanding stretch,
the source conditions on the descending refinements, and the
noncoverage of the new explicit rules. The root README was corrected
to impose its ternary source condition jointly with the binary
word before claiming a return to S. No unresolved mathematical
correction remains in the bound theorem set.

The aggregate verifies all 1,079 parent source hashes and all 41
files of the frozen sufficient-set parent component, then replays
the two primary and three independent suites with stable receipts.
Historical research suites and Lean are not replayed.

## Late follow-up record

[FOLLOWUP_NOTE.md](FOLLOWUP_NOTE.md) preserves a recursive-prefix
idea communicated after the above reviews. Its algebra was checked
in the ongoing discussion by the arithmetic and dynamics agents,
but it is explicitly outside the currently bound theorem set,
controls and report. It is not used in any current proof. This
provenance prevents a late chat-only candidate from silently becoming
an established dependency; a next checkpoint can develop and review
it separately.

## Limits retained

The positive rules cover specified progressions and one binary
refinement inside each exit class. They do not cover all remaining
sources. The length obstructions are scoped lower bounds, not a
proof that variable-length certificates cannot succeed. The common
no-descent prefix is finite for each input. Universal smaller-S
merger coverage and the Collatz conjecture remain unproved.
