# Independent internal review of strategy and depth transcription

Date: 8 December 2026. Reviewer: renewal recovery agent, separate from
the strategy contribution's author. This is an internal mathematical,
code, and transcription review, not external peer review or Lean
verification. Exact reviewed input hashes are in
[strategy_review.json](strategy_review.json).

## Scope and result

The reviewed sources are the strategy proof, its fresh verifier and
receipt, both report fragments, and the published terminal-depth proof.
The review passes. No mathematical correction was required.

The relative closure theorem uses sound identities of actual iterates,
including every integer and branch condition. Strong induction on the
smaller input is valid even if the certificate joins a later point of
that smaller trajectory: after reaching one, the shortcut cycle
1 -> 2 -> 1 ensures that later points also reach one. The theorem
does not prove either coverage premise, does not require the smaller
input to stay inside the frontier, and does not assert that the
prescribed source family is counterexample-complete.

The all-one continuation retains the original coefficient and carry.
The carry range is exactly h=1,...,d, giving
2/(3Gamma_p)*(1-(2/3)^d); the omitted initial increment is not
silently restored. Integer slack starts at least 50 and is
nondecreasing. This proves B_*=0, at most one short final truncated
block, and failure of the critical total. The actual base valuation
after the protected prefix is two, so the proposed first one-valued
checkpoint is even. The note and fragment explicitly distinguish this
formal control from an actual source orbit.

The depth transcription matches the published proof's phase restriction
and six unequal weights. Eligible minimum levels are 0,1,3,4; the
maximizing lengths concern excess over lambda*t, not total block
cost. The level-four row correctly uses internal length two.
Level-six blocks are cheap, the final possibly truncated block needs
no extra guard, and subtracting the original initial carry gives the
stated full ledger.

The sufficient weighted budgets, direct m/29 comparison, and
3400m alternative have the correct constants and size thresholds.
The finite r=12 comparison only proves a lower size bound for
nonbase prescribed parameters; it does not materialize a nonbase
trajectory. Every source-count premise remains explicitly unproved.

## Fresh checker review

I read the complete verifier, ran its three control functions without
calling the receipt-writing entry point, and compared the resulting
category counter with the saved receipt. All **4,392** assertions pass,
and all six recorded input hashes match current files. The receipt
was not overwritten. This rerun is not counted a second time in the
checkpoint total.

I independently recomputed the largest weight, the direct-comparison
slope 3353/176175000, constant 329784481/48600000, and first
positive margin 25363/1409400000 at m=356538. The finite controls
use exact rational arithmetic and explicitly mark arbitrary larger
L paths as formal. They do not certify universal coverage.

No report PDF image was reviewed as part of this source review.
Rendered-page review is a separate integration task.
