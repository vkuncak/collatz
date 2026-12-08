# Renewal carry priced by terminal depth

Date: 8 December 2026. Baseline: merged PR #33,
`47174a6d1089bac15c7f910cd7122cc40e57f62e`.

## Outcome

The new [proof](TERMINAL_DEPTH_BUDGET.md) strengthens the conditional
upper-bound interface while retaining the exact source, original target,
clock, coefficient, guards, and terminal congruence.

- Above the cheap per-visit rate `lambda=211/19440`, only selected short
  renewals ending at slack levels zero through five need an extra charge.
- Their integer prices are `(100304,79648,58048,44592,20652,12821)` over
  the common denominator `311040`. Level-six terminal blocks are cheap.
- The sufficient weighted target is `sum(w_sigma*R_sigma)<=2652m-3376`
  for the stronger upper bound `Delta_e<m/60`.
- Comparing directly with the necessary strict-loss lower bound shows
  that `29*B_*<=m` would already exclude retained loss failures for
  `m>=356538`. Every nonbase certified parameter meets that threshold.

**The prescribed-source count and weighted budget remain unproved.**
This supplies a more permissive sufficient condition, not a universal
actual-source upper bound or a proof of Collatz. The `m/29` condition
need not prove the stronger `m/60` estimate.

## Goal, verification, and continuation

[GOAL_AND_WORKFLOW.md](GOAL_AND_WORKFLOW.md) records the user's ultimate
proof goal and authorization for autonomous stacked PR checkpoints.
[PROVENANCE.md](PROVENANCE.md) distinguishes inherited inputs and the new
lead derivation. [ARITHMETIC_REVIEW.md](ARITHMETIC_REVIEW.md) records the
independent internal proof and checker review.

Run from the repository root:

    python research_directions/renewal-depth-budget-2026-12-08/verify_terminal_budget.py

The [validation record](validation.json) reports **23,028 exact finite
assertions** on rational price/threshold arithmetic, **5,536** positive
formal blocks at exact mechanical phases, and **200** guarded prefixes
of the actual accessible base source. Repeated runs are not counted again.
The ordinary proof establishes the uniform implication. These controls
are not a new historical-suite or Lean replay, or a nonbase trajectory.

The next stacked checkpoint studies changing-slack mechanical families,
long-past-word capacity for the selected terminal visits, and the exact
logical gates from this source-family problem to universal coverage.
The current compiled 406-page report still represents PR #33; this proof
is complete here and will be integrated in the next report checkpoint.
