# Independent review of the finite-phase manuscript

**Mathematical PASS, with two wording recommendations.** Reviewed
`research_report/sections/finite_phase_units.tex` in the separated-blocks
worktree, SHA-256
`a7e0c8b1144ebf1b9915edcafee6cc11ca5bbb83a487f44066928d8b37700e3d`.
No manuscript edits were made by this reviewer.

The cleared transition equation, rank `2s+1`, complete three-term
nondegeneracy audit, ESS count, functional zero-edge graph, and exact
dyadic transport agree with the independently reviewed research note.
Fixed centers and prime sets, positivity, terminal oddness, the distinct
transition requirement, and the separate repeated-cycle limitation are
all retained.

Both source-height inequalities have correct proofs. The real-height
recursion is `i_next <= kappa*i+H`; the separate integer recursion is
`i_next <= 2*i+floor(H)`. The final zero run accounts for the +1 in
the number of states. The escape-count corollary correctly charges at
most two edges to each uncovered state and correctly uses distinct
starting states before applying the finite solution count.

The reset family is correct, including its binary pattern, initial
precision three, first valuation one, and subsequent `(1,2)^(2k+1)`
prefix. It is explicitly related to the earlier resonance obstruction
rather than presented as a new general reset theorem. The example
retains source-height dependence and makes no whole-family termination
claim.

The simplified residual estimate is valid:

    (3^(L+2)+93)/64 < 3^L

is equivalent to `93 < 55*3^L`, which holds for every integer L>=1.
The slope comparison with `17/8` is correct, and the unknown maximum
exceptional starting value remains separate from the effective solution
count. No unproved finite-dictionary coverage implication is inserted.

## Wording recommendations

1. The last paragraph says the finite controls verify "both source-height
   budgets". Both exact drivers directly check the integer budget and
   its valuation identities; they do not numerically certify the real
   logarithmic inequality. Prefer "the integer source-height budget and
   the exact identities underlying the real bound". The real bound has
   its written proof and independent mathematical review.
2. In the reset example, "all displayed states remain above z_k" includes
   the initial state itself. "All displayed states remain at least z_k"
   states the intended non-descent condition exactly.

These are validation/scope wording changes, not defects in the proofs.

## Independent artifacts available for integration

- `RESET_BUDGET_AND_SOURCE_HEIGHT.md`
- `verify_reset_budget.py`
- `reset_budget_receipt.json`
- `FINITE_CENTER_INDEPENDENT_REVIEW.md`
- `PHASE_MANUSCRIPT_REVIEW.md`

All are in `separated-blocks-drafts/periodic_shadow_bounds/`. The
verification receipt records 906,020 overlapping exact assertions,
including 12,800 optimized phase-labelled prefixes. No formal-proof
assistant, external peer review, or universal Collatz proof is claimed.
