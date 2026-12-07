# Round 1: exact arithmetic classes and the literature boundary

This round starts from branch commit
`b20286b1cd877aade9d7944b9287964e57697125`. It leaves three proved
reductions and a corrected account of the external approximation results.
The mathematical claims below are ordinary proofs with exact computational
controls; they are not new Lean declarations.

For `L_r = 2*3^r+1`, `N_r = 2^L_r-1`, a smaller source reaching
`3^k*2^L_r-1` needs at least `k+r+2` odd steps. A fixed word and fixed
anchor index can work for at most one residual index. A single ternary
valuation of its ordered offset identifies that possible index. This is a
uniform obstruction to extending the prior positive example by a finite
catalogue of unchanged prefixes. See `prefixes/PREFIXES.md`.

At the second full checkpoint of `N_r`, every smaller two-phase source
has the same final even length as the original trajectory. Its long odd
length has deficit `K` in `1,...,r`; all other deficits are excluded.
For the remaining integral candidates, the source inequality is exactly
`3^h > 2^(h+b+1)`, and the surplus satisfies
`h > 1 + r*log(3)/log(3/2)`. Thus the unrestricted two-phase question
has been reduced to a precise set of congruences. See
`variable_phases/NOTE.md`.

For a general cofactor target `K*2^L-1`, an integral prefix of length
`t <= L` is automatically positive and realizes its word. Under the
short-word budget `3^(t-1) <= 2^L`, it is smaller than the Mersenne
source exactly when its coefficient contracts. This part needs no
irrationality estimate. See `literature/ELEMENTARY_COFACTOR.md`.

The literature audit separates cycle closure, effective logarithmic
separation, and fixed-dimensional unit-equation counts. In particular,
the ESS count is not an exponent bound, and the earlier six-phase
construction stays uniformly away from equal powers. The inspected
cycle papers do not imply a nonperiodic merger or universal coverage.
The audit also records the original Rhin chapter access limitation and
the exact universal statement available in a primary research application.
See `literature/LITERATURE_AUDIT.md` and `literature/SOURCES.md`.

## Checks and review

The prefix classifier was compared with direct inversion on 73,719
instances. Exact backward searches at `r=3`, anchors `k=1,2`, exhausted
all words through length 64 without a smaller source; this finite cap is
not a general exclusion. The phase algebra has 3,866 integral path
controls, additional positive general-exponent controls, and 128 exact
valuation/surplus checks. The elementary cofactor controls cover 85,974
instances, including 1,806 integral trajectories checked bit by bit.

The root reviewer read each proof, checked the integer-realization and
original-source comparisons, and compared the literature statements with
primary texts. The two classification components also received reciprocal
independent mathematical review. `proof_review.json` binds this review to
the component files without treating the finite checks as universal proofs.

## Decision for Round 2

Use the verified universal Rhin bound in the remaining close-power
regime; solve the reduced two-phase congruences with compressed exponents;
and test whether a repeated-block family escapes the fixed-prefix
obstruction. These are separate obligations. No universal residual
coverage is claimed by this round.
