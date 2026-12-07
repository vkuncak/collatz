# First-branch integration review

Reviewed on 2026-12-07, read only, in
`/workspace/scratch/bfca78c554f6/collatz-source-height-gap`.

Reviewer: source-arithmetic assistant component. This is internal
mathematical cross-review, not external peer review or formal verification.

## Outcome

**The integration passes after the small corrections listed below, which
were reported to the parent and confirmed in the working tree.** No
substantive proof error or invalid transfer to the actual residual source
was found. No repository files were edited by this reviewer.

Reviewed all requested sections:

- `source_height_gap.tex`
- `height_selection_and_debt.tex`
- `source_gap_appendix.tex`
- `real_exact_mean.tex`
- `real_lower_tails.tex`
- `real_support_carries.tex`
- `deep_conductors.tex`

The four detailed appendix proof fragments initially matched their
previously reviewed drafts exactly. The new main wrapper, summary table,
height/debt argument, and appendix wrapper were read in full.

## Corrections found and confirmed resolved

1. The main table now cites `depth:log-extension` as a **Corollary**,
   and `depth:boundary-subsequence` and `depth:boundary-all-lengths`
   as **Propositions**. `depth:near-budget` is correctly a Theorem.
2. The exact-mean finite-resonance proof now calls
   `sourcecyl:finite-counterexample` an **Example**.
3. The height-selection example includes `k=2`, whose source is one.
   Its closing sentence now correctly says that every first step reaches
   one, with **strict source descent only when k>=4**.

## Source selection and original-target checks

The ordinary height selector is exact under its stated condition
`h=bitlen(y0)<=s`. The representatives of the retained class are
`y0+j*2^h`; only the first is below `2^h`. The actual word is present
precisely when its actual total equals the specified total. The fiber
cardinality, normalized interval length `2^(-u)`, and discrepancy lower
bound `1/(2M0)` are all consistent.

Continuing Syracuse iteration at one with valuation two makes these
all-depth statements well defined. This convention does not manufacture
strict descent at one, and the corrected example now makes that explicit.

The censored restart remains a positive rational with denominator at most
three. The first actual endpoint gives `3*zeta>=2N-1`, which justifies its
separate first correction factor. The subsequent product uses actual odd
inputs at least `N`. The upper product, offset bound, and logarithmic
target-debt inequality have the correct factors and signs.

The contrapositive is stated correctly: if the upper product falls below
`N`, some actual checkpoint has descended by the end of the suffix. It
does not incorrectly assert that the final endpoint itself must be below
`N` after an earlier descent. The formal endpoint test retains the
original target through `G=N-Lambda*zeta`; contraction relative to the
restart is not substituted for that test. The optional integer-induction
argument is limited to the case where the restart is an ordinary integer.

The explicit residual example at `r=2` checks exactly: the source,
valuations `(1,2,5)`, three odd endpoints, numerator `27*y0+23`, and
comparison against `256*N` are correct. It demonstrates unpaid original
target debt without claiming failure of eventual descent.

## Residual cutoff and balance comparison

The source-height bounds `h>=L`, `b0+h<kappa*L-1`, and `h<n` follow
from the displayed source formula. They ensure every total `s>=n`
permits the source-height selector. The sharper half-precision statement
under `s/n>kappa` also follows.

At shortcut time `h`, the strict source cut correctly counts `p+1` odd
inputs. The affine bound gives `kappa*p>L-1-kappa`; combined with the
height bound, it yields precisely the displayed cutoff-drift inequality,
including its `+b0-kappa+1` constant.

The uncensored survival estimate and exact source logarithm retain the
original `N=2^L-1`. The two thresholds differ by
`5-kappa-epsilon_r-correction`, and the stated bounds below one quarter
for each small term are valid for `L>=7`. Thus the minimal cutoff count
does not give a new survival-compatible supercritical range. The
comparison with the existing balance margin uses the correct inequality
`3^25<2^40`.

The deficient-total sum is an exact zero-or-one count, not an estimate of
that indicator. The final joint restriction explicitly retains the
source cylinder, ordinary height, actual path guards, and original target.

## Summary table and scope

The table preserves the distinct quantifiers:

- The logarithmic extension is uniform for a fixed compact supercritical
  mean interval and fixed `D`, with every fixed inverse-power exponent.
- Exact-boundary nondecay is on a positive-density set relative to the
  admissible lengths `m=bN,u=aN` for each fixed rational mean.
- For means at least two, every sufficiently large admissible pair has
  a witness at **some** conductor within bounded loss below the boundary.
- The positive-kernel result gives a polynomially large coefficient after
  the permitted conductor reduction; it does not assert a primitive
  witness at each original conductor without that reduction.

The main text correctly warns that the mean-above-two obstruction does
not cover all deficient residual totals, whose asymptotic upper mean is
`32/17`. It also distinguishes full real support and approximate terminal
integrality from the exact carry lattice. The `O(L)` carry window is
restricted to actual path guards and the stated near-crossing regime.

Two optional exposition refinements were suggested, but are not needed
for correctness: explicitly announce before the table that compact
intervals and `D` are fixed; and display the chosen conductor in its
one-sided interval below the boundary instead of `boundary+O(1)`.
The existing conclusion already states that the witness is existential
and lies below the boundary.

The unproved analytic statement is uniform decay through the full
fixed-linear-slack range. Its initial logarithmic portion is already
covered by the positive extension. Calling the whole extension problem
open should not be read as denying that proved subrange.

## Dependencies and notation

A recursive input scan found **65 included TeX files**, no duplicate
labels, and no missing labels. All seven requested sections are included.
The `bitlen` operator is defined, and the `rstationjoint2026` bibliography
key is present. The support attribution remains scoped to paper 19/v2's
fair greedy construction; no unaudited synchronization or trace input
has entered this first branch.

The local uses of `b` as an adjusted word and `b0` as the initial
two-adic valuation are distinct. The use of `kappa=log_2(3)` remains
consistent with the preceding sections. No notation collision affecting
a statement or proof was found.
