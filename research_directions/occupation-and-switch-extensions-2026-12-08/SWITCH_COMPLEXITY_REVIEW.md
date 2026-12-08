# Independent internal review of the growing switch-complexity corollary

Date: 8 December 2026.

I reviewed `GROWING_SWITCH_COMPLEXITY.md` against the established late
repetition theorem in `collatz_ordinal/parity_gap/arithmetic/RESULTS.md`,
section 2, equation (8), and the report's `gap:late-bound`. The proposed
specialization is correct with its stated source, clock, and horizon
hypotheses. This is assistant mathematical review, not an external review
or a new audit of Yu's original theorem.

## Clocks, words, and nonvanishing

On the certified progression the normalization `H -> z` is one even
shortcut step. The retained sixteen odd transitions consume 51 divisions,
and hence 51 further shortcut steps. The first switch slot therefore
starts at time 52 from `H`, or time `L+6+52=L+58` from `N`.

The valuation pairs `(1,2)` and `(2,1)` have chronological shortcut words
`110` and `101`. Direct affine composition gives numerators `9y+5` and
`9y+7`, each over eight. In both cases `D=9-8=1`, so the old theorem's
nonvanishing condition is `y+5!=0` or `y+7!=0`. Positivity supplies it
without a no-crossing premise or a fixed-point exception.

For a run ending at tail time `u_a`, the inherited estimate is precisely

\[
u_a+6<C(u_{a-1}+3)(r+1+\log(u_{a-1}+1)).
\]

The upper logarithmic argument `53+3Q` charges the complete preceding
prefix. Replacing it by a constant independent of preceding time would
be invalid; the note does not do that. The induction on `u_a+3`, starting
from `u_0+3=55`, proves the displayed factor `55` and its strict inequality.

## Integer majorant and threshold

For `Q<=2L` and `r>=4`, the inequalities
`53+3Q<=53+6L<7L<7*3^(r+1)` are valid. Using `log7<2` and
`log3<4/3` gives a strict bound by `3(r+1)` after adding `r+1`.
Thus `M_r(Q)<D_r=6*10^16*(r+1)` with the unchanged constant.

Since `55+3Q` and `55D_r^R` are integers, their strict inequality gives
exactly

\[
Q\le\left\lfloor\frac{55D_r^R-56}{3}\right\rfloor.
\]

For `v=R+1` and `r_0=50v^2`, the exponent difference is

\[
50v^2-[4+(v-1)(2v+38)]
=48v^2-36v+34
=48(v-1)^2+60(v-1)+46>0.
\]

The comparisons `6*10^16<3^36`, `51<3^4`, and `55<3^4` therefore
prove the base inequality `55D_(r_0)^R<3^(r_0)`. Its propagation is
valid because `R<=r+1` and `(1+1/(r+1))^R<e<3`. Combining with the
integer bound gives `Q<3^(r-1)`. The contrapositive retains `Q<=2L`
and correctly has the strict form `R>sqrt(r/50)-1`.

The logarithmic asymptotic statement is also correct along any unbounded
set of parameters where the specified actual prefixes exist:
`alpha*L<=Q<=2L` gives numerator `r log3+O_alpha(1)` and denominator
`log r+O(1)` in the run-count lower bound. It does not assert existence
of those prefixes for every parameter.

## Checks performed and limits

An independent integer/rational control performed 264 assertions:

- Four checks of the two affine maps and `D=1`.
- One check of the clock constants 52 and 55.
- Two rational Taylor lower-bound checks certifying `log7<2` and
  `log3<4/3`.
- One combined check of the three elementary power comparisons.
- For each `R=1,...,64`, four checks of the exponent identity, base
  inequality, one-step propagation factor, and exact integer rounding.

These finite controls check the formulas and boundaries. The written
algebra and induction establish the uniform claims.

The conclusion is a lower bound on the number of constant-switch runs
in a long prescribed-source slot prefix. A binary switch word can have
arbitrarily many runs, so this does not reject the entire slot language
or establish descent. The separate endpoint theorem supplies its own
critical-band transfer. No extension of the report's carry/guard
equivalence, no universal coverage theorem, and no new Lean replay is
implied by this review.
