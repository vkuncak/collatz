# Subsequent work: approximation height and arithmetic inside retained carry cells

## Status and objective

This is a proposed plan. The experiments, additional theorems, and future
branches described below have not been carried out as part of this document.
The tree and continued-fraction comparison supplies a common language for
the work; it does not replace the existing proof obligation.

The primary objective remains **pointwise exclusion of the prescribed
middle numerator for the actual residual source**, retaining the original
descent target. In the notation of the existing bridge theorem, the target
is

\[
 D=2^uZ-3^m x\notin\mathcal A_{m,u}(\bar U),
\]

or an equally exact source-dependent bad-word count strictly below one.
Here the candidate endpoint, its backward suffix, the actual forward
prefix, the middle length and total, and every barrier refer to the same
ordered word. An interval containing the required integer is a relaxation;
it is not proof that a joining word exists.

There will be two proposed research continuations after one common finite
benchmark:

- `research/approximation-height-diagnostics`: determine whether a selected
  completion or rational reconstruction gives an arithmetic gain after
  reduced height, position, and source costs are charged.
- `research/interior-block-phase-defects`: seek a relation between separated
  blocks and distinct phase-completion changes that excludes a prescribed
  interior carry class.

The second is the main theorem effort. The first supplies diagnostics and,
if successful, a supporting approximation lemma. They are reconciled in the
third round below rather than combined by counting equivalent identities
as independent restrictions.

## Constraints retained throughout

1. The source is the specified residual integer, not an arbitrary
   representative of its partial binary cylinder. Complete odd-source
   precision includes the terminal oddness bit.
2. Descent is measured against the original `N`, even when the normalized
   checkpoint or a later state is much larger. Restarting at another
   checkpoint does not reset this target.
3. The horizon, valuation total, fixed prefix, suffix, and middle numerator
   are declared together. A result at the critical total does not cover
   every deficient total or the larger windows away from crossing.
4. Formal words, integer actual prefixes, and hypothetical nonrepeating
   infinite orbits are separate objects. Infinite real limits are not
   assigned to finite examples without an applicable hypothesis.
5. A periodic plateau can contain many positions but only one reduced
   rational approximant. Count distinct approximants and nonzero phase
   defects, not visits or copies of the same block.
6. A finite center dictionary does not imply a fixed number of terms or
   fixed prime support. A dictionary, its denominators, or its prime set
   growing with the horizon must have its cost included.
7. Source height remains part of every reset estimate. The explicit
   resonant family has a fixed incoming precision and an unbounded reset;
   it must remain an admissible control.
8. Tree depth and the canonical address are exact measures on the
   terminating basin. Their finiteness for every positive integer cannot
   be assumed in a new rank argument. Pulling back the two-adic metric
   through the parity conjugacy gives the existing two-adic metric.

The source-conditioned extrema, center-defect comparison, chronological
sum, and slack occupation identities remain established inputs. Rewriting
one of them in tree coordinates is an exposition improvement, not a new
estimate.

## Round 1: one finite benchmark in common coordinates

### Purpose

Freeze a small collection of inputs and cuts on which both proposed
continuations must agree. This is a diagnostic step, not another large
search for finite termination already recorded elsewhere.

Use the following controls, preferably by reusing their frozen exact data:

- A small terminating path such as `3 -> 5 -> 8 -> 4 -> 2 -> 1`, to check
  reverse address orientation, chronological parity order, and the
  distinction between zero-tail truncation and completion at `1`.
- The actual `r=4` prefix at cuts `16, 18, 19, 31, 32`, together with the
  fixed J71 suffix and the version without a fixed suffix. The recorded
  certificate margins and their preceding nonexclusions must agree.
- A prescribed sample of interior candidates in the retained bulk band
  for `r=4` and `r=5`, at critical total and fixed prefix/suffix depth.
  Select these cells before inspecting approximation scores. They remain
  formal retained candidates unless the complete source test is proved.
- The formal J71 near-word, which must lose permission to use actual-orbit
  theorems at its first failed positive-odd-integer guard.
- The actual `(1,2)^k` shadows and the patterned reset family, at a small
  declared set of parameters, plus the repeated positive-cycle control.
- The existing genuine surviving `r=5, n=660, J=0` prefix, so a proposed
  test cannot obtain its strength by rejecting an actual admissible path.

For each selected word and cut, record its length, cumulative valuations,
ordered affine numerator, exact source congruence, endpoint, original
target guards, relevant sharp interval, and required middle numerator.
When the recorded trajectory starts at a normalized checkpoint `z`, use
`b_k(z)`, `g_k(z)-z`, and `Q(z)`, retaining the original `N_r` as the
descent target. To study the original source `N_r` instead, prepend its
actual canonical prefix consistently in all coordinates.
For each declared center, also record the completion, its **reduced**
numerator and denominator, exact dyadic precision, shifted cofactor, and
whether the reduced approximant actually changed. Logarithmic scores may
aid comparison; exclusion decisions use integer or exact rational tests.

Any least-index completion diagnostic must retain the proved reduction
to completions at anchors `1, 2, 4`. It supplies a reference value, not an
independently established termination criterion.
After `2^k>=z`, complete cancellation in `g_k(z)` is exactly an actual
hit by time `k`, as proved in `TREE_APPROXIMATION.md`. Thus the potentially
useful new question is partial cancellation at changes of approximant,
under additional source-height and retained-cell conditions.

### Independent cross-coordinate check

Compute the same discrepancy in two ways:

1. by direct affine composition and the weighted numerator sum;
2. by reduced rational completion and the center-defect identity.

At fixed length and total, verify

\[
 K_c(W_p^+)-K_c^{\rm req}(Y)
 =d2^s\mathcal H_p(Y),
\]

and verify that the decrease after exposing an actual prefix is exactly
`d 2^s` times the weighted nonnegative loss. This must use the same
candidate `Y`; the required algebraic numerator is not assumed attainable.
The source-error persistence calculation provides a separate check of
the formal near-word's rejection.

### Go or stop

Proceed when both calculations agree, the J71 exclusions and preceding
nonexclusions are reproduced, and all actual shadows and surviving-prefix
controls are retained. Stop to resolve any disagreement in source bits,
word order, denominator reduction, or target before interpreting a
favorable numerical score. Do not enlarge the benchmark simply to collect
more instances of already known descent.

## Round 2: two focused continuations

### A. Approximation height diagnostics

For an actual finite prefix, compare a chosen family of periodic
completions with rational reconstruction at a specified binary precision.
The choice rule, allowed denominators or periods, and height budget must
be fixed before selecting a favorable approximant. Prove an optimality
claim only if the declared finite search space or a reconstruction theorem
actually establishes it; ordinary continued-fraction best-approximation
properties do not transfer automatically to the Collatz branch matrices.

For a candidate rational `a/b` with odd positive denominator and exact
precision `e = v2(z-a/b)`, the relevant elementary threshold is

\[
 2^e>|bz-a|.
\]

If the difference is known nonzero, this is impossible. A sufficient
height-based version is `2^e > z|b|+|a|`. Equality with the source must
be tested separately. The aim is to discover and then prove a mechanism
that forces a strict precision surplus from a **specified bad-prefix
hypothesis**, with the complete positional and source-height costs.
Finding a good approximant for an arbitrary sampled number is insufficient.

For phase completions, count each reduced approximant once across its
zero-defect plateau. When the center changes, keep its numerator,
denominator, introduced primes, and the entry and exit conditions. The
source-height bound is a constraint on the proposed construction; its
large constant is not evidence that a trajectory attains that bound.
When applying the finite phase-unit theorem, the chosen dictionary must
consist of centers `c=u/d>=1` with positive odd coprime `u,d`, as in its
statement. The tree approximants at complete odd-checkpoint precision have
positive terminal anchors `1,7/3`, hence chronological centers `-1,-7/3`;
that theorem does not transfer to them without a new degeneracy analysis.

The targeted literature task is rational reconstruction from congruences,
including uniqueness thresholds and reduced-height guarantees, followed
by comparison with relevant two-adic expansion or approximation methods.
The question is whether a published theorem supplies a missing bound for
our actual constrained approximants. It is not a search for a name to give
the existing parity expansion. Use inverse-tree counting results to
calibrate address-search costs; do not confuse a depth count with
pointwise coverage of numerical targets.

**Go:** obtain a proved selection lemma with a quantitative gain beyond the
existing completion/height identities on an explicitly parameterized class
of actual prefixes, or a useful sharp obstruction delimiting that gain.

**Stop or relegate to background:** the proposed measure merely restates
tree depth, canonical index, the two-adic isometry, or a raw chronological
sum; repeated blocks are being counted as distinct approximants; a small
product requires dropping reduced denominator factors; or the conclusion
requires algebraicity of the real limit without an independent proof.
Transcendence of that limit, if proved, is a separate result and is not
automatically an orbit contradiction.

### B. Separated blocks and phase defects inside a prescribed carry band

Couple the exact source congruence to the weighted changes of the same
ordered middle blocks. The candidate's real carry position is retained
throughout. A phase description is useful only if its changes impose a
restriction on attainable middle numerators or on their aggregate loss.
At fixed length and total, changing the comparison center alone adds no
inequality: its constant contribution cancels.

The first target should exclude a whole **interior** class that survives
the existing interval and bounded-suffix filters. The following provides
a precise milestone.

Fix an actual prefix of length `p`, total `t`, and endpoint `x`, and set

\[
 n=\lfloor17L/8\rfloor,\qquad s=U_n,\qquad
 m=n-p,\quad u=s-t,\quad
 \Lambda=3^m/2^u,\quad \Gamma=\Gamma_n,\quad
 A=\mathcal B(m,u)/2^u.
\]

Retain the hypotheses of the bounded-suffix theorem, in particular the
original residual source, `r>=4`, `Gamma_0>1`, all prefix guards,
`m>=7k+1`, and `1<Gamma<2`. Define

\[
 \omega_-=1+\Lambda,\qquad
 \omega_+=A-\frac{\Gamma(7k-1)}3,\qquad
 W=\omega_+-\omega_-.
\]

When `W>0`, consider the odd endpoints `Y>=N`, not divisible by three,
with

\[
 \omega_-+W/3\le Y-\Lambda x\le\omega_-+2W/3.
\]

Every such endpoint lies inside the proved retained bulk band. For
`p=o(L)` and `k=o(L)` in the applicable range, this class has order `L`
members. The milestone is a theorem excluding **all** of these endpoints,
or a similarly predeclared subband of nonvanishing relative width, for
one explicitly described infinite class of residual parameters. A
parameter progression is acceptable only after its prefix conditions and
infinitude have been justified. The class is fixed before the exclusion
argument; it is not selected afterward from successful finite samples.

This milestone is deliberately smaller than uniform residual descent.
It concerns the critical total. Covering every deficient total and the
larger windows away from crossing is a subsequent obligation.

#### A scale restriction on extending the J71 certificate

At critical total, each exposed-coordinate loss satisfies

\[
\begin{aligned}
0&\le
3^{n-1-i}2^{-s}(2^{V_i}-2^{S_i})\\
&\le3^{n-1-i}2^{U_i-s}
=\frac{\Gamma_n}{3}\,2^{-\{(L+i+2)\log_2 3\}}
<\frac{\Gamma_n}{3}.
\end{aligned}
\]

Consequently

\[
 \mathcal L_{p,q}<\frac{\Gamma_n}{3}(q-p).
\]

The central bulk band has upper headroom of order `Gamma_n L` (at least
`W/3` relative to the unrestricted upper endpoint). Exposing only `o(L)`
additional coordinates therefore cannot exclude that central band by
upper loss alone while the extension remains feasible. Early infeasibility
and a discrete hole remain possible. The new theorem must control a linear-scale aggregate
of losses symbolically, or detect genuinely discrete holes in the offset
set. A bounded number of extra bits cannot simply repeat the J71 success
uniformly throughout the bulk.

**Go:** prove a source-specific restriction on the joint block data that
separates the required middle integer for the entire declared interior
class. For a loss proof, the bound must exceed the candidate-dependent
headroom; for a discrete proof, it must exclude membership in the actual
ordered spectrum with its guards.

**Stop or change direction:** the argument only improves an already sharp
interval, only enlarges a sublinear suffix frontier, only reveals
sublinearly many coordinates for a linear-headroom loss claim, or proves
modular richness in an interval whose location is not the required carry
cell. Full forward decoding is trajectory replay unless a uniform
arithmetic compression is proved. Fixed-dictionary prime escape alone
cannot eliminate unrestricted cofactors; the uncovered case must be
handled rather than omitted.

## Round 3: reconcile and decide the next theorem

Compare the two continuations on the frozen benchmark and then on their
proved parameterized domains. Require the approximation branch to state
exactly what additional restriction it supplies to the middle-spectrum
problem. If it supplies only a coordinate change or a restatement of the
loss identity, retain it as exposition and do not count two estimates.

An independent reviewer should reconstruct the claimed exclusion from
the original source, the complete affine numerator, and the original
target inequalities. The reconstruction should not rely solely on the
same phase-label or approximant-selection implementation used to discover
the claim. The periodic shadows, resonant resets, and known surviving
prefix must still pass their applicable tests.

The decisions are:

1. **Interior-class exclusion proved:** publish its precise parameter,
   horizon, total, and cell scope, then attempt the other deficient totals
   and a wider parameter class. This is pointwise progress toward the
   residual objective.
2. **New approximation theorem, but no transfer:** state it separately and
   name the exact missing hypothesis needed for the middle-source problem.
   Continue only if that hypothesis has an actual-source route; a
   conditional theorem about an arbitrary real target is not residual
   descent.
3. **Only diagnostics or a proved obstruction:** document that outcome,
   retain the useful benchmark, and stop expanding the same relaxation.
   Reassess a growing inverse-certificate construction or a genuinely
   different arithmetic relation before another computational round.

No stage may claim uniform residual descent from a single endpoint,
single total, finite scan, or density statement. A residual-family theorem
would itself remain an intermediate result toward universal integer
coverage; nontrivial cycles and nonrepeating global trajectories retain
their separate hypotheses.

## Established inputs

- [Exact source-conditioned extrema and middle spectrum](../../research_report/sections/residual_bridge_problem.tex)
- [Short carry certificates and the center-defect loss identity](../separated-block-arithmetic/SEPARATED_BLOCK_ARITHMETIC.md)
- [Finite dictionaries and source-height constraints](../phase-dictionary-units/FINITE_CENTER_ESCAPE.md)
- [Resonant resets and their source-height cost](../phase-dictionary-units/RESET_BUDGET_AND_SOURCE_HEIGHT.md)
- [Reduced chronological completions and the raw-product obstruction](../../research_report/sections/chronological_approximants.tex)
- [Common coordinates and the paired-center constraints](../../research_report/sections/trajectory_bridges.tex)
- [Tree depth, integer coverage, and index sparsity](../../research_report/sections/rational_coverage.tex)
