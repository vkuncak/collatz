# Five further arithmetic research rounds

This component extends the unmerged `research/arithmetic-reductions`
branch from `b20286b1cd877aade9d7944b9287964e57697125`, following
the request for five further rounds and a reassessment of the
rational-approximation literature. The older research components are
preserved. The LaTeX report presents the results by dependency, rather
than in the chronological organization used here for reproducibility.

## Strongest established conclusions

Write `L_r=2*3^r+1`, `N_r=2^L_r-1`. At the second full checkpoint
`W_r=(3^(L_r+1)-1)/2^D`, every smaller two-complete-phase source has
word `1^a 0^b 1^c 0^D`, with `c=L_r+1-K`, `a=K+h`,
`1<=K<=r`, and an exact source condition `3^h>2^(h+b+1)`.

| Result | Source |
|---|---|
| A fixed inverse word at a fixed power-of-three anchor covers at most one residual index; any word needs at least k+r+2 odd steps. | [Fixed prefixes](round1/prefixes/PREFIXES.md) |
| Complete two-phase classification, exact slope criterion, and linear surplus-depth bound. | [Phase classification](round1/variable_phases/NOTE.md) |
| Verified Rhin separation gives an exact cofactor source test for every prefix length t<=L. | [Real approximation transfer](round2/approximation/RHIN_TRANSFER.md) |
| Fixed pumps and bounded expressions of odd-containing pumps eventually fail, with explicit certificates. | [Pumping theorem](round2/pumping/PUMPING.md) |
| Fixed finite-phase descriptions by polynomials in 3^r eventually fail, including variable even runs. | [Polynomial descriptions](round3/bounded_runs/BOUNDED_RUNS.md) |
| K=2 is impossible for every r; K=1 and K=3 cannot both succeed at the same r. | [Ternary centers](round3/three_adic/NOTE.md), [coupled precision](round4/three_adic_precision/NOTE.md) |
| Yu's theorem forces log b>sqrt(1+r/10^15)-1 uniformly over K, excluding every polynomial upper bound in r eventually. | [Uniform logarithmic bound](round4/uniform_yu/UNIFORM_YU.md) |
| Algebraic-root transfer excludes K=r for every r and gives 3^(7K-6r)<10^21(r+1)^3 for every remaining two-phase source. | [Complete boundary exclusion](round5/algebraic_boundary/RESULTS.md), [degree bound](round5/algebraic_bands/RESULTS.md) |
| A first actual coefficient crossing descends above a polynomial exceptional threshold; its exact finite-budget envelope is a continued-fraction record. | [Forward thresholds](round3/polynomial_thresholds/RESULTS.md) |

The boundary exclusion uses an algebraic Hensel root of degree at most
four and height linear in r. Yu bounds the inverse valuation by a
quadratic in r, while the actual source inequality demands exponential
depth. A finite set of 63 exact checks completes the proof. The more
general degree estimate retains the growth of the algebraic degree;
it does not treat that degree as fixed when the deficit varies.

## Literature corrections and the successful transfer

The old six-phase construction is uniformly far from equal powers and
does not need a rational-approximation estimate. Cycle bounds require
cycle closure and their additional structural hypotheses. The ESS
unit-equation theorem bounds solution counts, not heights, and fixed
phase count does not automatically supply its endpoint hypotheses.
See the [initial audit](round1/literature/LITERATURE_AUDIT.md).

The new uses of Rhin and Yu have explicit conclusions and verified
hypotheses. The original Rhin full proof was inaccessible; the precise
universal statement was checked in Siefken's primary research
application. Yu's original introductory theorem was read from the
rendered primary pages, including the height normalization and the
exponent-one refinement. A preliminary constant transcription was
corrected before integration; all retained files use the corrected
formula.

The [boundary approximation audit](round5/padic_approximation_audit/RESULTS.md)
explains why natural rational truncations lose the depth needed for a
contradiction, and why a tempting explicit Padé theorem fails its
hypotheses in the encodings examined. Retaining the full algebraic
root resolves that particular boundary instead. These qualifications
do not assert that all relevant literature has been exhausted.

## What is still unproved

No infinite positive reduction subfamily of the designated N_r was
obtained in these rounds. The remaining smaller deficits, longer
inverse words, and later checkpoints are not excluded. The forward
threshold theorem assumes an actual coefficient crossing; it does not
prove that one occurs. Universal Collatz convergence remains open.

Finite decisions and controls are recorded separately from uniform
proofs. The 36 complete two-phase gaps concern the listed parameters,
not all r. The eight actual first crossings are finite trajectories.
Neither a selected huge input nor a restricted inverse-language
exclusion is a new contiguous empirical counterexample bound.

## Reproducibility and proof status

Each component contains a Python checker and an exact JSON receipt.
The commands and their scopes are documented beside the proofs. They
use integer arithmetic, exact fractions, or certified rational
intervals. Each round has a root proof-review record, and major claims
received independent cross-review. The artifact manifest freezes these
records and their inputs. Hash integrity is distinct from proof
correctness.

No new Lean declaration or Lean replay is claimed. No historical test
suite was silently rerun. The new source and receipt files are confined
to this component; the report integration is in `research_report/`.

The five round summaries are [Round 1](round1/RESULTS.md),
[Round 2](round2/RESULTS.md), [Round 3](round3/RESULTS.md),
[Round 4](round4/RESULTS.md), and [Round 5](round5/RESULTS.md).
