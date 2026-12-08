# Independent review of the precision lattice and source-selection interface

Date: 8 December 2026. Reviewer: parallel global-source workstream.
Mathematical parent: `cba54f8743c93f79a779454a1b716afacc4784ce`.

**Outcome: accepted with the stated hypotheses.** The precision-weighted
lattice theorem, its report fragment, and the root's eligibility and
direct-pair certificate have correct ordinary proofs. They isolate a
height-selection problem; they do not solve it from heavy charge.

## 1. Full incoming data and exact precision

The local cofactor called C_0 is the inherited C_a, not a restart at
13. The shifted recurrence retains this incoming value. Its correction
at step i is divisible by `2^(P_i)`, and the strictly increasing P_i
therefore make the final source-power residue compatible with every
earlier full terminal-odd congruence. The algebraic construction of an
ordinary positive realization chooses a sufficiently large representative
of that residue. It does not identify the representative with the
prescribed exponential source or supply the original guards.

The row weights `2^max(0,B-P_i)` express exactly the stated
**coefficientwise guaranteed** lower bound on precision. They do not
characterize every possible cancellation that could give a stronger
valuation. That distinction is retained throughout the proof and the
next-step note.

## 2. The valuation-one witness gives the full congruence lattice

For a witness `c_(l+1)=1`, the unweighted adjacent difference is
`v_(l+1)-3v_l=(0,2^(P_l))`. The displayed weighted combination gives
`(0,2^B)` both at the equality boundary `B=P_l` and above it. Rows
zero and K have coprime first coordinates `2^(B-P_0)` and `3^K`,
so Bezout produces a first coordinate one. The congruence inclusion
then lets the vertical generator correct its second coordinate to
`-E_0`. These two generators prove the full equality and index;
only rows `0,l,l+1,K` were used. Repeated indices cause no problem.

The determinant cross-check is also valid. The suffix starting with
the valuation one has shifted target of valuation one. This gives a
weighted final minor of valuation B, while the adjacent vertical
identity removes any common odd divisor of all minors. The all-two,
missing-one, late-one, and excessive-precision examples correctly show
why the hypotheses cannot be deleted.

Odd common-factor reduction stays in the congruence lattice because
the factor is invertible modulo `2^B`. The constructive converse
supplies **new** row coefficients afterward; no divisibility of the
old coefficients by that factor is assumed. Division by an even
factor can lower precision. The resulting reduced-height equivalence
is exact, including both strict bounds `|u|,|v|<2^H`, the coprime odd
coordinates, and the numerator as well as denominator of the rational
approximation. Coefficient size remains unrestricted.

For an actual source, a representation at guaranteed precision B
may have coefficient minimum B' strictly larger than B. The parent
certificate still applies: it bounds B', and hence B. No assertion
that the original minimum is exactly B is needed.

## 3. Eligibility from a weight violation

The root note preserves the exact final truncated charge. With
`W_(<=9)>2100m`, weights at most 100304 require at least
`floor(2100m/100304)+1` counted blocks. Only the 25 distinct anchor
positions `q-24,...,q` can be ineligible. This count includes q and
the possible final truncated block once. It does not assume a guard
at that block's unseen crossing. The equality case `a=q-25` is
eligible, since its 25th following endpoint is q.

The lower bound in the note follows. The threshold m=1195 and the
value 13,764 at m=658614 are exact. The 1194 control shows why 1195
is the first threshold available from this counting argument alone;
it is not an assertion that a corresponding actual source profile
exists.

For each eligible anchor, its slack at most nine and 25 available
guards give total at most 49. Some letter must be one. Its incoming
local index satisfies `0<=l<25<=K`, so the four selected endpoints
and all admitted precisions lie within the guarded prefix through q.
Neither many eligible anchors nor their four-row descriptions provide
independence, a new determinant factor, or a height bound.

## 4. The direct odd-pair certificate and its explicit cap

The root's direct-pair version is a valid consequence of the inherited
signed logarithmic-form argument. In the nonzero case, that argument
uses the odd reduced rational pair, its bit-height H, the source
exponent `R=L+a+2`, and the divisibility at precision B. It does not
need a coefficient representation.

The zero case is handled by the new explicit hypothesis
`B<=S_q+8`, together with the guard at q. These give
`B<=U_q+8<4L`. Exact zero reduces to the absolute pair `(1,3^R)`,
so `H>R>=L`, and its claimed threshold is larger than 4L. Thus the
proof does not silently transfer the old coefficient-minimum cap to
an arbitrary sharper valuation. No nonvanishing assumption is hidden.

For the proposed missing implication,
`H_B=floor(B/[1672036692832000*(r+2)])>=2` and the strict integer
box imply reduced height at most H_B. Consequently a supplied pair
would meet the reverse weak inequality and contradict the direct-pair
bound. Existence of that pair from excessive actual charge remains
explicitly unproved. Restricting to the largest precision is correctly
described as a subcase, not as a reduction without loss of generality.
The full retained endpoint filter remains part of the source task.

## 5. Review evidence and separate authorship

The independent driver passed **393 exact controls**. It builds rows
from closed ordered-affine sums, tests membership by gcds of augmented
two-row minors, and covers all admissible precisions for eight focused
words. It includes negative shifted cofactors as algebraic controls,
the required parity and boundary failures, terminal-anchor indexing,
strict weight rounding, and the explicit zero-case cap. Generic odd
realizations and symbolic source-exponent inequalities are not promoted
to actual nonbase trajectories. The finite base-exponent zero pairs
do not assert that the base trajectory is guarded through q.

The canonical arithmetic suite was read and replayed without rewriting
its receipt: **12,852 assertions**. This replay is not added to either
the primary or independent assertion total.

The geometry proof received a complementary scope read: its sharp odd
norm has the B>=3 hypothesis, its extreme power-of-three residue has
the wrong precision scale for the shallow source task, even reduction
loses precision, and its source-cut nonvanishing argument is restricted
to the pigeonhole-size vector. Its detailed independent controls and
review receipt belong to the separate arithmetic reviewer; they are
not counted here.

The fixed odd source-divisor disposition was authored by this reviewer.
It is not included in this independent-review claim or control count;
the lead's separate review records its proof and scope. No fresh visual
audit of Yu's primary pages, historical-suite replay, Lean proof,
external peer review, source occupation bound, or Collatz proof is
claimed by this review.
