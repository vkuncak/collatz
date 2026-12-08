# Independent review of cofactors, elimination, and the source certificate

Date: 8 December 2026. Reviewer: parallel source-strategy workstream.
Integration parent: `6146085ec1b70d95f1de7d68700fbf9e4b517b67`.

**Outcome: accepted with the stated hypotheses and scope.** The ordinary
proofs, final report fragments, and exact checkers consistently distinguish
prescribed-source statements from ordinary-word, algebraic, and free-phase
controls. The results do not prove a source charge upper bound.

## 1. Shifted recurrence, first departure, and terminal oddness

For `M_i=C_i-2^(S_i+7)` and `X_i=e_i-1/Gamma_i`, the full-word
recurrence gives

\[
M_b=3^kM_a+2^{S_a+7}T_G,
\qquad X_b-X_a=T_G/(3^k\Gamma_a),
\]

with `T_G=3^k+B_G-2^V`. No incoming cofactor is discarded.
The one-step drift and the three actual base block targets -16, 38,
and -36 agree with those formulas.

The first nonzero term in the telescoped T_G has unique least dyadic
valuation. Initial h twos followed by one give valuation `2h+1`;
followed by a valuation at least three they give `2h+2`. Every later
nonzero term has strictly greater valuation. This proves both the
displayed valuation formula and `T_G=0` exactly for all-two words.

For an actual nonneutral word, the left side of
`2^V(y_b-1)=3^k(y_a-1)+T_G` is divisible by `2^(V+1)`. Since
`v_2(T_G)<=V`, the two right-hand valuations must agree. The extra
terminal-oddness bit is essential, especially when `v_2(T_G)=V`.
For neutral words the separate formula retains `y_a>1`, so the finite
valuation of `y_a-1` is defined.

## 2. Neutral residence and reduced denominator

The all-two residence estimate uses the strict phase comparison
`(2-kappa)k<delta_a+1`. With `kappa<65/41`, this gives at most
24 steps from level at most nine and at most 16 steps from level at
most six. A guarded crossing of a charged block has next level at most
six. The free-phase examples attain both bounds and are expressly not
asserted to be prescribed-source trajectories. Neither bound limits
the number of separate runs.

The reduced-denominator formula is exact under its hypotheses. Since
`3^k M_a` is odd,

\[
\gcd(3^kM_a,M_b)=\gcd(3^kM_a,T_G).
\]

The factor `2^(S_a+7)` can therefore be removed from the gcd, but not
from the dyadic valuation of the ratio minus one. For a nonneutral
complete charged word at cutoff nine, internal partial totals are at
most nine, k<=4, and V<=16, giving `0<|T_G|<2^16`. Together with
`M_a>2^(S_a+22)`, this proves the denominator and ordinary height
lower bounds. Guarded endpoints and high incoming carry ensure the
normalized ratio is positive. The all-two case is correctly exempt:
its ratio is one and its reduced height zero.

The potential comparison is also valid. Guarded endpoint reciprocals
lie in (0,1], and the inherited static-block carry is strictly less
than 1/3. Hence the absolute X change is less than 4/3. For `e_a>1`,
both positive X endpoints are at least `e_a-1`, giving the logarithmic
increment bound. These are upper bounds on potential changes, not a
charge estimate.

## 3. Prescribed-source versus other local controls

The actual base sign examples retain C_0=13 but are outside the stated
heavy logarithmic range. The translated high-carry examples change
C_0 while retaining L=163, N, the word, and the original coefficients.
Their checkpoint differences are even positive integers, so the full
word and its original guards survive. Both signs persist, and the
neutral `(2,2,2)` example has positive charge with exactly constant
positive X and Phi. No future full q/n endpoint contract is claimed.

A scope correction was made during review. Some numerical translated
starts can also equal prescribed source values for **other** parameters
and other L. Indeed the inherited isometry puts source differences in
the same cylinder when j has sufficiently many trailing zero bits.
The countercontrols violate the prescribed-source contract at the
**retained L**, not a numerical disjointness claim about every source
value in the family. The final note, report, and receipt flags now
state that qualification explicitly. No moving guard or phase is
transferred to the other parameter.

## 4. Formal elimination and the exact lattice

For coefficients fixed independently of formal E and C, the explicit
coefficient A is the same in front of both incoming terms. Setting
A=0 therefore removes both. For nested words the remaining dyadic
divisibility follows already from an arbitrary ordinary complete-word
representative. The coefficient minimum is taken over a nonzero
integer vector; rational denominator losses are not suppressed.

The rational-function statement is correctly restricted to transported
total states in `K(E+C)`. Independence of C as an identity then forces
independence of E. It does not cover a separate cofactor input, other
source data in coefficients, accidental numerical cancellation, or
Archimedean information. None of those omitted cases is declared
impossible.

Subtracting alpha_i times `(1,M_a)` from each endpoint generator gives
`(0,QT_i)`. Bezout's identity proves exactly

\[
\mathcal L=\{(A,D):D=AM_a+Qg z,\ A,z\in\mathbb Z\}.
\]

The determinant is Qg when g>0; the all-neutral case has rank one.
After a common divisor of (A,z) is removed, **odd A** is required for
`gcd(A,D)=gcd(A,g)`. The final summary preserves this hypothesis;
primitive even A can have additional dyadic cancellation. The exact
envelope extrema -65012 and 1516 are coarse-word extrema, not claims
that both extremizing words are charged at one phase. A bounded
nonneutral word controls g only when it is actually included among
the endpoints; an unbounded intervening gap is not silently put into
the bounded vocabulary.

The constructed `(A,D)=(1,1)` example correctly distinguishes common
factor reduction from numerical cancellation. Its local ordinary word
and large normalized cofactors are consistent, but its E is 7 modulo
eight and cannot be a power of three. Its phase is a constructed free
relative phase, not the original prescribed global phase. Thus it
tests a source-blind extension of the height statement without
refuting a prescribed-source theorem.

## 5. The sufficient small-combination certificate

The new certificate retains the entire prescribed-source row at every
selected endpoint. Terminal oddness gives divisibility by
`2^(S_b+8)`, and summing rows with integer coefficients gives the
coefficient-minimum lower bound B. This lower bound need not be the
exact valuation. Odd A forces both an odd D and an odd common factor,
so reducing the rational target loses no dyadic precision. Numerical
cancellation and coefficients using separate source data are allowed;
their final reduced height H is explicitly measured.

For the nonzero expression, the specialization of the inherited Yu
input uses bases `(3,-A'/D')` and exponents `(R,1)`. Both signs of the
second rational base are covered. Ordered heights `2,H`, with H>=2,
bound the logarithmic heights and the principal logarithm **divided by
ten**. In particular `|Log(-A'/D')|<H+4<=3H` suffices after that
division, including H=2. The last exponent has minimal dyadic
valuation, so the permitted last-height refinement gives h'=2.
The exact coefficient majorant is

\[
K_0=22000\cdot41^6\cdot8=836018346416000.
\]

The comparison `R<3^(r+2)` yields `log R<2(r+2)`, with natural
logarithms. Thus the nonzero result is precisely
`B<=v_2(AE+D)<2 K_0 H(r+2)`. Its nonvanishing hypothesis is retained
at the point of invoking Yu. The primary-page visual inspection was
performed separately by the lead and dynamics reviewer; it is recorded
in `YU_PRIMARY_CHECK.md`. This independent algebra review did not
repeat that visual inspection or audit the proof of Yu's entire paper.

The zero-expression argument is valid and necessary. Odd A implies
an odd coefficient, giving `B<=U_q+8<4L` from only the selected guards
and the unchanged horizon. If `AE+D=0`, reduction leaves absolute
values `(1,3^R)`, so `H>R>=L`. Its certificate threshold is therefore
strictly larger than 4L. The actual base control with A=171,
`D=-171*3^372`, B=431 and H=590 confirms that exact zeros really
occur; actualness and odd A alone cannot replace this case analysis.
Only the selected endpoint guards are claimed for this control.

This proof gives a sufficient rejection certificate for supplied row
data and coefficients. It does not construct such coefficients from
large charge. A stronger lower bound on the actual combined valuation
cannot simply replace B in the zero-case argument: the finite cap
`B<4L` depends on the specified coefficient minimum, while an exact
zero has infinite valuation.

## 6. Next-step scope and separate authorship

`NEXT_SOURCE_STEP.md` preserves the full endpoint-filtered source task,
completed charge plus exact final charge, and the distinction between
the cutoff-seven and cutoff-nine charged classes. It does not assert
either upper budget. It now states the ordinary inverse residue as
`j modulo 2^K`, and identifies it with the ordinary integer j only
once K exceeds the bit length of j. Dependent refinements are not
assigned independent probabilities.

The next-step note correctly separates stabilization of the integer
row lattice from its attached congruence precisions and coefficient
heights. Its proposed positive implication is explicitly unproved:
heavy actual charge with the full retained endpoint must force a
small-height combination meeting the arithmetic rejection threshold.
Ordinary-word examples and source-blind numerical cancellation do not
supply that implication.

The bounded-window theorem linked by that note was authored by this
reviewer. It is **not** counted as independently reviewed here. Its
separate authored checker is in `strategy/`, and its independent
review by the dynamics researcher is recorded in
`STRATEGY_REVIEW.md` and `strategy_review.json`.

## 7. Independent and canonical controls

The canonical dynamics, elimination, and certificate checkers were read
and replayed without rewriting their receipts: **15,345**, **10,025**,
and **5,936** assertions, respectively. No frozen checker main routine
was executed.

The independent driver passed **26,766** exact controls. It checks all
positive words of total at most twelve for neutrality, first-departure
precision, and actual ordinary-word representatives; stresses maximal
odd gcd cancellation on the 910-word envelope; checks neutral-run
thresholds using exact powers; verifies lattice determinant through
all two-by-two minors and reverse inclusion through Bezout; and tests
the essential oddness, primitivity, and dyadic-scale hypotheses with
explicit negative controls. Constructed values and free phases are
labelled separately from prescribed-source checkpoints.

The added certificate controls reconstruct the actual base trajectory
and recover its cofactors directly from the source identity. They
independently test signed coefficient combinations, exact reduction,
selected guards, the strict precision example B=60 versus actual
valuation 62, and the genuine zero-expression exception. They also
check the integer and rational majorants used in the specialization.
They do not numerically verify Yu's uniform theorem.

The final arithmetic TeX fragment also fixes its bare underscore
symbols without changing the mathematical statements. The review
receipt binds the final proofs, fragments, primary receipts and
checkers, this independent review, and the frozen dependencies. It
uses no scratch paths. No actual-source charge estimate, full nonbase
source, historical-suite replay, Lean proof, or external peer review
is claimed.
