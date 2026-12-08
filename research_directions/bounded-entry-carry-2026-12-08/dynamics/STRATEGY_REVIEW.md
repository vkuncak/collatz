# Independent review of the marked family and overlapping-window proof

Date: 8 December 2026. Reviewer: renewal recovery agent, separate from
the strategy contribution's author. The exact reviewed input hashes are
recorded in [strategy_review.json](strategy_review.json).

**Result: passed.** This is an internal ordinary-proof, code, and
transcription review. It is not external peer review or formal
verification, and it includes no visual inspection of a future report.

## Complete formal family

I read the full proof and report fragment against the frozen changing-slack
parent. The twelve-position barrier sum guarantees a pair 22 in each
specified slot range. The early and late candidates have the stated
offsets, remain fixed before choosing bits, and produce separated edits.
The local change from valuations 2,2 to 3,1 preserves positivity and
all barriers. The first tail step and terminal total stay unchanged.

The number F of full blocks satisfies both displayed bounds, including
the potentially equal relation F<=T/96. Each mark adds f_i/2 to the
nonterminal phase sum; the scaled upper-band surplus loses less than
L/40 and remains positive for L>=3500. The lower edge improves.
The original coefficient normalization and incoming carry are retained.
Every tail visit is still an original complete one-visit renewal,
including the final q to q+1 block of this full formal construction.
The count, weighted charge, and carry lower bounds therefore follow.

I checked the residence boundaries carefully. The absence of barrier
11 and 222 bounds unmarked episodes. A mark creates only a two-zero
episode. The first and last joins give the safe full-word bound of
three constant-slack visits. Between markers there are at most 153
non-three transitions. The last incomplete block can leave 190 such
transitions through the endpoint, so the valid mechanical bound is
191 visits. The proof keeps this transitions/visits distinction.

## Collision proof

The unique prefix valuation six separates every early window through
endpoint k+11. Remaining windows containing 33 are distinguished by
the fixed last 33 ending at J in {A-1,A}. Because k+12>A, there is
no missing case before that marker. A possibly repeated window starts
at an entry state at least A-2; its slack is therefore at most five.
This justifies the eleven possible differences e from -5 through 5.

For fixed entries s<t, h=t-s, and e, I independently derived

\[
b_{c+h}-X_j
=U_t-U_s+e-(U_{c+h-1}-U_{c-1})
\]

at the early candidate c of every contained left block. Both compared
sites lie in the nonterminal tail, and the deterministic right side
retains the full moving-phase contribution.

The dependency argument is valid even for overlapping windows. There
is exactly one selected equation for each distinct constrained source
bit. Its target is fixed, in a later block, or the same block's
complementary late candidate. The last case pins the source bit; a
later target determines it after later bits have been assigned.
Choosing all unconstrained bits and solving constrained bits in
descending order gives at most 2^(F-1-K) solutions. The proof does
not replace this argument with an unjustified independence assumption
or with acyclicity alone.

I verified the grid losses: at most two non-tail positions, one partial
block at each grid boundary in the stated conservative formula, and
exclusion of block zero. The resulting lower bound
K>=floor((L+5)/152)-3 and the union bound are correct. The exact base
numerator 1836190400 is below 2^35 while the denominator is 2^36;
the bounding ratio decreases for larger Q_0. At least 2^(F-2)
formal assignments therefore have all the required past words distinct.

The theorem is limited to symbolic injectivity and the listed formal
constraints. It supplies no actual source realization, integer endpoint,
full CRT/location compatibility, or universal count theorem.

## Fresh verification

I read the full verifier and ran its control functions without calling
the receipt-writing entry point. The result reproduces all **46,532**
recorded assertions, all category counts, and all six bound source
hashes. The saved receipt remains byte-identical. The rerun is not
counted again in the aggregate.

The controls include 17 formal profiles, 12 exact long-window controls,
and 1,827 triangular systems with 14,210 explicitly enumerated bit
assignments. Long windows use exact base-eight integers and exact
equality, not probabilistic hash equality. Direct affine endpoint
calculation separately checks the phase-sum formula. The collision
equation is checked as an exact residual identity even when sampled
windows differ. Negative controls show why repeated source variables
or backward dependencies invalidate the degrees-of-freedom count.

The uniform conclusion comes from the written counting proof, not
from the finite formal samples. No nonbase prescribed-source trajectory
was materialized, and no historical suite or Lean proof was replayed.
