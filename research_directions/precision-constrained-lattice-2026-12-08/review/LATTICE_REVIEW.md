# Independent review of the precision-constrained endpoint lattice

Date: 8 December 2026. Reviewer: parallel dynamics workstream.

**Decision: accepted with the stated hypotheses.** The reviewed inputs
are the final component files under `../arithmetic/`, including
`PRECISION_CONSTRAINED_LATTICE.md`, its checker, report fragment and
validation receipt. The result gives a constructive coefficient-level
equivalence with one dyadic congruence. It does not construct a small
pair from source charge or prove an occupation upper bound.

## 1. Full cofactor and ordinary realization

The local cofactor `C_0` in this note means the full incoming `C_a`.
For a prescribed-source application it is obtained from the original
recurrence beginning at 13; the anchor does not reset it. With
`Q_i=2^(s_i+7)` and `P_i=s_i+8`, the shifted recurrence has correction

\[
M_{i+1}-3M_i=Q_i(4-2^{c_{i+1}}),
\]

which is divisible by `2^(P_i)`. Since the positive valuations make
the P values strictly increasing, the last congruence propagates
back to every earlier endpoint. Its unique odd residue E_0 is thus
compatible with the whole selected word.

The ordinary realization argument is valid: choose a sufficiently
large positive representative E of that residue. Then each
`(3^i E+C_i)/Q_i` is a positive odd integer, and the unshifted
cofactor recurrence gives the desired odd-step divisions exactly.
The terminal oddness at every endpoint makes the displayed letter
the exact valuation. This is a realization of the local word,
not a proof that E is the prescribed power of three or that the
original source, phase, guards or endpoint contract holds.

## 2. The exact generator proof and four-row compression

At requested precision B, the scaling
`2^max(0,B-P_i)` is exactly the coefficientwise condition for the
displayed minimum precision to be at least B. It is not a claim
that all combinations with higher actual valuation must satisfy
that condition; extra cancellation can yield stronger valuations.

The essential witness is a valuation one at step `l+1`, with
`P_l<=B<=P_K`. At the lower boundary `B=P_l`, the two adjacent
rows are unscaled and give

\[
\widehat v_{l+1}-3\widehat v_l=(0,2^B).
\]

Above that boundary, `P_(l+1)=P_l+1` makes

\[
2\widehat v_{l+1}-3\widehat v_l=(0,2^B).
\]

The formula also holds at `B=P_l+1`, where the later row first
becomes unscaled. Rows zero and K have coprime first coordinates
`2^(B-P_0)` and `3^K`, so an integer Bezout combination gives
`(1,d_0)`. Its congruence permits a shift by the vertical generator
to `(1,-E_0)`. These two vectors generate the complete congruence
lattice of index `2^B`.

Only the indices `{0,l,l+1,K}` were used. Repeated indices pose
no problem, including the one-letter case `l=0,K=1`. This is a
four-row generation statement, not a coefficient-size bound. The
independent determinant argument also checks: a suffix beginning
with one has shifted-target valuation one, so the selected weighted
minor has exact valuation B, and the odd gcd of all minors is one.

The countercontrols correctly preserve the boundary hypotheses:
all twos give rank one, a nonneutral word without an eligible one
can have a larger index, and `B>P_K` makes every first coordinate
even. These are scope controls rather than a claim that no other
hypotheses could yield an alternative theorem.

## 3. Constructive converse, reduction and height equivalence

For a specified congruence pair, the representation by `(1,-E_0)`
and `(0,2^B)` is explicit. Substituting their weighted-row
representations and restoring the row scales gives original integer
coefficients with every nonzero coefficient precision at least B.
The argument is constructive without claiming small coefficients
or bounded complexity in the ordinary source parameter.

Odd common-factor reduction preserves the congruence, and equality
of the two lattices supplies a new representation at the same
precision. The original coefficients need not share that divisor.
The separate even-factor counterexample correctly loses a precision
bit and does not enjoy this saturation property.

For odd A, the congruence forces odd D, so their full gcd is odd.
For an integer `H>=2`, a reduced bit-height bound H is exactly
the existence of a primitive odd pair with both absolute coordinates
strictly below `2^H`. The rational-approximation form preserves both
the numerator and denominator restriction. Its coprimality condition
`gcd(u,z)=1` follows from `gcd(u,v)=1` and odd u; the centered
residue is unique in the stated range `H<=B-1`.

The application of the frozen certificate retains the actual source
power, selected original guards and endpoints at most q. A pair
in the required small box obtains coefficient precision at least B,
so the sufficient threshold with constant `1672036692832000`
applies to that representation. Source-dependent coefficients
are permitted by the frozen certificate. The existence of such a
small pair from heavy charge remains unproved. Exact zero is not
silently excluded: `(1,-3^R)` always belongs to the source congruence
lattice, and its large reduced height is handled by the existing
zero-case argument.

## 4. Focused independent controls and scope

`verify_lattice_review.py` passed **108 exact assertions**, recorded
in `lattice_controls.json`. It constructs local rows through the
unshifted cofactor recurrence and uses a modular inverse for the
unit generator. It does not import or rerun the authored checker.
The selected cases exercise both vertical-generator boundaries,
duplicate indices, four distinct indices, full and four-row minor
gcds, explicit coefficient recovery, nontrivial odd reduction and
the stated missing-hypothesis controls.

An independent actual-base example reconstructs the original prefix
from `C_0=13` and uses anchor 16 through endpoint 21, with following
word `(2,1,1,2,1)`. Its precisions are 59, 61, 62, 63, 65 and 66.
The prescribed source power is `3^181`; at precisions 61 and 66,
the review explicitly constructs coefficient representations of
`(1,-3^181)` preserving those precisions. Its reduced height is
287, so it is not a small-height certificate. The selected original
guards are checked, but no shallow-entry, heavy-charge, future
endpoint or nonbase assertion is made.

The authored receipt records **12,852 assertions**. Its seven input
bindings were verified, and its checker and report fragment were
read, but its full suite was not rerun for this review. The 108
review assertions remain separate from that primary count and all
other review suites. No source occupation theorem, full nonbase
trajectory, historical-suite or Lean replay, or external peer
review is claimed. `lattice_review.json` records the final input
hashes and the separate acceptance status.
