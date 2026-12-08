# Independent review of the guarded full-prefix gcd result

Date: 8 December 2026. Reviewer: parallel dynamics workstream.

**Decision: accepted with the stated hypotheses.** This review concerns
`../strategy/BOUNDED_ODD_GCD.md`, its report fragment, and the scope of
its authored checker and receipt. The result is an integer-lattice
restriction. It does not supply the reduced-height and dyadic-precision
combination required by the arithmetic contradiction certificate, nor
a prescribed-source charge upper bound.

## 1. Uniform argument reviewed

The source, original target and shortcut clock, protected incoming
prefix, original barriers, and cut q are retained in the authored note.
For an actual source prefix, the requisite guards must hold at every
index of the claimed window. Merely having the index inequality
`a+25<=q` or `a+17<=q` without those guards would not suffice.

If the initial slack is at most nine, the exact comparison
`3^25<2^40` bounds the barrier increase over 25 steps by 40, at
every initial phase. A guarded window therefore has total at most
49. Positive valuations all at least two would require total at
least 50. Hence a valuation one occurs within the window. The same
argument at slack at most six uses `3^17<2^27` and gives total
at most 33 over 17 steps, forcing a valuation one there as well.

During initial valuation-two steps, the slack cannot increase: each
barrier increment is one or two. The first different valuation A
therefore satisfies `A<=delta_a+2`. Its target after h initial twos
is exactly `4^h(4-2^A)`. This proves the single-endpoint odd-part
bounds 511 and 63. A completed charged block has guarded successor
slack at most `5+2-1=6`; the 17-step conclusion still requires
all those subsequent guards and does not assert another charged
crossing in that interval.

For all prefix endpoints, write the relative totals as V_i. The
identities

\[
T_i-3T_{i-1}=2^{V_{i-1}}(4-2^{a_{a+i}}),\qquad T_0=0
\]

form an integer triangular change of generators with diagonal one.
Thus the gcd of all prefix targets equals the gcd of these increments.
Its odd part is the gcd of the odd parts of `4-2^a`. A valuation
one contributes odd part one. When there is no valuation one,
the displayed Mersenne gcd formula in the note follows from the
Euclidean algorithm on positive exponents; the all-two case must
remain separate and has gcd zero.

The first-departure theorem supplies the remaining dyadic factor.
Before that departure the targets are zero; at and after it every
prefix target has the same finite valuation nu. Consequently the
full guarded window has target gcd exactly `2^nu`. Every later
nested positive continuation still has target valuation nu, so
adding its row cannot change this gcd or the integer row lattice.

The lattice statement includes the incoming row `(1,M_a)`. With
`Q=2^(S_a+7)` it is precisely

\[
D=A M_a+Q2^\nu z,\qquad A,z\in\mathbb Z.
\]

For primitive coordinates `(A,z)` with A odd, its two entries
have gcd one. The primitivity condition is about these coordinates,
not a selected representation by row coefficients. Stabilization
of this unfiltered integer lattice does not stabilize the attached
dyadic congruences, prevent large representation coefficients, or
bound numerical cancellation in D.

## 2. Boundaries and inverse scope

The original q boundary is preserved. There are at most 25 arbitrary
anchor positions without a full 25-step continuation, including q;
for completed-block anchors there are at most 24, since such an
anchor is at most `q-1`. The corresponding 17-step numbers are
17 and 16. These count positions in the terminal window, not all
charged blocks. The unique block truncated at `q+1` remains separate,
with no guard asserted there.

Totals 49 and 33 fall within the inherited 55-bit inverse-slope
theorem. That result uses the full incoming source cylinder and
terminal oddness; its source-residue formula is not an assertion
that guards persist across parameter cylinders. The full slope
`23644743928389883 mod 2^55`, reduced to the required precision,
must be used. The small residue 8443 alone does not determine the
inverse at these larger precisions. No inverse-curvature theorem
or historical source suite was rerun in this review.

## 3. Focused independent controls

`verify_strategy_review.py` passed **135 exact assertions** and writes
`strategy_controls.json`. It imports no authored checker and does
not duplicate the broad strategy enumeration. Its finite controls
support the ordinary proof review above; they do not replace that
uniform proof.

The controls include the two exact barrier bounds, sharp free-phase
guarded windows, the neutral run that fails at the next step, selected
full-prefix gcd classifications, and these essential restrictions:

- For `(5,1)`, the two prefix targets are -28 and -20. Their full
  gcd is four, but the final target alone retains odd divisor five.
  Merely selecting an endpoint whose last valuation is one is
  insufficient.
- A primitive vector of row coefficients can still yield nonprimitive
  lattice coordinates and a common odd divisor. Dividing the actual
  coordinates removes it, as the theorem requires.
- Omitting the incoming row changes the integer lattice. The full
  generator set is part of the assertion.
- Later actual endpoint precision can increase after the integer
  lattice has stabilized.

Three actual base-source controls use anchors 207, 209 and 212 and
the original cofactor recurrence from `C_0=13`. Their full-prefix
gcds become 16, 2 and 4, respectively, after the first observed
valuation one, and remain so through index 215. The base source
first loses the original guard at index 216. Accordingly these
examples verify the local gcd identity after an observed valuation
one; they do **not** claim that the full 17-step or 25-step guarded
window exists at those anchors. Arbitrary lattice examples and
free-phase examples are separately labelled and are not asserted
to be prescribed-source trajectories.

The authored receipt records 85,149 strategy assertions. That
receipt and its six bindings were inspected; its suite was not
rerun here. The **135 independent review assertions are separate**
from the authored strategy total and from the dynamics, arithmetic,
Yu-primary, and other review suites. No full nonbase source,
historical-suite or Lean replay, external peer review, source
occupation bound, or universal Collatz proof is claimed.

`strategy_review.json` binds the reviewed proof, fragment, checker
and receipt, the relevant inherited inputs, and this independent
review's note, checker and controls to their final file hashes.
