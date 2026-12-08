# Independent review of odd-pair geometry and the source selection task

Date: 8 December 2026. Reviewer: arithmetic direction, separate from the
geometry author. The reviewed final files and their exact SHA-256 values
are bound in `geometry_review.json`.

**Disposition: accepted with the stated hypotheses.** No mathematical
defect was found in the geometry proof, its checker, its report fragment,
or the root selection note and fragment. The checks below do not prove
the external logarithmic theorem or the missing implication from charge
to a sufficiently small pair.

## 1. Ordinary short vectors and integer boundaries

Proposition 1 has the explicit domain `B>=2`. With
`Q=2^floor(B/2)` and `W=2^ceil(B/2)`, there are Q integer bins and
Q+1 distinct residues. The two indices are distinct and can be ordered,
so their difference is in `[1,Q]`. Their representatives in the same
bin differ by strictly less than W. Odd multiplication is invertible
modulo `2^B`, and `Q<2^B`, so the difference is nonzero. The proof
therefore excludes both zero coordinates without invoking the
exponential source.

For odd A, Q is even throughout this stated domain, so `A<Q` and
its bit length has the claimed upper bound. For even A, the congruence
forces `v_2(D)=v_2(A)=t<B`. The proof correctly handles the potentially
delicate endpoint `t=floor(B/2)`: it is impossible for even B, while
for odd B both reduced absolute coordinates are one. The height floor
of two handles that last case. Precision drops to `B-t`; it is not
silently retained at B.

The independent driver constructs short vectors by the smallest cyclic
gap between sorted residues, rather than replaying the author's bin
construction. It also checks the author's routine on signed residues,
small boundary precisions and precisions above its recorded test range.
These are targeted controls of signs, strict inequalities and rounding,
not a second exhaustive enumeration of all residue classes.

## 2. Exact worst-case odd norm

The sharp theorem is correctly restricted to `B>=3`. Then
`Q=2^(B-2)` is even, and the odd integers of absolute value at most
`Q+1` give exactly Q+2 distinct odd residue classes modulo `4Q`.
Two such sets, after multiplication by a unit and negation, intersect
because their total cardinality exceeds the 2Q available odd classes.
Odd common-factor reduction preserves the congruence and decreases norm.

For `E=2^(B-1)+1`, the required congruence for odd A becomes
`D+A==2^(B-1) mod 2^B`. If both odd coordinates had absolute value
at most Q-1, their sum would have absolute value at most `2Q-2`,
which is too small for that residue. Thus the norm is at least Q+1.
The primitive pair `(Q-1,Q+1)` attains it, because its two odd entries
differ by two. Its bit height is B-1, including the lower endpoint B=3.
At B=1 or B=2 the minimum odd norm is one, while the defined bit height
is still at least two; those values are not included in the sharp
theorem's formula.

The even vector `(2,-2)` and its reduction exhibit an actual one-bit
precision loss. The note correctly distinguishes division of a pair
from division of its row coefficients. A new endpoint representation
after even division requires the weighted-lattice hypotheses at the
lower precision. The root direct-pair arithmetic criterion, however,
does not require a row representation and still applies when its own
precision cap holds; the note does not claim otherwise.

## 3. Scope of the extremal residue

For B>=4, the extremal residue is one modulo eight, so any exponent R
realizing it as a power of three is even. The elementary identity
`v_2(3^R-1)=2+v_2(R)` then forces `v_2(R)=B-3`. Its least positive
realizing exponent is exactly `2^(B-3)`; conversely that exponent gives
the specified residue. Thus its precision is logarithmic in its
realizing exponent. The B=3 residue is five modulo eight and is not a
power of three; the author's checker treats this boundary separately.

At a retained shallow source anchor, the stated inequality
`P_0>kappa R-L-9 >=(kappa-1)R+9>R/2+9` follows from
`delta_a<=9`, `a>=16` and the original barrier. This excludes treating
the free extremal residue as an actual shallow-source counterexample
at the required large precision. The note expressly leaves additional
source arithmetic and endpoint information available. Its conclusion
is a limitation on unrestricted odd-residue geometry and generator
count alone, not a general impossibility theorem for source methods.

## 4. Actual source-cut nonvanishing

The nonvanishing lemma uses the original cut, not only the looser
bound `q<=n`. In detail,
`q<=51L/32+4`, `R>=L+18`, and `19/12<kappa<8/5` imply

\[
B+1<\frac{63L}{20}+\frac{58}{5}
 <\frac{19}{6}(L+18)<2\kappa R.
\]

The middle difference is exactly `L/60+227/5>0`. Hence the short
vector has `|D|<2^ceil(B/2)<3^R<=|A3^R|` and cannot give an exact
zero expression. The lemma retains `B<=U_q+8`; the generic small-box
construction alone does not imply nonvanishing. The example E=1
correctly demonstrates this distinction.

The independent controls verify the same conclusion using a different
rational upper bound, `kappa<65/41`, and exact floor inequalities.
They test the ceiling boundary directly against manageable base powers
without asserting that the base trajectory remains guarded at q. Large
L controls use rational arithmetic only and do not build nonbase sources.

## 5. Root selection note and direct pair certificate

The strict weight count is correct. If all counted weights are at most
100304, a violation `W_(<=9)>2100m` requires at least
`floor(2100m/100304)+1` distinct counted anchors. At most 25 can lie
in the last positions `{q-24,...,q}`, including the possible final
truncated block. The eligibility threshold 1195 and the lower bound
13,764 at m=658614 are correct. The argument uses neither an unseen
final guard nor a restart of the original partition.

Every eligible anchor has its next 25 valuations guarded. The existing
49-total bound forces a valuation one, so the four-row lattice equality
applies at precisely the stated range `P_l<=B<=S_q+8`. This gives
applicability, not a short pair or independence between anchors.

The direct pair bound correctly reuses only the signed, reduced,
nonzero logarithmic argument in the frozen certificate. It gives a
separate zero-case proof from the explicit new cap `B<=S_q+8` and the
q guard. This replaces the old coefficient-minimum cap; no coefficient
representation is assumed. In the zero case the reduced denominator
is `3^R`, so H>R>=L, while B<4L. For nonzero pairs all the frozen
height, sign and exponent hypotheses remain unchanged.

The sufficient selection target has the correct strict box bounds,
floor-defined height cap and coprime odd coordinates. If that target
were forced by heavy charge in the full retained endpoint case, it
would contradict the direct pair inequality. That existence assertion
is explicitly unproved. The final precision is not assumed optimal,
and the endpoint filter and exact final charge remain present.

## 6. Resolved wording and verification record

Three precision improvements requested during review are present in
the bound final versions:

- The geometry fragment says **there exists** a primitive odd pair
  with the universal norm bound, making its existential quantifier
  explicit.
- The geometry outcome paragraph restricts its B-1 height statement
  to B>=3, consistently with the height floor and Theorem 2.
- The root note describes closure of **this coefficientwise precision
  bookkeeping question under the stated witness hypothesis**, keeping
  additional cancellation-derived precision outside that assertion.

`geometry_controls.json` records only the independent controls in
`verify_geometry_review.py`. The geometry author's 2,224-assertion
receipt was inspected and its file hashes checked; it is not added to
the independent assertion count. The review driver binds the four final
geometry files, both root selection files, the lattice proof and the
frozen certificate. It also binds this review and its own driver.

No frozen file, shared report, Git state, historical suite or Lean
development was modified or replayed. No external peer review or
source charge upper bound is asserted.
