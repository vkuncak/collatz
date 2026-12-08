# Independent review of the dyadic lifts and one-run merger family

Date: 8 December 2026. Reviewer role: charge_potential / expanding
direction, independently of the arithmetic author. Status:
**accepted with stated hypotheses**.

## Reviewed inputs and mathematical judgment

I read the complete `DYADIC_LIFTS_AND_RUN_FAMILY.md`, its exact checker,
its validation receipt and its report fragment. The accompanying review
receipt binds the actual bytes examined. The canonical 1,421 primary
controls are recorded separately; this review does not add that primary
total to its own control count or claim a new canonical replay.

The following uniform statements are accepted on their ordinary proofs:

1. Powers of two modulo 27 exhaust its eighteen units, giving the least
   nonnegative exponent and its exact size condition. Removing powers
   of two first gives the least member of `S` on the whole dyadic ray.
   The projection preserves eventual merger because every point on that
   ray reaches its odd part. The floor formula for a source already in
   `S` retains the necessary period eighteen.
2. The automatic odd predecessor is outside `S`; its canonical dyadic
   projection remains larger than the source. The three residue cases
   and the exact lower bound `549k+396` are correct. A smaller integer
   outside the set is never substituted for a smaller-set merger.
3. For every `v>=3`, both congruences on positive `w` are required. They
   give the exact word `1^(v-2)01` from the smaller `y` to the larger
   `x`. The intervening even input is exactly two modulo four. The
   strict difference formula is positive at the boundary `v=3` and
   remains positive uniformly. The endpoint orientation is suitable
   for strong induction by mergers, not a claim of direct forward
   descent from the larger point.
4. The period-six table of residues modulo 36 and the resulting
   progressions are correct. Their exact `v_3(4x+1)` values make them
   disjoint. The finite sum and the containing tail progression justify
   relative natural density `1/6`; no independence or coverage claim
   is hidden in the density calculation.
5. Every such ternary family meets every repeated `111100` source
   cylinder by the Chinese remainder theorem, with the stated product
   modulus. The same finite-sum/tail argument gives relative density
   `1/6` inside each fixed repeated-word cylinder. This concerns the
   initial point, not its expanding endpoint.
6. At an expanding endpoint the identity involving `17z+65` gives
   exact valuation five and normalized unit one modulo nine. The
   one-run test instead requires unit two there. The endpoint exclusion
   is therefore compatible with the initial-point intersections.
7. The distinct progression `15616847+34012224t` has valuation three
   and unit four modulo nine, so it is outside the one-run family.
   Its merger itself is proved in the expanding component, not inferred
   from disjointness.

No mathematical correction was required. The report fragment keeps
these hypotheses and limitations. In particular, it does not assert
coverage of the complement, reprove the external sufficient-set theorem,
or claim a Collatz proof.

## Focused independent controls

`verify_arithmetic_review.py` uses direct modular inversion for the
residue representatives, exact valuation/last-two-step checks rather
than the author's full-word sampling loop, and a separate CRT
construction. It also includes a wrong-unit negative control at fixed
valuation, explicit dyadic-projection size cases, the source-versus-
endpoint distinction, and the disjoint deeper progression. Exact
assertion totals and categories are in `arithmetic_controls.json`.

The finite controls test delicate identities and boundaries of the
written proofs. They do not establish the infinite claims by sampling.
No Lean replay, external peer review, or universal coverage is claimed.
