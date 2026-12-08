# Independent review of the first-block variation credit

Date: 8 December 2026. Reviewer: the parallel source-strategy workstream.
Reviewed component: `../dynamics/FIRST_BLOCK_VARIATION_CREDIT.md`, its
checker, report fragment, and frozen inherited block-price statements.

**Outcome: accepted with its stated hypotheses.** No mathematical defect
was found in the new first-block accounting or the conditional 1500m
weight threshold. The source weight premise remains unproved.

## Proof checks

1. **Clock, cut, and source scale.** The coefficient and carry remain on
   the original N scale. The exposed sum is
   `Delta e=e_(q+1)-e_(p+1)`, and the first visit at p is removed once.
   No guard or crossing valuation at q+1 enters the first-block or
   remaining-block costs.

2. **Existence and completion of the initial stop.** The exact rational
   bounds on `log_2 3` imply `delta_p>=65` and `d-delta_p>1`.
   Positive valuations then give
   `tau<=p+delta_p+1<q`. Thus the removed first block is complete,
   its next anchor is guarded, and it cannot belong to the weight sum
   selected by entry slack at most seven.

3. **The credit is taken from disjoint later variation.** After tau,
   `sum(a_i-w_i)_+ <= S_q-S_tau-(q-tau)` uses `w_i>=1`, not an
   assumption of monotone slack. The first crossing supplies
   `S_tau>=S_p+delta_p+1`, hence
   `V_tau<=V-delta_p+ell_0`. Only transitions after tau are used
   to pay the later internal drops. The remaining visit count is
   exactly `d-ell_0`, including the final truncated block.

4. **Endpoint optimization includes the first carry.** With
   `c=rho_7-lambda=509/241920>0`, the proof maximizes
   `f_p A_ell+c ell`, not the first carry alone. The second difference
   of A_ell is positive for ell>=2. The endpoint delta dominates
   ell=0,1,2 once delta>=54, with the two exact positive gaps given
   in the note. Since the retained delta is at least 65, the lemma
   applies. This justifies the boundary term `f_p A_delta` only after
   it is combined with the variation credit.

5. **Envelopes and strict-loss comparison.** Substituting the stated
   bounds for L and `log_2 3` gives
   `delta_p>(248m-23487)/901` and
   `V<498m/697-1016/41`. Applying their signs correctly in
   `lambda(d-delta_p)+rho_7 V` gives the reported rational upper
   slope and constant. The lower-minus-upper affine function has
   positive slope and changes sign between 147376 and 147377.
   `100304/67<1500` makes the count premise sufficient. The complete
   retained feasibility, future critical total, and central endpoint
   hypotheses remain explicit; guards alone are not treated as those
   future hypotheses.

6. **Inherited prices are used in their proved roles.** The deep-entry
   bound at D=7 prices actual carry excess per unit of internal drop.
   It is not substituted for the old fixed terminal weights. The new
   component preserves that distinction, the original partition, the
   final block, and the anchor-based definition of shallow weight.

## Exact checks examined and replayed

The canonical checker completed successfully with **19,776 exact
assertions**. Its controls include 156 guarded formal profiles at 624
cuts, 162 actual base-source cuts after the first stop, the convex
endpoint comparison, the rational threshold, and negative examples for
double initial subtraction and an unjustified separate first-carry
bound. The base cuts end at checkpoint 215; they are correctly
distinguished from the declared full q=263. The formal negative weight
control is expressly nonactual and has no asserted future endpoint.

The review also checked the inherited charged-block prices directly in
the frozen bounded-entry proof. No historical suite, nonbase trajectory,
Lean proof, or external peer review was performed or inferred.

The adjacent `dynamics_review.json` records the exact reviewed file
hashes and the canonical check receipt. Hash binding identifies the
reviewed versions; it does not replace the mathematical review above.
