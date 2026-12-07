# Independent review: height selection and real lower tails

Reviewer: conditional-offsets agent. Date: 2026-12-07.

## Reviewed files and verdict

- `HEIGHT_SELECTION_AND_TARGET_DEBT.md`: full mathematical review passed.
- `../../research_report/sections/height_selection_and_debt.tex`: integration spot-check passed against the corrected note.
- `SMALL_TAIL_AND_CARRY.md`: exact finite-tail identity, polynomial-scale estimates, exponential-scale qualification, original support argument and carry equivalence reviewed; all passed in the reviewed version.
- `NON_HAAR_PERIODIZATION.md`: current complete note reread and passed.
- `../../research_report/sections/real_lower_tails.tex`: current complete fragment reread and passed.

## Height and target debt

The height selector is exactly a zero-or-one-word event, with conditional mass equal to the actual-word indicator divided by the adjusted composition count. The interval discrepancy lower bound and the mean-two example are correct. The rational restart has the stated parity distinction, and the survival inequalities retain the original target.

Two earlier wording requests have been incorporated: the logarithmic debt inequality is a consequence, rather than an asserted equivalence with all survival hypotheses; and cutoff survival includes the endpoint at shortcut time `h`. The final TeX correctly includes every intervening shortcut state in its residual-family comparison.

The strict cutoff indexing, `u=s-h+1`, restart lower bound `(2N-1)/3`, offset test `F_m < N-Lambda*zeta`, and all displayed threshold signs pass. The claimed minimal cutoff gain falls beyond the previously available survival threshold, so the note correctly asserts no new descent range from that comparison.

## Lower tails and non-Haar periodization

The finite scaling identity correctly assumes at least two letters. Subtracting the final chronological valuation excess is a bijection, with exact binomial normalization. The product bounds and adjusted supercritical means give the stated uniform two-sided estimates on every fixed polynomial scale. The exponential-scale statement is explicitly separated from its critical equality case.

The no-Haar proof is valid at the endpoint mean two. Haar periodization forces an integrable density on the real line; the binary recursion and `p/q <= 1` then propagate zeros to each dyadic refinement. Continuity at zero gives the contradiction. The compact harmonic corollary follows from joint continuity and a finite subcover. It asserts no numerical harmonic cutoff and does not claim the result below mean two.

## Scope of this receipt

The later improved greedy full-support count `K_J <= J/3+1` and its final `real_support_carries.tex` translation have not been independently reread by this reviewer. Root is reviewing that material separately. This receipt does not claim those later revisions were covered.

The current height/debt theorem itself does not use a distinct-orbit hypothesis; its finite product bound allows repeated visits. Any subsequent replacement by a uniform reciprocal-orbit tail must explicitly retain the distinct-state restriction, as in the separately reviewed orbit-sparsity note.

No mathematical change to `DEEP_CONDUCTORS.md` or `../../research_report/sections/deep_conductors.tex` was required by the final reviews. The only final Markdown change records reviewed/frozen status; the previously noted recurrence boundary convention had already been repaired.
