# Independent review of expanding sufficient-set merger cylinders

Date: 8 December 2026. Reviewer: `global_bridge`. Status: accepted with
the stated hypotheses. This is an internal independent proof and
implementation review, not external peer review. The reviewed files
and exact byte hashes are listed in `expanding_review.json`.

## Mathematical review

The note consistently uses the shortcut map and the positive set
`S = 20 mod27`. Its first return has the exact word `111100` and
source cylinder `15 mod64`; the stated six-step residue itinerary has
no intermediate member of S. The affine identity with `17x+65`
proves the full repeated-word cylinder, including the `h=0` boundary.
The continuing parameter and all 63 exit lifts are exact residue
statements. Finite repetition of this single word is not promoted
to a descent argument.

All five inverse words compose to the displayed rational expression.
The conditions on the source index are exactly the same-set
integrality conditions, and the dyadic repeat cylinder is retained.
In particular the two arms really reach the same actual integer
checkpoint. The separate forward-polynomial controls below verify
both arms coefficientwise on the full infinite progression.

The inverse integrality lemma is valid because a negative 3-adic
valuation cannot disappear under multiplication by two, or under
subtracting one followed by division by three. The author made the
starting value's positivity explicit following this review. Starting
from a positive integer, an integral odd inverse requires an incoming
integer at least two, and hence supplies a positive odd predecessor.
The five numerators are positive for every allowed source; their
coefficient is strictly below one and their subtracted constants are
positive, giving the uniform strict source decrease.

The finite search's even-step cap follows by maximizing its permitted
odd-step count in the exact slope inequality. Unique prime-power
factorization gives the claimed equality case. Every odd inverse
refinement and final modulo-27 refinement preserves the original
parameter class. Coverage concerns the complete tested word budgets
and the full positive progressions accepted by the checker. It does
not include an unstated exception for a small source and does not
assert that all other possible words or smaller-source mergers fail.

The common class `k=0 mod19683` is compatible with every finite
repeat depth. Its exact value `v_3(4x+1)=4` and normalized unit one
modulo nine exclude the entire companion one-run family, whose
criterion at this valuation requires unit four. It also excludes the
five displayed classes, the `OEO` and direct inverse-return classes,
and the global note's two-arm class. The starts at positive repeat
depth are odd, so canonical removal of eighteen even divisions does
not supply a reduction either. This is an unresolved class for the
listed rules, not a trajectory proven not to terminate.

The fragment preserves the positive, actual, same-set, smaller-source
hypotheses and the finite-search scope. The present review does not
claim uniform coverage of S or a proof of Collatz.

## Separate exact controls

`verify_expanding_review.py` reconstructs parity cylinders directly
from the chronological shortcut map, without using the author's
closed cylinder routine. It checks actual first-return itineraries
and all 64 next-word lifts at eight specified repetition depths. It
then verifies all five infinite merger progressions by traversing
both **forward** words coefficientwise; reversing the inverse word's
order is explicitly tested.

A small exact rational oracle checks final integrality and positive
actualness, together with negative controls for the omitted positivity
hypothesis and for denominators other than powers of three. Two
separate finite word enumerations at `(h,D)=(0,4),(1,2)` solve the
membership congruence in the original source variable and compare
their exact covered subsets with the reviewed search. The full 28
primary searches are not rerun or counted as independent controls.
Targeted exact tests check the even-step budget and equality case,
and independently construct common unresolved CRT classes at four
specified repetition depths.

The independent suite passes **165 exact assertions**. Its category
breakdown, small search sizes and sample certificates are in
`expanding_controls.json`.
The author's primary receipt bindings are separately checked against
the source bytes; its assertion count is not added to the independent
total. A raw control-byte and source-path scan covers the reviewed
fragment. No report or primary-PDF visual inspection is claimed by
these code controls.
