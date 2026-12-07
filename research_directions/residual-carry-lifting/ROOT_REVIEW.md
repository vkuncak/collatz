# Root review of the residual carry continuation

Date: 7 December 2026. Baseline: `414e3d2091256d04c2d472742b7e3b8c0ae123d6`.

The root read both mathematical notes and the relevant baseline checkpoint,
first-crossing, carry, and chronological source statements. The crossing
budget is valid because `L+n+2<=4L`; its base inequality at `L=163` and its
integer monotonicity argument cover every claimed residual index. The known
initial word has no earlier coefficient crossing. Thus the exact-source
barrier equivalence retains every actual checkpoint and intermediate even
division, including normalization.

The fixed-total maximum uses `min(U_i,s-n+i)` at each intermediate prefix.
Both upper paths increase by at least one, and their minimum ends at the
prescribed total, so the maximizer is a feasible formal composition. No exact
source membership is inferred for this formal maximizer. The twelve-block
bound and its remainder table are rational breakpoint calculations. The
strict cap uses a ceiling minus one in the final integer carry bound.
The comparison concerns possible carry windows; the examples do not assert
actual survival at the target horizon.

Suffix residues use the original integral source, so the earlier prefix is
dyadic and vanishes after multiplication by `3^k`. An odd integral endpoint
then yields a positive odd predecessor when the displayed size guard holds.
For a merely formal word, the partial source condition gives exactly the
grid `2^(h-s) Z`; the ternary congruence multiplies its spacing by `3^k`.
The sharp countermodel reaches the first nonzero spacing and fails the full
source filter. It is explicitly not a residual-family counterexample.

The independent reviewers checked the opposite notes and strengthened the
remainder constant. A count asymptotic was corrected from `o(1)` to `O(1)`
to include integer rounding. The exact fixed-total maximum already implies
the block bound; taking their minimum is harmless but unnecessary. The
main exposition uses the fixed-total cap directly.

The component's two production drivers are executed before the artifact
manifest is frozen. They verify finite arithmetic identities and boundary
examples; they do not test a divergent orbit or prove an all-index exclusion.
Report transcription, source hashes, references, compilation and rendered
layout are reviewed separately after this source component is committed.
