# Bounded-entry carry and the remaining source bound

Date: 8 December 2026. Parent mathematical snapshot:
**29954f07112df5041d64955940ec773968b32b8e**. This continuation stays on
the same temporary integration branch as PR #35, targeting main.

The new upper ledger charges deep renewal entries to downward slack
variation. It leaves an explicit **fixed-depth source obligation**:

\[
\boxed{\mathcal W_{\le7}\le512m.}
\]

Here the weight counts the original charged renewal blocks whose anchor
slack is at most seven; their terminal levels are zero through five.
This bound, or the stronger sufficient count `196 B_(<=7)<=m`, would
contradict the retained feasible strict-loss condition for every nonbase
parameter. **Neither source bound is proved.** The proofs preserve the
original target, source, clock, horizon and endpoint contract.

## Results

| Contribution | Proved statement | Remaining limit |
|---|---|---|
| [Weighted deep entries](arithmetic/WEIGHTED_DEEP_ENTRY_AND_BOUNDED_VOCABULARY.md) | For D>=5, the old deep weight is at most `79648 V/D`, where `V=U_q-S_p-d`. Retaining the actual entry carry gives a sharper hybrid ledger for D>=7. | The bounded-anchor remainder must still be controlled using the prescribed source. |
| Fixed-depth contradiction | At D=7, `rho_7=28213/2177280`; the weighted 512m condition suffices for m>=2048785. All nonbase parameters exceed that threshold. | This is a direct contradiction target, not an unconditional bound or a proof of the stronger m/60 estimate. |
| Bounded vocabulary and moving precision | The remaining internal words have an envelope of 64 words; complete words have an envelope of 448 when the following anchor is guarded. A bounded entry requires inverse parameter precision proportional to L. | A finite vocabulary does not bound long concatenations. The zero-high-bit interpretation generalizes an inherited lemma and does not itself bound occurrences. |
| [Short clusters](dynamics/SHORT_CLUSTER_GRAMMAR_AND_CAPACITY.md) | After a complete guarded short block, subsequent anchors have slack at most six. Their exact free-phase word envelope has 297 words. | This is an envelope, not a source-realization or counting theorem. The final unguarded crossing is treated separately. |
| Capacity scale | The specified full-strip ceiling-capacity calculation needs past-plus-future word length of order L to reach m/29. | This limits that calculation; it is not a lower bound on actual occupancy or an obstruction to finer source arithmetic. |
| [Marked formal family](strategy/MARKED_FORMAL_FAMILY_AND_INJECTIVITY.md) | For L>=3500, exponentially many real-band formal completions have short residence episodes and many expensive renewals. For L>=6000, an exponential subfamily has all specified long past words distinct. | No actual prescribed-source realization, integer endpoints or complete CRT/location realization is asserted. |

The hybrid ledger is

\[
\Delta e\le\frac{211}{19440}(d+1)
+\frac{\mathcal W_{\le D}}{311040}
+\frac1D\left(\frac{869}{9720}+\frac1{3\,2^{D+1}}\right)\mathcal V
-\frac1{3\Gamma_p},\qquad D\ge7.
\]

It keeps the original coefficient and initial carry subtraction. It bounds
actual carry excess; the sharper price is not a bound on the old fixed
deep weights. Negative controls show why that substitution and extending
the same formula to D=5 or D=6 would be invalid.

## Exact next positive task

Prove a source-dependent budget for the weighted original charged blocks
with anchor slack at most seven, under the retained actual guards. The
complete endpoint hypotheses are additionally needed for the contradiction.
Every such anchor has a complete prefix with parameter depth
`K=S_a-51>=3^r-36`, and its inverse residue is the ordinary integer j.
The missing implication must connect this moving source information to
the number or weights of shallow entries.

The formal construction proves that residence, a bounded local vocabulary
and the stated long-word injectivity test alone do not give this budget.
The fixed-cylinder observation also cannot supply it: realizations of a
fixed finite word at larger parameters become deep. A useful next proof
must retain joint source arithmetic, actual integer locations, or another
condition beyond these particular combinatorial tests. No general
impossibility claim for all source-aware methods is made.

The [next source target](NEXT_SOURCE_TARGET.md) states an explicitly
unproved high-inverse-bit assertion at the first overweight prefix and
proves that it would suffice, reserving the maximum charge for the final
block. Its two-entry refinement calculation supplies no new charge bound.

Even a successful retained central-band contradiction leaves other bands,
totals, parameter classes, actual coefficient crossing and exhaustive
smaller-source certificate coverage as separate proof obligations.

## Verification and provenance

The three suites pass **228,481 fresh exact assertions**: 140,273 arithmetic,
41,676 dynamics and 46,532 strategy. Complete ordinary proofs establish
uniform claims. Internal readers other than the authors reviewed every
contribution; the three review receipts contain 22 input-hash bindings. Repeated runs
are not counted again.

Only the r=4 source is materialized, over 200 guarded cuts. Formal phase
profiles and finite inequality controls are explicitly separate. No enormous
nonbase source, historical-suite replay, Lean replay or external peer review
is claimed. The [provenance record](PROVENANCE.md), [internal review](REVIEW.md)
and [aggregate receipt](validation.json) state the exact scope. This is a
fresh reconstruction of arguments preserved in the conversation, not a
byte-identical restoration of lost unpublished files or receipts.

Run from the repository root:

    python research_directions/bounded-entry-carry-2026-12-08/validate.py

The component is frozen separately before report integration. The report
README records which snapshot its PDF actually contains; a TeX fragment
alone is not a claim of successful compilation or visual inspection.
