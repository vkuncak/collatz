# Verification of the related-work edition

The [169-page PDF](collatz_research_guide.pdf) and [Markdown](collatz_research_guide.md)
contain 99 numbered results, including conditional statements and corollaries.
See the [build details](build_summary.json), [validation](guide_validation.json),
[page review](visual_review.json) and [publication record](PUBLICATION.md).

## Reading editions

* Used Pandoc 3.1.11.1 and TeX Live via `latexmk`. The final guide log records one underfull box, no overfull boxes, missing glyphs, undefined controls or unresolved references.
* Checked chapter assembly, result identifiers, references and display delimiters. All 598 relative-link occurrences resolve to existing local targets, representing 389 distinct links. Checked the 653 repository link annotations in the guide PDF against their Git trees, using the verified base for live paths. All 15 Markdown files in the reading collection are represented. These checks do not certify external websites. Links to the local draft require publication to resolve on GitHub.
* Checked 2,176 files outside the guide against the [report snapshot](https://github.com/vkuncak/collatz/tree/27c546d45036738731a2209d131194b2eab386c1). The validation lists the shared navigation files changed since that snapshot.
* Rebuilt both catalogues. The 184 report inputs contain 505 statement and 481 proof environments. All section files are included. The [report validation](../research_report/report_validation.json) also checks that all 484 earlier statements and 463 earlier proofs are preserved verbatim.
* Preserved the 68 inherited bibliography keys. The expanded catalogue contains 98 entries. Checked the PDF text against page boundaries and inspected the [sample renders](visual_review.json).

## Checks for this edition

Ran all three [reading-note checks](../research_directions/related-work-notes-2026-12-12/README.md), including the optional prime tables. The new script exercises the one-bit witnesses, phase identities, hitting times, inverse ranks, integer weight inequalities and dyadic interval counts. Checked the local paths and math delimiters in the notes. The arguments in Chapter 3 and after S27 and D17 are ordinary mathematics. The classical linear program, the external logarithm estimates and the external formalizations were not rerun.

## Mathematical scope inherited from the previous edition

* [General sparse theorem](../lean/Collatz/Sparse.lean) and [earlier replay](../lean/sparse_verification.txt) cover the nested restrictions, recurrence, the common cycle witness and uniform interval count. The [new replay](../lean/modification_verification.txt) with Lean 4.37.0-rc1 covers all 38 project modules. The 31 declarations selected for the modification audit use at most `propext`, `Classical.choice` and `Quot.sound`. See the [exact statements and commands](../lean/MODIFICATION.md).
* Ran the [new finite checks](../research_directions/sparse-descent-2026-12-12/README.md), including the inverse and adaptive certificates, exponent inequalities and return examples. The executable examples illustrate the return tests. The asymptotic arguments and pointwise comparisons in S34–S35 and D15–D18 remain ordinary mathematical proofs. The sharper ballot estimates also lie outside the Lean replay.
* Neither modification establishes global convergence of the original map. No historical Lean projects or external verification of convergence were rerun.

See [build commands](README.md) and the [previous verification record](https://github.com/vkuncak/collatz/blob/2ea3ea9718634e5f823d425676bbe3a44c380fe8/guide/VERIFICATION.md).
