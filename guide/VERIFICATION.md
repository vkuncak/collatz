# Verification for the 12 December guide

The [153-page PDF](collatz_research_guide.pdf) and [Markdown](collatz_research_guide.md) contain 89 numbered guide results. Counts include conditional statements and corollaries. See [build details](build_summary.json), [catalogue validation](guide_validation.json), the [reviewed pages](visual_review.json) and [publication record](PUBLICATION.md).

## What was checked

* Built the guide with Pandoc 3.1.11.1 and TeX Live via `latexmk`. The final log has no overfull boxes, missing characters, undefined controls or unresolved references. One underfull box remains. Checked for replacement characters and two observed character-encoding errors in extracted text.
* Rebuilt the source and bibliography catalogues. The report graph has 171 inputs and no omitted section files. The result register retains full source text for 484 statement and 463 proof environments. It does not reclassify the status of the arguments.
* Checked the assembled Markdown against its chapters, result identifiers and references, display delimiters and all 531 relative-link occurrences representing 345 distinct targets. This tests local file existence. It does not verify the content of external sites.
* Verified the 2,079 inherited paths outside `guide/` against the pinned report checkpoint, allowing the explicitly recorded active navigation files to differ. The [report verification](../research_report/report_validation.json) separately compares the preceding 444 statements and 423 proofs byte for byte.
* Replayed the [survivor controls](../research_directions/survivor-constraints-2026-12-12/CHECKS.md), the [affine controls](../research_directions/affine-coalescence-2026-12-12/CHECKS.md), historical archive integrity and the report source manifest. The research records distinguish finite proof inputs from diagnostic examples.
* Built the new [Lean project](../lean/README.md) with 4.37.0-rc1. All 13 executable guards passed. All six project modules passed kernel replay. The 15 selected declarations in [the audit](../lean/verification.txt) use at most `propext`, `Classical.choice` and `Quot.sound`. The finite edge table needs no axioms. This proof concerns the Collatz maps, hitting and first returns.

## Limits

There is no new replay of the historical Lean projects or the published external convergence computation. The statistical, Diophantine and computer-assisted arguments in the research notes remain ordinary mathematics, subject to review. The current replay does not prove the Collatz conjecture.

See [build commands](README.md) and the [earlier verification record](https://github.com/vkuncak/collatz/blob/552f66ba8f9be0a5febe29b5930c9dec6b2fed17/guide/VERIFICATION.md).
