# Guide verification record

Date: **9 December 2026**. Source baseline: **59b2ffe9185bb72d2fff44e9c85cc4d72f9f7ee2**.

## Deliverable and scope

The revised complete guide has **140 PDF pages**, **44,634 words including its registers and bibliography**, and **72 numbered theorem or corollary statements**. Those statements retain different statuses: classical or project theorems, proved implications with open premises, and inherited results whose longer proofs are linked. Definitions, open objectives and finite experiments are identified separately.

This checkpoint synthesizes the existing project and adds a primary-source literature update. It does not establish universal Collatz descent, complete smaller-source merger coverage, or a newly verified Lean proof. Internal assistant cross-review is not external peer review.


## Post-merge editorial revision checks

The guide-only revision supplied after PR #46 was merged was rebuilt with **Pandoc 3.1.11.1** and `latexmk`. The revision makes no new mathematical claim. Its source-level audit checked the foundational definitions and later notation-introduction sites so that variables are introduced, typed or quantified, and bound before use. In particular, the finite parity-word discussion now fixes the word length, word, odd-count statistic, source and affine intercept before using them; the orbit deficit is written as `\Delta_t(n)`; forward and inverse composition orders and empty-word conventions are explicit.

The revision also moves narrative commit/hash provenance to Pandoc footnotes where that improves readability and removes all occurrences of the flagged adverb from the guide Markdown. The technically meaningful adjective **“actual”** remains where it contrasts genuine Collatz orbit data with formal candidate words or relaxed trajectories.

The revised PDF has:

- **No overfull boxes**.
- **No missing mathematical glyphs**.
- **No undefined controls or unresolved references**.
- One underfull paragraph warning, with no observed clipping or readability defect on the reviewed pages.

The revised PDF was rendered and directly inspected on pages 4, 5, 8, 9, 10, 83, 91, 94, 95 and 140, covering the rewritten foundational definitions, provenance footnotes, reproduction/build section and final bibliography page. No overlap, clipping or broken mathematical rendering was observed.

This editorial package contains only the `guide/` subtree. Therefore the baseline-dependent checks that require Git objects outside `guide/` (the 2,024-file manifest, complete report input graph, and repository-wide relative links) were **not rerun** in this isolated archive. Their PR #46 results below are historical checks of the same pinned baseline. After restoring this directory to the full repository, rerun:

    python guide/build.py
    python guide/validate.py

Those commands should be the authoritative full-repository validation before committing the revision.

## Catalogue completeness

The deterministic catalogue reads Git objects at the pinned baseline, rather than treating the evolving working directory as the old source.

- All **2,024 tracked baseline files**, grouped into **124 components**, have exact paths, Git blob identifiers, byte counts and SHA-256 hashes.
- The compiled report input graph contains **157 TeX files**, including every one of the **156 section files**. No section file is outside the graph.
- All **444 statement environments** and **423 proof environments** in that graph are indexed. The statement types are 152 theorems, 127 propositions, 79 lemmas, 68 corollaries, 12 definitions and 6 examples. These are environment counts, not independent-proof counts.
- The result catalogue retains complete original statement and proof TeX and its source labels. It does not infer an unconditional theorem from an inherited conditional statement.
- The bibliography retains all **66 distinct inherited keys** from the report and five bibliography fragments, preserves duplicate variants, and adds **11 references**, yielding **77 entries**.

The accompanying [source manifest](source_manifest.json), [result catalogue](report_results.json) and [bibliography catalogue](bibliography_catalogue.json) contain the exact data. The generators were rebuilt and checked for agreement with the committed output.

## Mathematical cross-review

Three internal review lanes drafted and cross-checked the main mathematical chapters. The lead integrated the introduction, foundations, literature, remaining project record and continuation plan. Reviews addressed specific correctness risks rather than treating an accumulation of results as evidence of a global proof.

The reviewed points included:

- Actual parity and inverse guards from terminal integrality of a fully specified word.
- The sufficient-set bridge, strong induction, exact recursive coverage collapse, annulus coordinates, necessary budgets and refined center inequalities.
- First coefficient crossing versus actual descent, the source-size budget, clocks, and the distinct old-cut and full-exposure charge ledgers.
- The fixed set of places in the periodic-completion product, including the distinction between factors of the fixed denominator and a changing denominator.
- The short ambient obstruction window versus the desired long-ascent deadline; exact floors, positive exponential-moment parameter and additive corrections.
- Weak-transition termination and preservation of every case in a residue split. A certificate for one child cannot discharge an obligation representing a union.
- The distinction between actual phase bounds and deliberately enlarged reset abstractions; historical formal assumptions and coverage limitations.
- The elementary complex interpolation calculations and the limited meaning of numerical basin pictures.

Clarifications from these reviews were incorporated into the guide. The recent paradoxical-segment bridge explicitly excludes starting values 1 and 2, retaining the published definition's nontrivial domain. No result from the unaudited recent first-crossing manuscript is adopted as a proved dependency.

The review does not claim a fresh proof audit of all 444 inherited report statements. Longer reconstructed or inherited arguments remain identified as proof outlines with exact source links.

## Original PR #46 build and link checks

The original full-repository checkpoint used Pandoc 3.1.11.1 and Tectonic. [build_summary.json](build_summary.json) binds the PDF, generated TeX, compiler log and rendering inputs.

The build has:

- **No overfull boxes**.
- **No missing mathematical glyphs**.
- **No undefined controls or unresolved references**.
- Two underfull paragraph warnings, with no observed clipping or readability defect in the reviewed pages.

The guide validator checked all **484 relative-link occurrences** in the assembled document, representing **312 distinct relative targets**. The complete source inventory additionally checks every baseline file's existence and bytes. PDF links use the pinned research snapshot, live main for navigation, and the guide branch for new artifacts; directory links use GitHub tree URLs.

The validator also checks generated-document consistency, unique guide result identifiers, referenced local result identifiers, balanced display delimiters, unfinished-heading placeholders, build input hashes, and credential-like text in guide sources. These are document and provenance checks, not substitutes for the mathematical proofs.

Commands run in this checkpoint include:

    python guide/build.py
    python guide/validate.py
    python tools/check_historical.py
    git diff --check

The catalogue and bibliography are regenerated by the build and compared independently by the validator. Their standalone check modes are also provided for future use.

## Rendered-page review

The first complete reviewed build had 137 pages. It was rendered with pdftoppm at 100 dpi, and **19 pages** were inspected: 1, 2, 9, 19, 20, 23, 31, 40, 51, 55, 70, 71, 80, 88, 95, 99, 113, 128 and 137. This sample covered the cover, contents, elementary proofs, sufficient-set arguments, ledger tables, density and resolver theorems, complex dynamics, registers and bibliography.

Two page-break issues were corrected: the beginning of E19 was separated from its displayed premise, and a report-index heading was separated from its first entry. The resulting **139-page final build** was reviewed at pages **55, 56, 57, 114, 115, 116 and 139**, confirming the corrections and the final bibliography layout. No clipping or overlap appeared in those final samples.

[visual_review.json](visual_review.json) records each build's PDF hash, sampled page numbers, image hashes and findings. Rendered images are reproducible intermediates in the ignored build directory. The page samples are not a claim that all 139 pages were visually inspected.

## Preservation and inherited evidence

The byte comparison confirms that **2,019 baseline files are unchanged**. The only five changed existing files are active navigation:

- AGENTS.md
- README.md
- CONTINUATION.md
- research_directions/BRANCHES.md
- research_report/README.md

All inherited mathematical components, the 484-page report PDF and its source manifest, historical records, and original verification receipts retain their bytes.

The archive integrity checker passed: 150 relocated files, 1,058,211 archived bytes, 1,143 primary Python receipt bindings and 2,181 available JSON file bindings. These overlapping counts are not additive proof counts. That command checks preservation; it does not replay the historical mathematical suites. No historical experiment suite or Lean development was rerun for this guide.

The live machine-readable document check is [guide_validation.json](guide_validation.json). Publication and exact Git heads are recorded separately in [PUBLICATION.md](PUBLICATION.md).
