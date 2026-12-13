# Verification of sparse returns and ordinal degree

[PR #60](https://github.com/vkuncak/collatz/pull/60) now has a
[197-page guide](collatz_research_guide.pdf), 135 numbered statements
and 113 references. The current additions are S59–S62 and D26.

* The [validation record](guide_validation.json) checks 750 relative
  links to 500 targets. Compared with the [Part XIV checkpoint](https://github.com/vkuncak/collatz/tree/fd7a73bc099b11c8e57a134a18887daa99a6d1e4)
  four navigation files changed out of 2,424 files outside the guide.
  All 544 statements and 520 proofs in 192 report inputs are indexed.
* [Visual review](visual_review.json) covers the new guide sections.
  Text bounds and repository paths were checked on all pages, including
  820 guide and 972 report links. Both builds have zero overfull boxes,
  unresolved references and missing characters. One underfull line
  remains in the guide's chronological approximants entry.
* [12 excursion checks](../lean/excursion_verification.txt) and
  [28 checks on tuples and sparse selection](../lean/thin_verification.txt)
  use at most the standard axioms in Lean 4.37.0-rc1. The finite
  time estimates and transfers are formal. The interpretation in
  terms of primitive recursion, the application of Inselmann's theorem
  and the simultaneous progression transfer are written proofs.
  No high-cutoff computation was rerun.

## Optimal prefixes and finite horizons

These figures refer to the [earlier edition](https://github.com/vkuncak/collatz/tree/edcf37d97a57742d87ff505f150f6fa300dbbf1c/guide).

[PR #60](https://github.com/vkuncak/collatz/pull/60) continues
with a [195-page guide](collatz_research_guide.pdf), 130 numbered
statements and 109 references. See S55–S58 and D24–D25.

* The [receipt](guide_validation.json) checks 736 relative links
  to 490 targets. Of 2,403 files outside the guide at the
  [Part XIII snapshot](https://github.com/vkuncak/collatz/tree/18707332f54206ef0605b0fbc4335155057c25e8),
  four navigation files changed. All 537 statements and 513
  proofs in the 191 report inputs are catalogued.
* The [sample renders](visual_review.json) cover the literature
  comparison, examples, estimates and continuation plan. Text
  bounds and repository paths were checked throughout both PDFs,
  including 805 guide links and 965 report links. The guide retains
  one underfull line in the chronological approximants entry.
  Both builds have zero overfull boxes, missing glyphs or unresolved
  references.
* [20 Lean checks](../lean/optimum_verification.txt) use at most
  standard axioms on Lean 4.37.0-rc1. The implication in S55,
  the signed parametrization in S57 and the modular lifting step
  in S56 are formal. The rest of S56, S58, D24 and D25 have
  written proofs. Three short [Python checks](../research_directions/optimal-prefixes-2026-12-13/README.md)
  cover cycle constants, sparse examples and the merger classification.
  No new high-cutoff run. The external height and the cited
  matching lower bound with the floor were not replayed.

## Inverse competition and exact rates

The following figures refer to the [earlier edition](https://github.com/vkuncak/collatz/tree/6326e3cd2207a630d2dde2fb1f9e5d42c9241efd/guide).

[PR #60](https://github.com/vkuncak/collatz/pull/60) includes the
[191-page guide](collatz_research_guide.pdf), 124 numbered statements
and 106 bibliography entries. S51–S54 concern smaller sources.
D22–D23 give the two counting arguments.

* The [validation receipt](guide_validation.json) checks 722 local
  links to 475 targets. Of 2,383 files outside the guide at the
  [Part XII snapshot](https://github.com/vkuncak/collatz/tree/95bd26a441c7ba9f8e5f1ee2912c35be72866119),
  only four navigation files changed. All 529 statements and
  505 proofs in the 190 report inputs are catalogued.
* The [sample renders](visual_review.json) include the comparison
  of the two clocks, the worked collision and its Lean check.
  Text bounds and repository links were checked throughout both
  PDFs, with 791 guide and 952 report links checked against the
  relevant trees. The guide retains one underfull line in the
  chronological approximants entry. Neither build has overfull
  boxes, unresolved references or missing characters.
* The [Lean receipt](../lean/competition_verification.txt)
  reports 21 declarations with at most the three standard axioms.
  The three examples for 39 in §6.22 also passed kernel reduction
  on Lean 4.37.0-rc1. The [direction](../research_directions/inverse-competition-2026-12-13/README.md) has
  five short Python checks, including the rational simple-arc bound.
  The entropy arguments and rates are written mathematics. No
  new high-cutoff interval or external computation was replayed.

## Sequences and least predecessors edition

The figures immediately below refer to the [previous edition](https://github.com/vkuncak/collatz/tree/6ecda36918e14a55f3557c481b76c067361ec8ac/guide).

[PR #59](https://github.com/vkuncak/collatz/pull/59) now includes
[185 pages](collatz_research_guide.pdf) and 118 numbered statements.
S47–S50, D20–D21 and R10 distinguish Lean results, written arguments,
explicit examples and asymptotic statements using external inputs.

* [Guide validation](guide_validation.json) checked 698 relative links
  to 456 unique targets and the hashes of 2,357 files outside the
  guide at the [Part XI snapshot](https://github.com/vkuncak/collatz/tree/3d35831e7ecfed6d7f828d70311c48fd6f0471f2).
  Four navigation files subsequently changed. The report catalogue
  preserves all 519 statements and 495 proofs in 189 inputs.
* [Selected page renders](visual_review.json) were inspected with
  Poppler. Text bounds and repository paths were checked on every
  page, covering 764 guide and 937 report links. The guide had one
  underfull line in the earlier chronological approximants entry.
  Neither build had overfull boxes, unresolved references or missing
  characters.
* The [incremental Lean checks](../lean/transitions_verification.txt)
  list the dependencies of 16 declarations. Only the standard three
  axioms occurred. No new high-cutoff interval check was attempted.
  [The research log](../research_directions/shifted-runs-2026-12-12/README.md) links the
  proofs and small Python checks for the counts, digits, mechanical
  comparison and inverse records.

## Return maps and interval edition

The figures below describe the [archived guide](https://github.com/vkuncak/collatz/tree/5fa789f84dd7b5a8860a43b18c86b23c20943a84/guide).

[PR #59](https://github.com/vkuncak/collatz/pull/59) expands the guide
to [181 pages](collatz_research_guide.pdf) and 111 numbered results.
[§3.10](parts/03_literature.md) compares the verification methods.
[S43–S46](parts/04_sufficient_set.md) cover the shifted branch,
record clock, lifting rule and interval theorem.

* Checked the [187-input report catalogue](report_results.json) against
  [the report checkpoint](https://github.com/vkuncak/collatz/tree/b1259e77e5164b436bc9c23fdebc13180fd88f77/research_report).
  It contains 510 statements and 486 proofs. [Report validation](../research_report/report_validation.json)
  preserves every previous statement and proof verbatim.
* Reviewed the [sample renders](visual_review.json) and scanned both PDFs
  for page overflow and corrupted text. All 665 local guide links in the
  assembled Markdown resolve, covering 440 unique targets. Checked 731
  repository links in the guide PDF and 922 in the report PDF against
  the respective Git trees, using the verified base for live paths.
* The [guide build](build_summary.json) uses Pandoc and TeX Live with
  latexmk. There is one underfull box, no overfull boxes, missing
  characters or unresolved references. The [validation](guide_validation.json)
  checks the catalogues and all 2,333 files outside the guide at the
  report snapshot, with three subsequent navigation updates.
* The 102 bibliography entries comprise 73 inherited keys and 29
  supplementary entries. The Williams reference moved into the report.
* The [native comparison](../research_directions/certified-prefix-2026-12-12/timings.txt)
  ran on cached imports alongside a C++ control. The extra axiom belongs
  only to the optional measurement. The [interval](../lean/prefix_merge_verification.txt)
  and [merger](../lean/prefix_lift_verification.txt) kernel receipts are
  from the preceding research checkpoint. No lengthy Lean run or
  external verification was repeated for this edition.

## Earlier single-class edition

The [previous 176-page PDF](https://github.com/vkuncak/collatz/blob/ef9fc8a6dd8fdc7ba4e1d9495cfec8ce93b7b631/guide/collatz_research_guide.pdf) and [Markdown](https://github.com/vkuncak/collatz/blob/ef9fc8a6dd8fdc7ba4e1d9495cfec8ce93b7b631/guide/collatz_research_guide.md)
contain 107 numbered results, including conditional statements and corollaries.
See [the previous verification record](https://github.com/vkuncak/collatz/blob/ef9fc8a6dd8fdc7ba4e1d9495cfec8ce93b7b631/guide/VERIFICATION.md).

## Reading editions

* Used Pandoc 3.1.11.1 and TeX Live via `latexmk`. The final guide log records one underfull box, no overfull boxes, missing glyphs, undefined controls or unresolved references.
* Checked chapter assembly, result identifiers, references and display delimiters. All 635 relative-link occurrences resolve to existing local targets, representing 420 distinct links. Checked the 697 repository link annotations in the guide PDF against their Git trees, using the verified base for live paths. All 15 Markdown files in the reading collection are represented. After pinning the guide links, all 176 pages matched the reviewed edition in extracted text and rendered pixels at 72 dpi. These checks do not certify external websites.
* Checked 2,176 files outside the guide against the [report snapshot](https://github.com/vkuncak/collatz/tree/27c546d45036738731a2209d131194b2eab386c1). The validation lists the shared navigation files changed since that snapshot.
* Rebuilt both catalogues. The 184 report inputs contain 505 statement and 481 proof environments. All section files are included. The [report validation](../research_report/report_validation.json) also checks that all 484 earlier statements and 463 earlier proofs are preserved verbatim.
* Preserved the 68 inherited bibliography keys. The expanded catalogue contains 98 entries. Checked the PDF text against page boundaries and inspected the [sample renders](visual_review.json).

## Checks for this edition

Lean 4.37.0-rc1 replayed 51 project modules. [CheckOdd.lean](../lean/CheckOdd.lean) includes three kernel examples, 18 executable tests and 45 axiom reports. The [replay record](../lean/odd_verification.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The formal results include S40, the bijection and inverse in S41, sufficiency and unique representation in S42, the executable compressed maps and a separate odd right inverse with a deadline of 25 shortcut steps.

Ran all eight [companion checks](../research_directions/odd-landing-2026-12-12/README.md). The [outputs](../research_directions/odd-landing-2026-12-12/CHECKS.txt) cover the inverse words, sharpness certificates, multiplicities, density and finite verification lists. The exact arithmetic description of the 111 progressions in S42, their minimal period and density, the optimality statements and the asymptotic counts have ordinary proofs. The finite experiments do not certify convergence of every retained input.

## Compressed landing in PR #57

Lean 4.37.0-rc1 replayed 46 modules. [The new checks](../lean/CheckThree.lean) include a kernel example, 13 executable tests and 33 axiom reports. The [log](../lean/three_verification.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The two S37 rows, their first-landing formula and valuation, both replacement bounds in S38 and the dynamics of S39 are formalized. The full list of convergent companions in S37 still uses an ordinary proof.

Ran all seven [component checks](../research_directions/three-halvings-2026-12-12/README.md). The [outputs](../research_directions/three-halvings-2026-12-12/CHECKS.txt) cover the inverse tables, both sharpness calculations, comparison examples, arithmetic counts and finite verification lists. The sharpness, density and asymptotic arguments use ordinary proofs. The long-delay estimate for unequal clocks relies on an external logarithm bound. The checks of finite lists leave the retained inputs as separate convergence obligations.

## Adjacent runs in PR #56

Lean 4.37.0-rc1 built the new modules and replayed all 41 project modules. [The eight examples and 14 axiom reports](../lean/CheckAdjacent.lean) cover both the descent and repeated-image cases. The [replay record](../lean/adjacent_verification.txt) lists at most `propext`, `Classical.choice` and `Quot.sound` for the selected results. The finite inverse tables for S36 use kernel reduction. No external convergence range is assumed for S36.

Ran all four [companion checks](../research_directions/adjacent-runs-2026-12-12/README.md). These cover the finite inverse certificates, 298 examples of the three-halving formulas, the adaptive words and 24 sample descents, rational inequalities and examples of passage estimates. In that edition S37, D19 and the additional comparison bounds had ordinary mathematical arguments. The sharpness result with unrestricted incoming time uses Barina’s published verification. The passage estimates use the rational Subspace Theorem. Neither external input was independently verified.

## Related-work edition in PR #55

Ran all three [reading-note checks](../research_directions/related-work-notes-2026-12-12/README.md), including the optional prime tables. The new script exercises the one-bit witnesses, phase identities, hitting times, inverse ranks, integer weight inequalities and dyadic interval counts. Checked the local paths and math delimiters in the notes. The arguments in Chapter 3 and after S27 and D17 are ordinary mathematics. The classical linear program, the external logarithm estimates and the external formalizations were not rerun.

## Earlier sparse and modified-map edition

* [General sparse theorem](../lean/Collatz/Sparse.lean) and [earlier replay](../lean/sparse_verification.txt) cover the nested restrictions, recurrence, the common cycle witness and uniform interval count. The [modification replay](../lean/modification_verification.txt) with Lean 4.37.0-rc1 covered the 38 modules then present. The 31 declarations selected for the modification audit use at most `propext`, `Classical.choice` and `Quot.sound`. See the [exact statements and commands](../lean/MODIFICATION.md).
* Ran the [new finite checks](../research_directions/sparse-descent-2026-12-12/README.md), including the inverse and adaptive certificates, exponent inequalities and return examples. The executable examples illustrate the return tests. The asymptotic arguments and pointwise comparisons in S34–S35 and D15–D18 remain ordinary mathematical proofs. The sharper ballot estimates also lie outside the Lean replay.
* Neither modification establishes global convergence of the original map. No historical Lean projects or external verification of convergence were rerun.

See [build commands](README.md) and the [previous verification record](https://github.com/vkuncak/collatz/blob/2ea3ea9718634e5f823d425676bbe3a44c380fe8/guide/VERIFICATION.md).
