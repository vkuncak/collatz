# Assessment scope, review and reproducibility

Date: **9 December 2026**.

## Scope and provenance

This checkpoint answers the user's request to compare results in the
report with results added after it and identify the most promising
directions. It is based on consolidated main
4bab7cae93b9d7c131695c373714846a388629e5, after PR #44 was merged.

Three internal assistant lanes read the relevant proof notes:

1. Report routes: endpoint exclusions, source occupation, lattice
   saturation and height, Mersenne crossing, source bits, compression
   and finite-feature rank barriers.
2. Post-report work: complete recursive constructor and exact coverage
   theorem, annulus calibration, fixed-word compiler and the
   sequence-existence supplement.
3. Global and density work: induction closure, sufficient sets,
   normalization, residual resolvers and the long-ascent transfer
   obstruction.

The lead synthesized these assessments, checked the principal formulas
and relevant source passages, and retained both positive results and
failure scopes. The report-route reviewer separately checked the
uniform-center criteria, refined source precision, inverse-integrality
argument, least-source size check and parity-tail implication.

These are internal assistant reviews. They are not external peer
review, formal verification, or an independent reproof of every
theorem in the 484-page report. The audit focused on the results and
interfaces that determine the research priorities; the whole PDF was
not visually reviewed or rebuilt.

## Principal baseline evidence

- The compiled report's sufficient-set and residual sections establish
  its current induction contract and selected families.
- The critical reassessment states the gap between excluded growing
  families and all actual survivors, as well as the broad safe crossing
  budget.
- The source-upper and endpoint-selection sections retain the actual
  source and precision/height limitations.
- The complete recursive source-coverage note proves collapse to one
  fixed-source test and the excluded exact annulus 17.
- The annulus receipt records six genuine forward-return progressions,
  not a uniform run-count theorem.
- The generalized-certificate note proves exact fixed-pair arithmetic
  and the original-target coordinate identities.

The detailed assessment files identify their exact repository sources.
An inherited validation count is described as inherited; it is not
counted as a new execution in this checkpoint.

## Primary literature checks

The lead reopened the primary sources supporting the main strategic
comparisons, including:

- [Monks et al., Theorem 6.4](https://arxiv.org/pdf/1204.3904):
  forward/cycle sufficiency of 20 modulo 27.
- [Monks, arithmetic-progression sufficiency](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf):
  merge sufficiency of a complete nonconstant positive progression.
- [Stérin, Theorem 1](https://arxiv.org/pdf/1907.00775):
  fixed-odd-budget regular ancestor expressions and their stated
  expression size.
- [Inselmann v3, Lemma 2.13](https://arxiv.org/html/2402.03276v3#S2):
  the quantitative progression-transfer hypotheses.
- [Yolcu–Aaronson–Heule, Theorem 3.17 and Sections 3.1–3.2](https://arxiv.org/pdf/2105.14697):
  the mixed-base termination equivalence and the scope of unary
  matrix-interpretation barriers.

The earlier literature supplement remains the broader bibliography.
This checkpoint does not claim that its review exhausts all Collatz
literature or independently verifies all proofs in the cited papers.

## New derived criteria and their status

Ordinary elementary proofs in the assessment establish:

- Uniform inverse integrality and S guards from a rational center with
  retained ternary precision.
- The exact early and post-exit size expressions, including intercepts.
- Thirteen additional retained ternary digits from the full annulus
  anchor, compared with the fixed affine centers.
- The canonical normalized lower bound for every forward state and
  every merging ancestor coprime to 3 of a hypothetical least S
  counterexample.
- A drift criterion retaining the additive +1 corrections.
- A sample-specific parity-count threshold necessary for failure of
  descent by time 2b, and an exponential-moment condition sufficient
  for a relative-density theorem.

These are conditional criteria and structural deductions. They do not
prove that a suitable merger word exists, that the resolver terminates,
that the parity-tail bound holds, or that a first Mersenne crossing
occurs.

A review clarification is retained explicitly: a leading ratio below
one is the strict-contraction criterion used in the bounded probe.
In principle, ratio one with a negative affine displacement could also
give a uniform reduction. All equal-ratio records in this probe are
the original reverse word and return the source unchanged.

## New bounded computation

Run from the repository root:

    python research_directions/strategy-assessment-2026-12-09/bounded_center_probe.py

The [driver](bounded_center_probe.py) uses fixed-denominator integer
numerators. It independently reproduces the original internal-lane
fraction-based code embedded in [POST_REPORT.md](POST_REPORT.md).
The [machine-readable receipt](bounded_center_probe.json) binds the
driver and two principal inherited source notes by SHA-256.

The checked finite search is:

| Probe | Domain | Result |
|---|---|---|
| Coarse center -65/17 | Every retained inverse state through length 30, with the smallest clock supporting its uniform S guard | 1,999 terminal-S records, no strict contraction; equalities are the original cycle |
| Refined centers F^c(20) | c=1,...,5; length at most 30; odd count at most 4c+14 | 1,991, 1,983, 2,002, 1,998 and 1,999 terminal-S records; none strictly contracting |
| Equal-slope records at refined centers | All equality records in those five searches | Center target 20 and original reverse word; no decreasing displacement |
| Actual source reconstruction | Both exact-annulus CRT units at each of those five clocks | Ten least positive sources and their full prescribed forward words replayed exactly |
| Seven-step exit-center prefixes | All 16 3-integral prefixes, followed by exact finite rational dynamics | Three periodic terminal centers; the others are strictly preperiodic |

No strict-contraction record reached an intercept check. The computation
does not exclude additional ternary partitions, longer words, larger
clocks, later meetings, or nonperiodic parameterized constructions.
Pruning of 3-divisible centers is sound because only even inversions
remain integral and those cannot reach residue 20 modulo 27.
Deduplication at fixed length preserves both the rational state and
its affine coefficient.

## Preservation and publication boundary

Only five inherited active guides are updated: root AGENTS.md,
README.md and CONTINUATION.md, the branch registry, and the report
reading guide. All new mathematics and computation are in this
additive assessment directory.

The tracked-source diff is checked against consolidated main. The
report PDF, mathematical LaTeX, source manifest, build receipt and all
inherited research components remain unchanged. The preserved PDF
SHA-256 is

c9904417850ffd57f333c122b1daa0be096f9ddde833e92b034b2af52c46c0ec.

Local Markdown targets and whitespace are checked for the new
assessment and active guides. No historical research-suite or Lean
replay is claimed.

This checkpoint is published in [PR #45](https://github.com/vkuncak/collatz/pull/45) on one main-based branch.
The initial verified research head is 3cf0b4995805b8acac2ec4691361cede47eeb138.
Main remains the canonical baseline; no remote historical branch is
deleted, no published commit is rewritten, and no merge is performed.
