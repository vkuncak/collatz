# Review and verification scope

Date: 8 December 2026.

## Mathematical and implementation review

A separate assistant reviewer read the complete generalized proof note and
compiler. The review found no mathematical defect in fixed-word solution
parametrization, positivity, strict-size truncation, source-congruence
intersection, or the repeated-block coordinates. Its wording suggestion to
state “positive integer x” explicitly in Lemma 3 was incorporated; no formula
or compiler change was needed.

The reviewed compiler SHA-256 is
`3bfea05ca4dfc6eb33ed7f109dd48b25d464212939bc51c04274382e733ab0e5`.
The reviewer reported 326 separately executed exact controls: 230 fixed-pair
completeness controls from direct trajectories, 9 word-guard controls,
35 finite-interval/gcd-refinement controls, 8 independent CRT source
reconstructions, 8 endpoint identities, 8 exact q valuations, 8 reduced
r-guard checks, 10 period checks and 10 prime-divisor period controls.
Those additional controls were run inline; they are not represented as a
separate reproducible script and are not added to the primary driver's counts.
The committed driver supplies the reproducible validation scope below.

The lead reviewed the three literature notes and the ordinary odd-budget and
graph-potential deductions. One draft sentence incorrectly suggested that a
fixed shortcut word could have an integral final state but incorrect internal
parities. It was corrected: terminal integrality is equivalent to every guard
for that fixed word and integer source. Checking a single representative or
matching two formal rational endpoints is a different condition.

These are internal assistant reviews. No external peer review or new Lean
formalization is claimed.

## Reproducible finite checks

Run `python research_directions/sequence-existence-literature-2026-12-08/validate.py`.
The [receipt](validation.json) binds the proof note, compiler, driver, and
frozen six-case calibration receipt. It covers:

- Every binary word of length at most 7 on a full source-residue cycle,
  comparing formal integrality against an independent step oracle.
- All 961 pairs of words of length at most 4 against all ordered S-pairs
  in the declared interval, plus actual whole-progression points.
- A separate finite singleton interval and impossible congruence refinements.
- 306 repeated expanding-block instances, wrong-guard controls, and
  48 normalized stress-class sources.
- Exact reconstruction of all six inherited source/target bases and steps.

One draft test compared two representations of a singleton progression as
objects; refining the singleton changes its unused step while leaving the
set unchanged. The test was corrected to check the represented singleton
and its bound. This was a test-expectation correction, not a compiler defect.

The ordinary proofs justify the general arithmetic formulas. These finite
checks do not prove universal existence of a merger, a successful unbounded
odd budget, or a complete residue cover. No ancestor-language engine or
residual termination solver was implemented in this checkpoint.

## Literature and preservation

Each assessment records the primary versions and passages inspected. The
lead independently opened the principal Stérin, Monks, Bernstein–Lagarias,
Laarhoven–de Weger, Applegate–Lagarias, Yolcu–Aaronson–Heule,
Krasikov–Lagarias, Inselmann and Tao sources. This verifies cited statements
at the indicated passages, not every proof or computational certificate in
those papers. Version or access limitations are recorded in the notes.

All existing mathematical components, the four annulus files, the 1,107
report-manifest sources, and the compiled 484-page PDF are preserved. The
report integrity check, recursive-component validation, annulus calibration
and historical relocation check passed again in this round with their
original scopes. The consolidation audit is
[recorded separately](../../historical/branch-consolidation-2026-12-08/README.md).
No report rebuild, new page inspection or historical Lean replay was run.
