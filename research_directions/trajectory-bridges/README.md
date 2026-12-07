# One trajectory across the Collatz approaches

This component connects the report's residual carry, source-cylinder,
chronological approximation, inverse coverage, periodic-word, and
shifted-state arithmetic approaches. It starts from merged main
`3fecd2c5b21ea98dc9d45d02ca678e6a75ae9999` (PR #16), whose manuscript
content is the reviewed `46d484dc99523c9af2bcb424ccb5f0e3d0482efb` report.

## Read the results

- [SYNTHESIS.md](SYNTHESIS.md): established connections and the remaining
  source-dependent objective.
- [CROSS_COORDINATE_BRIDGES.md](CROSS_COORDINATE_BRIDGES.md): the exact
  coordinate dictionary, slack as endpoint height, persistent source defects,
  paired completion centers, and the critical target-product restriction.
- [COMPARATIVE_TRACE.md](COMPARATIVE_TRACE.md): the same actual `r=4` source
  and formal J71 near-word examined in each coordinate system.
- [GLOBAL_BRIDGES.md](GLOBAL_BRIDGES.md): center defects, primitive periods,
  the explicit finite shadowing family, and a symbolic least counterexample.
- [SOURCES.md](SOURCES.md): existing report dependencies and primary-source
  roles, without a literature-priority claim.

The new report section is
[`research_report/sections/trajectory_bridges.tex`](../../research_report/sections/trajectory_bridges.tex).
The main text still ends with the proof program.

## What is established

Within the existing residual linear budget, a guarded formal endpoint obeys
`2^D N < x < 2^(D+1) N`: slack is exactly its dyadic height band.
The carry occupation and chronological sum are the same scaled quantity.
The original-target score is a chronological completion at center `-N`.

A failed source bit persists under every formal continuation. Once the
endpoint becomes nonintegral, adding any dyadically integral completion
center cannot improve its source precision. In the J71 example this
precision freezes at 52 bits despite a final total of 639 divisions.

The center defect controls both shifted-state evolution and changes of
chronological completion. All zero-defect words at a fixed periodic center
are powers of one primitive word; their actual source agreement has a
finite valuation budget. The family `2^(3k+1)-5` realizes exactly `k`
copies of `(1,2)`, then exits with valuation 3. Its moving phase shifts
remain smooth during the shadow, showing why fixed-center prime results
must retain that hypothesis.

For a hypothetical nonrepeating orbit, the real approximation error is an
absolutely convergent signed sum of actual block defects. The two centers
`1` and `-N` have complementary arithmetic for a Mersenne target. Under
the stated guards and ternary-valuation condition, the natural product
for the target completion is greater than one at a critical checkpoint.

These results do not prove uniform residual descent or universal Collatz
coverage. The complete actual `r=4` replay reaches one; the formal word
fails its source condition. The general shadowing family is only a
finite-prefix construction, with no assertion here that all its members
terminate or that its first exit already descends.

## Reproduce the exact finite controls

From the repository root:

```sh
python research_directions/trajectory-bridges/verify_comparative_trace.py --repo .
python research_directions/trajectory-bridges/verify_cross_coordinate.py --repo .
python research_directions/trajectory-bridges/verify_global_bridges.py
python research_directions/trajectory-bridges/plot_comparative_trace.py
```

The first three drivers use exact integers and rational numbers. The plot
uses floating-point logarithms only for drawing; its data comes from the
exact trace. Receipts report finite control ranges and driver hashes.
The controls overlap and should not be added as a count of distinct inputs.

Ordinary proof review and independent replays are recorded in
`ROOT_REVIEW.md`, `CROSS_REVIEW.md`, `TRACE_REVIEW.md`,
`GLOBAL_REVIEW_OF_TRACE.md`, and `proof_review.json`. These are internal
mathematical and computational reviews, not external peer review or a new
proof-assistant certificate.
