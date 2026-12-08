# Integration review: actual order, cap diagnostics, and prime escape

Date: 8 December 2026. Baseline:
`2276b243f2dfa5555e2abce3d4abfb1e8b108393`.

This round investigated the missing actual-cover bridge through three
independent angles: cap geometry, prescribed-source arithmetic, and
actual return dynamics. The lead reconciliation produced the general
finite-center escape theorem. All are ordinary mathematical arguments
with their explicitly attributed external inputs; these reviews are
internal assistant reviews, not external peer review or formalization.

## Independent reviews

- [Order and return dynamics](dynamics/ORDER_REVIEW.md), reviewed by the
  source-arithmetic agent, checks the full positive correction, coefficient
  height in Rhin's bound, equality case of the budget, linear-horizon
  specialization, lexicographic state ranks, and two-type countercontrol.
- [Cap covers](dynamics/CAP_COVER_REVIEW.md), reviewed by the dynamics
  agent, checks matching with either start parity, the shallow-count
  bridge, longest-block greedy proof, exact score recurrence and linear
  evaluation, mandatory trailing gap, and the formal slack-one limitation.
- [Shallow prime support](review/SOURCE_SUPPORT_REVIEW.md), reviewed by
  the dynamics agent, checks the zero-defect classification, seven-vertex
  count, short-word size, distinct occurrence counting, Beukers--Schlickewei
  group rank including the coefficient pair, and strict integer cutoffs.
- [General prime escape](review/PRIME_ESCAPE_REVIEW.md), reviewed by the
  source-arithmetic agent, checks normalized-center growth, the finite
  dictionary run constant, fixed-word unit reduction, vertex/edge deletion,
  and the order of quantifiers for growing prime pools.

Each review binds the inspected source bytes. The lead also read and
reconciled the complete proofs, checked the common source/target contract,
verified the two-variable published statement directly, and checked the
exact density coefficients and finite verification controls.

## Corrections and distinctions retained

The cap investigation first considered full-prefix partitions. Its exact
criterion shows that a single invalid pair defeats every such partition;
this cannot be interpreted as a lower bound on a large restart count.
The final account separates capacity, full-prefix block count, and the
interrupted schedule score. The matching lower bound from `E_0+E_1`
does not itself pay the restart costs.

Order rigidity concerns actual positive odd states, with all original
guards and a proved height budget. It is not applied to formal profiles
or to arbitrary longer trajectories. Actual extrema belong to the
selected shallow subsequence. The two-type control changes the source
and omits the full terminal contract.

The support and escape arguments count distinct actual endpoint pairs;
order rigidity supplies that premise. A fixed return word makes its
coefficients fixed. The sharper two-variable theorem is applied after
adjoining one coefficient-pair generator, so the rank is at most
`2|S|+1`, with bound `2^(16|S|+16)`. Many coefficient primes do not
cost independent generators, but the extra generator is not omitted.

The support notation uses `sigma` to avoid collision with the critical
division total `s`. Empty or singleton shallow sets are explicitly
handled in the span bounds. The general density proof fixes the return
length cutoff before taking a lower limit, then lets that fixed cutoff
increase; it does not substitute a moving dictionary into a fixed bound.
The prime pool may vary, but its growth hypothesis remains explicit.

The finite scripts do not prove Beukers--Schlickewei or Rhin. The latter
retains the earlier report's attribution and primary-source access
limitation. The former is a newly checked published input, with source
details in [SOURCES.md](SOURCES.md).

## Result of the reconciliation

The cap criterion is now exact and testable for a supplied prefix; it is
still not forced by the prescribed source. The actual survivor conditions
are stronger: distinct near-target visits must have many genuine turns
and a quantitatively growing prime support, with many visits escaping
too-small pools simultaneously across a fixed center dictionary.

No contradiction among those necessary conditions has been proved.
Increasing prime complexity and interrupted-cover failure are compatible
with the retained hypotheses. A new source-specific upper bound or
exhaustive cover remains necessary. No historical proof or receipt is
rewritten, and no historical research suite or Lean run is represented as
replayed by this component.

## Editorial correction during report integration

After the initial milestone `1dd33a4758fbd37d87706039c01f994af7ac7bf1`,
the report review caught a directional ambiguity in the component README:
"coverage upper bound" should read "escape upper bound", or equivalently
a sufficiently strong **lower** bound on shifted coverage. The theorem
already lower-bounds the uncovered count `U`; its formulas, proofs,
verifiers, receipts, and independent mathematical reviews are unchanged.
The README wording is corrected here and the component manifest and
validation bindings are regenerated. Repeated validation does not add to
the recorded 1,294,252 distinct suite assertions.
