# Independent review of the canonical cap-cover results

Date: 8 December 2026. Reviewer: `/root/survivor_dynamics`.
Scope: ordinary internal mathematical review, not external peer review
or a formal proof.

Reviewed source:
[CANONICAL_CAP_COVERS.md](../cover/CANONICAL_CAP_COVERS.md).

SHA-256 of the reviewed proof file:

    6ec5a852e16e9fda5e66c9fd3dba255aeb8e906a56434ba12fb428fc59251e18

## Outcome

All stated mathematical claims check out with their written hypotheses.
No correction is requested. The note provides an exact diagnostic and a
formal obstruction; it does not prove the actual-source cover condition.

## Checks

1. **Matching capacity.** Splitting a valid even block into length-two
   pieces preserves every cap because `B_(a+2u)>=B_a+3u`. This works
   for either parity of the starting boundary. The pieces form a
   matching on covered positions, while every matching itself gives a
   valid schedule. Thus `K_max=2 nu` is exact, including arbitrary gaps
   and unlimited block counts. The leftmost-edge exchange on a path
   proves the claimed greedy matching algorithm.

2. **Full-prefix partition criterion.** The affine normalization in
   `(A_b,W_k)` correctly transforms both odd and even cap positions.
   The anchors `A_b` are nondecreasing. Every containing block's anchor
   is at most `A_(k-1)`, so a locally invalid pair defeats every full
   partition; conversely all locally valid pairs yield a partition.
   Reanchoring a suffix proves that `F` is nondecreasing, including its
   empty-interval value. The standard induction then proves that the
   longest-block rule minimizes the number of blocks.

3. **Single obstruction.** Within twelve aligned increments, the
   comparison `3^12>2^19` forces an aligned `2,2` pair. A barrier word
   cannot contain `2,2,2` or `1,1`, so the following increments are
   `1,2`. Lowering only the designated two slacks to one gives positive
   valuation increments; returning to slack two happens at an increment
   two and leaves valuation one. Exactly the designated aligned pair
   fails eligibility. The initial slack and fourteen-position conditions
   are sufficient for the joins and available following pair. No actual
   source or terminal band is inferred from this control.

4. **Score recurrence.** State `D_i` has already paid for its current
   gap; state `C_i` has no current gap. Appending a gap, a block after a
   gap, or an adjacent block therefore gives exactly the two displayed
   transitions. `C_0=0` supplies an initial block without charging a
   fictitious leading gap. It also lets the empty schedule enter `D_1`
   with its one gap charge. The compulsory unexposed tail gives
   `max(D_d,C_d-g)`, not a charge for every final state. The empty
   schedule has negative score at the published costs and cannot meet
   the positive exclusion threshold.

5. **Linear evaluation.** For one parity, later starts have no smaller
   `F(a)`. Their valid-end searches therefore advance two pointers only
   linearly many times. The same monotonicity makes older low-valued
   deque candidates safe to discard: a newer dominating start expires
   no earlier. Each start is introduced and removed at most once.
   Arithmetic-operation counts are stated separately from the cost of
   generating the actual source prefix.

6. **Slack-one capacity.** Eligibility is exactly a barrier pair `1,2`
   or `2,1`. There are no adjacent ones. With `d>=12`, at least one
   adjacent `2,2` exists; after deleting those edges, every alternating
   component has at least as many twos as ones. This includes the first
   and last components, whose adjacent deleted edge fixes their relevant
   endpoint to two. Every one can be matched to a distinct two, proving
   the exact count. The strict bound using `kappa>19/12` and the displayed
   score difference are consistent.

7. **Block-length obstruction.** A valid slack-one block of length
   `2v` requires its barrier increase to be at most `3v`. For `v>=6`,
   the power comparisons make that increase at least `3v+1`, so every
   valid block has length at most ten. Its reward is then smaller than
   its block charge even before gap costs. Consequently no such schedule
   can meet the published inequality, regardless of where it is placed.

8. **Shallow-count capacity bridge.** Each eligible connected component
   is a path, so its unmatched vertex count is precisely its parity;
   summing gives `K_max=d-O`. An ineligible edge is charged either to
   its slack-zero first vertex or to its slack-at-most-one second
   vertex. Each vertex has only one outgoing and one incoming edge.
   The nested count `E_0+E_1` correctly permits a slack-zero vertex to
   receive both charges. Removing the bad edges yields `H_bad+1`
   components, proving the stated lower bound on capacity. The added
   verifier controls reconstruct component lengths independently of
   the matching count and check all three identities/inequalities.
   The result is correctly limited to unlimited-block capacity; no
   restart-cost or published-score lower bound is inferred.

## Evidence and limits

After completing the proof review, I also read the completed verifier and
its receipt. The two-parity endpoint search, deque dominance and expiry
logic, and covered/uncovered transitions implement the displayed
recurrences correctly. Their reference algorithms enumerate intervals or
complete next-block/gap decisions independently of the sliding windows.
The finite controls include positive feasible prefixes, both start
parities, four cost choices, full-cover partitions, the slack-one capacity,
and the isolated bad pair.

The final recorded run passes 362,058 exact assertions, including 26,971
prefix controls of the shallow-count bridge. I checked its four
source bindings against the available bytes, without rerunning the suite
or adding its assertions to a second count. Reviewed verifier SHA-256:

    8d8a623e93228a9c1c71ed7d6ce3250a4224bf9a3c337d132ae7c3843e4dbb0f

Reviewed receipt SHA-256:

    e05a5495fac9d56986b8f10cb143eadc610dead5cfd5d2532f24a93f5ffd2e16

These finite executions support the algorithms and controls; they do not
replace the written uniform proofs. No historical suite was replayed by
this review.

The converse of the optimized score test is restricted to the **published
sufficient inequality**, not to every possible exact endpoint or improved
cover criterion. The slack-one profile remains formal; endpoint
integrality and the prescribed-source congruence are not supplied. Those
scope distinctions are retained in the reviewed note.
