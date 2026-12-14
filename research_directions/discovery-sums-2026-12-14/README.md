# The last column and the whole table

[Report](../../research_report/discovery_sums.md) ·
[Guide](../../guide/discovery_sums.md) ·
[Book](../../lean/book/Chapter22.html) ·
[Continuing goals](../../CONTINUATION.md#three-different-questions)

This work starts from the merge of [#72](https://github.com/vkuncak/collatz/pull/72)
at `70b0fea669c1c290710e58a88d4f04fab0a43301`. Compare heights of the shortcut map
from every $0\le x<N$ through $n$ steps. Keep the start
count fixed when comparing earlier deadlines in one table.

## 1. Control the entire sum on one layer's scale

The estimate for a shifted power grid works with discrepancy
one, so it also works for a deterministic shift. This is
enough for every early column because the number of
periods doubles at each step back. Combine the bound with
the actual layer limit at each fixed distance from the end.
[The comparison theorem](../../research_report/discovery_sums.md#one-sequence-for-every-cutoff)
holds for all positive real powers. The proof uses
[Tannery's theorem in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Group/Tannery.html)
through an independent lemma on triangular arrays.
The proofs, explicit examples, axiom checks and kernel
replay passed in both projects.

**Reassessment.** We can now separate the deterministic
sequence $a_s(i)$ from the table size and use its exponential
approach to its limit above the first threshold. Compare
with [the earlier written calculation](../../research_report/power_limit.md).
Identify the constant term at one, the omitted tail below
one and the contribution of the last column above one.
Then compare these constants to the inverse profile and
ask which bounds carry information on individual trajectories.
No constant-refinement sequence is in progress.
