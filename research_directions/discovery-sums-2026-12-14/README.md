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

## 2. An exact identity and two limits from Chapter 14

[Checkpoint 1](https://github.com/vkuncak/collatz/commit/29736e65dccbe483fbc096f2cc5740a5b75ab716)
passed [the Pages check](https://github.com/vkuncak/collatz/actions/runs/49402305554).
To compare the two finite models, let the number of starts
grow first. At fixed depth both calculations give the same limit
of $W_s(N,n)/N^{s+1}$. Thus the finite models agree at
every depth. Only then use the uniform estimate to allow
the depth to grow with the starting interval. Read
[the proof](../../research_report/discovery_sums.md#an-exact-identity-at-every-depth)
and [Exercise 22.3](../../lean/Collatz/ProfileSums.lean).

For every power above one we now have Lean proofs of the
whole sum limit, the inverse profile limit and the distribution
of time left. In particular the last column carries a fifth of
the square weight in the limit. Independent normal fluctuations
of log height still rely on a written proof.

**Reassessment.** Decomposing by true discovery time
produces a single decreasing sequence for every fixed power.
This gives more than the priority expansion when we ask about
the second term at and below one. Work on that next. The
distribution of heights alone leaves the exact source of a
record undetermined.
