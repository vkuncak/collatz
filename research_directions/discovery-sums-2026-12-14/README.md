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

## 3. The common intercept and the first omitted term

[Checkpoint 2](https://github.com/vkuncak/collatz/commit/32bb2eee4cb6f41c9d00cfa0dc671522c2d414b0)
passed [the Pages check](https://github.com/vkuncak/collatz/actions/runs/49404864413).
With [the common intercept](../../research_report/discovery_sums.md#at-one-there-is-a-common-intercept),
the first power now has an absolute asymptotic after normalizing
by $N^2$. Its slope equals the old high-tail coefficient times
the speed. The second term has a waiting-time interpretation.
For smaller powers a geometric squeeze gives the signed
correction. It is positive for $s_*<s<1$ and zero at and below
the lower threshold. See [the four cases](../../guide/discovery_sums.md#which-power-changes-what).
Both projects build and the new proofs passed kernel replay.
A temporary test module reused an existing name and caused
an import cycle in the scratch build. The independent lemma
is now in [DiscountTail](../../lean-mathlib/CollatzAnalysis/DiscountTail.lean).
The earlier GeometricTail module is unchanged.

**Reassessment.** The three summation targets have been met.
Improving a numerical estimate for $B$ would leave the main
gap untouched. Return to one actual start. Investigate a
fixed period count for the top-copy test, using the high-path
correction estimate and the rigidity of offsets on an escaping
path. The next checkpoint should either prove this reduction
or explain the obstruction. The question of nontrivial cycles
remains separate.

## 4. From averages back to one fixed integer

[Checkpoint 3](https://github.com/vkuncak/collatz/commit/102895634d7f51c4b0a60778fe806288cb3333fd)
passed [the Pages check](https://github.com/vkuncak/collatz/actions/runs/49407479556).
The new [fixed-copy theorem](../../research_report/fixed_copies.md)
combines Chapters 3, 19 and 21. An escaping path has a finite
pool of relevant earlier rivals, each with a rigid lead. This
forces its earlier multiplier ratio to become exactly constant.
Quantization then decides all period counts simultaneously.
[One failure per pair](../../research_report/fixed_copies.md#one-finite-failure-per-pair)
is necessary and sufficient for boundedness.

The kernel checks the visits from 34 starts through step 58.
They imply a complete description of all copies of 27 from
depth 8 on. See [the example](../../guide/fixed_copies.md).
All four new modules of Chapter 23 passed build and kernel replay.

**Reassessment.** The fixed integer is now present in the
theorem at every depth. This addresses a limitation of the
averaging approach while leaving an infinite family of pairs.
The remaining obstacle is when rivals meet. Before attacking
that question, seek an effective pool of competitors valid for
every deadline, without an escape hypothesis. The high arc
estimate and a shortest arrival from an interval suggest a
route. Keep the problem of ruling out nontrivial cycles separate.

## 5. Closing review

[Checkpoint 4](https://github.com/vkuncak/collatz/commit/ef320ec8e4fc6001ef0a4b37a35e0885783bedda)
passed [the Pages check](https://github.com/vkuncak/collatz/actions/runs/49410485103).
The closing example returns to the five-bit maximum in
[Chapter 1](../../lean/Collatz/FixedTime.lean). Copy $9j$ of
31 reaches the same endpoint as copy $j$ of 27 three steps
sooner, and fits in the table exactly when $9j<8M$.
See `earlier31` and Exercise 23.2 in
[ScreenRivals](../../lean/Collatz/ScreenRivals.lean).
This explains one direction of the test without having to
know the profile.

Run `python3 review.py` here to reproduce the [short checks](review.txt).
The [script](review.py) computes the inverse maxima recursively.
It checks the finite identity with exact fractions for powers
1, 2 and 3 from depth 0 through 7. A separate forward iteration
checks the two discovery tables, 426 copy comparisons and
the list of visits to 46. These examples complement the Lean
proofs for all the stated parameters. Builds and kernel
replay covered all nine changed core modules and all eleven
new analysis modules with Lean 4.37.0-rc1. The two clock
receipts have 1,145 and 1,922 entries respectively.

**Reassessment.** Adding the columns and shifting the starts
answer different questions. Height, first arrival and
maximal multiplier can select different paths to the same
value. [The continuing goals](../../CONTINUATION.md#keep-the-three-questions-together)
give an example of each distinction and separate the
analytic question at the lower threshold from the
investigation of individual trajectories. Next seek a
bound on competing starts that is independent of the
deadline, including on paths that repeat.
