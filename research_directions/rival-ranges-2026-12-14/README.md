# From the first arrival to the best multiplier

[Goals](../../CONTINUATION.md#keep-the-three-questions-together) ·
[Guide](../../guide/rival_ranges.md) ·
[Report](../../research_report/rival_ranges.md) ·
[Chapter 24](../../lean/book/Chapter24.html)

This branch starts at the [reviewed head of #73](https://github.com/vkuncak/collatz/commit/c69a04a5efff6ffa0749476e6cf7246d8b73cce3).
That release ends with the example of 27 and 31 and the
question of a rival list independent of time. Its
[Pages check](https://github.com/vkuncak/collatz/actions/runs/49412206825)
passed. The 650-page fallback links to source `7ef7841`.
Following the [closing review](../discovery-sums-2026-12-14/README.md#5-closing-review),
we keep separate the exact maximum, distribution of discovery
times and boundedness of single trajectories.

## 1. A bound for all deadlines

Choose the first arrival from a whole interval, then use
the simple high path bound. This applies at once to all
paths, including paths that repeat. The [uniform theorem](../../research_report/rival_ranges.md#the-first-arrival-gives-a-uniform-bound)
bounds all starts attaining the best multiplier for a
target on the given path. It also bounds best strictly
earlier arrivals by shifting the start once.

The [two-list check](../../guide/rival_ranges.md) combines
this result with the odd-step cost and the empty path.
With $9\cdot2^{58}$ starts and the low bits of 27 the
generic first-visit procedure has just 5086 candidate pairs.
It needs no guess about 31. The three new modules built,
passed kernel replay and use the same clock receipt as
the rest of this part of the book. All concrete checks
here use kernel reduction.

**Reassessment.** A fixed set of possible sources is now
explicit. We have no bound on how long we must wait for a
rival to meet the path. Before returning to that question,
use the dependence of the high path estimate on the minimum
input. Ask if the predicted least start and the true least
start are relatively close at every deadline, even very
late ones. Then see what the argument forces in one hypothetical
escaping component. Keep the elapsed time and the change
of source explicit. No repeated constant refinement is in
progress.

## 2. A narrow interval and a sparse correction

[Checkpoint 1](https://github.com/vkuncak/collatz/commit/3ac76d0abf03e651278b3639fad561c5b25249b5)
was first reviewed locally against the release branch of
[#73](https://github.com/vkuncak/collatz/pull/73).
The merge at `c4842e06163e91462bc01ef8a8d407953594d9ff` preserved the reviewed tree.
All 31 files in the [deployment](https://github.com/vkuncak/collatz/actions/runs/49414390061)
matched the staged site. [PR #74](https://github.com/vkuncak/collatz/pull/74)
now targets `main`.

[The least-start estimate](../../research_report/recovery_rows.md)
holds for all horizons. Only a final interval of vanishing
relative size can contain a missed first arrival. Restrict
its low bits using the old binary tree. This yields one list
of extra forward starts for **all** deadlines, recovering the
full set of heights and hence the running maximum. The older
list works on its own for the running maximum. The new one
needs the inverse predictions too.

Run `python3 miss.py` here. The [small tables](miss.txt)
suggested the last row alone could suffice. Screening the
distance five with the actual affine error gave promising
candidates. Some were eliminated by earlier arrivals.
[ProfileCheck](../../lean/Collatz/ProfileCheck.lean)
confirms an error of five at 46 bits and time 57 with
a pruned kernel check. The [script](miss.py) gives a
separate direct calculation.

**Reassessment.** The error can vanish relatively and stay
positive in integers. Avoid chasing examples at larger
constants. Seek a theorem about its dependence on the target
at a fixed deadline. The profile repeats every $3^n$ targets
and inverse paths advance by integer increments. Then ask
which such comparisons persist along a single forward path.

## 3. A finite test at each deadline

[Checkpoint 2](https://github.com/vkuncak/collatz/commit/6f34df2327339793d98d4ea9afd2d506c52f307f)
passed the [Pages check](https://github.com/vkuncak/collatz/actions/runs/49416270967).
[Chapter 25](../../lean/book/Chapter25.html) answers its question
on shifting the target. The stride is the period divided by the
path multiplier. Distinct strides always differ by more than
the possible error. For every $y\ge3^n$ the least start
therefore [attains the best multiplier](../../research_report/target_shifts.md).
The error then repeats exactly. Even below the threshold
the two choices agree in every [short table](shift.txt)
checked by `python3 shift.py` here.

At time five the [path from 27 to 71](../../guide/target_shifts.md)
has the largest possible error. The five-row example
at depth 57 gives infinitely many examples, with the
same first date. These statements and the general
formulas have kernel proofs. The small forward enumeration
is a separate check. The receipts cover 1,249 core and
1,922 analysis queries.

**Reassessment.** Fixed deadlines now give a finite search
for the worst error. Increasing that search alone does not
address an unbounded deadline. Try shifting the source by
one binary period. Does the word test decide whether that
row is the smallest possible source for its actual endpoint?
The distinction between the first time and the smallest
source matters. Then use the fixed lists from checkpoint 1
to return to individual trajectories. No constant tuning
is in progress.

## 4. One binary copy

[Checkpoint 3](https://github.com/vkuncak/collatz/commit/2ab47ac7335327c18854c6511c3d9e0ee69f3e51)
passed the [Pages check](https://github.com/vkuncak/collatz/actions/runs/49418707118).
Now [shift the source](../../guide/one_binary.md).
The word wins if and only if the first positive copy is
the least start for its endpoint by that same deadline.
The value occurs just once in the rectangle ending at
that entry. This supplies the exact first date for the
presence of a smaller visitor in [207/v1, §1](https://rstation.ai/problems/collatz/papers/207/v1).
The criterion for boundedness itself already appears in
207, which also studies the much harder distribution of
the counts. Core Lean proves the criterion directly.
Mathlib supplies the [same-deadline result](../../research_report/one_binary.md)
using the earlier unconditional Gelfond formalization.
The remainder of the time interval cannot overturn a
visit from a least source at least $2^n$.

Run `python3 minima.py` for the [independent search](minima.txt).
For a fixed minimum through $2^{22}$ this checks **all**
deadlines by stopping each path at a repeat or a value
below the proposed minimum. The [search justification](../../research_report/one_binary.md#least-starts-arriving-before-the-deadline)
uses the uniform strip. The check is outside Lean.
Receipts cover 1,292 core and 1,937 analysis statements.

**Reassessment.** The clock restriction matters. The
valuation words of [152, Definition 1.2](https://rstation.ai/problems/collatz/papers/152/v1)
and [167, Proposition 5](https://rstation.ai/problems/collatz/papers/167/v1)
permit rivals with arbitrarily many divisions but a
bounded odd count. Try proving that a word winning
asymptotically can fail this stricter test only at its
smallest positive lift. Then revisit the cost of the
exceptional set. This could change an exponential
threshold into a polynomial one. Keep the existence of
a permanent winner in one component in view.
No constant refinement is in progress.

## 5. Only the first start can be exceptional

[Checkpoint 4](https://github.com/vkuncak/collatz/commit/686a0d77283ccba8d1f03974a5a8e22a28c19870)
passed the [Pages check](https://github.com/vkuncak/collatz/actions/runs/49422069883).
The [next comparison](../../guide/odd_visitors.md)
leaves the visitor's duration unrestricted. A single
odd target is equivalent to testing all shortcut
prefixes. At depth $h$ with $e$ falls, the winning word
settles every positive lift and every start at least
$4\cdot2^e$. The second inequality uses the [power gap](../../lean-mathlib/CollatzAnalysis/GapBelow.lean).

[The count](../../research_report/odd_visitors.md#the-mass-of-exceptional-cylinders)
combines the active tree, the clock bound and the new
cutoff. Lean checks $E_h\le160/2^h$ for $h\ge2$ and
$2^h E_h\to0$ for the difference between the two families
in [167](https://rstation.ai/problems/collatz/papers/167/v1).
The calculation uses exact odd residue weights. It includes
the [last-valuation test](../../lean/Collatz/SyracuseMinimum.lean)
of [152](https://rstation.ai/problems/collatz/papers/152/v1).
Receipts cover 1,352 core and 1,964 Mathlib queries.

**Reassessment.** The first representative could still fail.
The sum tells us why such failures would be rare. For a
different question, track the inverse contribution of
each odd step on the visitor and bound every suffix
multiplier using the winning path. That may give a
polynomial bound on the starting value. After this
compare first arrivals across cutoffs in one hypothetical
escaping component. Keep time and height on the original
trajectory separate from replacement witnesses.
No constant refinement is in progress.

## Closing review

[Checkpoint 5](https://github.com/vkuncak/collatz/commit/f0d0d7ab5661dc3969cc907688c23cd029e5c330)
passed the [Pages check](https://github.com/vkuncak/collatz/actions/runs/49426394699).
The core and Mathlib proofs of this revision stop at
[the last odd-cylinder test](../../lean/Collatz/OddCylinder.lean)
and [the bound on the exceptional mass](../../lean-mathlib/CollatzAnalysis/OddMass.lean).
The cumulative receipts contain 1,352 and 1,964 axiom queries.
The reader contains 444 result cards and 1,045 register entries.
These are checks of different objects. A register entry may
describe a written result or an experiment.

| Question | Witness or check | What remains |
| --- | --- | --- |
| Can omitting additions lose a record? | [27](../../guide/target_shifts.md) is the least start to 71 by step five, yet the estimate gives 28. The same row supplies [the missed peak](../../lean/book/results.html#r-lost-peak). | Count the extra rows needed for a given time or fall budget. |
| Can the chosen path be wrong? | [Shifts](shift.py) check three periods through depth ten. [Minima](minima.py) tests possible disagreements for minima through $2^{22}$ at all deadlines. | The theorem after one ternary period leaves the first period open. |
| Does one moving row decide the word? | [79 and 39](../../guide/one_binary.md) meet at 101. The smaller visitor arrives a step earlier. | Existence of a defeat for every fixed positive $x$ remains open. |
| Does eventual success force strict success? | [7 and 29](../../guide/odd_visitors.md) test two classes. 29 already fails the eventual condition. | No example is known here that passes the eventual test and fails the strict test. |

The Python checks are outside Lean [NoLean]. The power gaps used in
the [one-copy proof](../../lean-mathlib/CollatzAnalysis/BinaryMinimum.lean)
and the [odd-visitor bound](../../lean-mathlib/CollatzAnalysis/ExceptionMass.lean)
are proved in the project. The smaller polynomial threshold in
the former module has an explicit additional assumption. The
boundedness criterion itself is due to [207](https://rstation.ai/problems/collatz/papers/207/v1).
The odd comparison uses [152](https://rstation.ai/problems/collatz/papers/152/v1)
and improves the exceptional mass bound in [167](https://rstation.ai/problems/collatz/papers/167/v1).

**Next.** See the [research plan](../../CONTINUATION.md#what-changes-in-the-research-plan).
Start with the interaction between time, falls and errors
in rows. Return to the possibility of permanent winners in
one component. No constant refinement is in progress.
