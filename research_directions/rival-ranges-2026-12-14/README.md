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
