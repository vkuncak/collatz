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
