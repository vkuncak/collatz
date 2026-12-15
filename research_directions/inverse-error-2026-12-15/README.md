# Which deadlines can have a large inverse error?

[Guide](../../guide/fall_charges.md) ·
[Proofs](../../research_report/fall_charges.md) ·
[Chapter 27](../../lean/book/Chapter27.html) ·
[Research priorities](../../CONTINUATION.md#what-changes-in-the-research-plan)

This branch starts at [the reviewed head](https://github.com/vkuncak/collatz/commit/6a43562db18058f755ddbf1967f30b4426d0d2d8)
of [PR #74](https://github.com/vkuncak/collatz/pull/74).
The [Pages check](https://github.com/vkuncak/collatz/actions/runs/49434891833)
passed. The print fallback covers Chapters 1–26 from
[the reviewed HTML](https://github.com/vkuncak/collatz/commit/514440ced497f80f1dfc0f4258d76a52ae157369).
It has 687 pages and 449 bookmarks. All 8,823 pinned
line links passed the source check. The HTML and Lean
sources remain authoritative during this draft.

## 1. From a fall budget to an exact worst case

The [quarter bound](../../research_report/fall_charges.md#the-quarter-bound)
answers the first question in the closing review. More
specifically, through the latest date with a budget of
$b$ falls the inverse test plus visits from the last $b$
starting rows recovers every running maximum. The theorem
does not price the inverse search itself.

The [order comparison](../../lean/Collatz/LastRise.lean)
then suggests one word at each deadline. At deadline 51,
[the exact maximum](../../lean/Collatz/RowReturn.lean) is
eight over all targets. The example persists arbitrarily
far out. The proof uses the same fall estimate as the
[first-drop comparison](../../lean/Collatz/WordComparison.lean).
The [much longer upper bound](../../lean-mathlib/CollatzAnalysis/ErrorRange.lean)
specifies its external input. The receipts cover 1,422 core
and 1,967 Mathlib axiom queries.

**Reassessment.** The central question has changed.
We have the best possible order under a prefix constraint.
We need to compare it with all other arrivals at the
same target. Try synchronizing a shortest rival with a
suffix, using the narrow range of multipliers on the
candidate's own prefixes. A finite search should test the
structure of that comparison. A family of words can have
large errors without coming from one ordinary integer.
Keep the problem of a permanent winning row in a single
component separate. No constant refinement is in progress.
