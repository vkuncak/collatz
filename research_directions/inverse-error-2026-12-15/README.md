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

## 2. How short can a winning rival be?

[First checkpoint](https://github.com/vkuncak/collatz/commit/738d38e44441e2dad582db5406947f8a49574b00) ·
[Chapter 28](../../lean/book/Chapter28.html) ·
[Guide](../../guide/error_sweep.md) · [Full proof](../../research_report/error_sweep.md)

The restriction to a shortest rival gives a strict window
of width $3/2$ in the ratio of multipliers. A greedy prefix
stays between one and three. Together these force the extra
rise and then force it to disappear. This gives a short
kernel proof of the example at 19, where the last rise
improves the tag from two to three.

The [order check](../../lean/Collatz/AllCuts.lean)
and [return check](../../lean/Collatz/BracketTime.lean)
prove the reduction. The cumulative core receipt has 1,475
queries without native axioms. The Mathlib count stays at
1,967. In the [separate native receipt](../../lean/order_verification.txt)
three checks establish the formula at every deadline
$0\le n\le8192$. A fourth computes $F_{8192}=1243$.
On the existing build the native module took under
ten seconds. See [the commands](../../lean/README.md).

An independent [Node.js program](verify.mjs) with no
dependencies uses signed gaps, no interior count restriction
except the ballot test, and a different cutoff for returns.
Reproduce [its output](verify.txt) with Node.js 24 from here.

```sh
node verify.mjs | diff -u verify.txt -
```

The program also checks the transition on ordinary input
pairs and enumerates all targets in the first period through
step 11. The final rise improves the integer answer 403
times through step 8,192.

**Reassessment.** Further finite checks would tell us
little about unbounded growth. Try distributing the cost
of the rises by their positions in a rotation. For a lower
bound, consider many near-minimal orders, allowing some
extra rises to keep other visitors away. Keep the question
of the winning prefixes of an ordinary integer separate.
No series of constant refinements is in progress.
