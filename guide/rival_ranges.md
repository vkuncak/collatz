# Checking nine periods with two short lists

[Chapter 24](../lean/book/Chapter24.html) ·
[Report and proofs](../research_report/rival_ranges.md) ·
[The two five-bit winners](fixed_copies.md#who-got-there-first)

Put $n=58$ and take nine blocks of $2^n$ starting numbers.
Run the shortcut map from $27+8\cdot2^n$. Is it first to
reach its endpoint among all those starts? We already know
the answer from the [special certificate for 27](fixed_copies.md).
Can we decide it without being told to try 31?

## Two searches on the same small target

The unshifted row from 27 reaches **46** with 37 rises.
The shifted endpoint is $y=46+8\cdot3^{37}$. Both searches
look for visits to 46.

| Search | Allowed times | Candidate starts | Pairs |
| --- | --- | --- | ---: |
| Better multiplier or a smaller tied start | 0 to 58 | 0 to 39 | 2360 |
| Earlier multiplier too large for this copy | 0 to 57 | 0 to 46 | 2726 |

For the first search compute $27+\lfloor37/3\rfloor=39$.
For the second, begin one step later at $T(27)=41$.
Now $41+\lfloor36/3\rfloor=53$, but no best competitor
can start above the target 46. Starting at 46 itself
has multiplier one and takes zero steps.

For each visit, count the odd inputs $h$ and steps $s$.
In the first search the multiplier $3^h/2^s$ must beat
$3^{37}/2^{58}$, or tie it from below 27. The second
search asks if $9\cdot2^{58}\cdot3^h>2^s y$.
Neither search finds a disqualifying visit. Try eight
periods, changing the 9 to 8 and the 8 in $y$ to 7.
Now 31 at step 55 disqualifies the last copy. The lists
of starts and times do not change. The Lean kernel checks
both answers in [TestCopies](../lean/Collatz/TestCopies.lean).

## Why a fixed list exists even at enormous depths

For each path to a target divide the target by the path's
multiplier. The result is always at least the start, since
odd steps add something. A larger multiplier gives a
smaller quotient. So just **one** path with a small quotient
puts an upper bound on **every** maximizing start.

Where do we get such a path? Allow starts up to some $X$
including our own, and take the **first** arrival. It cannot
repeat, since skipping the loop would be quicker. After
the initial step it cannot visit $[0,X]$ either, since
starting afresh there would be quicker. For $X$ large
enough all its inputs are high, and
[the correction estimate](../lean/Collatz/ArcBudget.lean)
bounds its quotient by $10X/9$.

Taking $X=\max(x,3\cdot2^{499})$ thus gives a single
finite list for the whole path from $x$. For 27 this
number is wildly impractical. The two small lists above
use the complementary estimate from the rise counts.
The fixed list matters for a different question. Even
if we follow the same input for arbitrarily many steps,
we need never introduce a start beyond that list. The
time needed to compare the paths is still unknown.
