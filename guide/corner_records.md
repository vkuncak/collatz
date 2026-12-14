# Would the inverse test find 4616?

[Proofs](../research_report/corner_records.md) ·
[Chapter 21](../lean/book/Chapter21.html) ·
[First arrivals](first_winners.md)

Start a row at each integer from 0 through 27. At each step
halve an even number and replace an odd number by $(3x+1)/2$.
The largest number in the whole table, even if we never stop,
is 4616. It occurs only once, on the row from 27 at step 45.

Here is a tempting shortcut for finding which heights $y$
are present. Run the map backwards for up to $n$ steps.
Among all paths to $y$ of length $i\le n$ look for the
largest multiplier $3^h/2^i$, where $h$ counts odd steps.
Predict $y$ if this multiplier times the number $N$ of rows
is strictly greater than $y$ (`Multiplier.Predicted`).

For example, follow the start 27.
$$
 27\to41\to62\to31\to47\to71 .
$$
We have four odd steps, so the test compares 71 with
$28\cdot81/32=70.875$. The path comes up short as
evidence for its own endpoint. The omitted additions
were enough to make the difference.

## Trying longer paths

Could another path rescue the prediction? A path passing
the test has to start below 28, because all the omitted
additions are nonnegative. The rows below 27 never leave
the set consisting of 0 through 26 and eight extras
$29,32,35,38,40,44,53,80$. The row from 27 first enters
that set at step 59. Before then no value can repeat,
or it would loop forever outside.

So there is just one way to reach 71 in the table.
After step five even the best effort on this row cannot
catch up. On an even step both quantities halve, while
on an odd step only the true trajectory gets the extra
half. **Every height from step five through step 58,
including 4616, stays missing for good.**

## What to do if we want a sum

Keep the prediction. Look at the last $\lfloor n/3\rfloor$
rows as well. Together they give **exactly** the set of
heights through step $n$ (`CollatzAnalysis.Survival.restore`).
For a table of a million starts through step 20 this
means six extra rows. The idea is to measure the additions
in units of the best available multiplier. Each odd step
can then cost at most a third of a starting unit.
No row farther away from the cutoff can cause a miss.

For the heights discovered precisely at step $n$ we have
to allow mistakes in either direction. Some old heights
might only now be predicted. Even so, each mistake comes
from the same strip of rows, and their combined effect
on the normalized power sum goes to zero if we always take
at least a fixed fraction of a binary period $2^n$.

## What to do if we want records

Let $x$ be just large enough to set a new all-time record,
meaning its highest value beats every value from every
smaller start (`Multiplier.HighRecord`). Let $n$ be the
first time it reaches that maximum. With exactly $x+1$
rows, the test will ever find the record **if and only if**
$x=2^n-1$. This would be the initial climb to $3^n-1$.

Now look back at [coordinated climbs](../research_report/coordinated_climbs.md#large-winners-with-prescribed-time-and-multiplicity).
For almost every bit length $k$, some start below $2^k$
already reaches at least $3^k$. Thus even the one
candidate left by the test is excluded. This is a
statement about the lengths $k$, with at most
$O(X^{287/320})$ exceptional lengths below $X$. It says
nothing about how many records actually occur. For
extreme heights the small strip can be decisive.
