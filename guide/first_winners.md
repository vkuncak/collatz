# Seeing a height for the first time

[Proofs](../research_report/first_winners.md) ·
[Chapter 21](../lean/book/Chapter21.html) ·
[What the winners carry](height_powers.md)

Run four shortcut steps from each start below 16. Take
the rows with the best multiplier at their destination
(break ties by smaller start, allow every arrival up to
step four). The winners are $7,11,15$. Their endpoints
are $13,20,80$. Which of these are discoveries?

* $13$ was there at the beginning.
* $20$ took one step from $13$.
* Only $80$ first appeared at the fourth step.

The important asymmetry is that a discovery **always**
has a winner in a table of complete periods. If two
paths reach a new height at time $n$ with different rise
counts, drop enough steps from the longer list of rises
to match the shorter one. This would reach the height
earlier and still start inside the table. The proof uses
the size bound for a full binary period.

## Slide a word up the table

Keep $n$ fixed and let the number of starts be $M2^n$.
Each parity pattern has one start in each block of $2^n$
consecutive rows. A winner remains a winner in every copy.
Write $Y$ for its first endpoint and $H=3^h$ for the spacing
of endpoints, where $h$ counts rises. Let $B$ be the best
multiplier reaching $Y$ strictly earlier, multiplied by
$2^n$. It remains the same for all copies. The new heights
from this pattern are precisely
$$
 Y+Hj\quad(0\le j<M,\quad Y+Hj\ge MB).
$$
For the pattern of $7$ the numbers are $Y=13,H=27,B=18$.
At $M=2$ the last copy starts at $23$ and ends at $40$.
It passes the new bound $36$. This is how a winner that was
already seen turns into a discovery.

## What makes this hard?

For every winner, $B<H$. The last copy passes once
$M(H-B)\ge H-Y$. If the best earlier path saves $d$
steps and uses $k$ fewer rises then $B/H=2^d/3^k$.
Close powers make the gap small. At 19 steps $239$ ends
at $244$ with 12 rises. A path of zero steps is almost
as good. This one word forces at least **75 periods**,
and Lean checks that 75 work for all words at that depth.

At arbitrary depth, $2^n+1$ periods always suffice. Using
the [explicit hypothesis from Rhin](../lean-mathlib/CollatzAnalysis/Rhin.lean),
$2+n^{14}$ suffice. This is a bound on the **range of
starts** needed to read off every winner, with no claim
that explicitly listing all those rows is efficient.

## One fixed positive start

Select the last row congruent to the start modulo $2^n$
in each of the tables of $6^n$ rows. All orbits are bounded
exactly when, for each such fixed start, the selected rows
eventually stop giving new heights. The universal table
ensures the original word loses exactly when the last
copy fails. See [the prefix criterion](../research_report/multiplier_order.md).
This statement still permits cycles. The prevalence of
winners for random parity words leaves the question for
each fixed positive integer open.