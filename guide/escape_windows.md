# Where would the winners of one escaping trajectory have to be?

[Chapter 34](../lean/book/Chapter34.html) · [Report and proofs](../research_report/escape_windows.md) ·
[The finite test](../lean/Collatz/WindowTest.lean)

Suppose a Collatz trajectory from one ordinary integer
$x$ escapes to infinity. Other starts whose trajectories
eventually meet it form its **component**. We will stay
with this one component as the bit length grows.

Think of starting values as rows and shortcut times as
columns. At a visit to a height $y$ there are two contests.

* In a table of $N$ rows, who reaches $y$ **first**?
  Use the smaller row on a tie.
* Among **all** starts reaching $y$ by our date, who
  obtains the largest **multiplier**? With $h$ odd steps
  in $s$ shortcut steps this is $3^h/2^s$. Again use the
  smaller row on a tie.

Call a start a permanent multiplier winner if it wins
the second contest at **every** step. This differs
from beating every competitor regardless of the time
it takes. The latter honor can go to only one start
per escaping component.

## One escape requires five winners in three bit lengths

**Theorem (core Lean).** If $x$ escapes, for every
sufficiently large $k$ at least five distinct starts
in $[2^k,2^{k+3})$ are permanent multiplier winners
whose trajectories meet the trajectory of $x$.

This is a requirement on **the same five starts at
all times** within that block. Different blocks can
have different winners. The winners need not lie on
the path from $x$. They can meet it later.

**Equivalent test.** All trajectories are bounded
exactly when, for arbitrarily large $k$, there is
a deadline by which **all but at most four** starts
in this block have lost. Those four need no further
examination. The [one-copy test](one_binary.md)
can detect a loss. No theorem here bounds the required
deadline. Even a tiny fraction of an enormous block
could leave thousands of unresolved rows.

## How can we locate winners without knowing the trajectory?

Put $N=\lfloor3m/2\rfloor$. Take any height $y\ge N$
seen from below $N$. Begin with its first arrival from
the lower table. Let that starting value be $z$.
Then $T(z)\ge N$. Otherwise starting at $T(z)$ would
reach $y$ one step sooner. Since $T(z)\le(3z+1)/2$,
we have $z\ge m$.

Now allow all starting values. Who has the greatest
multiplier by that first date? Its starting value $v$
cannot be smaller than $z$. Any such visit would be
in the lower table and would have beaten $z$ on time
or on the tie rule. What stops $v$ from being huge?

The [bound on competing starts](rival_ranges.md)
gives $v\le5m/3$ for $m\ge2^{500}$. In particular
**every high visit from the lower table can be reproduced
at least as soon by a winning row in $[m,5m/3]$**.
This part holds for every trajectory.

For an escaping path those visits go arbitrarily high.
The interval has only finitely many rows. At least one
of them must win at arbitrarily late times. Since a
loss is permanent that row wins forever. The matching
visit puts it in our original component.

## How do we get five?

Take the permanent first row $z$ of this component
in the lower table. It exists by [counting new
values](fall_clock.md#one-count-three-clocks).
The [comparison on one visit](clock_agreement.md)
does not yet tell us that $z$ wins both contests forever.
But for any chosen positive $q$ and all sufficiently
large $m$ we can choose $v$ winning forever with
$$
                     z\le v\le (1+1/q)z.
$$
Thus every interval starting at $m$ with fixed ratio
greater than $3/2$ contains a permanent multiplier
winner. Five consecutive intervals of ratio $193/128$
fit within a factor of eight, since $193^5<8\cdot128^5$.
That is three bit lengths. The [integer subdivision](../research_report/escape_windows.md#five-in-three-consecutive-bit-lengths)
keeps the intervals disjoint.

## What does a common loss deadline buy?

Return to one interval $[m,5m/3]$ with $m\ge2^{500}$.
If every row there loses by step $L$, we have a
certificate for **all** starts below $N$. Count the
winning visits on the interval before $L$. Say there are
$D$ of them, counting each winning cell separately.

| Question about the lower table | Bound |
| --- | --- |
| How many different heights ever appear? | At most $N+D$ |
| When is the last new value seen? | By step $D$ |
| When does each individual row repeat? | By step $N+D$ |

The first line uses the replacements. The second uses
the fact that once a column adds no new value, no later
column can. The third counts the visits along just one
row. It could keep encountering values known from
other rows long after the last discovery.

For $m=2^k$ every replacing row has $k+1$ bits. Even an
arbitrarily long path from below $N$ cannot exceed the
[running maximum](fall_clock.md) for that bit length
through step $L-1$. The [time-dependent bound](../research_report/escape_windows.md#bounds-on-height-and-discovery-time)
also works before that date. A replacement can arrive
early, so we have to keep all columns up to the deadline.

The threshold $2^{500}$ makes this a structural result.
It gives no practical increase in a verified convergence
limit. And a repeated value can lie on a cycle.

**Open question** Can an escaping component avoid having
a single row win both contests forever, even taking the
first contest only against starts at most that row?
If it can, many pairs of very close starting values
would have to reverse the order of the two contests.
