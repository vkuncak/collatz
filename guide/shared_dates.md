# Can the same row win both contests?

[Chapter 35](../lean/book/Chapter35.html) · [Report and proof](../research_report/shared_dates.md) ·
[One component in every large band](escape_windows.md)

Look at one path from $z$. At every step ask two questions
about its current height.

* Did anyone get here first, among starts at most $z$?
* Did anyone get here in time with a better multiplier,
  including larger starts? On a tie use the smaller start.

A **joint winner** answers no to both at every step.
If we ask the first question, an earlier arrival from
$z$ itself also counts. The second question uses
$3^h/2^s$ for a path with $h$ odd inputs in $s$ steps.

## A consequence of one hypothetical escape

**Theorem (Lean).** Suppose the path from $x$ escapes.
Consider starts with $k+1$ bits, where $x<2^k$. Take
any $d\ge0$ with $40d+642\le k$. Among the starts in
this band whose paths meet the path from $x$ there must
be at least one of the following.

1. A joint winner.
2. At least $2^d$ pairs $z<v$, with the entire first pair
   below the second, and so forth. The smaller row is
   always first against starts at most itself but loses
   the multiplier test. The larger row wins the multiplier
   test forever and gets to their common heights at least
   $d+5$ steps earlier.

The second alternative would require a disagreement on
each smaller row. We do not know a single example.
The [checked agreement](clock_agreement.md) through
1,024 steps does not imply agreement forever.

## Where do so many pairs come from?

Imagine moving a table cutoff $N$ a little. The previous
[comparison](escape_windows.md) gives one permanent first
row $z$ below the cutoff and one permanent multiplier
winner $v$ nearby. When the two differ, $z<N\le v$.
In the part of the band we use, their difference is
at most $v/(32\cdot2^d)$. So the next cutoff need move
only a short distance before it has to supply an entirely
new pair. This is where the count comes from.

The two multipliers are also close. Two paths which
differ in time by $t$ steps have multiplier ratio a
power of three times $2^t$ or its reciprocal. A small
nonzero difference requires a sufficiently large $t$.
The [stronger estimates](../research_report/shared_dates.md#stronger-leads-and-assumptions)
show that for arbitrarily large $d$ we can demand a
time lead exceeding **the number of pairs** $2^d$.

## How to see all the disagreements at one height

Take two pairs $z_1<v_1<z_2<v_2$. Keep following $x$
until all four rows have joined it. Write $y$ for
the current height. From earliest to latest the visits
to $y$ have to come from
$$
                 v_2,\quad z_2,\quad v_1,\quad z_1,\quad x .
$$
Indeed the larger row in each pair has a lead.
Between the pairs, $z_2$ must beat $v_1$ because it
is always first among starts at most $z_2$. The time
intervals are disjoint. The paths themselves can overlap.

Pick the deadline $i$ when $z_1$ reaches $y$.
It is the least possible start by this deadline.
Once it has lost the multiplier test, the [inverse
error](target_shifts.md) falls strictly if we replace
$y$ by $y+3^i$. The date when $z_2$ gets there gives
a second such drop at the **same** original $y$,
using a different power of three. The same reasoning
works for every pair and for every later height on
the path.

**Consequence.** If on some unbounded sequence of
dates only a bounded number of deadlines give such
a drop at the current height, an escaping component
must have joint winners at every sufficiently large
bit length. We need no bound on all other targets.

**Open question** How many deadlines can give a
strict drop at a single target? Even excluding every
drop would leave the joint-winner case. A separate
question is when the inverse error itself is zero.
