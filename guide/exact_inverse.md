# When does the inverse get the right start?

[Chapter 36](../lean/book/Chapter36.html) · [Proof and Lean names](../research_report/exact_inverse.md) ·
[The two clocks](clock_agreement.md)

Follow one positive start $x$ under the shortcut $T$. At date
$n$ put $y=T^n(x)$. Look at **every** visit to $y$ by date $n$,
including a visit from $y$ at time zero. The search is finite.
A height $z$ has the predecessor $2z$ and, when $z\equiv 2\bmod 3$,
also $(2z-1)/3$.

* Let $A_n$ be the smallest starting number among these visits.
* A visit of $s$ steps with $h$ odd inputs has multiplier
  $3^h/2^s$. Let $D_n$ be $y$ divided by the largest such
  multiplier, rounded down.

Since the actual iteration also adds something on odd steps,
$D_n\ge A_n$. Call the estimate **exact** when $D_n=A_n$.
The target and the allowed time both change at the next date.

## How 27 loses one row

| Date | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| Height from 27 | 27 | 41 | 62 | 31 | 47 | 71 |
| Least start $A_n$ | 27 | 27 | 27 | 27 | 27 | 27 |
| Estimate $D_n$ | 27 | 27 | 27 | 27 | 27 | 28 |

The last visit has four rises. We get
$\lfloor 71\cdot32/81\rfloor=28$. Even picking the
winning path and finding the right source of that path
leaves a question about rounding. In the [example from 11](../lean/Collatz/MovingRow.lean),
the estimate stays exact through the first visit to one,
although the least start goes from 11 to 10 to 3 to 1.

## Two ways to be right

Write 1 for a rise and 0 for a fall. Some visit from
the least start by the deadline must have one of these
forms, and either suffices.

$$
           1^i0^j \qquad\text{or}\qquad 1^i010^j
           \qquad(i,j\ge0).
$$

Here is why. For one visit from $a$, track how much room
is left before the rounded estimate becomes at least $a+1$.
In units of the current height this is the multiplier
times $a+1$, minus the height. It starts at one, stays
one through the first climb and halves at the first fall.
Either next step leaves a quarter. Another rise from
then on loses the remaining room. The word from 27 to
47 is $1101$. Extending it to $11011$ loses that quarter.

**The height consequence (Lean).** Among heights reached
from starts below $2^k$, the largest that can ever have
an exact inverse at a deadline admitting such a start
is $3^k-1$. The row $2^k-1$ gets there at step $k$.
At later times a new height record for the table must
therefore cost at least one row of inverse error.
This may still leave the prediction inside the table.

## What a run of correct answers means

**Theorem (Lean with Mathlib).** Take any $L$ consecutive
dates of a fixed trajectory from $x>0$. If none of their
heights is one, the number $Z$ of correct estimates satisfies

$$
                         10Z\le L+45x .
$$

So $5x+1$ consecutive correct answers force a visit to one
**inside the block**. Conversely, if the trajectory reaches
one, all sufficiently late answers are correct. Thus a single
run of this prescribed length, arbitrarily long runs and
eventual exactness are each equivalent to reaching one.

Why count dates? A correct answer with a given least
source $a$ uses a short initial segment of the path
from $a$. A nontrivial cycle is too long to repeat any
height within the blocks used in this count. The least
source can only decrease. A binary digit identity pays
for all its changes. The [report](../research_report/exact_inverse.md#paying-for-a-change-of-row)
gives the argument.

The length is known in advance, the starting date is
unknown. Computing both inverse quantities can cost more
than following the original trajectory. The value of the
test is that it turns a question about visits to one into
one about the accuracy of an approximation.

**Open question** What forces such a run for every positive
integer? Controlling the largest error over *all* inputs
at each depth [asks a different question](error_law.md).
The next experiment should keep the input fixed.
