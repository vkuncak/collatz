# Add from the end

[Chapter 22](../lean/book/Chapter22.html) ·
[Proofs](../research_report/discovery_sums.md) ·
[One column](discovery_mean.md)

How do we turn an estimate for one column into an estimate
for the **whole** table? Keep a fixed list of starting values,
iterate the shortcut map and write each different height in the
first column where it occurs. Here is the sum of squares on
these lists for two tables of the same duration.

| Starts | Time 0 | 1 | 2 | 3 | 4 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 to 15 | 1240 | 1218 | 1901 | 2809 | 6400 | 13568 |
| 0 to 39 | 20540 | 17752 | 23206 | 31005 | 30410 | 122913 |

[Lean checks the example](../lean/Collatz/WholeLayers.lean).
The last column contributes about 47 percent in the first
case and 25 percent in the second. What can be independent
of the starting range?

## The extra factor of two

A word of length four has one copy in every block of 16 starts.
For a word of length three a block of eight already suffices.
Count backwards. At each step the available number of periods
**doubles**. With 40 starts we go from $2.5$ through $5,10,20$
to $40$ periods.

This helps us compare the sum for each column with an average
of integrals. Counting the shifted grid instead of integrating
can leave an uncertain point at either end, regardless of
how many points fit between them. So the normalized error
gets a factor of $1/2$ for each step back, up to a fixed
constant. This even works for the worst shift.

## Why the last column gives enough precision

For each $s>0$ let $a_s(i)$ be the [integral average](discovery_mean.md)
at step $i$. Multiply by $\eta_s^i$, where
$\eta_s=(1+3^s)/2^{s+1}$, and add for $0\le i\le n$.
This gives a single sequence computed from parity words.
It approximates the distinct power sum divided by $N^{s+1}$
for **every** cutoff sequence $N\ge c2^n$ with $c>0$ fixed.

Measure the difference in units of $\eta_s^n$. Counting
back one column changes that unit by $1/\eta_s$, but the
error also gets the factor $1/2$. Crucially,
$1/(2\eta_s)<1$ even for powers below one. So the total error
from all sufficiently distant columns can be made arbitrarily
small. Each of the few remaining columns is covered by the
[discovery limit](../research_report/discovery_mean.md#the-discovery-limit).
That is why the error tends to zero on the last column's scale.

There are two further issues. The power $s=1$ is where
$\eta_s$ passes through one. The smaller threshold near
$0.4881$ determines whether the normalized contribution of
one column has a positive limit. Neither comparison describes
where one particular starting value will be at every late time.

## Why do cubes answer a question about squares?

Imagine many more rows, keeping the number $n$ of steps fixed.
Divide all heights by the number of rows. The heights in one
residue class modulo $3^n$ become a fine grid from zero up to
the best inverse multiplier $U_n$. To sum their squares we
integrate $x^2$ over that interval. This gives $U_n^3/3$.
Average over the classes. Counting the same heights in order
of discovery gives the sum of the column estimates.

Since we took two limits of the **same** quantity, the two
answers agree [exactly](../research_report/discovery_sums.md#an-exact-identity-at-every-depth).
Exercise 22.3 in [the book](../lean/Collatz/ProfileSums.lean)
recovers the second column mean by subtracting two such
averages. With only four starts and two steps, however, our
two estimates of the final limit are $103/100$ and $1545/2700$.
The finite table can be quite far from its grid approximation.

For squares each later column has a factor $5/4$ in its
scale. Count back from the last column. In the limit its
predecessors contribute $4/5,(4/5)^2,\ldots$ times as much.
Including the last column itself gives $1/(1-4/5)=5$.
So the last column's share approaches **one fifth**, even
with just one period of starts. The growing-depth comparison
justifies that last step. Simply taking more and more rows
at a fixed depth would leave it open.

## A second term for the sum of the heights

At power one every late column has nearly the same weight
after we divide by $N^2$. Its limiting contribution $J_1$ is
the slope $\gamma K$ from [the high tail](fall_clock.md).
The early columns contribute more. Their total excess over
that rate approaches a finite positive constant $B$.
Thus the sum divided by $N^2$ is $(n+1)J_1+B+o(1)$.
The $+1$ counts the initial column.

How can we estimate $B$ before knowing $J_1$? Read the
[small examples](../lean/Collatz/ThreeSums.lean) from the inverse
profile. Let $A(n)$ be half the average of $U_n^2$. Subtract
$n+1$ copies of the **last** increment, which is at least
as large as every future one. The result is a lower bound.

| Steps | Model total $A(n)$ | Last increment | Lower bound for $B$ |
| ---: | ---: | ---: | ---: |
| 0 | $1/2$ | $1/2$ | $0$ |
| 1 | $17/24$ | $5/24$ | $7/24$ |
| 2 | $83/96$ | $5/32$ | $19/48$ |
| 3 | $287/288$ | $19/144$ | $15/32$ |

These bounds [increase all the way to $B$](../research_report/discovery_sums.md#the-intercept-counts-finite-rejection-dates).
There is a waiting-time explanation. Choose a uniform mark once.
With rise probability $3/4$, shade the interval below the square
of the current earlier ratio $b_i$. When the mark is first
covered, record the step. A loss of the word shades everything,
but a smaller change can already cover the mark. Give a mark
that is never reached a score of zero. Averaging over all
marks and words gives $2B$.

## Which power changes what?

Write $\eta_s=(1+3^s)/2^{s+1}$. Measure the total in units
of $N^{s+1}$, using at least a fixed fraction of a period.

| Power | Size of the normalized total | Role of the last columns |
| --- | --- | --- |
| $s>1$ | Grows like $L_s\eta_s^n$ | The last one has share tending to $1-1/\eta_s$. |
| $s=1$ | Grows like $(n+1)J_1+B$ | Late columns contribute about $J_1$ each. |
| $s_*<s<1$ | Tends to a positive constant | The omitted tail is asymptotic to $\eta_s^n\eta_s J_s/(1-\eta_s)$. |
| $0<s\le s_*$ | Tends to a positive constant | The difference from the limit is $o(\eta_s^n)$. |

Here $s_*\approx0.4881$. The [tail estimate](../research_report/discovery_sums.md#below-one-the-omitted-tail-changes-at-the-winning-threshold)
uses just a geometric series after the comparison with actual
tables. These limits leave room for an exceptional trajectory,
so the next question follows a fixed start as the depth grows.
