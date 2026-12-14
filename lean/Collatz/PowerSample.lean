import Collatz.TimeAndHeight

/-!
# Which columns matter?

Take the same 16 starts through four steps. Imagine three
readers of this table. One gives each **different** entry
one vote. The next gives $y$ votes to the entry $y$. The third
gives it $y^2$ votes. Count a vote in the column where the
value first appears anywhere, including the initial column.

**How many votes were cast by halfway?** Compute the
totals through columns two and four (`FirstRows.votes`).

$$
\begin{array}{c|r|r|r}
 \text{Votes for }y &\text{By step 2}&\text{By step 4}&\text{Early share}\\\hline
 1 & 21&23&91.3\%\\
 y & 241&374&64.4\%\\
 y^2 & 4359&13568&32.1\%
\end{array}
$$

The entry 80 first appears at the deadline. By itself it
contributes 6400 votes in the third experiment. Will just
a few entries still make such a difference in a longer table?
-/

namespace Collatz.FirstRows

def votes (N t p : Nat) := ((seen T N t).map (fun y => y^p)).sum

theorem three_votes :
    votes 16 2 0 = 21 ∧ votes 16 4 0 = 23 ∧
    votes 16 2 1 = 241 ∧ votes 16 4 1 = 374 ∧
    votes 16 2 2 = 4359 ∧ votes 16 4 2 = 13568 := by
  decide +kernel

/-!
## The same split at three powers

Take $N=2^t$ starts, through step $t$. Give each distinct
entry $y$ a weight $y^p$, for a fixed real number $p\ge0$.
At $p=0$ we count **every** value once, including zero.
Write $W_p(N,i)$ for the total through column $i$
(`CollatzAnalysis.Powers.total`). The starting interval
stays fixed when we stop early.

**Theorem.** Stop at $k$ with $k/t\to a$, $0<a<1$.
The [fraction of weight already discovered](results.html#r-three-clocks)
has three different limits.

$$
 \frac{W_p(N,k)}{W_p(N,t)}\longrightarrow
 \begin{cases}
  1 & 0\le p<1,\\
  a & p=1,\\
  0 & p>1.
 \end{cases}
$$

The proof (`CollatzAnalysis.Powers.three_clocks`) works
for any $N\ge 2^t$. Even the endpoints $a=0,1$ work if
both $k$ and $t-k$ grow without bound.

The [middle case](results.html#r-moving) is the uniform
discovery time from Chapter 13. On either side much more
holds. Fix any small tolerance, say one percent. For
$p<1$ some **fixed number of initial columns** contains
at least 99 percent of the weight, however long the table.
For $p>1$ the **last few columns** do the same. The required
number can depend on $p$ and the tolerance. See the
[finite bounds](results.html#r-power-clock).

## Why the split occurs at one

A rise multiplies the slope by $3/2$, a fall by $1/2$.
Take the mean of their $p$-th powers
(`CollatzAnalysis.Powers.factor`),
$$
 \alpha(p)=\frac{1+3^p}{2^{p+1}}.
$$
At power one this gives one. Between powers zero and one
it is less than one, and above one it is greater. At
power two it is $5/4$.

For $N=2^t$ the [slots of a word](results.html#r-band-count) explain
why this multiplier matters even after all repetitions
have been erased. In column $i$ each word with $h$ rises
contributes $N/2^i$ slots, each below $3^h N/2^i$. Count
them all, allowing overlaps. Adding the $p$-th powers of
the bounds gives $N^{p+1}\alpha(p)^i$.

For a lower bound take the upper half of the slots in
column $t-1$. Retain words that earn one point per rise,
spend two per fall and never go into debt
(`ResidueProduct.Credit`). For each fixed number of rises
we already know that their [endpoints are distinct](results.html#r-power-words).
Different rise counts put these endpoints in disjoint
intervals $[3^h,2\cdot3^h)$. The new point is how much
weight survives the credit test. Give each word weight
$3^{ph}$. At every power $p\ge1$ we retain at least
one fifth of the total.

## Exercise 14.4

**Statement.** Use the [square sum bound](results.html#r-square-sum)
$$
  10^t/50\le W_2(2^t,t)\le 5\cdot10^t
$$
for $t\ge1$. Can any one row keep one percent of the
square weight for all large $t$?

<details class="proof" markdown="1">
<summary>Solution</summary>

The [maximum](results.html#r-sharp) is $3^t-1$.
Each row visits at most $t+1$ distinct values, so its
share is at most $50(t+1)(9/10)^t$. This tends to zero.
The same argument covers **any** choice of $t+1$ entries.
See [the bound for other powers](results.html#r-few-powers).

</details>

These bounds leave room for variation from one length
to the next. We will now see [why the ratio converges](results.html#r-power-limit).
[Chapter 22](Chapter22.html) gives the proof via discovery times.
-/

end Collatz.FirstRows
