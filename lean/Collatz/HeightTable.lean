import Collatz.WordRoot
import Collatz.TernaryProfile

/-!
# Two ways to measure the high tail

In the table at the start of this chapter, we counted 15
different values from eight starts (`FirstRows.seen`).
At larger cutoffs a useful question is how many of the new
values reach, say, **one and a half times** the cutoff.
There is a second, related question about how often the
inverse search can find such a large multiplier.
-/

namespace Collatz.FirstRows

theorem eight_starts :
    seen T 8 7 = [0,1,2,3,4,5,6,7,8,11,17,26,13,20,10] ∧
    layer T 8 6 = [10] ∧ layer T 8 7 = [] := by
  decide +kernel

/-!
## A table small enough to check

Take all starts below $N=36$ and allow two shortcut steps.
The only values at least $54$ are $62,71,80$, reached by
two rises from $27,31,35$. The number of high states per
start is $3/36=1/12$.

Now fix the destination $y$ and look backwards. Write
$U_t(y)$ for the largest multiplier $3^h/2^i$ among all
paths of length $i\le t$ ending at $y$, with $h$ rises.
Remember that `FirstRows.profile` stores $2^t U_t(y)$.
Here are all nine possible answers, one per ternary residue.

$$
\begin{array}{c|rrrrrrrrr}
 y\bmod 9&0&1&2&3&4&5&6&7&8\\\hline
 4U_2(y)&4&4&6&4&4&6&4&4&9
\end{array}
$$

Only one residue has multiplier **strictly greater** than
$3/2$. This gives the fraction $1/9$. To get the count per
start, measure how far each multiplier exceeds $3/2$ and
average. We get $(9/4-3/2)/9=1/12$, exactly as above.
-/

theorem two_columns :
    (List.range 9).map (profile 2) = [4,4,6,4,4,6,4,4,9] ∧
    (seen T 36 2).filter (fun y => 54 ≤ y) = [62,71,80] := by
  decide +kernel

/-!
## Why one power of height separates the two answers

Fix a depth $t$. Average over the residues $y\bmod 3^t$,
each with the same weight. For $s>0$ write
$$
 E_t(s)=\operatorname{avg}_y\max(U_t(y)-s,0),\qquad
 P_t^>(s)=\Pr_y[U_t(y)>s].
$$
Here the probability is just a fraction of a finite list.
The first expression counts different high states per start
in the large-interval limit. When $N$ is suitably divisible,
the count is already exact at finite $N$. We saw this with
$N=36$. See [the counting formula](results.html#r-inverse-profile).

Think of the $U_t(y)$ as vertical bars. Raise a horizontal
line from $s$ to $s+\delta$. The fraction $P_t^>(s)$ tells
us how many bars can lose some length above the line.
Each bar still sticking out at $s+\delta$ has lost the full
$\delta$. Thus
$$
 \delta P_t^>(s+\delta)\le E_t(s)-E_t(s+\delta)
       \le \delta P_t^>(s).
$$
This reasoning works even at a tie. In the example $U_2=3/2$
occurs twice.

Let $E$ and $P$ be the limits as the deadline tends to
infinity, with $s$ fixed. There is **one positive number**
$K$ with
$$
 \lim_{s\to\infty}sE(s)=\lim_{s\to\infty}s^2P(s)=K,
 \qquad 1/4000\le K\le1.
$$
So doubling an already high threshold roughly halves the
number of different values above it **per start** and
quarters the fraction of inverse roots. In the two limits,
the extra power comes from the factor $\delta$ above.
For example take $\delta$ to be a small fixed fraction of
$s$, let $s$ grow, then let that fraction go to zero.

[Both limits are checked in Lean](results.html#r-two-tails).
The hard parts are showing that the scaled excess settles
to a limit and that the limit is positive. For the first,
[compare two translations](results.html#r-two-shifts)
of the graph against log height. For the second, the score
test (`ResidueProduct.Credit`) and the destination condition
(`ResidueProduct.Root`) let us
[count many disjoint classes](results.html#r-positive-tail)
even after we allow different word lengths.

## What if the deadline is short?

A high threshold takes time to reach. Write $x=\log s$ using
natural logarithms. To see how fast $x$ can grow with the
deadline, compare the benefit of extra time on the two
predecessor branches. The gain from a maximum is at most
the sum of the gains on those branches. That comparison
is valid even when *both* paths improve at the same root.

On the graph of $sE_t(s)$ against $x$, one more step
compares the values at $x+\log 2$ and $x-\log(3/2)$
with weights $1/4$ and $3/4$. The same weights apply to
$s^2P_t^>(s)$. Their weighted shift is $-\gamma$ with
$$
 \gamma=\tfrac34\log 3-\log2\approx0.1308.
$$
Consequently a useful first estimate for the time needed
at a very large threshold is $\log(s)/\gamma$. For instance
the line crosses a thousand times the cutoff at about 53
shortcut steps. That number locates the line. It gives no
guarantee for the first occurrence in a particular table.

**Theorem.** As $x,t\to\infty$, both scaled statistics
tend to $K$ when $(\gamma t-x)/\sqrt{t+1}\to+\infty$.
They tend to zero when the same quotient tends to
$-\infty$. The [finite bounds](results.html#r-depth-rate)
come from a quadratic whose weighted average after a shift
we can compute exactly.

## All heights at once

The comparison by translations also gives a [uniform
calculation](results.html#r-all-heights). Let $p_t(x)$ be
the probability of reaching score at least $x$ after $t$
tosses of the coin described below. For **every** positive
factor $s$, multiply the eventual profile statistic by
$p_t(\log s)$. This estimates the corresponding statistic
through step $t$.

For instance, count each distinct value at least $sN$ once.
Multiply the count by $s/N$. For $2^t=o(N\sqrt{t+1})$, the
difference from
$$
                 s E(s)\,p_t(\log s)
$$
tends to zero **uniformly in $s$** (`CollatzAnalysis.Table.Fits.all_heights`).
Here $E(s)$ is the limiting count per start with the
starting interval growing first. Using $s E(s)$ keeps
the dependence on small fixed $s$. The estimate controls
absolute error after scaling. If the predicted quantity is
very small it may tell us little about relative error.

## At the dividing line

The [midpoint theorem](results.html#r-depth-transfer) puts
both limits **halfway** between zero and $K$ at
$x=\gamma t$. It also allows any shift that becomes
negligible compared with $\sqrt t$.

## The whole curve [NoLean]

[Moving](results.html#r-depth-normal) by $z\sqrt{vt}$ from this center,
with $v=3(\log3)^2/16$, gives $K$ times the fraction of a
standard normal distribution above $z$. Only the expansion
of the two translations uses a binomial distribution. No
independence assumption on Collatz paths is needed.

## Which part needs probability?

Imagine tossing a coin with a $3/4$ chance of heads and
paying $\log(3/2)$ for heads and $-\log 2$ for tails.
After $n$ tosses, $h$ heads have probability
$\binom nh 3^h/4^n$. The [comparison checked in Lean](results.html#r-depth-transfer)
proves that **if** the probability of reaching a given
score near the mean tends to $q$, **then** each scaled
height statistic at that offset tends to $Kq$.
At the center we need only $q=1/2$.
Lean uses an explicit premise for general offsets
(`CollatzAnalysis.Visits.BinomialLimit`). At the center
we can [prove the premise](results.html#r-table-center)
directly. With $4m$ tosses, pair the chance of $3m-j$
heads with that of $3m+1+j$ heads for each $0\le j\le3m$.
The left member is always at least as large. Multiplying
each difference by $2j+1$ and adding gives exactly one,
because the mean is $3m$. The differences near the middle
are small since each single probability goes to zero.
The sum far away is small because of those large weights.
So the two halves become equal.

We first defined these statistics using the profile at
each deadline. The next lesson [transfers the result](results.html#r-table-error)
to an actual table with just $2^t$ starts. As always, the
[maximum at one time](results.html#r-fixed-time) can depend
on a single exceptional row.
-/

end Collatz.FirstRows
