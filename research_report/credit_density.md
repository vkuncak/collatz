# More time for a rival, uniformly over full periods

[Chapter 89](../lean/book/Chapter89.html) · [Guide](../guide/binary_transducers.md) ·
[Core checks](../lean/stream_credit_rate_verification.txt) ·
[Mathlib checks](../lean-mathlib/stream_credit_rate_verification.txt)

## The sampling convention

Fix an observation date $d$ and an extra rise allowance $R$.
Put $P=2^d3^R$. In $[0,P)$ keep the starts that pass the
[comparison by multiplier](credit_programs.md) even if a
rival is allowed $R$ more rises, with arbitrary time. Call
this set $S(d,R)$. In Lean it is `Extra.cells`. For odds
$z=p/(1-p)>0$, write
$$
 U_z(d,R)=\sum_{x\in S(d,R)}
        \frac{z^{h_d(x)}}{(1+z)^d3^R},\qquad W_d(z)=U_z(d,0).
$$
Here $h_d(x)$ is the number of odd steps. We are averaging
over **independent chronological parities** with probability
$p$ of a rise, and uniform choices of the extra ternary
digits. We make no randomness assumption on an integer orbit.
At $z=1$ this is the fraction of the whole table that passes.

**Theorem (Lean).** The mass decreases weakly in each of $d,R$.
The two children of a cell when $d$ increases have opposite
next parities since the endpoints differ by $3^{h_d(x)+R}$.
When $R$ increases, all three children have the same parities.
Both refinements preserve the total weight, and a rejected
cell stays rejected. See `Extra.rows_down` and `trits_down`.

Choose $c,R$ with $2^c<2\cdot3^R$ and $3^R<2^{c+1}$.
For **actual** smaller positive starts, count the $X$ in
$[AP,(A+1)P)$, $A\ge1$, with no such start reaching
$T^d(X)$ by time $d+c$. The cardinality and mass with the
same formula are exactly $|S(d,R)|$ and $U_z(d,R)$.
See `Extra.period_card` and `period_mass`.
The default $R=\lfloor(c+1)\log_3 2\rfloor$ works for
every $c$.

## One replacement consumes ternary digits

**Theorem (Lean).** For every $z>0$,
$$
 W_d(z)\le\sum_{j=0}^R\sum_{i=0}^{\lfloor8j/5\rfloor}
     \frac{(1+z)^i}{(3z)^j}\,U_z(d+i,R-j).
$$

Consider an **ordinary** winner $x$ in $[0,P)$ at date $d$
with $h$ rises. Choose a winner $v$ for the same terminal
height with rise budget $h+R$. If a replacement is necessary,
first choose a better path, then [an ordinary winner](multiplier_order.md)
with no more steps or rises and at least as good a comparison.
Since $x$ already won against all rivals by date $d$, this
replacement needs strictly more steps and rises. Iterate,
subtracting each rise increase from the remaining budget.
See `Credit.backup`.

The final path has $d+i$ steps and $h+j$ rises. We have
$2^i\le3^j$, so $5i\le8j$. The endpoint is below
$3^{h+R}$ by the full block bound. Dividing out the new
multiplier gives
$$
          v<2^{d+i}3^{R-j},\qquad v\in S(d+i,R-j).
$$
For fixed $i,j$ the replacement tells us the height and
therefore the unique original winner $x$ there. The ratio
of the two masses is exactly the coefficient in the sum.
This proves the inequality without counting all paths to a
given target. The formal proof is `Credit.link` followed by
[`Extra.ledger`](../lean-mathlib/CollatzAnalysis/StreamPayments.lean).

## A positive share at all allowances

**Theorem (Lean).** Suppose $z\ge1$, $0\le a<1$ and
$(1+z)^8\le(3za)^5$. Then for every $d,R$,
$$
              U_z(d,R)\ge\frac{1-a}{2}\,W_d(z).
$$
In particular at $z=2$ (rise probability $2/3$) the share
is at least $3/200$, using $a=97/100$. Throughout
$5/3\le z\le2$ we obtain $3/2000$ using $a=997/1000$.
At odds above $1/(\log_2 3-1)$ in this interval, the
[positive mass theorem](surviving_words.md) bounds $W_d(z)$
away from zero uniformly in the date. Thus increasing the
allowance arbitrarily fast still leaves positive biased mass.

Indeed the sum of coefficients for fixed $j$ is at most
twice the largest, hence at most $2a^j$. Increasing the date
can only reduce the remaining mass. Thus for fixed $d$ we have
$W_d(z)\le2\sum_{j=0}^R a^j U_z(d,R-j)$ for every $R$.
Sum over $R$ and take averages. The total coefficient of
each $U_z(d,k)$ in the sum is at most $2/(1-a)$.
Monotonicity gives the result by the sequence lemma of
[Chapter 19](surviving_words.md). See `Extra.fixed_share`,
`band_share`, `explicit_share`, `all_dates` and `real_share`.

## How much can further refinements change?

**Theorem (Lean).** With the same hypotheses, for any $m\ge r$,
$$
 U_z(d,r)-U_z(d,m)\le\frac{2a^{r+1}}{1-a}W_d(z).
$$
A newly defeated start at $r+1$ has a replacement with
**exactly** $r+1$ more rises (`Credit.full_cost`).
Consequently the decrement at that step is at most
$$
       \sum_{i=0}^{\lfloor8(r+1)/5\rfloor}
          \frac{(1+z)^i}{(3z)^{r+1}}W_{d+i}(z)
       \ \le\ 2a^{r+1} W_d(z).
$$
Sum the geometric series. The first inequality, `Extra.new_cost`,
also holds for other odds $z>0$.

Here is a version for **ordinary counts**. Put
$\eta=H_2(\log_3 2)$, $H=\eta\log 2$, and
$N(d,r)=|S(d,r)|/3^r$. The critical odds $z_*=1/(\log_2 3-1)$
are in the interval just studied. All these starts have
$3^{h_d(x)}\ge 2^d$ by testing the empty path. Thus their
weight at $z_*$ is at least $e^{-Hd}/3^r$. Apply this to
each newly defeated cell on the finer period and telescope
(`Extra.edge_difference`, `fair_tail`). This gives
$$
 0\le N(d,r)-N(d,m)
       \le 2^{\eta d}\,\frac{2000}{3}(997/1000)^{r+1}.
$$
The error is absolute on the exponential scale. The weighted
result gives an error relative to the **ordinary test at
the same bias**. Neither permits ignoring rare starts in an
exhaustive verification. These bounds also hold against the
limit of the finite tables by monotonicity. Interchanging
that limit with a natural density needs an additional argument.

## Counting the actual cells

**Theorem (Lean with Mathlib).** For every $\gamma<\eta$,
for all sufficiently large $d$, **simultaneously for all**
nonnegative allowances $R$,
$$
           2^{\gamma d}\le N(d,R)\le 2^{\eta d}.
$$
This applies to the actual count divided by $3^R$ in every
complete period above the first, with the corresponding
time allowance $c$. See `Extra.uniform_rate` and `real_rate`.

The upper bound follows from the same critical weight
bound. For the lower bound choose $z>z_*$ sufficiently
close to $z_*$, and use the positive mass just proved.
The argument of [Chapter 86](isolated_starts.md) on
both sides of a cut slightly above the new mean gives
the count. The extra factor $3^R$ cancels on the two sides
of the mass comparison. No restriction on $R$ as a function
of $d$ occurs. The proof of `Extra.many_cells` also works
for subsets carrying mass bounded below.

## Comparison and limits

[Weaver 178, Theorems 1 and 2](https://rstation.ai/problems/collatz/papers/178/v1)
estimates unweighted survival against visitors of arbitrary
duration. That gives the stronger lower order
$2^{\eta d}(d+1)^{-3/2}$ for $N(d,R)$ for every $R$.
Indeed, fix $d,R$, choose $c=\lfloor R\log_2 3\rfloor$
and use periodicity beyond $P$. Complete-orbit survival is
a subset of survival under that deadline. The ballot upper
bound used in 178 matches this order. See the
[previous comparison](surviving_words.md#comparison-with-the-unweighted-count-nolean).
We claim no improvement to this fair-bit order. The biased
inequality, its effective tail and the Lean proof of the
exponential rate use no estimate from 178.

**Open question.** What if the input width is $n$ and
the observation date is slightly **past** $n$, with extra
time also for the rival? The full period may far exceed the
input interval. A count per period does not settle this.
