# Adding the first-visit power sums

[Guide](../guide/discovery_sums.md) ·
[Chapter 22](../lean/book/Chapter22.html) ·
[One column](discovery_mean.md) ·
[Original question on squares](power_limit.md)

Start at every integer $0\le x<N$. Under the shortcut map $T$
write $V_{N,n}$ for the distinct heights through time $n$,
including time zero. Give each height weight $y^s$ with $s>0$
fixed, and set
$$
 W_s(N,n)=\sum_{y\in V_{N,n}} y^s,\qquad
 D_s(N,i)=W_s(N,i)-W_s(N,i-1)
$$
with $W_s(N,-1)=0$. The start count $N$ stays the same in
both terms, including for a partial binary period. Use
$p_s=3^s/(1+3^s)$ and $\eta_s=(1+3^s)/2^{s+1}$.

Recall the [finite integral average](discovery_mean.md#the-discovery-limit)
$a_s(i)=\mathbb E_{p_s}[(1-b_i^{s+1})/(1+s)]$.
In a word of $i$ independent bits with rise probability $p_s$,
$b_i$ is the best earlier multiplier divided by the final
multiplier on winners and one on losses. This depends on
the word alone. We know $a_s(i)\downarrow J_s$. At time zero
$a_s(0)=1/(1+s)$.

## One sequence for every cutoff

**Theorem (Lean).** For every fixed $s>0$ put
$$
 A_s(n)=\sum_{i=0}^n\eta_s^i a_s(i).
$$
Then for every $c>0$ and every sequence with $N\ge c2^n$ eventually,
$$
 \frac{W_s(N,n)}{N^{s+1}}=A_s(n)+o(\eta_s^n).
$$

The precision tracks a single late column even for $0<s<1$,
where this error is exponentially small compared with a fixed
constant. There is no need for $\eta_s>1$ or for a positive
$J_s$. This uses a bound at **each** distance from the last
column, in addition to convergence of the individual layers.
See [WholeComparison](../lean-mathlib/CollatzAnalysis/WholeComparison.lean),
`total_steps` and `table_comparison`. Compare the finite
integer example in [WholeLayers](../lean/Collatz/WholeLayers.lean).

## An estimate at every span

**Lemma (Lean).** For $N>0$ and every $i\ge0$, put $R_i=N/2^i$.
Then
$$
 \left|\frac{D_s(N,i)}{N^{s+1}\eta_s^i}-a_s(i)\right|
 \le\frac{2+\lfloor i/3\rfloor(i+1)p_s^i}{R_i}
 \le\frac{C_s}{R_i}.
$$
Here and below $C_s$ is independent of $N,i$.

Use [the grid estimate](discovery_mean.md#one-uncertain-point-at-each-cut)
on each word by itself. A deterministic shift has discrepancy
at most one. Comparing its grid to the integral costs at most
$2/R_i$, with no independence required. Average over words,
then apply [the strip bound](corner_records.md#a-power-sum-pays-little-for-these-rows)
to recover the true layer. Since $0<p_s<1$, the remaining
numerator is bounded. See [WideLayer](../lean-mathlib/CollatzAnalysis/WideLayer.lean),
`single_grid`, `wide_layer` and `wide_constant`.

## A lemma on sums read backwards

**Lemma (Lean).** Let $r>0$ and $0\le d<r$. Suppose that for
each fixed $j$, $e_{n,n-j}\to g_j$ as $n\to\infty$, and for
all sufficiently large $n$ and every $0\le j\le n$,
$|e_{n,n-j}|\le C d^j$. Then
$$
 r^{-n}\sum_{i=0}^n r^i e_{n,i}
   \longrightarrow\sum_{j=0}^\infty r^{-j}g_j.
$$
Reverse the finite sum and extend by zero. The summands
are dominated by $C(d/r)^j$ so this is the
[dominated convergence theorem for series](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Group/Tannery.html#tendsto_tsum_of_dominated_convergence).
[BackwardSum](../lean-mathlib/CollatzAnalysis/BackwardSum.lean)
proves `backward_sum` with any summable bound and
`weighted_backward` for geometric weights.

Apply the lemma with $e_{n,i}$ equal to the signed discrepancy
in the preceding section for the table of size $N(n)$. For
fixed $j$ we have $g_j=0$, since both terms tend to $J_s$ and
$R_{n-j}\ge c2^j$. The bound gives $|e_{n,n-j}|\le(C_s/c)2^{-j}$.
Take $d=1/2$, $r=\eta_s$. The strict inequality follows
immediately from $1+3^s>2^s$. This proves the theorem.

The change of weights is exact for the finite predictions.
The comparison to multiplier models and mixing in
[the previous chapter of the report](discovery_mean.md#why-the-distinction-matters)
applies here. The contribution of this step is the error
estimate for partial periods on the shrinking scale, using
a classical sequence theorem.

## An exact identity at every depth

Let $U_n(y)$ be the largest multiplier of any inverse word
of length at most $n$ at $y$, including the empty word.
It depends only on $y\bmod 3^n$. It ignores the additive shift.

**Theorem (Lean).** For all $s>0$ and every $n\ge0$,
$$
  A_s(n)=\frac1{3^n}\sum_{y=0}^{3^n-1}\frac{U_n(y)^{s+1}}{1+s}.
$$
This compares two **finite** expressions. In particular the
increment of the right side from $n-1$ to $n$ is exactly
$\eta_s^n a_s(n)$. We can recover all the means from the
inverse profiles, or all these moments from the means.

**Proof.** Hold $n$ fixed. As $N\to\infty$, the estimate at
every span shows that $W_s(N,n)/N^{s+1}\to A_s(n)$, since
there are just $n+1$ summands. Independently, integrate
$x^s$ up to $N U_n(y)$ in each residue. The general
[table comparison](../lean-mathlib/CollatzAnalysis/TableEstimate.lean)
bounds the absolute error after normalization by
$$
 \frac{5}{N}\sum_{|w|\le n}(\lambda_w+\tau_w)^s,
$$
where $T^{|w|}(x)=\lambda_w x+\tau_w$ on the word. Indeed
$0\le N\lambda_w+\tau_w\le N(\lambda_w+\tau_w)$ for $N\ge1$.
Both limits are for the **same** sum, proving the identity.
The fixed-depth bound alone says little when $n$ grows.
Use the [earlier comparison](#one-sequence-for-every-cutoff)
for that step. See [PowerPrimitive](../lean-mathlib/CollatzAnalysis/PowerPrimitive.lean)
and [ProfileIdentity](../lean-mathlib/CollatzAnalysis/ProfileIdentity.lean),
`fixed_profile`, `fixed_series` and `profile_series`.

## Above one the last column has a positive share

**Theorem (Lean).** For $s>1$, $c>0$ fixed and any $N\ge c2^n$
eventually,
$$
 \frac{W_s(N,n)}{N^{s+1}\eta_s^n}\to
 L_s=\frac{J_s}{1-\eta_s^{-1}}>0,\qquad
 \frac{W_s(N,n-j)}{W_s(N,n)}\to\eta_s^{-j}
$$
for fixed $j\ge0$. The fraction first seen at $n$ tends to
$1-\eta_s^{-1}$. For $s=2$ this is **one fifth**.

Read $A_s(n)/\eta_s^n$ backwards. Each fixed $j$ gives
$\eta_s^{-j}a_s(n-j)\to\eta_s^{-j}J_s$. Bound the remaining
terms by the corresponding geometric tail. The comparison
transfers the limit to the whole table. The earlier table
has the same $N$, with at least $2^j c$ periods, giving the
second assertion. Subtract the ratio for $j=1$ from one.
See [GrowingTotal](../lean-mathlib/CollatzAnalysis/GrowingTotal.lean),
`total_above`, `through_fraction`, `last_fraction` and `last_fifth`.

For one full period and $s=2$, the exact profile identity
gives a second route to the same number,
$$
 \frac{W_2(2^n,n)}{10^n}\to L_2,\qquad
 \frac{\sum_{y<3^n}(2^n U_n(y))^3}{3\cdot3^n\cdot10^n}\to L_2.
$$
[Lean](../lean-mathlib/CollatzAnalysis/ProfileIdentity.lean)
uses the book's integer definitions directly in `square_total`
and `cube_profile`. The [earlier proof](power_limit.md) assigns
each height to a preferred word. We get the constant directly
from the true discovery times. The joint normal fluctuation
statement there still relies on a written argument.

## At one there is a common intercept

Give each distinct height its own value as weight. Let
$Q_n$ be the average of $U_n(y)^2$ over the $3^n$ classes.
Recall the [high tail](fall_clock.md#from-the-sum-to-the-next-column)
constant $K=\lim_{u\to\infty}uE(u)$, where
$E(u)=\sup_n\operatorname{avg}(U_n-u)_+$.
Put $\gamma=(3/4)\log 3-\log2$.

**Theorem (Lean).** The first discovery mean and the high
tail coefficient satisfy
$$
 a_1(i+1)=(Q_{i+1}-Q_i)/2,\qquad J_1=\gamma K.
$$
Indeed $\eta_1=1$, so the finite identity telescopes, and
the earlier [slope theorem](../lean-mathlib/CollatzAnalysis/ConcaveLaw.lean)
identifies the limit. Conversely we can recover $K$ as
$J_1/\gamma$. This gives decreasing finite approximations
to $K$ with exponentially small error. See
[CalibratedSlope](../lean-mathlib/CollatzAnalysis/CalibratedSlope.lean),
`added_mean`, `first_slope` and `tail_by_discovery`. The
last theorem uses the proved existence of the high tail.

**Theorem (Lean).** For fixed $c>0$ and $N\ge c2^n$ eventually,
$$
 \frac{W_1(N,n)}{N^2}=(n+1)J_1+B+o(1),\qquad
 B=\sum_{i=0}^\infty(a_1(i)-J_1)\ge\frac7{24}.
$$
The same $B$ works for every such sequence of cutoffs.
In particular the difference of two totals, each divided by
the square of its own start count, tends to zero. Comparing
the two **slopes** alone would allow an unbounded difference.
The intercept relative to $nJ_1$ is $J_1+B$.

**Proof.** The [rate for integral averages](discovery_mean.md#two-errors-with-different-origins)
gives $0\le a_1(i)-J_1\le C r^i$ with $0<r<1$. For any
sequence with those gap bounds, the remainder after $n+1$
terms is between zero and $C r^{n+1}/(1-r)$. Thus
$$
 0\le B-\big(Q_n/2-(n+1)J_1\big)\le C r^{n+1}/(1-r).
$$
The first gap alone is at least $1/2-5/24$ since
$a_1(1)=5/24$. Apply the whole-table comparison at one.
The exponential estimate here concerns the **model**. The
error for the actual table also involves mixing.
See [ColumnIntercept](../lean-mathlib/CollatzAnalysis/ColumnIntercept.lean),
`gap_remainder`, `intercept_rate`, `intercept_lower`,
`total_intercept` and `difference_limit`.

## The intercept counts finite rejection dates

Use independent bits with rise probability $3/4$. With one
uniform mark $u$ in $[0,1]$, reject at the first date $i$
with $u<b_i^2$. The earlier ratio $b_i$ only increases.
This is different from waiting for the word itself to lose,
which corresponds to reaching $b_i=1$.

**Theorem (Lean, interval lengths and series).** The probability
assigned to date $i+1$ is
$$
 d_{i+1}=\mathbb E[b_{i+1}^2-b_i^2]=2(a_1(i)-a_1(i+1)).
$$
Then
$$
 \sum_{j\ge1}d_j=1-2J_1,\qquad
 \sum_{j\ge1}j d_j=2B .
$$
This first moment omits infinite dates. It has no division
by the probability of finite rejection. The formulas can be
read entirely in terms of finite words and interval lengths.

**Proof.** Sum the differences to get the first formula. For
the second, finite summation by parts gives increasing lower
estimates for $B$ which need no knowledge of $J_1$,
$$
 B_n=Q_n/2-(n+1)a_1(n)=\frac12\sum_{j=1}^n j d_j \uparrow B.
$$
Indeed $(n+1)(a_1(n)-J_1)\to0$ by the geometric bound.
See [RejectionDate](../lean-mathlib/CollatzAnalysis/RejectionDate.lean),
`reject_interval`, `reject_probability`, `reject_mean`,
`rejection_moment`, `lower_increasing` and `lower_tendsto`.
The general use of tail probabilities and summation by parts
is elementary. The content here is the identification with
a constant term for **distinct integer heights**.

## Below one the omitted tail changes at the winning threshold

**Theorem (Lean).** For $0<s<1$ the constant
$$
 C_s^\infty=\sum_{i\ge0}\eta_s^i a_s(i)
$$
is finite and at least $1/(1+s)$. For $N\ge c2^n$
eventually with fixed $c>0$,
$$
 \frac{C_s^\infty-W_s(N,n)/N^{s+1}}{\eta_s^n}
     \longrightarrow \frac{\eta_s J_s}{1-\eta_s}.
$$
For $s_*<s<1$ the normalized sum eventually lies strictly
below its limit. At $0<s\le s_*$ we obtain an error
$o(\eta_s^n)$ and do not prescribe its sign. Here
$s_*=\log_3(1/(\log_2 3-1))$ is about $0.4881$.

**Proof.** For any nonnegative sequence $a_i\downarrow L$
and $0<r<1$, squeeze the omitted terms,
$$
 \frac{rL}{1-r}\le r^{-n}\sum_{i>n}r^i a_i
 \le\frac{r a_{n+1}}{1-r}.
$$
Apply this with $r=\eta_s$ then use the whole-table comparison.
See [DiscountTail](../lean-mathlib/CollatzAnalysis/DiscountTail.lean),
`discount_bounds` and `discount_limit`, and
[BelowOne](../lean-mathlib/CollatzAnalysis/BelowOne.lean),
`total_below`, `total_tail`, `below_eventually` and `tail_zero`.

**Open question** What is the leading correction at $s=s_*$
for $N=2^n$? The [critical survival law](critical_words.md)
does not specify either the earlier ratio conditional on
winning or its dependence on the actual starting fraction.
