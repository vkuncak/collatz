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
