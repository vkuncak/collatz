# Height products at a fixed distance between starts

[Guide](../guide/neighbor_heights.md) · [Chapter 15](../lean/book/Chapter15.html) ·
[Lean proofs](../lean-mathlib/README.md#products-of-neighboring-heights) ·
[Exact computations](../research_directions/power-clocks-2026-12-14/neighbors.txt)

An earlier result, [affine coalescence](../research_directions/affine-coalescence-2026-12-12/COALESCENCE.md),
says that the fraction of neighboring starts whose outputs
differ at step $t$ tends to zero over a full binary period.
Do the few disagreements account for a negligible fraction
of the squared heights?

## The product theorem

Use the shortcut map $T$, with the obligatory division by
two on the odd branch. Put $Y_x=T^t(x)$, and, for a fixed
integer gap $d\ge0$, put
$$
 A_t(d)=\sum_{0\le x<2^t} Y_xY_{x+d},\qquad
 D_t=\sum_{0\le x<2^t}(Y_{x+1}-Y_x)^2 .
$$
We include zero. Use the actual second start even if it is
outside the first period. Use exactly column $t$ and one term
per row, including repetitions. In particular $A_t(0)$ is
different from the [sum of distinct squares](power_limit.md)
over all columns up to $t$.

**Theorem.** There is an effectively approximable function
$\rho$ on the nonnegative integers with $\rho(0)=1$ such that
$$
 \frac{A_t(d)}{10^t}\to\frac{\rho(d)}{3},\qquad
 \frac{A_t(d)}{A_t(0)}\to\rho(d).
$$
For adjacent starts,
$$
 \frac9{1000}\le\rho(1)\le\frac{16}{125},\qquad
 \frac{D_t}{A_t(0)}\to 2(1-\rho(1))
 \in [1.744,1.982].
$$
The coefficient $\rho$ is an **uncentered** correlation.
The denominator is the sum of squares on the first interval.
No assumption of eventual convergence enters these statements.
See [the limit proof](../lean-mathlib/CollatzAnalysis/HeightProducts.lean)
and [the difference identity](../lean-mathlib/CollatzAnalysis/NeighborDifferences.lean).

The apparently paradoxical conclusion combines two results.
The normalized squared differences stay large by the theorem
in Lean. Only a vanishing fraction of terms are nonzero by
the earlier written coalescence theorem. Neither proof uses
the other. The second claim is a statement about counting
starts equally. The first is sensitive to large heights.

## Finite bounds and a probability interpretation

Let $h_t(x)$ be the number of odd inputs at times $0,\dots,t-1$.
Say a pair **meets in balance** at time $t$ when both the
outputs and the rise counts agree. This is exactly agreement
of the two affine outputs on the whole binary class of $x$.
Indeed replacing $x$ by $x+2^t j$ adds $3^{h_t(x)}j$ to its
output. Equality at $j=0,1$ suffices. A balanced meeting
persists at later times and on all lifts. See
[BalancedRows](../lean/Collatz/BalancedRows.lean).

Write $h=h_t(x)$ and $h'=h_t(x+d)$ in the following three
sums, all over $0\le x<2^t$.
$$
 \begin{aligned}
 L_t&=10^{-t}\sum_{x\text{ met in balance}} 9^h,\\
 V_t&=10^{-t}\sum_x\min(9^h,9^{h'}),\\
 U_t&=10^{-t}\sum_x 3^{h+h'} .
 \end{aligned}
$$
A row has probability $9^h/10^t$ under independent parity
letters with rise probability $9/10$. The parity bijection
makes these weights sum to one. Then $L_t$ is the probability
of a balanced meeting by $t$. Thus its limit is the probability
of ever meeting in balance on the infinite parity tree.
Everything needed below can be stated in finite terms.

Clearly $L_t\le V_t\le U_t$. Each row has two lifts and
their next parities are opposite. For a matched pair the
two children split the weight in proportions $1:9$. Hence
$L_t$ increases weakly. The sum of two minima is at most
the minimum of the two sums, so $V_t$ decreases weakly.

If the two rows have the same next parity, the two children
multiply the unnormalized product by 1 and 9. If they differ,
both factors are 3. The normalized product mass retained is
therefore exactly 1 or $3/5$. This proves monotonicity of
$U_t$ and quantifies the loss at a disagreement. See
[PairWeights](../lean/Collatz/PairWeights.lean) and
[NeighborMass](../lean-mathlib/CollatzAnalysis/NeighborMass.lean).

## Why the bounds meet

Fix $k\le n$. Follow the product mass between these two
times. If a pair has a first parity disagreement in this
interval, charge all of its surviving descendants to that
first loss. At most $3/5$ of the incoming mass survives and
$2/5$ is lost. Thus the total mass of such descendants is
at most $3(U_k-U_n)/2$. In Lean the same argument uses
a decreasing sum of three times the product mass plus twice
the part that has already had such a disagreement.

It remains to bound pairs unmatched at $k$ and with all
parity choices equal from $k$ up to $n-1$. Let $R_{k,n}$ be
their product mass. Write
$$
 M=2^{n-k},\quad x=r+2^k j,\quad r<2^k,\quad 0\le j<M .
$$
At time $k$ the two values are $A+3^a j$ and $B+3^b j$.
Here $A,B,a,b$ depend only on $d,k,r$. Agreement of all
remaining parity choices forces equality modulo $M$.
If $a=b$ and $M>A,B$ this forces $A=B$, contrary to being
unmatched. Otherwise the slopes differ. The quotients upon
division by $M$ and the equality of remainders determine the
difference of the values. Since the slopes differ, there is
at most one $j$ for each quotient pair.

Both quotients are less than $C=3^k(2^k+d+1)$ by the elementary
estimate $T^k y\le3^k y$. In particular, for $M\ge C$,
$$
 R_{k,n}\le 2^k C^2(9/10)^n\to0\quad (k\text{ fixed}).
$$
The uniform count uses no probabilistic independence between
the two rows. See [QuietRows](../lean/Collatz/QuietRows.lean) and
[QuietCount](../lean-mathlib/CollatzAnalysis/QuietCount.lean).

We have proved
$$
 2(U_n-L_n)\le3(U_k-U_n)+2R_{k,n}.
$$
Take $n\to\infty$, then $k\to\infty$. All three limits agree.
Denote their common value by $\rho(d)$. In particular
$L_t\le\rho(d)\le V_t$ for every $t$. Exact computation of
these rational bounds until their difference is below any
positive rational tolerance must terminate. At gap one and
depth three they are $9/1000$ and $128/1000$. The only
balanced pair is $(4,5)$. See
[NeighborLimit](../lean-mathlib/CollatzAnalysis/NeighborLimit.lean).

## From slope factors to actual heights

For $x<2^n$ we have $0\le T^n(x)<3^{h_n(x)}$ by the
[least endpoint formula](../lean/Collatz/SourceDigits.lean).
For the second row the analogous bound has the extra factor
$d+1$, since the quotient of $x+d$ by $2^n$ is at most $d$.
Thus the product of actual heights divided by $10^n$ is at
most $d+1$ times the product mass at each pair.

Freeze the rows met in balance at $k$. At $n\ge k$ their
product of heights is exactly the square of the first height.
Their total product **mass** is still $L_k$. To evaluate the
actual products, choose the parity word of the first row
with probability $9^{h_n(x)}/10^n$ and multiply its probability
by the square of the fraction $T^n(x)/3^{h_n(x)}$.
Conditional on any fixed prefix of length $k$, this last
fraction becomes uniform on the unit interval by
[endpoint uniformity](biased_sources.md). Its mean square
therefore tends to $1/3$. The [Lean proof](../lean-mathlib/CollatzAnalysis/UniformSquare.lean)
rounds the fraction up to a grid edge and sums the resulting
cutoff probabilities. It uses no hypotheses about individual
residue weights.

If $F_{k,n}$ is the actual product sum on those frozen rows
divided by $10^n$, we have
$$
 F_{k,n}\to L_k/3,\qquad
 0\le A_n(d)/10^n-F_{k,n}\le(d+1)(U_n-L_k).
$$
Again take $n$ large then $k$ large. At $d=0$ every pair has
met by time zero. This gives the two limits in the theorem.
The last equality follows from
$D_t=2A_t(0)+1-2A_t(1)$, since $T^t(2^t)=1$ and $T^t(0)=0$.
The [executable examples](../lean/Collatz/HeightNeighbors.lean)
and the sums in the limit proof are
[identified in Lean](../lean-mathlib/CollatzAnalysis/NeighborExamples.lean).

## A smaller state for numerical enclosures [NoLean]

Keep the two affine rows ordered by their slopes. Write
$Y=3^s X+b$, where $s\ge0$ is the difference of exponents
and $b$ can have either sign. At a tie take $b\ge0$ by
interchanging rows. Store the sum of the smaller weights
$9^{\min(h,h')}$ in each state. Start at $(0,d)$.
A state $(0,0)$ is absorbed, retaining its entire normalized
weight. In each row below take the stated multiplier on the
**unnormalized** weight and divide by 10 in the next round.

| Condition | $X$ even | $X$ odd |
| --- | --- | --- |
| $b$ even | $(s,b/2)$, factor 1 | $(s,(3b+1-3^s)/2)$, factor 9 |
| $b$ odd and $s>0$ | $(s+1,(3b+1)/2)$, factor 1 | $(s-1,(b-3^{s-1})/2)$, factor 9 |
| $b$ odd and $s=0$ | $(1,(3b+1)/2)$, factor 1 | $(1,(1-3b)/2)$, factor 1 |

These are obtained by applying the two shortcut branches
to $X,Y$. In the last cell the row with smaller slope
changes, explaining the sign. After the update take the
absolute value of the offset if the exponents tie. Both
choices for the parity of $X$ occur once per node, since
its slope on the unused digits is odd.

Keep at most 2,000 unresolved states at any depth. The
discarded weight contributes zero to the lower bound and
its full amount to the upper bound forever. This is valid
because the sum of the smaller weights never increases
after normalization. [The integer computation](../research_directions/power-clocks-2026-12-14/neighbors.py)
checks both the complete and truncated calculations by direct
iteration on 216 small cases. At depth 64 with gap one it gives
$$
 0.099050\le\rho(1)\le0.099257
$$
after outward rounding. This interval encloses the **limit**.
The product ratio at step 64 may lie outside it.
The tight numerical interval uses the state calculation.
The wider three-step interval above is in Lean.

## Comparison with fair starting classes

[Gao](https://doi.org/10.1016/0012-365X%2893%2990240-T) asked
about neighboring integers on the ordinary clock. Compare
[Said Duran](https://doi.org/10.5281/zenodo.23003524) for a
formalized density theorem. On the shortcut clock the balanced
meeting in [Leen, Theorem A and Lemma 2.3](https://doi.org/10.5281/zenodo.23268751)
is exactly the equal-output and equal-count event used here.
That manuscript gives a sharp tail for **fair** starting classes.
Our earlier [affine-pair argument](../research_directions/affine-coalescence-2026-12-12/COALESCENCE.md)
also gives a tail of order $t^{-1/2}$ for a fixed nonzero gap
in that sampling rule.

The two-row arithmetic and the ordered state have precedents
in those synchronization arguments. The present calculation
uses the different probability $9^h/10^t$, derived from squared
heights, and identifies the balanced meeting probability with
a limit of products of actual heights. We do not rely on a
literature-wide priority claim.
