# 3. What Hercher counts, and where his merger applies

Christian Hercher, [*There are no Collatz m-Cycles with $m\le91$*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html),
*Journal of Integer Sequences* **26** (2023), Article 23.3.5.
Read the [journal paper](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)
together with the [14 June 2026 corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).
The linked [arXiv v3](https://arxiv.org/abs/2201.00406v3) predates that correction.

Two different connections matter for this project. Hercher's **Lemma 9**
gives exactly the last meeting in one of our smaller-source comparisons.
His **Theorem 23** gives a lower bound on the number of local minima
of a nontrivial cycle. Our lower bound on the number of landings uses
some of the same ideas with a different decomposition of the cycle.

## Four counts on a single cycle

Use the shortcut map $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$.
This is Hercher's $C$. His $T(n_i)$ denotes a sum of reciprocals.
Take a single traversal of a nontrivial positive integer cycle of least
period $P$, omitting the repeated endpoint. Its cyclic parity word is
a concatenation of runs $1^{k_i}0^{\ell_i}$ with both exponents positive.

| Count | Meaning | Relevant statement |
|---|---|---|
| $m$ | Number of runs of ones, equivalently cyclic occurrences of $01$ | Hercher, Theorem 23, $m\ge92$ |
| $K=\sum_i k_i$ | Number of odd inputs | Hercher, Corollary 29, $K>1.375\cdot10^{11}$ under its verification hypothesis |
| $P=K+\sum_i\ell_i$ | Shortcut steps, Hercher's $K+L$ | The ordinary map takes $P+K$ steps |
| $J$ | Number of inputs congruent to $20\bmod27$ | [Landing argument](../landing-dynamics-2026-12-12/CYCLES.md), $J\ge90$ under the stated external inputs |

Indeed, a shortcut step increases the input exactly when the input is
odd. A local minimum therefore occurs at the odd input in a transition
$01$. A landing can be even or odd. For instance, the trajectory
$40\to20\to10\to5\to8$ has a landing at 20 and a local minimum at 5.
There can even be many landings in a strictly decreasing stretch.
Start at $20\cdot 2^{18b}$ and halve repeatedly. Every eighteenth
halving returns to the class, since $2^{18}\equiv1\bmod27$.
Conversely the alternating tail $1,2,1,2,\ldots$ has local minima
and no landings. These are examples about the two counting rules.
They make no assumption about the existence of a nontrivial cycle.

In particular, replacing 90 by 92 in the landing argument would require
an additional comparison theorem. The [return correspondence](../../lean/Collatz/Loops.lean)
counts visits, with no local-extremum condition. Neither period has a
known absolute upper bound here.

## Prior bounds and the correction

[Simons and de Weger, *Acta Arithmetica* **117** (2005), Theorem 3(b), p. 55](https://www.impan.pl/shop/publication/transaction/download/product/82263?download.pdf#page=5)
exclude $1\le m\le68$. Their [updated manuscript v1.44 (2010), Theorem 3](https://deweger.net/papers/%5B35a%5DSidW-3n+1-v1.44%5B2010%5D.pdf)
extends the exclusion through 75. Hercher cites the updated version for
bounds on $K$ when $m$ is bounded. The figure 83 in his introduction
describes an estimate of what updating the earlier method could yield.
For the exclusion through 91 the appropriate reference is
[Hercher, Theorem 23, pp. 15–16](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=15).

Here is the idea. Let $n_i$ be the first input of an odd run and set
$R_i=\sum_{j=0}^{k_i-1}1/T^j(n_i)$. Telescoping the ratios around the
cycle and bounding a geometric series gives

$$
0<\Lambda=P\ln2-K\ln3
=\sum_{x\ {\rm odd}}\ln(1+1/(3x))
<\frac13\sum_{i=1}^m R_i
<\sum_{i=1}^m\frac1{n_i}.
$$

The last inequality uses $T^j(n_i)\ge(3/2)^j n_i$ within the run.
See also Simons and de Weger, Lemma 4 and Corollary 5, and Hercher,
Remark 7 and Theorem 16. When $m$ is small and $K$ is large, many odd
steps must fit into few runs. The divisibility $2^{k_i}\mid n_i+1$
forces large inputs for long runs. Hercher's Lemma 20 controls growth
between successive minima. Theorem 21 exploits the resulting constraints
on a block of minima to bound the sum more sharply. An upper bound on
$\Lambda/(K\ln2)$ squeezes $P/K$ into a short interval just above
$\log_2 3$. Continued fractions force $K$ higher, enabling another round.
Under $m\le91$ the final lower bound exceeds the earlier upper bound.

**What changed in 2026.** The original argument on p. 14 of Theorem 21
bounds individual later summands without sufficient justification.
The correction bounds the **whole selected sum**, which is what the
iteration needs. Here are details that also clarify how to handle the
strict inequalities in the corrected proof.

Write $\delta=\log_2 3$, $s=m_2$, $A=sK/m$ and
$x_i=\log_2(n_i+1)$. Choose a length-$s$ cyclic window maximizing the
sum of the $x_i$. Its sum is at least $A$ by averaging, since
$x_i\ge k_i$. The entry just before the window is at most its last
entry by maximality. Thus $x_{i+1}\le\delta x_i$ holds even across
the artificial seam of this window, using Lemma 20 and relaxing strict
inequalities. Put $v=A(\delta-1)/(\delta^s-1)$.

Scale the window down to sum $A$. This can only increase
$\sum_i 3/(2^{x_i}-1)$. The closed set with that sum, nonnegative
coordinates and the cyclic growth inequalities is compact. Every
coordinate is at least $v>0$ by summing its successive growth bounds.
A convex function takes a maximum at a vertex here. At a vertex at
least $s-1$ growth inequalities must be tight, and all $s$ cannot be
tight since $\delta^s>1$. Thus the coordinates are a cyclic rearrangement
of $v,\delta v,\ldots,\delta^{s-1}v$. This proves the required estimate

$$
\sum_{\rm window} R_i
< \frac{3}{2^v-1}+\frac{3(s-1)}{2^{\delta v}-1}
\le \frac{3}{2^v-1}+\frac{3(s-1)}{(2^v-1)^\delta}.
$$

This compactness argument spells out the aggregate repair. The journal
version uses $X_0=695\cdot2^{60}$ in Theorem 23. The arXiv version
reports $704\cdot2^{60}$ in Definition 4. For the separate, computer-assisted
[Corollary 29, pp. 20–21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=20)
the needed verified interval ends at $3\cdot2^{69}$, strictly below
[Barina's published $2^{71}$ verification](https://doi.org/10.1007/s11227-025-07337-0).
These are external results. We have not replayed Hercher's computations.

The historical figure 92 should not be read as a current record.
For example, [Xinjun Wang's preprint, Theorem 14](https://doi.org/10.5281/zenodo.21670936)
reports the exclusion through 95 under its listed inputs. The
[archived Lean development by Lee Marshall](https://doi.org/10.5281/zenodo.24425005)
contains [`main_statement_111_barina_only`](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/Gelfond/Main.lean#L74),
stating $m\ge112$ assuming verification through $2^{71}$.
We checked the source statement without rebuilding that project.
These comparisons concern the count of minima only.

Our landing proof instead cuts at $20\bmod27$, tracks runs at
$26\bmod27$ and proves a bound of the form
$\Lambda<(7/2)\sum_{i=1}^J1/m_i$ with a specially chosen minimum
$m_i$ in each truncated return section. The cut points, the potential
on the residue graph and this reciprocal estimate are the parts one
must supply before applying the same kind of rational approximation.

## An exact overlap in the smaller-source argument

[Hercher, Lemma 9 and Remark 10, pp. 5–6](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=5)
apply even without periodicity. Suppose an odd positive integer $u$
has exactly $k$ initial odd steps followed by at least two even steps.
Then

$$
T^{k+2}(u)=T^{k+1}((u-1)/2).
$$

To see why, put $Y=(u-1)/2$, $Z=T(u)=3Y+2$ and $n=k-1$.
Since $Z+1=3(Y+1)$, both $Z$ and $Y$ have exactly $n$ initial odd
steps. Through them the relation persists. At the first even inputs
$Z_n=3Y_n+2$, the second halving is possible on the $Z$ arm exactly
when $Y_n=4a+2$. The remaining paths are

$$
12a+8\longrightarrow6a+4\longrightarrow3a+2,\qquad
4a+2\longrightarrow2a+1\longrightarrow3a+2.
$$

This is the $1^n00$ case in the [proof following Theorem G](../affine-coalescence-2026-12-12/BRIDGE.md).
In that application $x$ has prefix $(111100)^h0000011$, $A=6h+7$,
$p=(9x-103)/16$, $Y=T^{A-4}p$ and $Z=T^A x$. Taking the auxiliary
input $u=2Y+1$ gives $T(u)=Z$. Lemma 9 now gives exactly
$T^{A+n+2}x=T^{A+n-2}p$, including $n=0$. The project-specific work
is obtaining the pair from the original source with $0<p<x$ and
$p\equiv20\bmod27$, and tracking the two elapsed times. For $Y_n=4a$
there is just one halving on the $Z$ arm and the next pair is
$9a+2,a$. Lemma 9 gives no merger for that branch.

The [earlier search notes](../../collatz_ordinal/counterexample_search/pattern_search/coalescence/REPORT.md)
and [report](../../research_report/sections/search_evidence.tex) already
credit this merger. The [literature review](../../guide/parts/03_literature.md)
and [approximation audit](../../research_report/sections/approximation_audit.tex)
record the cycle theorem and its correction. The explicit substitution
above connects those references to the later sufficient-set argument.
