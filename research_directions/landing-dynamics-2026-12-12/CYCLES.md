# A lower bound on the number of landings in a cycle

**Theorem.** A periodic orbit of the landing map in
$S=20+27\mathbb Z_{\ge0}$ has least period **at least 90**. More generally,
if one traversal takes $P$ shortcut steps and visits $S$ exactly $J$ times,
then, with $\kappa=\log_2 3$,

$$
 J\ge \log_\kappa(P/\log P)-O(1).
$$

We count each starting point once, excluding the repeated endpoint.
The [return correspondence](../../lean/Collatz/Loops.lean) identifies these
traversals with nontrivial positive shortcut cycles. The terminal value one
is outside $S$. This gives no upper bound on either period and does not
address escape to infinity.

This is a mathematical proof with a [rational arithmetic checker](check_cycles.py).
It uses two published inputs from the report.

* [Barina's verification](https://doi.org/10.1007/s11227-025-07337-0)
  below $M=2^{71}$ implies that every value in such a cycle exceeds $M$,
  since $M$ itself reaches one.
* For $0<O\le P$, $P\ge2$, Rhin's bound gives
  $|P\ln2-O\ln3|\ge P^{-13.3}$. We use the
  [report's statement and source qualification](../../research_report/sections/arithmetic_approximation.tex),
  via [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf).
  The original Rhin proof was unavailable to the report authors.

Neither external input is reverified here. Rhin is used to bound the
logarithmic size of a small point in terms of the period. The finite
period comparisons use much sharper direct inequalities.

## 1. A cycle with few returns must spend time at 26 modulo 27

Write $b=0,1$ for the parity of an input $n$, so that
$T(n)=((1+2b)n+b)/2$. Let $O$ be the total number of odd inputs.
Every cycle value is a unit modulo 27. Indeed an odd step enters the units
and both steps preserve them. An all-even positive cycle is impossible.
Multiplying the ratios $T(n)/n$ gives

$$
 0<\Lambda=P\ln2-O\ln3=\sum_{n\text{ odd}}\ln(1+1/(3n)).
$$

In particular $P/O<\log_2(3+1/M)<1.585$. Put $a=\kappa-1$,
so $0.584<a<0.585$.

For the edge from residue $u$ to $v$ use the following table. The last
two columns will control the reciprocal sum.

| $u$ | $f$ | $D$ | $C$ |
|---|---:|---:|---:|
| 1, 7, 19, 25, 10, 16 | 2 | 3.1 | 3.1 |
| 2, 11, 14, 23, 5, 20 | 1 | 6.2 | 4.1 |
| 8, 17 | 0 | 11 | 5.1 |
| 4, 22 | 0 | 5.5 | 5.1 |
| 13 | 0 | 9.5 | 6.1 |
| 26 | –1 | 19 | 6.1 |

Substitution of $v=14((1+2b)u+b)\bmod27$ in the 36 cases gives

$$
 2b-1\le f(u)-f(v)+2[v=20]+[u=v=26].
$$

Let $R$ count the $26\to26$ steps. Telescoping around the cycle gives

$$
 (2/1.585-1)P<2O-P\le 2J+R. \tag{1}
$$

Split the cycle into its $J$ first-return sections from $S$ to $S$.
The only way out of residue 26 is an even step to 13, and both steps
from 13 go to 20. Thus each section contains at most one uninterrupted
run of $26\to26$ steps. Denote its length by $r_i$, zero if absent.

## 2. Each section contributes little to the logarithmic correction

When $r_i>0$, let $m_i$ be the minimum value from the section start up
to and including the input to the first loop step. When $r_i=0$ take
the minimum of all the section's inputs. Then

$$
 \Lambda<\frac72\sum_{i=1}^J\frac1{m_i}. \tag{2}
$$

To prove this, truncate a section at its first loop input or, if there
is no loop, at its last input. For any prefix of the truncated path
with endpoint $n$ of residue $v$, let $W$ be the sum of $m_i/x$ over
its odd inputs $x$, excluding the endpoint. Then

$$
 W\le\min(D(v)m_i/n,C(v)).
$$

This starts at zero. For a step from $x$ of residue $u$ to $n$, put
$t=1/2$ for even and $t=1.501$ for odd. We have $n/x\le t$. Thus the
updated sum is bounded by both $(D(u)+b)t\,m_i/n$ and $C(u)+b$.
For each edge with $v\ne20$ other than the 26 loop, the table satisfies
$(D(u)+b)t\le D(v)$ and $\min((D(u)+b)t,C(u)+b)\le C(v)$.
This proves the induction since $m_i/n\le1$.

Consequently the truncated sum is at most 6.1. Without loops the last
input adds at most one. With loops their inputs increase by a factor
at least $3/2$, so they contribute at most three in total. The exit
step is even. The input at residue 13 is at least $3m_i/4$ and adds
at most $4/3$. Thus every full sum is at most
$6.1+3+4/3<10.5$. Applying $\ln(1+z)<z$ gives (2). This replaces a
factor proportional to the shortcut period by one proportional to
the number of returns.

## 3. Several small points limit the total period

Choose $c\ge1$ distinct sections with $m_i+1\le2^B$. Cut the cyclic
path at one occurrence of each selected minimum in its defining range.
Each piece is assigned the consecutive sections starting with its
own selected section and ending just before the next selected section.
If their count is $d$, the piece contains exactly their runs, because
the cuts precede the runs. The $d$'s are positive and sum to $J$.

Within one piece, index the assigned sections by $j=1,\ldots,d$.
Before the run in section $j$ the piece has visited $S$ at most $j-1$
times after the cut. The change of $\log_2(n+1)$ in a step is at most
$a(2b-1)$. This is equality for odd inputs, while for even inputs
$(n+2)/(2n+2)\le2/3$. By the edge inequality, the input $n$ to a
positive run therefore satisfies

$$
 \log_2(n+1)\le B+a\left(3+2(j-1)+\sum_{l<j}r_l\right).
$$

Here $3$ bounds the range of $f$. The first $r_j$ steps are odd, so
$2^{r_j}\mid n+1$ by the exact shifted multiplier $3/2$. Also
$27\mid n+1$. Thus $r_j+4\le\log_2(n+1)$. The resulting upper bound
on $r_j$ holds trivially for zero runs as well.

Writing $R_j=\sum_{l\le j}r_l$ within the piece, we obtain

$$
 R_j\le\kappa R_{j-1}+B-4+3a+2a(j-1),\qquad R_0=0.
$$

Summing the two geometric series, extending their positive terms to
infinity after division by $\kappa^d$, gives

$$
 R_d\le\left((B-4)/a+3+2/a\right)\kappa^d.
$$

For $c$ positive counts summing to $J$, the sum of $\kappa^d$ is at most
$\kappa^{J-c+1}+(c-1)\kappa$, by transferring units from smaller counts
above one to the largest. Keeping the constant part of the
geometric sum exact gives
$R_d\le K(\kappa^d-1)$ with $K=(B-4)/a+3+2/a$, since the finite weighted
average of $j-1$ under weights $\kappa^{-j}$ is at most $1/a$. Hence

$$
 R\le K(\kappa^{J-c+1}+c), \tag{3}
$$

using $\kappa-1<1$. The gain from cutting at several small points is
that the largest exponent drops by one for each extra cut.

Let $m_*=\min_i m_i$. By (2) and Rhin,
$m_*<(7/2)JP^{13.3}$. Taking $c=1$ and $B=\log_2(m_*+1)$ in (3)
gives $P=O(\kappa^J\log P)$ by (1) and $J\le P$. This proves the
asymptotic statement.

## 4. Excluding all periods through 89 returns

Suppose $J\le89$. Equations (1) and (3) give $P<F(c,B)$ where

$$
 F(c,B)=\frac{178+((B-4)/0.584+3+2/0.584)
                 (1.585^{90-c}+89)}{2/1.585-1}.
$$

First, $B_*=\log_2(m_*+1)<1024$. Indeed
$B_*<10+13.3\log_2 P$. If $B_*\ge1024$, replace the factor
$(B-4)/0.584+3+2/0.584$ in $F(1,B)$ by the larger $B/0.584$.
This affine upper bound has positive intercept and is less than
$2^{72}$ at 1024. Hence $P<F(1,B_*)<2^{72}B_*/1024$. Substitution contradicts
$10+13.3(72+\log_2(B_*/1024))<B_*$, which holds at 1024 and thereafter
by differentiation. Thus $P<2^{72}$.

For the next comparisons, take integers $p,q,r,s>0$ with
$p/q>\kappa>r/s$ and $ps-rq=1$. Write
$(P,O)=u(p,q)+v(r,s)$ with integer coefficients. Since $P/O>\kappa$,
$u=Ps-Or\ge1$. If $P<p+r$ then $v\le0$, whence
$\Lambda\ge p\ln2-q\ln3$. The five pairs in the checker give

| Pair | If $P$ is below | Then $M\Lambda$ exceeds |
|---|---:|---:|
| 1 | 12587715785705330118969 | 0.21 |
| 2 | 325919355854421968365 | 8 |
| 3 | 123139092617126647266 | 23 |
| 4 | 43497921996957973433 | 63 |
| 5 | 7354673373747273033 | 358 |

Let $h$ count the sections with $m_i<2^{83}$. All others contribute
at most $89/4096$ to $\sum M/m_i$. For each row below, take $c$ cuts
at minima with $m_i<2^B$. The column $U$ bounds the contribution of
the $h$ small sections to that sum. Every row satisfies both
$F(c,B)<p+r$ for the indicated pair and
$(7/2)(U+89/4096)$ below the pair's lower bound. This contradicts (2).

| $h$ | Additional condition on the small sections | $c$ | $B$ | $U$ | Pair |
|---|---|---:|---:|---:|---:|
| 0 | use $m_*$ | 1 | 1024 | 0 | 1 |
| 1 | $m_i\ge 2^{77}$ | 1 | 83 | $1/64$ | 1 |
| 1 | $m_i<2^{77}$ | 1 | 77 | 1 | 2 |
| 2 | any | 2 | 83 | 2 | 2 |
| 3 | some $m_i\ge2^{74}$ | 3 | 83 | $2+1/8$ | 2 |
| 3 | all $m_i<2^{74}$ | 3 | 74 | 3 | 3 |
| 4–6 | any | 4 | 83 | 6 | 3 |
| 7–17 | any | 7 | 83 | 17 | 4 |
| 18–89 | any | 18 | 83 | 89 | 5 |

These cases exhaust $J\le89$. The conclusion is a lower bound only.
The argument leaves open the possibility of very long runs at residue
26 interspersed with very long sections where the net height falls.

Run `python3 check_cycles.py` in this directory. It checks the edge
inequalities, bounds for the logarithms, determinant and sign conditions,
and all numerical case comparisons using exact fractions. It encloses
$\ln n$ by summing $2\sum_{j=1,3,\ldots,199}x^j/j$, $x=(n-1)/(n+1)$,
with a tail at most $2x^{201}/(201(1-x^2))$. No scan of starting values
or numerical floating-point assumption enters the proof.
