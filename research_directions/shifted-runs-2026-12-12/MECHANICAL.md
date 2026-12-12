# How many letters of a mechanical word must change?

Here we sharpen the [earlier separation tests](../related-work-notes-2026-12-12/02-cycle-words.md).
We use [injectivity of factors on short intervals](TWO_SIDED.md).
Grouping starts of comparable height improves the asymptotic Hamming
constant by a factor of two. The finite tests below need only elementary
estimates.

Let $d$ be the parity word of a positive integer shortcut cycle of
**least** period $N$ with $O$ odd inputs, and let $w$ be any rotation
of the upper mechanical word of slope $\rho=O/N$. Put
$\kappa=\log_2 3$ and $H=\#\{i:d_i\ne w_i\}=2r$.

**Claims.** Along any sequence of such cycles with $N\to\infty$,
the direct counting argument gives

$$
 \liminf\frac{H}{\sqrt N}\ge\frac{2}{\sqrt\kappa}.
$$

If all differences lie in one cyclic interval of length $t$, then

$$
 t\ge\frac{N}{3-2/\kappa}-O(\log N).
$$

The latter coefficient is $0.575327\ldots$. The asymptotic statements
use the same [external logarithm estimate and source qualification](../landing-dynamics-2026-12-12/CYCLES.md)
as the earlier tests. We give the precise finite inequalities first.

## Count at each height

Define periodic integer heights $q_i$ by

$$
 q_{i+1}-q_i=d_i-w_i,\qquad \min_i q_i=0.
$$

Thus $0\le q_i\le r$. Set $\Lambda=N\ln2-O\ln3>0$ and choose any $A$ with

$$
 2^A\ge\frac{N}{2(1-e^{-\Lambda})}.
$$

At the input $x_i$ of letter $d_i$ we have

$$
 x_i\le 2^A 3^{1+q_i}. \tag{1}
$$

Indeed a suffix of length $\ell$ ending just before position $i$ has
at most $\rho\ell+1+q_i$ ones. The mechanical count differs from
$\rho\ell$ by less than one and the signed change is
$q_i-q_{i-\ell}$. In the affine formula for a full period ending at
$i$, each odd input adds $1/2$ times its subsequent suffix multiplier.
Every such multiplier is at most $3^{1+q_i}$ since $3^\rho<2$.
The full multiplier is $e^{-\Lambda}$, proving (1).

The mechanical word has at most $L+1$ distinct length-$L$ factors.
Indeed their prefix counts are
$\lceil z+j\rho\rceil-\lceil z\rceil$ for $1\le j\le L$ and
$0<z\le1$. They change at at most $L$ cuts, each with its value at
the cut equal to the value immediately to the left. Whenever several
unchanged length-$L$ factors start at states at most $2^L$, those
factors must be distinct. Their positive starting states are distinct
by least period, and equal factors require a difference divisible by
$2^L$. Hence there are at most $L+1$ such starts globally.

## Scattered differences

For $r>0$, cut after a mismatch that leaves height zero. Record
the heights $q^{(i)}$ immediately after successive mismatches, including
the return to zero as the $2r$-th mismatch. Let $g_i$ be the number of
unchanged letters following mismatch $i$ up to the next mismatch.
Then $\sum_i(g_i+1)=N$ and $q^{(i)}\le\min(i,2r-i)$.

Choose an integer $u\ge1$, and for $0\le j\le\lfloor r/u\rfloor$ set

$$
 L_j=\lceil A+\kappa u(j+1)\rceil,\qquad
 D(q)=L_{\lfloor q/u\rfloor}.
$$

Group the gaps by $j=\lfloor q^{(i)}/u\rfloor$. Each start in that
group has $x\le 2^{L_j}$ by (1). Across the whole group there are at
most $L_j+1$ unchanged length-$L_j$ factors fitting inside its gaps.
Gap $i$ contributes $\max(0,g_i+1-L_j)$ of them. It follows that

$$
 N\le \sum_{i=1}^{2r} D(\min(i,2r-i))
       +\sum_{j=0}^{\lfloor r/u\rfloor}(L_j+1). \tag{2}
$$

The right side is nondecreasing in $r$ for fixed $u,A$. The first sum
is $D(0)+2\sum_{q=1}^{r-1}D(q)+D(r)$. For $r=0$ the whole word is
mechanical, giving $N\le\lceil A+\kappa\rceil+1$.

Take $A=14.3\log_2 N$ using Rhin's bound
$\Lambda\ge N^{-13.3}$ and $1-e^{-\Lambda}\ge\Lambda/(1+\Lambda)$.
With $u=\lceil\sqrt r\rceil$, the first sum in (2) is at most
$\kappa r^2+O(r\log N+r^{3/2})$ since $\sum_i\min(i,2r-i)=r^2$.
The second sum is $O(\sqrt r\log N+r^{3/2})$. On any subsequence
with $r=O(\sqrt N)$ the errors are $o(N)$, proving the first claim.

## Differences in one interval

The unchanged complement of length $N-t$ has constant height $q$.
Start at that height and split the edited interval at a minimum of
height zero. If this minimum occurs $a$ letters into the interval,
one needs $q$ net downward changes before it and $q$ net upward changes
after it. Thus

$$
 q\le\rho a+1,\qquad q\le(1-\rho)(t-a)+1,\qquad
 q\le 1+\rho(1-\rho)t.
$$

The first two inequalities count available mechanical ones and zeros.
The last takes their weighted average. If the complement has length
at least $2L+1$ for $L=\lceil A+\kappa(1+q)\rceil$, it contains
at least $L+2$ unchanged length-$L$ factors, contradicting the global
count. Hence

$$
 N\le [1+2\kappa\rho(1-\rho)]\,t +2A+4\kappa+2. \tag{3}
$$

This is automatic if the complement is empty. Distinct positive states
give $\Lambda=\sum_{x_i\text{ odd}}\ln(1+1/(3x_i))\le(1+\ln N)/3$,
so $\rho=1/\kappa+O((\log N)/N)$. With the same $A$ as above, (3)
gives the second claim.

## Stronger asymptotic bounds from the finite window

With the arithmetic inputs of the
[finite window inequality (1)](../shifted-runs-2026-12-12/WINDOW.md),
we obtain the stronger conclusions

$$
 \frac{H\log_2 M}{N}\longrightarrow\infty,\qquad
 \frac{H}{\sqrt N}\longrightarrow\infty,\qquad
 t\ge\frac{N}{2-1/\kappa}-o(N),\qquad M=\max_i x_i .
$$

The interval coefficient is $0.730422\ldots$. These conclusions give
no effective thresholds.

**Arcs with boundedly many differences.** Fix $B$. Along any sequence
of arcs of length $g\le N$ with at most $B$ differences from the
control and $g\to\infty$, the starting state $x$ satisfies

$$
 g\le\log_2 x+o(g). \tag{4}
$$

Throughout the arc the binary logarithm of the state differs from
$\log_2 x$ by $O_B(1+\log g)$. Indeed for every prefix the discrepancy
in odd count contributes at most $\kappa(B+1)$. The logarithmic
correction is at most $(1+\ln g)/(3\ln 2)$ by summing over at most
$g$ distinct inputs. The absolute linear drift is at most

$$
 \frac{g\Lambda}{N\ln 2}
 \le\frac{g(1+\ln N)}{3N\ln 2}
 \le\frac{1+\ln g}{3\ln 2},
$$

since $(1+\ln z)/z$ is nonincreasing for $z\ge1$.

The arc contains at least $(g-B)/(B+1)$ consecutive unchanged
letters. On this subarc of length $f$, some state exceeds
$2^{\lfloor(f-1)/2\rfloor}$ by the repeated-factor argument above.
Thus $\log_2 x\gg_B g$, and every state through the endpoint exceeds
$x^{1/2}$ eventually. We need only consider arcs with
$\log_2 x\le g$, so the scale $\lfloor\log_2 x\rfloor$ is comparable
to $g$.

Fix $0<\varepsilon<1/(B+2)$ and set
$\ell=\lfloor\varepsilon g\rfloor$. The arc has at most
$(B+1)\ell+1$ distinct length-$\ell$ factors. At most $B\ell$
starts meet a difference, and all remaining factors are mechanical.
This is fewer than the number of starts for large $g$. All hypotheses
of the finite window inequality now hold with integer input $x$,
window length $g$ and guard exponent $1/2$. Consequently

$$
 g\le \log_2 x+\kappa((B+1)\ell+1)+o(g).
$$

Take the upper limit after dividing by $g$, then let
$\varepsilon\downarrow0$ to obtain (4).

**Scattered differences.** Distinct positive states give $M\ge N$.
The direct count (2) with the logarithm estimate gives
$H\gg\sqrt N$. Suppose $H\log_2 M/N$ stays bounded along a
subsequence. Then $\log_2 M=O(\sqrt N)$. The cyclic arcs of length
$g=\lceil2\log_2 M\rceil$ have on average $gH/N=O(1)$ mismatches.
Select one with at most that many. Its starting state is at most $M$,
so (4) gives $g\le\log_2 M+o(g)$, a contradiction. This proves the
first limit. By (1) we have $\log_2 M\le\kappa H/2+O(\log N)$ with
$A=14.3\log_2 N$, giving the second limit.

**Differences in one interval.** Apply (4) with $B=0$ on the
unchanged complement of length $g=N-t$. We can restrict to
$g\to\infty$, since bounded complements already satisfy the claim.
Its starting height $q$ satisfies the earlier bound
$q\le1+\rho(1-\rho)t$. Therefore

$$
 N-t\le\log_2 x+o(N)
 \le\kappa\rho(1-\rho)t+o(N)
 =(1-1/\kappa)t+o(N).
$$

This proves the stated interval estimate.

## A bound that also counts visits to smaller states

The same finite window argument gives

$$
 \sum_{i=0}^{N-1}\frac{1}{\log_2 x_i}=o(H). \tag{5}
$$

This implies the first limit above since each term is at least
$1/\log_2 M$. Write $m=\min_i x_i$. Along a sequence with $N\to\infty$
we have $m\to\infty$, since each positive integer belongs to at
most one cycle and that cycle has a fixed least period. In particular
the denominators are positive eventually.

Partition one lap greedily. At a start with $s=\log_2 x$, take
$\lceil2s\rceil$ inputs, truncating only if the lap ends first.
If all these inputs have logarithm at least $s/2$, their contribution
to (5) is at most $2\lceil2s\rceil/s=O(1)$. For a full arc the number
of differences tends to infinity uniformly. Otherwise there would
be a sequence of full arcs with a fixed bound on differences, giving
$\lceil2s\rceil\le s+o(s)$ by (4), impossible since $s\to\infty$.

If some input has logarithm below $s/2$, let $b$ count the differences
in the arc. Apply the same prefix estimate as in (4) up to that
input, now retaining $b$ explicitly. It gives

$$
 s/2\le\kappa(b+1)+O(1+\log s).
$$

Thus $b\gg s$ uniformly. The whole arc contributes at most
$\lceil2s\rceil/\log_2 m=o(b)$. Summing both cases proves (5),
since there is at most one truncated arc of the first kind, costing
$O(1)=o(H)$.

## A reusable sequence lemma

The asymptotic argument also applies to a family of binary controls
of length $N$ and weight $O$ satisfying two uniform conditions.
For fixed constants $A_0,C_0$ require at most $A_0\ell$ cyclic
length-$\ell$ factors, and deviation at most $C_0\sqrt g$ from
$\rho g$ ones on every arc of length $g\le N$. Then (4), (5),
$H/\sqrt N\to\infty$ and the $0.7304\ldots$ interval conclusion
still hold, with the same external inputs.

Indeed on a $g$-arc with at most $B$ mismatches the log variation
is now $O_B(\sqrt g+\log g)$. There are at most
$(A_0+B)\ell$ distinct factors. For a sufficiently small fixed
$\ell/g>0$ a repeat forces $\log_2 x\gg_B g$ as before, so
the window proof of (4) applies unchanged. On the whole cycle
(1) gains $C_0\sqrt N$ in the exponent of 3 in place of the
constant one. Thus if $H=O(\sqrt N)$ we have $\log_2 M=O(\sqrt N)$.
Some arc of length $\lceil2\log_2 M\rceil$ has boundedly many
mismatches by averaging, contradicting (4). For (5) the extra
$O(\sqrt s)$ in the drop estimate is $o(s)$. The interval proof
uses $q\le\rho(1-\rho)t+O(\sqrt N)$ from the two subarcs in (3),
which suffices after division by $N$. The explicit finite constants
below still concern mechanical controls alone.

## A finite example without an external logarithm estimate

For the [compressed search](../../collatz_ordinal/counterexample_search/theory/RESULTS.md)
take $N=217\,976\,794\,617$ and $O=137\,528\,045\,312$.
Here $\gcd(N,O)=1$, so any cycle with those counts has least period
$N$. The following bounds hold for every rotation of the control.

* At least **740,726 letters** must differ.
* One cyclic interval covering all differences must have length at
  least **125,406,781,127**.

To check the constants, $8\cdot10^{-13}<\Lambda<10^{-12}$ by taking
the first 50 terms of $\ln z=2\sum_{i\ge0}v^{2i+1}/(2i+1)$,
$v=(z-1)/(z+1)$, for $z=2,3$. The remaining terms sum to at most
$2v^{101}/(101(1-v^2))$. Thus $A=77$ suffices by the elementary
exponential bound above. Use $\kappa<317/200$ from $3^{200}<2^{317}$.
For $u=400$ and $r=370\,362$, replace $L_j$ in (2) by
$77+634(j+1)$ for $0\le j\le925$. The resulting right side is
$217\,975\,936\,676<N$. This excludes all $r\le370\,362$, with
$r=0$ handled separately. Direct substitution in (3) gives the
interval bound.

These are necessary conditions on the parity word of a cycle.
They leave open the existence of a cycle with a sufficiently
different word.
