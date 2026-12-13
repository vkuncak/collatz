# How many first entries can have a specified charge?

Let $x_j=T^j(x)$ be any nonrepeating positive shortcut trajectory.
Put $c(u)=\log(1+1/(3u))$ on odd inputs and $c(u)=0$ on even
ones. For any positive $u$ whose trajectory eventually meets this one put
$$
 \Xi(u)=u\exp\left(\sum_{j\ge0} c(T^j u)\right).
$$
These series converge by the [uniform interval estimate](../sparse-descent-2026-12-12/IMAGES.md)
with $p=H_2(\log_3 2)-10^{-10}=0.9499555270\ldots$.
We use the extension of the charge of [Alhawarat and
Schimmelpfennig, §4](https://doi.org/10.5281/zenodo.24998185) to all positive
shortcut starts, keeping even inputs as separate steps.

An entry at date $k$ means a start $z$ first hits the ray
$\{x_j:j\ge0\}$ at $x_k$. Allow zero steps. Fix a real $Y\ge1$.
We count **distinct entry dates** with $\Xi(z)=Y$.
For an interval $I$ of nonnegative dates let
$$
 \Delta_I=\sup_{k<\ell\text{ in }I}\sum_{j=k}^{\ell-1}c(x_j)
$$
with zero for intervals containing at most one date.

**Theorem.** Uniformly in $x,Y,I$, the count is
$$
 \ll (\sqrt{Y}+Y\Delta_I)^p \log(2Y). \tag{1}
$$
This holds also for an infinite interval. In particular it is
$O(Y^{p/2}\log(2Y))$ on any interval with $\Delta_I\le Y^{-1/2}$,
including a sufficiently late tail for each fixed $Y$.

Suppose an incoming arm has $d$ extra odd steps at equal balance
with the reference. It has $2d$ extra shortcut steps. Cancelling
the shared tail gives
$$
 Y=(4/3)^d\Xi(x).
$$
Conversely this equality of charges forces both count differences
by unique factorization of powers of 2 and 3. Any meeting at these
count differences already has them at the first entry, since the
ray is injective.

If all $x_j\ge x$, then $\Delta_{[0,\infty)}\ll x^{p-1}$ by dyadic
summation, and $\Xi(x)\asymp x$. Consequently, for each fixed
integer $d$, the number of first entries on the **whole** ray is
$$
 O_d(x^{p^2}\log(2x)),\qquad p^2=0.9024155034\ldots .
$$
More generally, if $0\le d\le b\log_{4/3}x$ with fixed $b\ge0$,
it is $O_b(Y^{p(1-(1-p)/(1+b))}\log(2Y))$ since $Y\ll x^{1+b}$.

## Proof

Choose one start for each counted date, and include its entire
incoming path strictly before entry. These paths are individually
injective and pairwise disjoint, or two of them would have the same
first entry. Let $D$ be their union together with the ray.

**Interval bound.** Every interval of $H\ge2$ consecutive positive
integers contains $O(H^p\log H)$ members of $D$. Indeed at a common
time $L=O(\log H)$ the image of that interval has $O(H^p)$ elements by
the cited image theorem. Any endpoint outside the ray has at most one
preimage in $D$ at that time. For an endpoint on the ray, group
preimages by the time $i\in[0,L]$ needed to hit the ray. For each $i$
the first entry is forced by injectivity along the ray and so is
the starting state on its single chosen arm. Include points of
the ray itself under $i=0$. This proves the bound. The ray alone
has the bound $O(H^p)$ by injectivity.

Let $s_k$ be the sum of $c$ on the selected arm before entry.
For any $H\ge2$, at most $O(H^p\log H)$ arms visit a value below
$H$ before entry. For the others disjointness and dyadic summation
give
$$
 \sum s_k\le\sum_{u\in D,\ u\ge H}\frac1{3u}
 \ll H^{p-1}\log H .
$$
Thus at most $O(H^p\log H)$ additional arms have $s_k>1/H$.
All remaining starts satisfy
$$
 z=Y\exp\left(-s_k-\sum_{j\ge k}c(x_j)\right).
$$
Since $e^{-v}$ is 1-Lipschitz for $v\ge0$, these distinct starts
lie in an interval of width $Y(\Delta_I+1/H)$. Apply the interval
bound there and take $H=\max(2,\lceil\sqrt Y\rceil)$. The
variation on any ray is uniformly bounded by dyadic summation,
so the logarithms are $O(\log(2Y))$. This proves (1).

## Scope

[Alhawarat and Schimmelpfennig, Theorem 4.2](https://doi.org/10.5281/zenodo.24998185)
already count distinct first entries with bounded relative charge
on one nonrepeating odd orbit. Here equality of charges, the
correction variation, and the simultaneous bound for the **union**
of the chosen arms allow localization. The constants from the
image theorem are ineffective. For fixed $x$ and $d\to\infty$ the
whole-ray estimate from (1) remains $O_x(Y^p\log(2Y))$. The
smaller power $p/2$ requires control of the variation on the
chosen interval. The theorem supplies no deadline for a first
rival and no existence assertion.
