# 5a. The first coefficient crossing through thirty-two landings

The [paradoxical-sequence question](05-paradoxes.md) becomes more
tractable when both endpoints are in $S=20+27\mathbb Z_{\ge0}$ and we
bound the number of visits instead of the number of shortcut steps.
We combine [Rozier and Terracol](https://arxiv.org/pdf/2502.00948v5)
with the [landing cycle estimates](../landing-dynamics-2026-12-12/CYCLES.md).
The new step is to allow a downward reset at the end of a segment.
No periodicity hypothesis is needed.

## Statement

Let $x\in S$, $y=T^P x\in S$ and $P>0$. Let $K$ count odd inputs
before time $P$, and let $J$ count visits to $S$ at times $1,\ldots,P$.
A paradoxical segment has $3^K<2^P$ and $y\ge x$.

**Theorem.** Subject to the external inputs below, the complete list
with $1\le J\le32$, over **all positive starting values in $S$ and
all shortcut lengths**, is

| $x$ | $P$ | $K$ | $y$ | $J$ | First earlier landing below $x$ |
|---:|---:|---:|---:|---:|---|
| 884 | 46 | 29 | 911 | 8 | 47 at shortcut time 9 |
| 1127 | 65 | 41 | 1154 | 11 | 182 at shortcut time 28 |

Thus $F^8(32)=33$ and $F^{11}(41)=42$ despite the contracting
coefficients. In both cases an earlier landing was below the starting value.
For every start, **up to the thirty-second actual return**, the first time
the cumulative coefficient falls below one at a return coincides with
the first strict descent at a return. If neither has happened, the
two tests are still in agreement up to that horizon. Indeed, the
affine remainder is nonnegative, so descent requires contraction.
A first contraction without descent would occur in the table, where
there was already a descent. In particular a single genuine return
descends exactly when its coefficient is less than one.

Use actual shortcut times and odd counts from the original start.
An arrival at 1 terminates the experiment. There is no further visit
to $S$ on that path. The index map collapses both 1 and 20 to index
zero, so distinguishing these events matters. The theorem gives no
uniform deadline for either crossing.

## External inputs and the two finite examples

1. We use [Rozier and Terracol, Theorem 5.3 and its proof on pp. 15–16](https://arxiv.org/pdf/2502.00948v5#page=15).
   Outside their 593 pairs, the proof gives $x>2.8\cdot10^{19}$ and
   the smallest input before the endpoint is at least $23\,035\,537\,407$.
   The latter follows from their cited maximum excursion record since
   the orbit from that minimum reaches $y\ge x$. We use only the weaker
   lower bound $M=2^{34}$ on all inputs. This step relies on their
   computation and the cited records.
2. We use $|P\ln2-K\ln3|\ge P^{-13.3}$ for $0<K\le P$, $P\ge2$,
   from Rhin as quoted in [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf).
   See the [source qualification](../../research_report/sections/arithmetic_approximation.tex).
   Neither external input is independently reverified here.

The [checker](check.py) enumerates $3\le x\le4614$ through time 92,
recovers the 593 pairs and keeps those with both endpoints in $S$.
This gives exactly the displayed rows. In the rest of the proof we
assume there is another pair with $J\le32$. The case $K=0$ strictly
decreases and $P=1$ cannot qualify.

## Cutting a segment as if it were a cycle

We recall the [cycle proof, §§1–3](../landing-dynamics-2026-12-12/CYCLES.md)
precisely enough to specify the changes. Split the segment at the $J$
returns. In each section there is at most one run of edges
$26\to26\bmod27$. Leaving 26 requires an even step to 13 followed by
the return to 20. Let $r_i$ be the run lengths, possibly zero,
and $R=\sum r_i$. In a section with a positive run take $m_i$ to
be its minimum from the section start up to and including the first
run input. Otherwise use the minimum of all its inputs. Put
$m_*=\min m_i$ and $\kappa=\log_2 3$.

The product of step ratios now has an extra term of known sign,

$$
0<\Lambda=P\ln2-K\ln3
=\sum_{z\ {\rm odd}}\ln(1+1/(3z))-\ln(y/x)
\le\sum_{z\ {\rm odd}}\ln(1+1/(3z)).
$$

The same product gives $P/K\le\log_2(3+1/M)<1.585$. Both endpoints
have residue 20 and all inputs are units modulo 3. Hence the
telescoping edge inequality and the section-by-section reciprocal
estimate in the cycle proof give

$$
0.26P<2K-P\le 2J+R,\qquad
\Lambda<\frac72\sum_{i=1}^J\frac1{m_i}. \tag{1}
$$

The reciprocal estimate uses only the local step bound
$T(z)/z\le1.501$ on odd inputs, valid for $z\ge M$.
No information about the orbit after $y$ is used.

For the remaining height estimate join the last endpoint $y$ back to
$x$ by a bookkeeping reset. This contributes **no** shortcut step,
odd input, visit, or loop. Its endpoints have the same residue, and
$\log_2(x+1)\le\log_2(y+1)$. The reset can only lower the upper
bound on the height along any piece crossing the join.

Choose $c\ge1$ distinct sections with $m_i+1\le2^B$ and cut at the
chosen minima. Each cut precedes its assigned run, so each piece has
$d$ consecutive assigned sections with $\sum d=J$. Before the run
in its $j$-th section there were at most $j-1$ returns after the cut.
The edge potential has range three, and each step with parity $b$
increases $\log_2(z+1)$ by at most $(\kappa-1)(2b-1)$. A run of
length $r_j>0$ starts at a $z$ with $27\cdot2^{r_j}\mid z+1$.
Consequently, with $a=\kappa-1$ and $R_j$ the run total so far on
this piece,

$$
R_j\le\kappa R_{j-1}+B-4+3a+2a(j-1),\qquad R_0=0 .
$$

Summing gives $R_d\le((B-4)/a+3+2/a)(\kappa^d-1)$ since the weighted
mean of $j-1$ with weights $\kappa^{-j}$ is at most $1/a$.
For given $J,c$, convexity makes $\sum\kappa^d$ largest at lengths
$J-c+1,1,\ldots,1$. Using (1), $J\le32$ and $1.584<\kappa<1.585$
now gives

$$
P<F(c,B)=
\frac{64+((B-4)/0.584+3+2/0.584)(1.585^{33-c}+c)}
     {0.26}. \tag{2}
$$

## Four rational comparisons

Let $B_*=\log_2(m_*+1)$. From (1) and Rhin, $m_*<112P^{13.3}$,
so $B_*<7+13.3\log_2 P$. If $B_*\ge1024$, use (2) with one cut and
enlarge the factor $(B-4)/0.584+3+2/0.584$ to $B/0.584$.
This enlarged affine upper bound has positive intercept and value
below $2^{34}$ at $B=1024$. Hence $P<2^{34}B_*/1024$. This
contradicts $7+13.3(34+\log_2(B_*/1024))<B_*$ at 1024 and
thereafter by differentiation. Thus $P<F(1,1024)<2^{34}$ in every case.

For integers with $p/q>\kappa>r/s$ and $ps-qr=1$, write
$(P,K)=u(p,q)+v(r,s)$. Then $u=Ps-Kr\ge1$ is an integer.
If $P<p+r$ then $v\le0$, hence $\Lambda\ge p\ln2-q\ln3$.
The following bounds are checked by rational series for the logarithms.

| $(p,q)$ | $(r,s)$ | $p+r$ | Lower bound on $\Lambda$ for $P<p+r$ |
|---|---|---:|---:|
| $(10439860591,6586818670)$ | $(9809721694,6189245291)$ | 20249582285 | $10^{-11}$ |
| $(630138897,397573379)$ | $(357638239,225644606)$ | 987777136 | $10^{-10}$ |
| $(272500658,171928773)$ | $(357638239,225644606)$ | 630138897 | $10^{-9}$ |
| $(102225496,64497107)$ | $(85137581,53715833)$ | 187363077 | $8\cdot10^{-9}$ |

Call a section small if $m_i<2^{44}$. Integrality allows $B=44$ in (2)
for any cuts in small sections.

* With no small sections, (1) gives $\Lambda<112/2^{44}<10^{-11}$,
  contradicting the first row since $P<2^{34}$.
* With just one and $m_*\ge2^{36}$, we have $P<F(1,44)<726\,000\,000$
  and $\Lambda<(7/2)(2^{-36}+31\cdot2^{-44})<10^{-10}$, contradicting
  the second row.
* With just one and $m_*<2^{36}$ take one cut at $B=36$. With two
  or three small sections take two cuts at $B=44$. In either case
  $P<\max(F(1,36),F(2,44))<593\,000\,000$ and
  $\Lambda<(7/2)(3\cdot2^{-34}+29\cdot2^{-44})<10^{-9}$,
  contradicting the third row.
* With at least four, $P<F(4,44)<183\,000\,000$ and
  $\Lambda<112/2^{34}<8\cdot10^{-9}$, contradicting the fourth row.

These cases exhaust the possibilities. This is a bound in the number
of returns with an unrestricted shortcut clock. The argument uses the
actual section minima, so it does not automatically apply to arbitrary
integer maps having similar average coefficients.
