# A binary stopping-time argument for Vasilyev's Question 7.12

This appendix gives an ordinary mathematical argument, separate from
the Lean formalization of the ternary landing theorem.

Oleg Vasilyev, [*Up or down at every integer*, arXiv:2611.20344v2](https://arxiv.org/pdf/2611.20344v2),
defines $T_S$ to send $x$ to $\lceil3x/2\rceil$ on $S$ and
$\lceil x/2\rceil$ elsewhere. The shortcut map $T$ has $S$ equal to
the positive odd integers $O$. Question 7.12 on p. 33 asks about the
cost of changing $S$.

* Let $\delta_k$ be the minimum density of $S\mathbin{\triangle}O$
  among $2^k$-periodic $S$ giving **uniform descent**. This means
  every cycle of the residue graph has multiplier below one
  (Definition 5.10, p. 24).
  Let $\delta_k^-$ be the minimum restricted to $S\subseteq O$
  (p. 30, above Table 6.2). Do these densities tend to zero?
* Is there a single density-zero set of changes for which all orbits
  provably reach the cycle $(1,2)$ or at least stay bounded?

Both answers are yes. Only odd inputs need to be changed. The key is
that a **first** drop from $x$ certifies a drop for every earlier point
on the way. The test deciding which steps to change can therefore be
run on the original map, even though the conclusion concerns the
modified map.

## Periodic changes giving uniform descent

Write $o_j(x)$ for the number of odd inputs in the first $j$ steps of
$T$ and $M_j(x)=3^{o_j(x)}/2^j$, with $M_0=1$. For $k\ge1$ remove
the classes

$$
R_k=\{x\ge1:M_j(x)>1 \text{ for every } 1\le j\le k\}
$$

from $O$. The first test forces odd parity. The first $k$ parities
are determined by $x\bmod2^k$ and all words occur once. Indeed two
representatives differing by $2^k$ have the same first $k$ parities,
and differ by the odd number $3^{o_k}$ after $k$ steps. This proves
the bijection by induction starting at $k=0$.

This is exactly the classical test that the **coefficient stopping
time** exceeds $k$. [Terras (1976), Theorem 1.2, Definitions 1.5 and
1.12, and Theorem 1.17](https://doi.org/10.4064/aa-30-3-241-252)
gives the parity structure, calls the surviving words active, and
already proves that their proportion tends to zero. The next step
is to check what happens when their starting classes are changed.

Consider any path of $k$ steps in the modified residue graph. From a
removed class its first step has multiplier $1/2$. Otherwise choose a
positive representative $x$ of the initial class. Let $t\le k$ be the
first $j\ge1$ with $M_j(x)<1$. Equality is impossible at positive times.
For every $0\le i<t$,

$$
M_{t-i}(T^i x)=M_t(x)/M_i(x)<1.
$$

Thus no step up to this first drop is changed. To see this even with
the graph's multiple successors, at time $i$ the residue agrees with
$T^i x$ modulo $2^{k-i}$ by induction. These bits suffice for the
$t-i$ remaining parities of the original map, so every lift passes the
same drop test and avoids $R_k$. Taking the original step loses at most
one more bit of agreement.

Every path therefore has a contracting prefix of length at most $k$.
If a cycle had product at least one, repeat it indefinitely. Cutting
this path into successive contracting prefixes would force its product
at the cut points to tend to zero, since only finitely many prefix
products occur. A repeated cycle with product at least one has prefix
products bounded away from zero. This proves uniform descent, in the
sense of Vasilyev's Theorem 5.11. The argument leaves open which small
cycles a particular periodic modification has.

Put $\rho=\log_3 2$, $\theta=H_2(\rho)$ and $\lambda=2^\theta$,
where $H_2$ denotes binary entropy. Here $1/2<\rho<1$ and $\lambda<2$.
Let $W_k$ count length-$k$ words with $o_j-\rho j>0$ at every nonempty
prefix, where $o_j$ counts the ones in that prefix. These are precisely
the removed classes. With $z=\rho/(1-\rho)>1$, counting just the last
inequality gives $W_k\le(1+z)^k z^{-\rho k}=\lambda^k$. Hence

$$
0\le\delta_k\le\delta_k^-\le W_k/2^k\le(\lambda/2)^k\longrightarrow0 .
$$

## A single computable change giving convergence

For $x\ge2$ put $h(x)=\lfloor\log_2 x\rfloor$. This time use actual
values and remove

$$
R=\{x\ge2:T^j(x)\ge x \text{ for every }1\le j\le h(x)\}.
$$

Again every removed input is odd. It now drops immediately to
$(x+1)/2<x$. For any other $x\ge2$, let $t\le h(x)$ be the first
strict drop. For $0\le i<t$ write $y=T^i(x)$. Then
$T^{t-i}(y)<x\le y$ and $t-i\le h(x)\le h(y)$. Thus $y\notin R$.
The entire first descent survives. Strong induction proves convergence
for $T_{O\setminus R}$, and the steps at 1 and 2 are unchanged.

To count changes, take $x\in R$ and $1\le j\le h(x)$. All inputs
in these steps are at least $x$. Consequently

$$
1\le \frac{T^j(x)}x\le 2^{-j}(3+1/x)^{o_j},
\qquad
o_j-\rho j\ge -j\log_3(1+1/(3x))>-(1-\rho).
$$

The last estimate uses $j\le x$ and $1/3<\log(3/2)$ with natural log.
For the same product estimate under strict increase above the start, see
[Assani and Ebbighausen, Section 2, equations (3)–(4)](https://arxiv.org/pdf/2310.08749v1).
Prepending a single 1 therefore turns any such prefix into a word
counted by $W_{j+1}$. On $[2^j,2^{j+1})$ the parity bijection gives
at most $W_{j+1}\le\lambda^{j+1}$ changes. Summing over scales gives
$O(H^\theta)$ changes below $H$, in particular density zero.
The same bound is uniform in intervals of $H\ge2$ consecutive integers.
For the portion at or above $H$ use $j=\lfloor\log_2 H\rfloor$.
Each word of length $j$ occurs at most twice there.

For the **original** map, every tail avoiding 1 has a minimum, which
necessarily belongs to $R$. Thus this binary construction also gives a
computable recurrent set without imposing any ternary address.

## The ballot estimate

In fact $W_n=\Theta(\lambda^n/n^{3/2})$. Here is a proof for the
irrational slope $\rho$. The generating function is the strict
positivity case of [E. Sparre Andersen, *On the fluctuations of sums of
random variables II*, Theorem 1, equation (3.6)](https://doi.org/10.7146/math.scand.a-10407)
with independent fair bits and increments $b-\rho$. We derive it
directly to keep the counting convention explicit.

Let $A_n$ count words with $o_n-\rho n>0$ just at the endpoint.
For $r=\lceil\rho n\rceil$ the binomial tail starting at $r$ is bounded
above and below by constant multiples of $\binom nr$, since successive
ratios are at most $(1-\rho)/\rho<1$. Stirling's formula gives

$$
A_n=\Theta\!\left(\binom nr\right)=\Theta(\lambda^n/\sqrt n).
$$

Let $P_+(u,v)$ and $P_-(u,v)$ count words by zeros and ones whose
nonempty prefixes all have strictly positive, respectively strictly
negative, weight $o_j-\rho j$. Include the empty word in both. Split
an arbitrary word at its unique minimum prefix weight, allowing the
empty prefix, and reverse the first part. Irrationality excludes ties.
The two resulting words have negative and positive prefixes respectively,
and reversing the construction recovers the original word. Hence

$$
P_-P_+=\frac1{1-u-v}.
$$

On taking formal logarithms, all monomials in $\log P_+$ have positive
weight and those in $\log P_-$ have negative weight. Extracting positive
weights from $\sum_{n\ge1}(u+v)^n/n$ and then putting $u=v=z$ gives

$$
1+\sum_{n\ge1}W_nz^n=\exp\!\left(\sum_{n\ge1}\frac{A_n}{n}z^n\right).
$$

Scale $z$ by $1/\lambda$ and write $a_n=A_n/(n\lambda^n)$,
$B=\sum_{n\ge1}a_n<\infty$. In any composition of $n$ into $m$
positive parts some part is at least $n/m$. Choose its position in
at most $m$ ways. Given the remaining parts its size is determined,
so its factor is at most $C(m/n)^{3/2}$. Therefore

$$
a_n\le W_n/\lambda^n
\le Cn^{-3/2}\sum_{m\ge1}\frac{m^{5/2}B^{m-1}}{m!}.
$$

This proves the claimed order. In the interval estimate above one may
now replace $H^\theta$ by $H^\theta/(\log H)^{3/2}$, since the bounds
on consecutive dyadic scales grow geometrically for large $j$.
On a full dyadic block of width $2^j$ at least $W_j$ inputs are removed,
because positive prefix weights imply actual increase at every prefix.

## Matching lower bound for periodic modifications

Vasilyev's disjoint-cycle observation on p. 30 also gives the correct
order here. The ordinary graph modulo $2^k$ in parity coordinates has
edges that shift off the first bit and append either bit. Indeed the
two lifts of the start modulo $2^{k+1}$ give both choices for the next
parity. Each rotation class of length-$k$ words with
$r=\lceil\rho k\rceil$ ones therefore gives a cycle by repeating the
word. Even for a shorter primitive period its up fraction is
$r/k>\rho$. These expanding cycles have pairwise disjoint vertex sets.
Changing steps away from a cycle leaves it intact. So at least one
vertex per rotation class must be changed, allowing changes of either
parity. We obtain

$$
\frac{\binom kr}{k\,2^k}\le\delta_k\le\delta_k^-
 \le\frac{W_k}{2^k},
\qquad
\delta_k,\ \delta_k^-=\Theta\!\left(\frac{2^{-(1-\theta)k}}{k^{3/2}}\right).
$$

This concerns uniform descent of periodic modifications. It gives no
criterion for convergence of the unmodified map.

## Finite checks

Run `python3 -B check_binary.py` in this directory. The
[checker](check_binary.py) enumerates both successors at every step
until contraction for all starting residues through $k=14$. The
removed counts agree with the generating function. It also checks
descent for the adaptive modification on starts from 2 through
199,999. The proofs above are independent of these finite tests.
