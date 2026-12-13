# Two first returns can require a much larger intermediate value

Use section **values** $S=27\mathbb N_0+20$ in the theorem. Write
$L$ for the first positive return or termination at 1 and set
$$
 M(y)=\min_{p\in S,\ L(p)=y}p,\qquad
 M_2(y)=\min_{p\in S,\ L(p)=y}M(p).
$$
Every section target has a predecessor. The [exact formula](MINIMUM.md)
computes $M$. Iterating that formula can fail even as a test of
whether $M_2(y)<y$.

**Theorem.** There are arbitrarily large $y\in S$ of
[weight](README.md) one with the following properties.

* At least $y^{1/500}$ distinct section predecessors $p$ lie
  below or at an explicit height $H\ge y^{1+1/120}$.
* For **every** such $p$,
  $M(p)>y^{1/4}M_2(y)$. In particular the first
  $\lfloor y^{1/500}\rfloor$ predecessors in increasing order
  miss every optimal pair.
* Every optimal intermediate $p$ has
  $c(p)>(37/96)\log_2 y$, where $c(p)=v_3(4p+1)-2$.

The exponents are convenient bounds. The second conclusion concerns
the cost **ratio**. The third tells us which intermediates to
look for. Large ternary valuation can outweigh a large ordinary
height. This is a statement about positive integers and actual
first returns. No assumption on divergence or cycles is involved.

## A concrete failure of greedy descent

Here use **indices** and $m(f)=\min F^{-1}(f)$. Both lines below
are in forward order.
$$
\begin{aligned}
111577100831&\longrightarrow125524238435\longrightarrow29787490175,\\
19884107&\longrightarrow211822152360\longrightarrow29787490175 .
\end{aligned}
$$
Each reverse choice on the first line is the smallest available.
The second line starts below the target. The [reconstruction algorithm](RECONSTRUCT.md) also establishes
that this second line attains the optimum.

In fact put $d=25+64j$, $q=(3^d-3)/4$, $f=(9q-40)/64$.
Here $q\equiv40\bmod64$, so $q\to f$ has word `001100`.
As $4f+3=(9\cdot3^d+5)/64\equiv95\bmod243$,
the first matching rule gives $p=m(f)=(16q-15)/27$ with word
`1000101101`. Now $4p+3=16\cdot3^{d-3}-1\equiv8\bmod9$
gives $m(p)=(8p-1)/9$ with word `101`. These formulas imply
$f<m(p)<p<q$. Yet $m(q)=O(2^d)$ by the 48 rules, whereas
$f$ grows as a positive constant times $3^d$. Thus the greedy
descent test fails for arbitrarily large targets.

## Why shorter competitors lose the ternary factors

For two paths $T^t q=T^s p=y$ with $s<t$, write
$$
 2^t y=3^h q+B,\qquad 2^s y=3^j p+D .
$$
Here $h\le t$, $j\le s$ and $0\le B\le3^t-2^t$,
$0\le D\le3^s-2^s$ by induction. Then
$$
 3^{t+2}\mid4q+1 \quad\Longrightarrow\quad
 3^{t+2}\nmid4p+1 .
$$
Indeed if both divisions held, putting $a=2^{t-s}$ gives
$$
 4B+a3^j\equiv4aD+3^h\pmod{3^{t+2}}.
$$
Both sides are at most $5\cdot3^t$, but the left side is even
and the right side odd.

Consequently, for two returns $r\to p\to y$ with $c(y)=1$,
$s$ the second gap and $u$ the first, the above conditions give
$c(p)\le t-1$. With all inputs above 32, multiply the two
[time inequalities](README.md) to get
$$
                   2^{s+u}y^5\le2^{4t}r^5. \tag{1}
$$
[UnequalClocks](../../lean/Collatz/UnequalClocks.lean) proves the
arithmetic lemma, the weight bound on actual walks and (1).
[Axiom reports](../../lean/unequal_verification.txt).

## Building many competitors which are all too expensive

Fix any odd $t=2n+3\ge3001$. Prescribe the word
$W=(01)^n101$ from a section point $q$ with
$$
             4q+1=3^{12t+3}w,\qquad
             0<w<2^{t+3},\qquad 3\nmid w.
$$
Such $q$ exists. The word prescribes one residue of $q$ modulo
$2^t$. Solve for $w$ modulo $2^{t+2}$ and choose the least
positive representative or the next one to avoid multiples of
three. The first 01 goes through 10 to residue 2, the remaining
pairs alternate 1 and 2 modulo 27, and the last 101 goes through
17 and 22 to 20. The values stay large since each step divides
by at most two. The last odd step from residue 22 gives
$v_3(4y+1)=3$ at $y=L(q)$. Thus $c(y)=1$.

We will use
$$
    2^{(37/2)t}w< y<2^{20t},\qquad
    M_2(y)\le M(q)<2^{-6t}y. \tag{2}
$$
Indeed $h=(t+1)/2$ and $3^h q\le2^t y\le3^h q+3^t$.
For the lower bound use $q>3^{12t}w$ and $3^{12}>2^{19}$.
For the upper bound use $q<54\cdot3^{12t}2^t$, giving
$y<100\cdot3^{25t/2}$. Now $3^{25}<(4/5)2^{40}$
and $100^2(4/5)^{101}<1$. Finally the normalized parameter
for $q$ is $2^{12t}w$, so $M(q)<(512/3)2^{12t}w$ by the
[least source bound](MINIMUM.md). This proves (2).

Take $H=2^{t/6}y$. For $L(p)=y$ with $p\le H$, the first-return
time $s$ satisfies $2^s y^5\le16p^5$, hence $s\le4+5t/6<t$.
The floor assumption holds since all forward orbits starting at
1 through 32 are bounded and converge, whereas $y$ exceeds
their maxima. Also $p>y/2$, so the same reasoning applies to
any preceding return into $p$. Inequality (1) now gives
$$
 M(p)\ge2^{-4t/5}y,\qquad
 M(p)/M_2(y)>2^{5t}>y^{1/4}.
$$
For the count apply the [uniform multiplicity theorem](../odd-landing-2026-12-12/SPARSE.md)
at $X=2^{t/6-55}$. There are at least
$X^{3/10}/16=2^{t/20-20.5}>2^{t/25}>y^{1/500}$ odd first
predecessors up to $2^{55}Xy=H$. Also $H>y^{1+1/120}$.

Finally any optimal intermediate exceeds $H$. The time inequality
on $M_2(y)\to p$ gives $p^5\le2^{4c(p)}M_2(y)^5$.
Consequently $c(p)>(5/4)(6+1/6)t>(37/96)\log_2 y$.

## Scope and next test

The older [two-landing construction](../index-restrictions-2026-12-12/MINIMUM.md#2-earlier-visits-can-exclude-additional-indices)
places a smaller ancestor in every ternary neighborhood on a
subprogression. Here even a growing initial segment of the ordered
inverse list can miss the optimum by a power of the target.
The [literature comparison](../optimal-prefixes-2026-12-13/RELATED.md)
discusses optimization with fixed odd counts. The unequal-length
argument uses the same elementary parity-word algebra, with no
fixed odd count on either arm.

The polynomial separation is a written proof using the earlier
multiplicity certificate. [check_two.py](check_two.py) checks
the small example, integer constants and paths including $t=3001$.
The targets vary. This supplies no bound on the number of missed
decreases of a fixed forward trajectory.

For two returns minimize the exact cost $M(p)$ over $L(p)=y$.
Its argument $P=(4p+1)(2/3)^{c(p)-1}/27$ discounts large ternary
valuations exactly. [The next result](RECONSTRUCT.md) uses this
parameter to reconstruct entire families of long incoming words
in time polynomial in the bit length of $y$. The next issue
is how to carry this argument through a third landing.
