# One odd residue class represents every nondecreasing first return

Let $S=20+27\mathbb N_0$ and let $L$ be the first positive-time
shortcut visit to $S$ or 1. As usual $x=27k+20$ and
$F(k)=\lfloor L(x)/27\rfloor$.

**Theorem.** Suppose $z=L(x)\ge x$. There is an explicit $y\in S$
with $L(y)=z$ whose index $j$ satisfies

$$
 j\equiv83\pmod{128},\qquad j\le192k+147.
$$

For even $k$ we have the stronger bound $j\le144k+115$.
Thus a positive index either descends or can be replaced by a
source in one residue class with the same first return. Computing
the replacement takes only arithmetic on the target.

## Formula from the target

Write $4z+1=3^h w$ with $3\nmid w$. Since $z\in S$ we have $h\ge3$.
There are two cases in the construction.

* If $h\ge4$, take the unique $\lambda\in\{h-3,h-4\}$ with
  $2^\lambda w\equiv2\pmod3$.
* If $h=3$ and $w\equiv2\pmod3$, take $\lambda=0$.

Below we show these cases cover every nondecreasing return.
Write $2^\lambda w=3m+2$. Then the desired formulas are

$$
 j=128m+83,\qquad y=27j+20=1152\cdot2^\lambda w-43.
$$

Indeed put $n'=27\cdot2^\lambda w-1$. The source $y$ is odd
with $T(y)=64n'$. The prefix 1000000 visits the residues
$17,22,11,19,23,25,26$ modulo 27, ending at $n'$.
There follow $\lambda$ odd steps to $3^{\lambda+3}w-1$.
Writing $b=h-3-\lambda\in\{0,1\}$, we have
$3^{\lambda+3}w\equiv 3^b\pmod4$. Thus the last two
parities are $0,b$ and the result is $z$. During this suffix
the trajectory remains at residue 26 until the halving takes it
to 13, followed by 20. This proves the first-return assertion.

## Why the formula applies

Use the [heights on the units modulo 27](../landing-dynamics-2026-12-12/GROWTH.md).
Until the first visit to 26 or return to 20, every step of parity
$p$ from $s$ to $s'$ with $s'\ne20$ satisfies

$$
 2p-1\le f(s)-f(s').
$$

An odd step multiplies the shifted value $v+1$ by $3/2$.
Every even input before this return is at least 8, because the
trajectory stays prime to 3 and inputs 2 and 4 reach 1 without a
visit to $S$. An even step therefore multiplies the shifted value
by at most $5/9$. On any prefix with $j_1$ odd and $e$ even
steps the shifted multiplier is bounded by
$(3/2)^{j_1-e}(5/6)^e$.

### No visit to 26

The residue 13 can only come from 26. Thus the final predecessor
of $z$ must be 4 or 22 modulo 27, with an odd step to $z$.
Each is 1 modulo 3, so it comes by a halving from some $v$ of
residue 8 or 17. Both have height zero. From $f(20)=1$ we obtain

$$
 z=(3v+2)/4\le(9/8)(5/6)^e(x+1)-1/4,
$$

where $e$ counts even steps **before** $v$. If $e\ge1$, this
is strictly below $x$ since $x\ge20$. Otherwise there is just
one step before $v$, because the excess of odd over even steps
is at most one and $x$ itself has neither residue. The word is
101, so $x$ is odd and $z=(9x+7)/8$. In this case
$4z+1=27(x+1)/6$ with $(x+1)/6\equiv2\pmod3$.
Hence $h=3$ and the formula gives $y=192x+149$.

### First visit to 26

Call the value there $n$. Since $f(26)=-1$,

$$
 n+1\le (9/4)(x+1).
$$

If $x$ is even we may start the estimate after the first halving,
at residue 10 of height two. This gives

$$
 n+1\le(27/8)(x/2+1)=(27/16)(x+2).
$$

Write $n+1=2^\ell 3^v w$ with $w$ coprime to 6 and $v\ge3$.
After $\ell$ odd steps the final two parities are $0,\delta$
for some $\delta\in\{0,1\}$. Thus $4z+1=3^{\ell+v+\delta}w$,
so this is the same $w$ as in the formula. If $h=3$ we would have
$\ell=\delta=0$ and $z=n/4<x$. Hence $h\ge4$.

The crucial comparison is

$$
 \frac{n'+1}{n+1}
 = 2^{\delta-b}(2/3)^{v-3}\le 2.
$$

Since $y+43=(128/3)(n'+1)$ we get $y+43\le192(x+1)$ and,
for even $x$, $y+43\le144(x+2)$. These are exactly the claimed
index bounds.

## How often the even bound is necessary

For even $x$, equality $y=144x+245$ in this construction requires
the path after the first halving to reach 26 in three odd steps.
Indeed equality requires odd excess three and no further even
steps in that prefix. Write $u=x/2$. Then $u$ is odd,
$r=v_2(u+1)\ge3$, $n+1=27(u+1)/8$ and $v=3$.
The ratio above equals two exactly when $\delta=1$ and $b=0$.
Here $(u+1)/8\equiv1\pmod3$ since $u\equiv10\pmod{27}$, so
$\delta=1$ forces $b=0$. Conversely all these long runs with
$\delta=1$ give equality and have $z>x$.

The [odd-source calculation](ONE_SHARP.md) proves that on
$1661/2187$ of that last family even allowing **every** odd
index cannot improve the bound. This is the fraction for each
fixed $r$. Among positive even indices $k$, the condition
$r\ge3$ on $u=10+27(k/2)$ has fraction $1/8$ and the last
parity condition halves it. Summing over exact $r$ is valid since
the tail $r\ge R$ has density $2^{-R}$. Consequently the exact
relative natural density of even $k$ with $F(k)\ge k$ whose
least odd replacement is $144k+115$, measured among all positive
even indices, is

$$
 \frac{1661}{34992}.
$$

Among $k\equiv2\pmod4$ the corresponding fraction is
$1661/17496$. On other nondecreasing even inputs the construction
or one of the cheaper odd sources gives a strict improvement.

Run `python3 -B check_universal.py` for the
[finite residue checks and sample replays](check_universal.py).
The exact odd-source density uses the separate first-return
enumeration linked above.
