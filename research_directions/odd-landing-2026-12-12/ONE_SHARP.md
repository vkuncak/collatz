# The least odd source after one halving and a long odd run

Let $T$ be the shortcut map, $S=20+27\mathbb N_0$, and $L$ the
first positive-time visit to $S$ or 1. Write $x=27k+20=2u$
with $u$ odd, so $u=10+27i$ and $k=2i\equiv2\pmod4$.
Use $F(k)=\lfloor L(x)/27\rfloor$.

Suppose $u+1=2^r w$, $w$ odd, $r\ge3$, and put $E=3^r w$.
Let $\delta=1$ for $E\equiv3\pmod4$ and $\delta=0$ for
$E\equiv1\pmod4$. Then
$z=L(x)=(3^{r+\delta}w-1)/4$.

## Sharp bounds

**Theorem.** The smallest odd $y\in S$ with $L(y)=z$ satisfies
the following bounds. For every fixed admissible $r$ in each row,
the last column is the exact relative natural density of equality.

| $\delta$ | Range | Bound on $y$ | Bound on odd index $(y-20)/27$ | Equality fraction |
|---|---|---|---|---|
| 1 | $r\ge3$ | $144x+245$ | $144k+115$ | $1661/2187$ |
| 0 | $r\ge4$ | $36x+29$ | $36k+27$ | $95/243$ |

For $\delta=1$ the first landing always increases. For $\delta=0$
it increases exactly when $r\ge6$, so $r=3$ in that case is a
direct descent.

In particular, on **every** $k=142+192m$ with $m\ge0$,

$$
 F(k)=180+243m>k,\qquad
 \min\{j\text{ odd}:F(j)=F(k)\}=144k+115=20563+27648m.
$$

Here $i=71+96m$, $r=3$, $w=241+324m$, $\delta=1$ and
$i\equiv2\pmod3$. Thus both the slope 144 and then the intercept
115 are necessary for this type of replacement even when direct
descent is allowed.

## All cheaper options

For $\delta=1$ the twelve classes below are disjoint. In each
there is exactly one odd replacement cheaper than $144x+245$.
Outside them the only odd source through this cutoff is the
universal choice $144x+245$. None of the classes includes an
$i\equiv2\pmod3$.

| Modulus of $i$ | Residues with cheaper source |
|---:|---|
| 9 | 7 |
| 27 | 6, 19 |
| 81 | 12, 42, 49 |
| 243 | 39, 105, 112, 138 |
| 729 | 354 |
| 2187 | 1974 |

For $\delta=0$ and $r\ge4$ the cheaper classes are
$0\bmod3$, $4,7\bmod9$, $20\bmod27$, $32\bmod81$ and
$41\bmod243$. The [checker](check_one_sharp.py) prints every
formula in both rows, including a second cheaper choice on
$0\bmod9$ in the latter row. The output columns are modulus,
residue, prefix, last parity, slope in $x$ and intercept.
For instance, $i\equiv7\pmod9$ in either row allows $(256x+109)/9$.

The binary conditions at fixed $r,\delta$ specify a single class
of $i$ modulo $2^{r+2}$. By the Chinese remainder theorem these
ternary classes have their ordinary relative frequencies. Their
union has fraction $526/2187$ or $148/243$, respectively.
Both fractions are reduced, so seven and five ternary digits of
$i$ respectively are necessary and sufficient to decide strict
improvement.

## The two routes to the landing

From $x$ the halving visits residue 10 modulo 27. The odd run
leads through 2 and 17 to 26 and stays at 26, leaving $E-1$.
The steps $0,\delta$ through residue 13 give the stated first
return $z$. Since $i\equiv7\pmod8$ we have $u\ge199$.
The comparisons with $x$ follow from
$z=[3^\delta(3/2)^r(u+1)-1]/4$.

For either upper bound write $U=72\cdot4^\delta$ and
$y=U(u+1)-43$. This is an odd member of $S$.
Its prefix 1000000 reaches

$$
 n+1=2^{2\delta-1}(3/2)^3(u+1),
$$

where $n$ denotes the value after the prefix. The residues after
departure are $17,22,11,19,23,25,26$. In the first row the remaining
word is $1^{r-2}00$ and in the second it is $1^{r-4}01$. They end
at $z$ with no earlier visit to $S$. The two inputs $x,y$ use
different last parities before reaching $z$, so their paths
first meet at $z$ itself. Indeed any shared point before the
first return would give the same remaining path.

In contrast, **every** cheaper replacement in the $\delta=1$ row
meets $x$ at $T^2 x$. The calculation below shows that the two
paths have the same first value in residue 26. The prefix from
$x$ is 0111, while every cheaper prefix ends in 0011. Reversing
the last two odd steps gives the same input $T^2x$, with different
parities just before that point.

## Why the lists are exhaustive

We use the [first-return fiber calculation](../three-halvings-2026-12-12/FIBERS.md).
Both possible immediate predecessors of $z$ are 13 modulo 27,
since $3^4\mid4z+1$. Each can only come from residue 26.
On a candidate path from $y$ let $n$ be the first visit to 26
and $n+1=2^\ell q$ with $q$ odd. The remaining word must be
$1^\ell 0b$ with $b\in\{0,1\}$. Thus
$3^{\ell+b}q=4z+1=3^{r+\delta}w$.
Here $3\nmid w$ and $27\mid q$. Consequently for some $h\ge3$,

$$
 q=3^h w,\quad \ell=r+\delta-b-h,\quad
 n+1=2^{\delta-b}(3/2)^h(u+1). \tag{1}
$$

Let the prefix to $n$ have $j$ odd and $e$ even steps. It starts
with an odd step since $y$ is odd. The
[residue heights](../landing-dynamics-2026-12-12/GROWTH.md) give
$j\le e+2$ throughout the prefix. The checker verifies the
height inequalities directly. Also $z>250$ in both table ranges,
and every positive input below 20 reaches 1 below 250. Thus each
even step before the meeting multiplies the shifted value by at
most $11/21$, and each odd step by $3/2$. For $y\le U(u+1)-43$
we obtain

$$
 2^{\delta-b}(3/2)^h
 \le (9/4)(11/14)^e\frac{y+1}{u+1}
 <(9/4)(11/14)^e U .
$$

This forces $(3/2)^h<648$ and $(11/14)^e>1/192$, hence $h\le15$
and $e\le21$, independently of the run length.

### Exact finite calculation

Follow the parity choices modulo 27 from 20, starting with the
forced 1. Stop at the first return to 20 or arrival at 26. Keep
the 443,768 prefixes ending at 26 subject to the count bounds.
Track $D$ in $2^{j+e}(n+1)=3^j(y+1)+D$. Start at $D=0$,
multiply by 3 for an odd step and add $2^{j+e}$ for an even step,
using counts before the step.

For each prefix and allowed $h,b$, put
$p/d=2^{j+e+\delta-b-h}3^h$ with $d$ a power of two in lowest
terms. By (1),

$$
 y+1=\frac{p(u+1)-dD}{d\,3^j},\qquad
 27pi\equiv d(D+21\cdot3^j)-11p\pmod{3^{j+3}}.
$$

Discard slopes in $u$ at least $U$ whose value exceeds the cutoff
already at $u=199$. Solve the displayed congruence for the
remaining possibilities. It tests the ternary part of $y\in S$.
All survivors have $h=3$, so $\ell\ge0$ in both table ranges.
Then $n$ is integral and the only possible denominator of $y$
is a power of 3 before the congruence test. Thus $y$ is integral.
All inverse letters from $n$ must give integers since a power of 3
in a reduced denominator could never disappear. This gives the
prescribed parities. The survivors are positive and within the
cutoff for all $u\ge199$ by checking the slopes and values at 199.
Their suffixes reach $z$ by (1) and the choice of $\delta$.

This leaves 13 formulas for $\delta=1$ and eight for $\delta=0$.
In the first row all cheaper prefixes end in 0011 and have $b=1$,
proving the earlier assertion about $T^2x$. Run
`python3 -B check_one_sharp.py` for the exact calculation.
