# How many three-halving candidates can merge by the first return?

Use [the two rows](../adjacent-runs-2026-12-12/THREE.md) with $x=8u$, $a+1=2^r w$,
$E=3^r w\equiv3\pmod4$ and $Q=L(x)=(3E-1)/4$.
We impose the arithmetic conditions alone. The incoming path may
make **arbitrarily many landings**. We test for some $y\in S$,
$0<y<x$, reaching $Q$. Any earlier meeting extends to $Q$.

**Theorem.** For each fixed row and admissible $r$, the set
passing this test has relative natural density $p$ satisfying

| Row | Parameter | Exact fraction through $r+14$ incoming odd steps | Bounds with no incoming limit |
|---|---|---:|---:|
| A | $a=16+27m$ | $506739/3^{13}$ | $0.3178<p<0.361$ |
| B | $a=73+81m$ | $191118/3^{12}$ | $0.3596<p<0.425$ |

The finite test is exact on individual candidates. The function
`exact` in [the checker](check_three_cover.py) returns the whole
table indexed by $m$ modulo the denominator. A set bit excludes
that index as a least nonconverging member of $S$. Even the finite
test covers more than the [upper bound of 27.14% for smaller
direct ancestors of $x$](../sparse-descent-2026-12-12/inverse/README.md).
The index $(x-20)/27$ is $4+8m$ or $28+32m$, respectively, so
its free ternary digits are uniform in each family.

Conversely **more than 63.9% of A and 57.5% of B** escape every
smaller-source merger through this visit, including paths through
other members of $S$. This leaves later source times open.

## Two ways into the endpoint

Use $i=0,1$ for A and B respectively. Write

$$
 a=A+3^{3+i}m,\qquad x=Ga+B,\qquad
 (A,G,B)=(16,8,0)\text{ or }(73,32/3,-8/3).
$$

For fixed $r$ the binary conditions fix one class of $m$ modulo
$2^{r+2}$, so each ternary test has its ordinary relative frequency
by CRT. Both rows give $a>1000$ by checking the possible residues
through 1000. Also $Q>x$ by the lower bound on $r$.

The only two predecessors of $Q$ are $(E-1)/2$ and $(3E-1)/2$.
Both are 13 modulo 27. They cannot start the incoming path,
and their only predecessors are their doubles. Thus we must reach
one of

$$
 Z_h=3^{r+h}w-1=(3/2)^t 2^h(a+1)-1,\qquad t=r+h,\qquad h=0,1.
$$

Reaching either suffices. The final two steps have one odd input
for $h=0$ and none for $h=1$. A path to $Z_h$ with $t+j$ odd
inputs reaches $Q$ with $r+1+j$.

## Exact coverage through $j=13$

Reverse from $Z_h$ by doubling and $O(v)=(2v-1)/3$. Through
$k\le t$ odd inversions and $e$ doublings the value is

$$
 2^{e+h}(3/2)^{t-k}(a+1)-c.
$$

The leading term is integral since $2^t\mid2^h(a+1)$. The
integer $c$ starts at 1 and is updated by doubling or by
$c\mapsto(2c+1)/3$ when integral. Hence $1\le c\le2^e$.
For each $e$ the function `centers` records every attainable
$c$ and its minimum odd count. Double the preceding list and close
under the odd update, which strictly decreases $c>1$. Extra odd
updates may be inserted at the beginning when $c=1$.
Thus a center is attainable with exactly $t$ odd inversions if
and only if its recorded count is at most $t$.

If $j\le0$ the displayed formula gives $y\ge\rho a$ with
$\rho=2^{e+h}(3/2)^{-j}$, so $\rho<G$ is necessary. This requires
$e\le3$ and $-j\le5$. Testing $y\equiv20\pmod{27}$ using $a=A$
and modular division by 2 rules out all cases.

For $j>0$, cut **just before** the first extra odd inversion.
With $e$ doublings so far, the value is $V=2^{e+h}(a+1)-c$.
The next odd inversion can lead to $S$ only for
$V\equiv2,8\pmod9$. The remaining word begins with this
inversion. If its length is $d$, the final value is

$$
 y=\frac{2^L(a+1)-C}{3^j},\qquad L=e+h+d,\qquad
 \rho=2^L/3^j .
$$

Start $C=c$. A doubling doubles $C$. An odd inversion after $o$
extra odd inversions replaces $C$ by $2C+3^o$. The normalized
offset $C/2^L$ starts at most 1 and increases at that odd step by
at most $(3/2)^o/2$. Summing yields

$$
 \rho\big(a+1-(3/2)^j\big)\le y<\rho(a+1).
$$

In B with $j=1$, $\rho>G$ implies $\rho\ge2G$ and $y>x$.
For $L\le5$ direct substitution of $A=73$ in the congruence for
$y$ leaves only $L=5$ and $y\ge x$.

For $i<j\le13$, the checker brackets $G$ strictly between
$2^M/3^j$ and $2^{M+1}/3^j$ for the appropriate integer $M$.
The offset bounds at $a=1000$ already show that $y<x$ is
equivalent to $L\le M$. The inequalities only improve for larger
$a$. For each allowed word we need exactly

$$
 a\equiv 2^{-L}(C+20\cdot3^j)-1\pmod{3^{j+3}}.
$$

This ensures integrality of every earlier step since a power of
three in a reduced denominator cannot disappear. Integral inverse
steps preserve positivity. If compatible with $A$, the congruence
fixes one class of $m$ modulo $3^{j-i}$.
The checker takes the union, refining the previous table by three
at each depth. It computes both the union at the shortest allowed
run $r=6+i$ and the enlargement allowing all centers regardless of
their odd count. The tables coincide at every depth. This proves
the exact assertions uniformly in $r$.

## Bounding all remaining incoming paths

The [unrestricted density theorem](../survivor-constraints-2026-12-12/LATE.md)
applies directly on the progression of $x$ with fixed row and $r$,
using the actual word to $Q$. Thus the natural density exists and
is given by the union of successful ternary cylinders. For $j>13$,
the slope relative to $x$ is $\rho/G$, which cannot equal one.
For the density calculation it suffices to stop at $y\in S$ with
$\rho<G$. This concerns natural density, with no pointwise
claim excluding late words of higher slope.

Use the [inverse weights](../survivor-constraints-2026-12-12/DENSITY.md)
$f_b=W_b/W_{20}$ on residues modulo 27. When the step of the
current progression is 27 times a power of two, an inverse odd
step splits its cylinder in thirds, giving the three possible
residues $v$ with $3v+1\equiv2b\pmod{27}$ if available. Drop
multiples of three. A doubling preserves the cylinder. Thus the
identities

$$
 4f_b=f_{2b}+3\sum_{3v+1\equiv2b\bmod27}f_v
$$

conserve total weight when a cylinder of relative mass $p'$ and
slope $\rho$ in $a$ is given weight $p'f_b(G/\rho)^2$. A successful
node has weight at least its mass. Summing up to the first success
or a cut bounds all continuations, by first using finite trees.
For row B at $V$ one additional ternary digit is fixed, so the
first odd inversion is deterministic. After it the same rule applies.
Before it one can bound the conditional cost by three times the
unconditioned cost.

The function `tail` starts one search per $(h,e,c)$, ignoring the
limit on odd updates to the center. For $e\ge26$ there are at
most $2^e$ choices of $c$, and the total cost is at most

$$
 3^i (\max f) G^2(1+1/4)\sum_{e\ge26}2^{-e}.
$$

For smaller $e$ perform the first odd inversion as above. Thereafter
store integer multiplicities at $(j,l,b)$ where $j$ counts extra
odd inversions and $l=e+h$ plus the number of doublings since $V$.
Each copy has mass $3^{i-j}$, slope $2^{l+j}/3^j$ and residue $b$.
A doubling increases $l$ and sends $b$ to $2b$. An odd inversion
increases $j$ and gives one copy at each allowed child residue.
Whenever $b=20$ and the slope is below $G$, stop. Charge its mass
only for $j>13$, since earlier hits have already been counted
exactly. Continuations of a stopped path cannot add a new class.
All other overlaps can only enlarge the upper bound. Stop the
remaining paths at $l=200$ or $j=201$ and charge their weights.

| Row | Mass charged at hits after 13 | Weight at cuts | Cost for $e\ge26$ |
|---|---:|---:|---:|
| A | $<0.043146$ | $<0.0000003$ | $<0.0000077$ |
| B | $<0.065280$ | $<0.0000005$ | $<0.000041$ |

Adding these to the finite fractions proves the stated bounds.
Run `python3 -B check_three_cover.py` for the exact integer and
rational checks. No external numerical verification range is used.
