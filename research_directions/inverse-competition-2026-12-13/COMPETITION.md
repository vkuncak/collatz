# How late can a smaller source first differ?

Use the record map $P$ from $9n-1$, with an odd input adding one
to balance and an even input subtracting one. A positive $k$th
record is the first visit to balance $k$ and is written $9P^k(n)-1$.
The [one-unit bound](ONE.md) and its [Lean development](../../lean/Collatz/StripOne.lean)
supply the only strip estimate used below. The path of a **least**
positive source of a positive $k$th record stays at balance at
least $-1$.

Let $k\ge1$ and $P^k(n)>0$. Suppose its least source is $m<n$.
Let $E$ and $E'$ count even inputs on the two respective paths.
Their shortcut lengths are $k+2E$ and $k+2E'$. Write

$$
 n-m=2^t d,\qquad d\text{ odd},\qquad \kappa=\log_2 3 .
$$

Then $t$ is exactly the number of common initial shortcut bits.

**Theorem.** If the smaller source needs at least as many steps,
$E'\ge E$, then

$$
 (4/3)^E>3\cdot 2^t d. \tag{1}
$$

In particular the **original** shortcut length satisfies

$$
 k+2E> k+\frac{2(t+\log_2(3d))}{2-\kappa}.
$$

The coefficient of $t$ is about $4.819$. If the smaller source
takes strictly more steps, we also have $(4/3)^E>(9n+5)/12$.
For a shorter competing path put $R=(3/4)^{E-E'}$. Then

$$
 9\cdot2^t d < (1-R)(9n-1)+3(4/3)^{E'}. \tag{2}
$$

In particular, a shorter path can give a saving from the change
of slope. Applying the bound for equal clocks to all meetings
would miss this case.

## Lifting an actual substitution

Put $X=9n-1$ and $X'=9m-1$. An initial parity word of length $t$
fixes a single class modulo $2^t$. Indeed two inputs differing by
$2^t$ times an odd integer follow the same $t$ bits and then their
values differ by an odd number. Both paths here end at the first
hit of the same balance, so neither could stop strictly inside
their common prefix. If both stopped there their endpoints would
be distinct by the positive slope. Thus their first discrepancy
is exactly at time $t$.

More generally take any prefix $U$ from $X$ of length $t$ with
$h$ odd inputs, reaching $y$. An earlier section source following
this prefix can be substituted at $y'$ precisely when

$$
 y-y'=9\cdot3^h d,\qquad
 1\le d\le\left\lfloor\frac{n-1}{2^t}\right\rfloor ,
 \qquad m=n-2^t d. \tag{3}
$$

Here $d$ may be even if the common prefix is longer. This follows
by the affine prefix map and uniqueness of the binary class.
The upper bound on $d$ is essential. A ternary congruence alone
can certify an inverse into nonpositive integers. In particular
no substitution preserving this prefix can start at time
$t\ge\lceil\log_2 n\rceil$, regardless of how much of the future
it changes.

For a proposed replacement word ending at a positive section value,
test its inverse there for integrality and (3). This enforces
the actual parities. Applying the wrong first parity would create
a denominator two which all remaining shortcut affine steps would
increase. For a test of $P^k$, the substituted path must reach balance
$k$ **first** at the designated endpoint. A path between the indicated
positive section values cannot hit 1 because 1 and 2 form a closed
cycle.

There is an exact unrestricted version for a fixed source with
$P^j(n)>0$ for all $j$. It is least for every $j$ if and only if
there is no smaller positive section source meeting it at equal
balance at **any** two shortcut times. The forward implication
follows by continuing both arms until the common future first reaches
a balance exceeding both previous maxima. That record exists by
the hypothesis on $n$. The converse follows by taking an equal
record as the meeting. Thus one can test all first discrepancies
using the finite list (3) with odd $d$ and $t<\lceil\log_2 n\rceil$.
The lengths after those discrepancies remain unbounded.

## The sharp affine estimate in the strip

For a word $W$ of length $l$ with $H$ ones, write

$$
 T_W(X)=\frac{3^H}{2^l}(X+D(W)),\qquad
 D(W)=\frac13\sum_{i=0}^{H-1}\frac{2^{i+e_i}}{3^i},
$$

where $e_i$ is the number of even inputs before odd input number
$i+1$. For any word of balance $k\ge0$ with $E$ zeros staying at
balance at least $-1$, we have $e_i\le\min(E,i+1)$.
All these bounds are attained together by $(01)^E1^k$. Hence

$$
 D(W)\le B(k,E):=\big(3-(2/3)^k\big)(4/3)^E-2. \tag{4}
$$

Indeed each 01 adds $2/3$ times the current inverse multiplier
and multiplies that multiplier by $4/3$. The final ones add
$(4/3)^E(1-(2/3)^k)$. This is the exact maximum under the strip
and count constraints. For $k>0$ the maximizing word first
hits $k$ at its end, and is realized by arbitrarily large section
starts, since 9 is odd. Sharpness here concerns the offset bound.
We make no assertion of simultaneous sharpness for two merging arms.

For the actual two words put $D=D(W)$, $D'=D(W')$ and now allow
$R=(4/3)^{E'-E}$ in both directions. Equality of endpoints means

$$
 X'+D'=R(X+D).
$$

Only the least source needs the strip bound. Divide (4) on that
arm by $R$ and rearrange to obtain

$$
 B(k,E)\ \ge\ 9(n-m)+D+(1-1/R)(X'-2). \tag{5}
$$

For $R\ge1$, use $X'\ge8$ and $D>0$ to get (1).
For $R\ge4/3$ the right hand side exceeds
$9(n-m)+(9m-3)/4\ge(9n-3)/4$, giving the additional bound.
For $R<1$, instead use the identity

$$
 9(n-m)=(1-R)X+D'-RD
$$

and $D'\le B(k,E')<3(4/3)^{E'}$ to obtain (2).

There is also a strip-free test for equal clocks. If the differing
suffixes have $j$ ones and $e$ zeros each, their $D$ values differ
by $9\cdot3^h d$ by (3). Both lie between $1-(2/3)^j$ and
$2^e(1-(2/3)^j)$ by putting all zeros last or first. Thus

$$
 9\cdot3^h d\le(2^e-1)(1-(2/3)^j)<2^e .
$$

This test applies even to a smaller source whose minimality is unknown.

## Checks

At $k=9$ the sources 1003 and 1000 first reach the same record
at level nine, with output 22 and length 61 on both arms.
At $k=1$ the source 21 takes five steps to output 18, whereas
12 takes one. Run [check_competition.py](check_competition.py)
with `python3 -B check_competition.py`. It compares every positive
collision against the least source for $1\le n\le4096$ and
$1\le k\le10$. There are 15,360 shorter comparisons, two ties
and no longer ones in this sample. The estimates allow competitors
not seen in a finite sample.
