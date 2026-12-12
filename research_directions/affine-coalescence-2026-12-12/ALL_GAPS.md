# An obstruction simultaneous in all smaller Mersenne exponents

[Theorem B](README.md) gives a density-one result for gap one.
It is natural to ask if choosing a different gap on each failure
gives a uniform bound. Here we prove the contrary for early clocks.
This result concerns Mersenne comparison sources. It leaves
arbitrary smaller positive sources available.

## Theorem L

Write $N_L=2^L-1$. Consider the designated branch
$r=4+2^{54}j$, $L=2\cdot3^r+1$, $j\ge0$.
For **every** integer $n\ge0$ there is a computable class of $j$
modulo $2^n$ on which no $1\le g<L$ gives
$$
 T^{L+i}N_L=T^{L-g+u}N_{L-g},\qquad
 0\le i\le59+n,\qquad 0\le u\le\lfloor L/2\rfloor. \tag{1}
$$
The two post-ascent clocks may differ. The entire first assertion
is elementary, with a finite table. It holds also for $i$ arbitrarily
larger than $L/2$ within its specified range.

There is a second, asymptotic version. Fix
$0<\epsilon<1/\log_2(3/2)$. For all sufficiently large $L$ on these
classes there is **no** meeting anywhere from time zero through
$L+59+n$ on the source and through
$L-g+\lfloor(1/\log_2(3/2)-\epsilon)L\rfloor$ on the comparison.
The threshold is independent of $n,g$ and uses the Subspace Theorem.

## 1. The actual exceptional parameters

Set $Z=T^{59}(3^L-1)$ as in
[the aligned ascents](../survivor-constraints-2026-12-12/GAPS.md).
We use $Z\equiv-1\bmod 2^n$. This is one full class of $j$
because $v_2(Z_j-Z_{j'})=v_2(j-j')$, as proved there. In particular
the next $n$ letters really are odd. Starting with $j=0$ modulo 1,
at each precision retain the unique lift that passes the next bit
test. For instance, $n=18$ gives $j\equiv225921\bmod 262144$.
This constructs arbitrarily long delays on positive integers.
An infinite choice of compatible lifts is not asserted to be a
nonnegative ordinary integer.

## 2. No synchronized identity

For a tail of $t$ steps from $a-1$, write the value as
$(3^k a+C)/2^t$. Start with $C=-1$. At step index $i$ an odd input
sends $C$ to $3C+2^i$, and an even input leaves it unchanged.
For $a=3^L$ at $t=59$ we have
$$
 k=19,\qquad C=1017098322077811559 .
$$
The comparison uses $a/3^g$ and gives parameters $l,F$ at the same
depth. A synchronized identity requires equality of the leading
powers as well as the constants. An identity before 59 persists to
59 by appending the common continuation. An identity at $59+t$,
$0\le t\le n$, requires
$$
 d=l-g-19\ge0
$$
since all $t$ new source inputs are odd. Thus $g\le40$, even though
the gap was unrestricted. At depth 59 the comparison value is
$3^d(Z+1)-m$ with
$$
 m=\big(3^d(2^{59}+C)-F\big)/2^{59}.
$$
It is integral. Since $3^L\equiv3^{163}\bmod2^{59}$, one finite
[calculation](check_mersenne.py) gives the entire list for $d\ge0$.

| Gaps | $d$ | $m$ |
|---|---:|---:|
| 1, 2 | 8 | 18134 |
| 3, 4, 5, 6 | 8 | 18118 |
| 7, 8 | 1 | 8 |
| 9, 10 | 0 | -1 |

For the next $t$ steps the parities agree respectively with those
from $-1$ and $-m$, by the choice of $Z$. Equality of leading
powers requires exactly $d$ even steps on the comparison path in
those $t$ steps. Equality of the affine maps then requires
$T^t(-m)=-1$. This is impossible. For $m\le0$ the path is
nonnegative, and for $m>2^d$ the magnitude stays above 1 after
at most $d$ halvings, since odd steps on negative integers do not
reduce the magnitude. This argument uses signed integers to check
the intercept and actual positive integers for the trajectories.

## 3. Why allowing unequal clocks does not help in (1)

During the source tail through $59+n$ the value is at least
$(3^L-1)/2^{59}$, since the last $n$ steps increase. During the
comparison tail through $u\le L/2$ the value is at most
$(3/2)^u3^{L-g}$. If $i>59+L/2$, the source exceeds this upper bound
when $(3/2)^{i-59-u}$ is large enough. For a sharper argument use
the fact that at time $59+t$ the source equals
$$
 (3/2)^t\,(3^{L+19}+C+2^{59})/2^{59}-1 .
$$
For $t>u$ equality would imply
$3^{19+g}(3/2)^{t-u}<2^{59}$, by comparing the two values plus one.
Consequently $i\le u+59+48$ since
$3^{20}(3/2)^{48}>2^{59}$.

The following direct divisibility argument avoids losses in that
preliminary bound. For a possible equality with $i,u$ let
$s=\max(i,u)$ and let $a,b$ be the two odd counts. Write the two
offsets as $C_i,F_u$. Clearing denominators gives
$$
 2^{s-i}3^{L+a}-2^{s-u}3^{L-g+b}
       =2^{s-u}F_u-2^{s-i}C_i. \tag{2}
$$
We have $|C_i|\le3^i$, $|F_u|\le3^u$ by the geometric bound for
the ordinary nonnegative affine numerator and the initial minus
one. If $i\le L/2$, then $s\le L/2$. Both powers of three have
exponent at least $s+1$. Indeed the source is at least
$(3^L-1)/2^s>2\cdot3^s$ for $L\ge163$, whereas a comparison
exponent at most $s$ would give a value at most $2\cdot3^s$.
Thus the left side is divisible by $3^{s+1}$ and the right has
absolute value at most $2\cdot3^s$, forcing zero.

For $i>L/2$ use the actual lower bound
$(3/2)^{i-59}(3^L-1)/2^{59}$ for the source. Put $s=i$. If
$L-g+b\le i$, then the comparison is at most $2\cdot3^i/2^u$.
Equality would require
$$
 3^L-1\le 2\cdot 3^{59}\,2^{i-u}.
$$
This is impossible for $L\ge163$ by $i-u\le107$.
The other exponent $L+a\ge L+i-59>i$ as well. Thus (2) again
forces zero. Unique prime factorization now gives $i=u$ and
$a=b-g$. The offsets must match too. This is exactly the identity
excluded in Section 2, proving (1).

## 4. The longer window, including both ascents

For the asymptotic statement allow signed post-ascent indices
$-L\le i$ and $-(L-g)\le u$. The value at a negative source
index $i$ is $2^{-i}3^{L+i}-1$, and likewise on the comparison.
Throughout the specified source interval the value is at least
$2^L-1$ for $L\ge163$. If the comparison has ended before completing
its ascent it is still large at a meeting. Otherwise the last
$u$ steps can grow the value plus one by at most $(3/2)^u$,
so every comparison value after its ascent up to the meeting
is exponentially large in $L$, with exponent bounded below in
terms of $\epsilon$. Also $i=O_\epsilon(L)$ at any meeting by
the same growth comparison as in Section 3 (a pre-ascent comparison
is at most $3^L$).

On each arm the common value is therefore a power product
$2^{-i}3^{L+a}$ or $2^{-u}3^{L-g+b}$ times $1+O(2^{-cL})$ for
some $c>0$. At a negative index use $a=i$ or $b=u$ and the
exact ascent formula. At a nonnegative index use the product
bound of [Theorem K](POINTWISE.md). The two power products must
be equal by the same dimension-two Subspace Theorem argument,
after clearing powers of two. Thus $i=u$ and $a=b-g$.
If the indices are negative this would force $g=0$. Otherwise
Section 2 rules it out. $\square$

## Sharpness for the adjacent exponent

In Theorem B the order $1/\sqrt{\log M}$ of the relative number
of misses at the logarithmic tail deadline is sharp for the
fixed adjacent comparison on the full $r$ sequence and on the
designated $j$ branch. This concerns allowing **both** tail
clocks up to $\lfloor\log_2 M\rfloor$.

Split $r$ by parity. At depth six the two possible source bases
$3^3,3^7$ give exponent gap 1 and intercepts $-2,-1$ respectively
after sorting. On the $j$ branch at depth 59 the gap is 8 and
the intercept is $-11573$. These states are nonidentical, as
[checked directly](check_mersenne.py). At the stated depth each
subsequence fills exactly one binary input class, with the unused
bits ranging bijectively over each next power of two, by the
valuation calculation of Theorem B. The lower-slope state also
has this property because its slope in those bits is odd.
Hence the lower bound in Theorem A applies to the remaining bits.
Every interval of $M$ indices contains at least one full period
of those bits on each indicated subsequence, accounting for a
fixed positive fraction of the interval. Except for $O(\log M)$
initial terms we have $L\ge 2\lfloor\log_2 M\rfloor$, $L\ge163$.
The first case of (2) then forces every meeting in the window to
be an identity. This proves the matching lower order bound.
