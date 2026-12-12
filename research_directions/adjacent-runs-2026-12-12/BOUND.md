# A sharp merger bound using the entire first odd run

Write $T$ for the shortcut map and $S=20+27\mathbb N$ with zero
allowed as an index. Let $o_t(u)$ count the odd inputs before time
$t$, and put $r=v_2(u+1)$, so the first $r$ inputs are odd and the
next is even.

**Theorem.** Every positive $u$ prime to 3 admits a positive
$y\in S$ with

$$
 T^t u=T^d y,\qquad 3y\le128u+28,\qquad
 t\le\max(5,r+2),\qquad o_d(y)-o_t(u)\le4 .
$$

One can use either $t\le5,d\le11$ or $t=r+2,d=r+4$.
The constants $128/3$ and $28/3$ in the affine bound for $y$ are
optimal in that order. More precisely, for **every fixed bound**
$N\ge0$ on the incoming odd excess $o_d(y)-o_t(u)$, arbitrarily
large $u$ with arbitrarily large $r$ force $3y\ge128u+28$ for
**every** merger by $r+2$ with that excess bound. There is no
separate restriction on $d$.

This improves the [finite-word bound](../sparse-descent-2026-12-12/inverse/README.md)
$48u+26$ by allowing a variable clock. The optimality assertion
keeps the initial run and the stated restrictions on the comparison.
For instance, unrestricted mergers for any converging $u$ could
always use $y=20$.

## Upper bound

Use the [earlier table](../sparse-descent-2026-12-12/inverse/check.py)
over residues modulo 2187 and the first five parities. Its
witnesses have $t\le5,d\le11,o_d(y)\le4$. With $D=81\cdot32$
the table gives $y=(au+b)/D$. At each positive ternary representative
$s$ the [checker](check_bound.py) tests

$$
 3a\le128D,\qquad 3(as+b)\le(128s+28)D.
$$

These suffice since $u\ge s$. Of 46,656 cells only two fail,
both with $u\equiv1504\pmod{2187}$ and the first four inputs odd.

Here $u\equiv19\pmod{27}$ and $u+1=2^r w$ with $r\ge4$ and
$w$ odd. The exits from the exact odd runs of $(u-1)/2,u,2u+1$
are respectively

$$
 Z_-=3^{r-1}w-1,\qquad Z=3^r w-1,\qquad Z_+=3^{r+1}w-1.
$$

They are all even. For $A=3B+2$ with $B$ even, $4\mid A$ implies
$T^2 A=T^2 B$, by writing $B=4k+2$. If $4\mid Z$, use this with
$Z,Z_-$. Otherwise $4\mid Z_+$ and we use $Z_+,Z$. This is the
adjacent-run merger of [Hercher, Lemma 9](https://arxiv.org/pdf/2201.00406v3).

The two cases have respective witnesses $y_-=4u-2$ and
$y_+=12u+8$. Both belong to $S$ and obey the claimed size bound.
Direct substitution gives

$$
 T^4 y_-=T((u-1)/2)=(3u-1)/4,\qquad
 T^2 y_+=T(2u+1)=3u+2.
$$

The remaining odd counts up to $Z_-,Z_+$ are $r-2,r$ respectively.
Adding the two exit steps gives $d=r+4$ in either case, and the
incoming odd counts through the merger are both $r$. This proves
the upper bound.

## A simultaneous obstruction on two initial odd runs

Write $G=128/3$, $B=28/3$ and $a=44287$. Suppose $u\ge a$,
$u\equiv a\pmod{3^{N+3}}$ and put

$$
 v_h=2^h(u+1)-1,\qquad h\in\{0,1\}.
$$

**Claim.** If the first $t$ steps from $v_h$ are odd,
$T^t v_h=T^d y$, $y\in S$, and $q=o_d(y)\le t+N$, then
$y\ge Gu+B$.

Reverse the path from the common value by $E(z)=2z$ and
$O(z)=(2z-1)/3$. Up to and including the $t$-th odd inversion,
at a position reached after $j\le t$ odd inversions and $e$
doublings, the current value is

$$
 2^{e+h}(3/2)^{t-j}(u+1)-c .
$$

Here $c$ starts at 1. The two updates are $2c$ and $(2c+1)/3$.
The leading term is integral because $2^t\mid v_h+1$, so $c$
stays integral and $1\le c\le2^e$. For each $e$ a finite superset
of the possible $c$ is obtained by doubling the preceding set and
closing under the integral odd update. The latter decreases every
$c>1$ where it applies. At $e=0$ use $\{1\}$.

If $q<t$, set $k=t-q$ and $\rho=2^{e+h}(3/2)^k$ at the end.
Then $y=\rho(u+1)-c\ge\rho u$. Either $e\ge6$ or $k\ge10$
already gives $(\rho-G)a>B$. For smaller $e,k$, the checker
verifies this same strict inequality when $\rho>G$. Otherwise
it tests $\rho(a+1)-c\equiv20\pmod{27}$ using the inverse of 2.
No candidate passes.

If $q\ge t$, split the inverse word immediately after the $t$-th
odd inversion, or before any step for $t=0$. At the split,
replacing $u$ by $a$ gives the integer

$$
 V=2^{e+h}(a+1)-c\ge2^e a.
$$

Let $Y$ be the result of applying the remaining inverse letters
to $V$. The exact change is

$$
 y-Y=\rho(u-a),\qquad \rho=2^{h+d-t}/3^{q-t}.
$$

Thus $Y$ is integral and congruent to 20 modulo 27. All
intermediate inverse steps from $V$ must be integral, since a
factor of three in a reduced denominator could never be removed.
The steps preserve positivity, so $Y$ is a positive member of $S$
whose trajectory visits $V$. Also $Y<\rho(a+1)$ since $c>0$ and
the remaining offsets are nonpositive. If $Y\ge G(a+1)$ then
$\rho>G$ and $Y>Ga+B$, proving the claim in this case.

For $Y<G(a+1)$ the checker follows every candidate to 1. The peak
is $12\,324\,038\,948<2^{19}a$, so only $e\le18$ can occur.
Neither point of the cycle at 1 can equal $V$. The complete list
of hits is

| $h$ | $e$ | $c$ | $Y$ | Steps from $Y$ to $V$ | Odd inputs on that path |
|---:|---:|---:|---:|---:|---:|
| 0 | 2 | 3 | 1889588 | 5 | 1 |
| 0 | 3 | 6 | 1889588 | 4 | 1 |
| 0 | 4 | 12 | 1889588 | 3 | 1 |

In each row $Y=Ga+B$ and $\rho=G$, since a remaining path of
length $i$ with $j$ odd inputs has $\rho=2^{h+e+i}/3^j$.
This finishes the claim.

## Through the two exit steps

Take any $r\ge11$. Choose $u=2^r w-1$ in the anchor progression
with $3^r w\equiv3\pmod4$. There are arbitrarily large choices
by the Chinese remainder theorem, since the congruences on $w$
have coprime moduli. The claim covers every time through $r$
on the source arm. Write $Z=3^r w-1$, $Z_+=3Z+2$ and

$$
 Q=T^2 Z=Z_+/4=(3^{r+1}w-1)/4.
$$

The intermediate point $Z/2$ has residue 13 modulo 27, so it
cannot itself be $y$. Its only inverse step is doubling, since
$13\equiv1\pmod3$. Any merger there therefore gives one at $Z$
with unchanged odd excess.

At $Q$, taking $d=0$ gives $y=Q>Gu+B$ since $r\ge11$. The only
predecessors of $Q$ are $Z/2$ and $Z_+/2$, both 13 modulo 27.
Thus $d=1$ is impossible, and the next inverse step is forced
to be a doubling. We arrive either at $Z$ with one odd inversion
used or at $Z_+$ with none. The source has used $r+1$ odd steps
through $Q$. The reduced comparisons have exactly the same odd
excess, since $Z$ and $Z_+$ end runs of lengths $r$ and $r+1$
from $v_0$ and $v_1$. The simultaneous claim proves the lower
bound for both.

Run `python3 -B check_bound.py` here for the finite parts. The
checks use integer and rational arithmetic.

## Any fixed extra time after the exit

The lower bound also survives any fixed $H\ge0$ further source steps.
Keep the incoming excess bound $N$ fixed. Choose $r\ge11$ so large
that

$$
 (3^{H+1}+2^{H+2})3^{N+10}(2/3)^{r-11}<1.
$$

In addition to the anchor congruence choose
$3^{r+1}w\equiv-3\pmod{2^{H+2}}$. This is again compatible by CRT,
forces the same exit and makes the next $H$ inputs from $Q$ odd.

Suppose some $y\le Gu+B$ merges by time $r+2+H$. Extend the meeting
to that time along both trajectories, preserving odd excess. Write
$q,e$ for the incoming odd and even counts. Then
$q\le r+H+1+N$. The common endpoint is

$$
 W=T^H Q=\frac{3^{r+H+1}w+3^{H+1}-2^{H+2}}{2^{H+2}}.
$$

In reverse, $O(z)+1=(2/3)(z+1)$ and
$E(z)+1\ge(3/2)(z+1)$ for $z\ge1$. Thus

$$
 G>\frac{y+1}{u+1}\ge\frac34(3/2)^{r+H+e-q}.
$$

Since $(3/4)(3/2)^{10}>G$, we get $e\le N+10$ and
$q\ge r+H-9\ge H+2$.

Reverse the first $H+2$ steps from $W$, using $j$ odd inversions.
The value is $3^{r+H+1-j}w+c$ with $c$ integral. The offset $c$ is
the image of $C=(3^{H+1}-2^{H+2})/2^{H+2}$ under those affine
inverse letters. Its shifted value starts at $C+1$ and is updated
by $s\mapsto2s-1$ or $s\mapsto2s/3$. Consequently
$|c+1|\le 3^{H+1}+2^{H+2}$.

At least $r-11$ odd inversions remain. Through that many, the
coefficient of $w$ stays integral, since the exponent of 3 is
initially at least $r-1$. Thus each subsequent offset is integral
too. If $c+1\ne0$, both updates preserve nonzero integer values
along this path. The first increases absolute value by a factor
at most 3, and the second multiplies it by $2/3$. At the indicated
cut the absolute value is strictly below one by the choice of $r$,
a contradiction.

Hence $c=-1$. Following the same $H+2$ affine letters forwards from
$-1$ must give $C$. For the shifted value after $i$ steps, take
numerator $n_i$ over $2^i$. Then $n_0=0$, with updates
$n_{i+1}=n_i+2^i$ for even and $n_{i+1}=3n_i$ for odd. We need
$n_{H+2}=3^{H+1}$, the maximum possible. Indeed $n_1\le1$,
$n_2\le3$, and $3^{i-1}+2^i<3^i$ for $i\ge2$. Equality forces
the first step even, either second step, and all later steps odd.
On the actual path these two suffixes start at $Z$ or $Z_+$.
The simultaneous obstruction applies with the same odd excess.
Thus $y\ge Gu+B$ as claimed.

## Sharpness with unrestricted incoming time through the exact exit

One can even drop the bound on incoming odd excess in the optimality
statement using David Barina’s published verification of convergence
[below $2^{71}$](https://doi.org/10.1007/s11227-025-07337-0).
We use that result as an external input. Put $M=2^{71}$, which
itself also reaches 1, and choose a positive integer $N$ larger
than the maximum shortcut time to reach 1 over $[1,M]$. Only its
finiteness matters. Fix any $r\ge11$. In the progression above with
$u\equiv a\pmod{3^{N+3}}$, $u=2^r w-1$ and $3^r w\equiv3\pmod4$,
the relative natural density admitting any merger with $y<Gu+B$
by $r+2$, **with no restriction on $d$**, is less than
$8\cdot10^{-10}$.

Extend any meeting to $Q$ and use the two forced steps above. It
suffices to consider $h=0,1$ with $t=r+h$ and endpoint
$T^t v_h$. By the simultaneous claim a successful inverse path
uses more than $t+N$ odd inversions. Cut immediately after that
many. If its length is $t+e$, then $e\ge N$ and the slope in $u$
is $R_e=2^{e+h}/3^N$.

At $u=a$ the cut value $v$ is an odd unit modulo 3 in the sense
that it is odd and prime to 3. Indeed the change in the cut value
is $R_e(u-a)$, divisible by 54, and an actual cut ends with an odd
inversion on a path from $S$. The argument for the simultaneous
claim, applied just to the cut, gives $0<v<R_e(a+1)$. In particular
one has a genuine forward path from $v$ to the earlier split
$V\ge a$, using $N$ odd inputs. This is impossible for $v\le M$,
since it would have already entered the trivial cycle. Hence

$$
 R_e>M/(a+1).
$$

We give the density details because the union involves unbounded
clocks. For a fixed $h$, the [late-endpoint estimate](../survivor-constraints-2026-12-12/LATE.md)
allows us to upper bound the relative natural density by the
relative ternary measure of the inverse words of slope at most $G$.
Here is the small change for our size threshold. On a dyadic block
$D\le u<2D$ every possible source has $y<88D$. Lemma 2 there
applies with block size $64D$, since the endpoint is an injective
affine function of $u$ with fixed slope. Thus clocks
$d\ge L=\lfloor\log_2(64D)/4\rfloor$ contribute $o(D)$.
A shorter word with $q$ odd inversions gives
$y=\rho(u+1)-C$ with $\rho=2^{d+h-t}3^{t-q}$ and
$0<C\le2^{d+1}$ by the inverse affine formula. If $\rho>G$ then
$\rho-G\ge1/(3\cdot2^t3^q)$, so $y<Gu+B$ implies
$u=O_t(6^d)$, impossible on large blocks. At equality of slopes,
keep exactly the intercepts below $B$. The terminal conditions of
these words are ternary congruences on the free progression parameter.
Their union is a disjoint union after discarding contained cylinders.
There are fewer than $2^L$ words, so counting even on a partial block
costs $o(D)$ in rounding. Conversely each finite union of successful
cylinders works for all sufficiently large lifts. Taking increasing
finite unions proves the density assertion for this test, including
the union over the two $h$.

At fixed $h,e,v$ all paths reaching the cut give the same value
$v+R_e(u-a)$. Its step on our progression is 27 times a power of
two. The [inverse weights](../sparse-descent-2026-12-12/inverse/README.md)
$f_i=W_i/W_{20}$ therefore bound the relative ternary measure of
all successful continuations by $f_{v\bmod27}(G/R_e)^2$.
Indeed a cylinder of relative mass $p$, residue $i$, and slope
$\rho$ has weight $pf_i(G/\rho)^2$. The identities
$4f_i=f_{2i}+3\sum_{3j+1\equiv2i}f_j$ modulo 27 conserve total
weight under inverse branching. A terminal $S$ node of slope at
most $G$ has weight at least its mass. Stop at the first such
node and pass from finite trees to their union.

For a given residue there are at most $(a+1)R_e/54+1$ odd
candidates. Sum the two geometric tails over $e$ and then both
values of $h$. With $I=(a+1)/M$ the resulting bound is

$$
 2G^2\frac{22906492245}{3225220096}
 \left(\frac{(a+1)I}{27}+\frac{4I^2}{3}\right)
 <8\cdot10^{-10},
$$

where the fraction is $\sum_i f_i$. The fixed large precision of
the progression depends on the verification range. No such
external input is required for the bound with fixed odd excess.
