# A computable peak in a growing window

[Guide](../guide/wide_peaks.md) · [Chapter 15](../lean/book/Chapter15.html) ·
[Near multiples](../lean/Collatz/FewFalls.lean) ·
[Two runs](../lean/Collatz/TwoLongRuns.lean) · [Construction](../lean/Collatz/WidePeaks.lean)

The [fixed-window count](isolated_peaks.md) puts many isolated
heights near $3^{9t/10}$ at time $t$. Here the window grows,
the height is within a constant factor of the maximum, and
we give a specific start. The two results concern different
scales and different starting sets. All times below use the
shortcut map, including any steps after first reaching one.

## One start near two fixed-time maxima

Let $M(k,t)$ be the maximum of $T^t$ over the $k$-bit starts
$2^{k-1}\le x<2^k$. Define
$$
 S(F,m)=(2^{F+1}-1)(m+1).
$$

**Theorem.** For nonnegative integers $m,g$, set $F=g+2$.
For every integer
$$
    k\ge S(F,m)+S(F,2F)+2
$$
we can compute a start $x$ with the following properties.

* Every integer in $[x-2^m,x+2^m]$ has $k$ bits.
* At **both** times $t=k-1,k$, for every other start
  $y$ in this window, $T^t(x)>3^g T^t(y)$.
* The center satisfies
  $6T^{k-1}(x)\ge M(k,k-1)+1$ and
  $18T^k(x)\ge M(k,k)+1$.

In particular $k\ge15m+122$ suffices for a factor of three.
For $k\ge64\cdot4^g$ one can take $m=2^g$. For example,
at every bit length from 65,536 onward this supplies a factor
of 243 to distance $2^{32}$ on both sides. These are sufficient
conditions. No optimality of the threshold is asserted.

In [WidePeaks](../lean/Collatz/WidePeaks.lean) the function
`Neighbors.center` and theorems `wide_peak`, `times_three` and
`growing_peak` cover these statements. The comparisons use
`Neighbors.standsOut`, with the leftmost start set to $x-2^m$.

## A near multiple with few falls

Write $Z=x+1$. A rise is a step from an odd input and takes
$Z$ to $3Z/2$. A fall is a step from an even input and takes
$Z$ to $(Z+1)/2$.

**Lemma.** Let $Q$ be an odd positive integer, $A$ a nonnegative
integer, and assume
$$
 Q\le 2^m,\qquad |Q(x+1)-2^n A|\le 2^m.
$$
If $n\ge S(F,m)$ steps from $x$ contain at most $F$ falls,
then writing $h$ for the rise count gives
$$
   Q(T^n(x)+1)=3^h A,\qquad Q(x+1)\le2^n A.
$$

**Proof.** Induct on $F$. With no falls, both sides of the
initial comparison are multiples of $2^n$ and differ by
less than $2^n$. Thus they agree and the formula follows.

Otherwise let the first fall follow $r<n$ rises. Write
$x+1=2^r w$ with $w$ odd. Divide the initial difference
by $2^r$. The first quotient is odd and the second even,
so the difference was nonzero and $r\le m$. Put $b=n-r-1$.
After the first fall the shifted value is $Z'=(3^r w+1)/2$.
Use $A'=3^r A$. We have
$$
 |QZ'-2^b A'|\le
 \tfrac12\big(3^r 2^{m-r}+Q\big)\le2^{2m+1}.
$$
Here $3^r\le4^r$ and $r\le m$. The recursion
$S(F,m)=m+1+S(F-1,2m+1)$ gives the required length for
the remaining $b$ steps. The induction hypothesis gives the
endpoint equation, with $r$ rises restored by the factor $3^r$.
The shifted lower bound
$2^n(T^n(x)+1)\ge3^h(x+1)$ now gives the asserted side.
See [`few_exact` and `few_side`](../lean/Collatz/FewFalls.lean).

## A single fall separates the two climbs

**Theorem.** Suppose the initial word of $x$ begins
$1^a0\,1^b$ with $a\ge S(F,m)$ and $b\ge S(F,2F)$.
Every $y\ne x$ within $2^m$ of $x$ has **more than $F$
falls** by time $a+1+b$.

**Proof.** Write $x+1=2^a w$ with $w$ odd. Suppose $y$
has at most $F$ falls in the full segment. Apply the lemma
to its first $a$ steps with $Q=1$, $A=w$. If $f$ denotes
its fall count in that part, we obtain
$$
 T^a(x)+1=3^a w,\qquad T^a(y)+1=3^{a-f}w .
$$
If $f=0$, both initial shifted starts are multiples of $2^a$
within distance $2^m<2^a$, contradicting $y\ne x$.

Both shifted values are odd, so both now fall. Write
$U=T^{a+1}(x)+1$, $V=T^{a+1}(y)+1$, $Q=3^f$. Then
$$
 2^b\mid U,\qquad QV-U=(Q-1)/2>0.
$$
Also $Q\le 2^{2F}$. Apply the lemma to the last $b$ steps
from $T^{a+1}(y)$ with $A=U/2^b$ and error exponent $2F$.
It says $QV\le U$, a contradiction.
See [`rival_falls`](../lean/Collatz/TwoLongRuns.lean).

## Any continuation that keeps its fall budget

**Corollary.** Set $F=d+g$. Let $t\ge a+1+b$ and suppose
$x$ has used at most $d$ falls at time $t$. If $x\ge2^{F+1}$,
then each such rival satisfies
$$
  3^g(T^t(y)+1)\le T^t(x).
$$

Indeed $x\ge 2^m$ follows from $a>m$, so
$y+2^{F+1}\le3x$. The [envelope](../lean/Collatz/OneFall.lean)
with at least $F+1$ falls gives
$$
 2^t(T^t(y)+1)\le3^{t-F-1}(y+2^{F+1}).
$$
Multiply by $3^g$ and use $3^{t-d}x\le2^t T^t(x)$.
This gives `fall_gap` and `towers` in
[TwoLongRuns](../lean/Collatz/TwoLongRuns.lean).

**Uniqueness.** In the two-climb theorem take $F=d$,
$m\ge d$ and $t\ge a+1+b$. If $x$ has at most $d$ falls,
its height and fall count at time $t$ identify it among **all**
natural starts. Indeed if two rows with $h$ rises and $e$ falls
agree, the bounds
$$
 3^h x\le 2^t T^t(x),\qquad
 2^t(T^t(x)+1)\le3^h(x+2^e)
$$
on each row put the starts within $2^e\le 2^m$ of each other.
Apply the two-climb theorem. This is `one_count_one_height`.
Inside the $(t+1)$-bit band the [budget test](../lean/Collatz/WordGrowth.lean)
also recovers any fall count $e<t$ from the height
(`upper_band_same`).

## Computing the start

Set $a=S(F,m)$, $b=k-a-2$, $n=k-1$. The least nonnegative
residue $v$ satisfying
$$
 3^a v\equiv -1\pmod {2^{b+1}}
$$
is odd. Put $w=v+2^{b+1}$ and $x=2^a w-1$. The odd
factor $w$ puts the fall immediately after $a$ rises.
The congruence supplies the next $b$ rises. The added
$2^{b+1}$ lifts the source by $2^{k-1}$ to the $k$-bit
band without changing these first $n$ parities. Since
$x+1$ is an odd multiple of $2^a$ between two multiples
of $2^{a+1}$, the whole window fits.

The start has one fall at time $n$ and at most two at
time $k$. Apply the continuation estimate twice with
$d=2$. Here $n>2F$ ensures $x\ge2^{F+1}$. The lower
bound at time $n$ is $3^{n-1}$ by the budget test. A single
step loses at most a factor of two. Now use
$M(k,n)+1=2\cdot3^n$ and $M(k,k)+1=3^k$.
This proves the theorem. The case $g=1$ is substitution.
For growing $g$, put $m=2^g$ and use $2g+6\le6\cdot2^g$
in the length bound (`enough_time`).

## Comparison with earlier results

The one-fall congruence and the height envelope were already
available in [Chapter 3](../lean/Collatz/OneFall.lean).
The growth estimate in time is sharp at $2^k-1$. Its immediate
predecessor already shows why a single climb cannot yield
unbounded separation. At time $k$ their shifted heights are
$3^k$ and $3^{k-1}$ (`top_pair`).

The run arithmetic is familiar from [Bařina](https://doi.org/10.1007/s11227-025-07337-0).
[Alick](https://github.com/justinalick/collatz-m-cycles-101-lean/tree/d18959450f9acb5c0fa8c54310bc799a636d7db4)
and [Marshall](https://doi.org/10.5281/zenodo.24425005) also
use consecutive runs, for bounds on local minima in cycles.
Here a small spatial displacement must satisfy two incompatible
constraints on its **own** fall count. This gives simultaneous
comparisons across starting numbers at two fixed times.
Compare [maximum excursions](https://arxiv.org/abs/0910.1944),
where the time can vary. We make no general priority claim.

**Open question** For a threshold close to $M(k,t)$, how
many different heights can have witnesses with such growing
windows? A single center does not estimate this proportion.
