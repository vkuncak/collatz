# Optimal paths beyond the input bits

Does the end of the freely specifiable parity bits force an early
loss? Here are two limits on that approach. Let $L$ be the bit
length of the section index $n$, so the path starts at $9n-1$.
In both constructions every subsequent state through the stated
time exceeds the start. At each prefix **both** the starting value
and the time are minimal among all positive paths to that endpoint
at the same balance. Competitors can start outside the section,
take arbitrary time and overshoot the balance. The floor from
$4n-1$ holds as well by prepending two odd steps.

1. Infinitely many powers of two $n$ have this property through
   at least $4L/3+\Omega(\log L)$ steps.
2. Any specified nonempty binary word occurs **strictly after**
   the first $L$ steps on such a protected segment for infinitely
   many indices of the form $5\cdot2^A$. These indices have two
   ones in binary. The endpoint can be a first record.

These are separate families. The first rules out the universal
premise of [the horizon test](README.md) with coefficient $4/3$
or less, even rounded up. The second rules out a forbidden
factor independent of its position there. Neither approaches
the large coefficient in the sufficient condition.

## Two simultaneous minima

Use the [padding theorem](../inverse-competition-2026-12-13/PADDING.md).
In the shifted coordinate $X=x+1$, a word $W$ of length $t$,
with $h$ ones and $d$ zeros, acts by
$$
 X\mapsto(3^h X+D_W)/2^t,\qquad
 D_W=\sum_{i:\, W_i=0}2^i3^{\#\text{ones after }i}.
$$
Suppose the path starts with $1^A W$, where $W$ starts with 0,
$A\ge3d$. Every state after time zero is higher than the start.
If $W$ minimizes the number of zeros for its length and numerator,
the padding theorem excludes every smaller start at the same
balance $b=A+h-d$ and endpoint.

It also follows that no faster path can win. If its shifted
start is at least $X$, and it has at most $d-1$ zeros, its shifted
endpoint is at least $X(3/2)^b(3/4)^{d-1}$. The actual endpoint
is at most $X(3/2)^b(3/4)^d(1+1/X)^d$ since every shifted input
is at least $X$. Here $X\ge 2^A\ge 8^d$, so
$(1+1/X)^d\le\exp(1/8)<4/3$. This is a contradiction.
Both minima propagate to every prefix by continuing to the end.

## Selecting an exponent without prescribing the tail

Fix any odd $u\ge1$. After the initial $A$ ones from
$n=2^A u$, the physical input is $x_A=9\cdot3^A u-1$.
Take its actual next $t\ge1$ bits $W$. They start with zero.
Suppose $A\ge3d$. Pick a word $V$ of the same length and
numerator with the fewest zeros, say $d'=d-r$.
Its numerator is odd so $V$ starts with zero too. Set
$$
 B=A-r,\qquad n'=2^B u .
$$
We have $B\ge3d'$ and $h(V)=h(W)+r$. From $x_B$ the formal
$V$ therefore has exactly the same shifted output as $W$ from
$x_A$. Since this is integral, all its bits are correct. A first
wrong bit would introduce a denominator of two, which every
subsequent operation increases. Thus $n'$ has both minima up to
time $B+t$. The two displayed paths have the same **total odd
count**, with balances differing by $r$. Changing the exponent
selects a new example. It is distinct from constructing a rival
at the original balance.

This selection needs at most $O(t^2)$ tail steps given the
starting powers. For $A-d+1\le i\le A$ compute both $T^t(x_i)$
and $i+h(W_i)$, where $W_i$ is the actual tail at $x_i$. Use
the first $i$ matching **both** entries at $A$. Equality of the
second entries cancels the multiplicative terms in the endpoint
identity, so the numerators coincide. Conversely the minimizing
word above yields such a match. For $u=1,A=30,t=10$ this picks
$B=27$, giving 37 steps for a 28-bit index.

For $A=3t$ it always works and $2t+1\le B\le3t$. For every
$1\le m\le t$, varying odd $u<2^m$ gives $2^{m-1}$ distinct
indices below $2^{3t+m}$, protected for at least $t-m$ steps
beyond their own bit lengths. The odd part recovers $u$.

For a sharper infinite family choose $s\ge6$ integral and set
$$
 u=1,\quad A=2^{s-2}-1,\quad
 t=\lfloor A/3\rfloor+\lfloor s/2\rfloor.
$$
Squaring from $3^2\equiv1\bmod8$ gives
$9\cdot3^A\equiv3\bmod2^s$. Hence the first $s$ tail bits
are those of 2, namely alternating 0 and 1. Since $t\ge s$
this forces $d\le\lfloor A/3\rfloor$. Apply the selection lemma.
Now $L=B+1$, $2A/3<B\le A$ and
$$
 B+t-4L/3\ \ge\ \lfloor s/2\rfloor-2.
$$
This proves the first assertion.

## Choosing bits past the bit length

Given $U$ of length $m\ge1$ put
$$
 W=0\,1^{2m+1}U\,1^{m+1},\qquad t=4m+3.
$$
Every nonempty suffix has positive balance. The first zero
contributes 1 to $D_W/3^h$ and the remaining zeros contribute
at most $2(2/3)^{2m+1}(2^m-1)<2$. A word of the same odd
numerator with fewer zeros would start with zero and contribute
at least $3^{h+1}$ from this bit alone. Thus $W$ minimizes zeros.

Its input class $a\bmod2^t$ is unique by the parity coding
bijection, or by solving $3^h(a+1)+D_W\equiv0\bmod2^t$.
The initial 011 gives $a\equiv6\bmod8$. To realize this tail
from $n=5\cdot2^A$, solve
$$
 3^A\equiv(a+1)/45\pmod {2^t}.
$$
The right side is $3\bmod8$. Odd exponents modulo $2^{t-2}$
give exactly those classes once each. Indeed
$v_2(3^{2^j}-1)=j+2$ for $j\ge1$ by successive squaring,
so the order is $2^{t-2}$ and counting suffices.

Take any such lift with $A\ge3(m+1)$. We can choose one with
$A<3(m+1)+2^{4m+1}$. Then $L=A+3$, while $U$ starts at
zero-based position $A+2m+2>L$. Both minima hold through
$A+t$, a first record by the suffix condition. With the bounded
lift we can prescribe at least order $\log L$ consecutive bits.

## Checks and scope

Run [check_beyond.py](check_beyond.py) for 160 comparisons with
exhaustive minimization, 96 direct inverse searches, seven
longer examples and all 510 nonempty prescribed words through
length eight. The large lifts use modular arithmetic.
Compare [the positive copy results](RELATED.md) and the earlier
factor construction with freely chosen input bits. The point
here is control relative to the actual size of a sparse index
while retaining both minima. The two infinite constructions
use written proofs. No publication priority is claimed.

[PowerLift.lean](../../lean/Collatz/PowerLift.lean) verifies the
squaring identity and the existence of a suitable exponent in
**every** interval of length $2^{t-2}$ for each target congruent
to 3 modulo 8 (`Collatz.PowerLift.period` and `exists_pow`).
