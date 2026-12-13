# Many successful lengths from a shared prefix

Use $1$ for an odd step and $0$ for an even step. A word of
length $t$ fixes its starting residue modulo $2^t$. For large
growth we need a representative well below $2^t$. Counting all
the words we like does not by itself address that requirement.

## A finite theorem

Fix $P\ge2$, $L\ge1$. Take **any** set of $N>0$ distinct length-$L$
words $w$ with $e$ falls each. Set
$D=2^L$, $B=2^P$, $Q=DB$, $F=Q/4$. Consider the words

$$
                1^m\,0\,1^{P-1}\,w.
$$

In **every** interval of $F$ consecutive nonnegative $m$, except
for a fraction at most $8B/N$, there are at least $N/(2B)$
distinct $k=m+L+2$ bit starts realizing these words. They have
exactly $e+1$ falls up to time $t=k+P-2$. Consequently

$$
 T^t(x)\ge x\,3^{t-e-1}/2^t
 > x^\kappa\,3^{P-e-3}/2^{P-2},
 \qquad \kappa=\log_2 3.
$$

The finite theorem through the fall count is
[`many_starts`](../../lean-mathlib/CollatzAnalysis/Trials.lean).
The last display uses the ordinary product lower bound and
$x<2^k$. The two exponents can also be kept nonnegative by
clearing denominators. No Subspace Theorem or distribution
hypothesis is used.

## Why can a temporary random shift help?

Use the shifted coordinate $x+1$. Let $R$ be the root in this
coordinate for $0\,1^{P-1}w$ modulo $Q$. All roots are distinct.
The shared part forces $R\equiv-1\bmod B$. Indeed $R-1$ is even
and after halving we want the new shifted value $(R+1)/2$ to
be divisible by $2^{P-1}$.

For $a=3^{-m}\bmod Q$ we want the representative $z=aR\bmod Q$
in $(2D,4D)$. Then $x=2^m z-1$ has $k$ bits and takes $m$ rises
to shifted value $3^m z$. Thus it realizes the word.
[SharedPrefix](../../lean/Collatz/SharedPrefix.lean) also checks
that the $F$ multipliers are distinct, using the order of $3$
modulo powers of two.

First count over **all** odd $a'$ modulo $Q$ and all $b$ modulo $Q$.
Test whether $a'R+b\bmod Q$ lies in the smaller bin $[3D,4D)$.
A single root has probability $1/B$. Two distinct roots have joint
probability at most $1/B^2$.

Here is a direct count for the latter assertion. Write $a'=2i+1$,
$0\le i<Q/2$, and $d=S-R>0$ for the difference of the roots. If
$D\mid d$, two hits would agree modulo $D$ and hence be equal in
the bin, which is impossible. Otherwise write $2d=qr$ with $q$
a power of two and $r$ odd. Then $q\mid D$. For a double hit,
record three integers

1. the first output in the bin,
2. $\lfloor i/(Q/q)\rfloor$,
3. $i\bmod(D/q)$.

This determines the second output modulo $D$ and hence exactly.
The output difference now gives $i$ modulo $Q/q$, since $r$ is
odd. We have recovered $i$, and the first output recovers $b$.
So at most $D(q/2)(D/q)=D^2/2$ of $Q^2/2$ seeds work.

The hit count has mean $N/B$ and variance at most $N/B$ by the
pair bound. At most a fraction $4B/N$ of the seeds have fewer than
$N/(2B)$ hits. [Bucket](../../lean-mathlib/CollatzAnalysis/Bucket.lean)
and [Variance](../../lean-mathlib/CollatzAnalysis/Variance.lean)
give the counting proof using only finite sets and integers.

**Remove the shift.** For each of our multipliers $a$ and each
$b=Dj+c$, $0\le c<D$, choose $a'=a+Dj\bmod Q$. This is odd and

$$
     a'R+b\equiv aR+c\pmod Q.
$$

Every hit in the smaller bin gives an unshifted hit in $(2D,4D)$,
since $c<D$. A bad $a$ therefore costs $Q$ bad seeds, and the
seeds for different $a$ are disjoint. Our $F$ multipliers occupy
half the odd residues, giving the stated $8B/N$.
See [Shift](../../lean-mathlib/CollatzAnalysis/Shift.lean).
This is a deterministic statement even for adversarial suffixes.

## Comparison and scope

The auxiliary calculation is in the tradition of multiply-shift
hashing. See M. Dietzfelbinger, T. Hagerup, J. Katajainen and
M. Penttonen, *A reliable randomized algorithm for the closest-pair
problem*, J. Algorithms 25 (1997), 19–51, and M. Thorup,
[High Speed Hashing for Integers and Strings](https://arxiv.org/abs/1504.06804v9),
§§2.3, 3.1 and 3.3. Strong universality with extra bits is a
different statement. Here even at the original precision it
suffices to bound **two hits of the same specified bin**.
We give the proof to keep this distinction visible. The step
specific to these words is eliminating the shift simultaneously
for all roots and then counting the actual length parameter.

The [previous density argument](../coordinated-climbs-2026-12-13/DENSITY.md)
used specially structured blocks and a Fourier estimate. Now we
can choose a family by its cardinality and the properties of its
members. There is still a cost. For a fixed fraction of extra
steps, $P$ must be linear in $k$. The period of the current
argument would then be exponential in $k$. Average control on
that scale does not produce a start of the required small size.
