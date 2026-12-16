# Testing a possible record at two different scales

[Chapter 74](../lean/book/Chapter74.html) · [Guide](../guide/binary_transducers.md) ·
[Reproduction](../research_directions/binary-transducers-2026-12-16/README.md) ·
[Core receipt](../lean/stream_settle_verification.txt) ·
[Mathlib receipt](../lean-mathlib/stream_settle_verification.txt)

Write $M(k,t)$ for the largest value at time $t$ of the shortcut
on $2^{k-1}\le x<2^k$. Write $R(k,t)=\max_{i\le t} M(k,i)$.
A fresh record beats every earlier column. Let $\sigma_c(x)$ be
the first time $i$ when $3^{h_i}<2^i$, with $h_i$ odd inputs
to the first $i$ steps. Allow infinity.

The [grammar theorem](grammar_escape.md) leads to the question
of how much a coefficient deadline alone buys us. We get an
elementary recursion for records and a separate estimate with
a number-theoretic premise for the time to repetition. The
former needs no estimate on how close powers of two and three
can come to one another.

## A record that survives two tests

**Theorem 1.** Take $0<k<L$, $J<k$ and
$$
                     L+J\le 3\cdot2^{k-J}.
$$
If there is any record after time $L-1$, then at least one of the
following holds.

1. Some $k$-bit start has $\sigma_c(x)>L$.
2. Some $r$ with $0\le3r<L$ has $\sigma_c(r)>J$.

In fact if the second alternative is excluded, **every** winning
start for **every** fresh record at $t>k$ has
$\sigma_c(x)>\min(t,L)$. If both tests pass, the all-time peak is
already $R(k,L-1)$. These are [StreamPeakBound](../lean/Collatz/StreamPeakBound.lean)
theorems `Overshoot.alive`, `Overshoot.final` and
`Overshoot.obstruction`.

**Proof.** Suppose the first contraction is at $i\le\min(t,L)$.
For each rise the additive correction, when measured in starting
units, is at most $1/3$ since every previous multiplier is at least
one. Thus for $y=T^i(x)$,
$$
          3\cdot2^i y\le 3^{h_i}(3x+h_i),\qquad 3y<3x+i.
$$
See [StreamOvershoot](../lean/Collatz/StreamOvershoot.lean). This
is the same offset estimate as in the
[earlier report](sections/arithmetic_approximation.tex), Theorem
`approx:crossing`. Here we keep the possible overshoot.

A winner stays at least $2^k$ after its first step through the
record by [BandRecord.outside](../lean/Collatz/BandRecord.lean).
So $y=2^k+r$ with $3r<L$. As the small test passes, let
$j=\sigma_c(r)\le J$. At $r=0$ we use $j=1$. Applying the
previous estimate to $r$ gives
$$
          3T^j(r)<3r+j<L+J\le3\cdot2^{k-j}.
$$
Put $a=h_j(r)$. The exact lifting law gives
$$
     T^j(y)=T^j(r)+3^a2^{k-j}<2^k,
$$
since $3^a\le2^j-1$. If $i+j\le t$ this contradicts the
winner staying above the band. Otherwise $u=t-i<j<k$. The room
inequality gives $r<2^k$. Therefore
$$
     T^u(y)+1\le(3/2)^u(y+1)
       \le (3/2)^{k-2} 2^{k+1}<3^k.
$$
This misses the earlier value $M(k,k)=3^k-1$.
[StreamRestart](../lean/Collatz/StreamRestart.lean) verifies the
two estimates. This last argument is why the second test **does
not add its deadline to the peak time**.

## A kernel-checked example

For $k=100$, $L=10000$, only $0\le r\le3333$ enter the second
test. The exact largest $\sigma_c(r)$ there is 81, attained by
703. So $J=81$ works since $10081\le3\cdot2^{19}$. Every
winning start of a fresh 100-bit record at time 10000 or later
would have to survive through step 10000. This does not say
that such a record exists. No search over 100-bit starts was
performed. [StreamSmall](../lean/Collatz/StreamSmall.lean)
uses kernel reduction for the 3,334 starts and for the witness.

The example illustrates the recursion. For this deadline the
[earlier results on coefficient agreement](fall_clock.md)
already suffice. The advantage here is a general way to reach
the conclusion using a smaller instance of the same test, with
no analytic input.

## An all-time peak before the coefficient deadline

**Theorem 2.** Suppose $C\ge2$ is an integer such that
$\sigma_c(x)\le Cn$ for every $n$ and $0<x<2^n$. For
$k\ge16C^2$ put $d=Ck-1$. Then
$$
 R(k,t)=R(k,d)\quad(t\ge d),\qquad
 2^d(M(k,t)+1)\le3^d 2^k\quad(t\ge0).
$$
In particular the all-time peak is polynomial in the starting
size and a linear search horizon suffices. The exponent in the
bound as a power of $2^k$ is $1+C\log_2(3/2)$. The constant $C$
is hypothetical.

To see this, take $m=\lfloor k/(2C)\rfloor\ge8C$. Then
$k<2C(m+1)\le m^2$ and $Ck<m^3\le2^m$. Apply the same
hypothesis at $m$ bits to cover the small side, with $J=Cm$,
and at $k$ bits for $L=Ck$. Since $m\le J\le k/2$ the room
inequality holds. Apply Theorem 1 and the sharp growth envelope.
[StreamPeakScale](../lean/Collatz/StreamPeakScale.lean) also
states this as a consequence of the existence of the separator.
The threshold $16C^2$ is a convenient sufficient condition.
The first theorem can be used directly at much smaller scales.

## Leaving a band and reaching a finite set

**Theorem 3.** Let $L$ bound $\sigma_c$ on the $k$-bit band.
Suppose $3^h<D(2^i-3^h)$ whenever $0<i\le L$, $h\le i$
and $3^h<2^i$. If $2DL\le A=2^{k-1}$, every $x<2^k$
reaches a value below $A$ in at most $2(D+1)L$ steps.

At the first contraction from $x\ge A$, the offset and the
gap give $(D+1)T^i(x)\le D(x+L)$. Therefore
$$
          2(D+1)T^i(x)+A\le2(D+1)x.
$$
As long as we remain in the band we can repeat, spending at
most $L$ steps each time. This proves the claim. See
[StreamBandExit](../lean/Collatz/StreamBandExit.lean).

**Corollary, with two explicit hypotheses.** Assume the time
bound of Theorem 2 and the [two-logarithm estimate](../lean-mathlib/CollatzAnalysis/Rhin.lean)
`RhinTwo`, as in [the order comparison](fall_clock.md).
Set $L=Ck$, $D=L^{14}+1$. The gap holds and the room inequality
holds eventually. Iterating Theorem 3 for at most $k$ levels
reaches a fixed finite set by time $2k((Ck)^{14}+2)Ck$. Every
cycle meets this set, so there are at most finitely many cycles.
The time bound of Theorem 2 already excludes escape via
[the prefix theorem](regular_escape.md). Each of the finitely
many small positive starts therefore eventually repeats. Adding
a constant gives a bound of $O(k^{16})$ on the time to a
**repeated state**. If the small starts have all been checked to
reach 1, the same order bounds the time to reach 1. We have
neither established the time hypothesis nor checked such a
hypothetical finite set.

[Core](../lean/Collatz/StreamSettle.lean) proves the iteration
and the consequences for cycles. [Mathlib](../lean-mathlib/CollatzAnalysis/StreamSettle.lean)
uses `RhinTwo` as an explicit premise, applies the earlier
verified [conversion](../lean-mathlib/CollatzAnalysis/Accurate.lean)
and proves that the polynomial room condition holds eventually.

### Relation to the first-drop literature

[Terras](https://doi.org/10.4064/aa-30-3-241-252) asked about agreement
of the first coefficient contraction with the first actual drop.
[Garner](https://doi.org/10.1090/S0002-9939-1981-0603593-2) and
[Rozier and Terracol](https://arxiv.org/abs/2502.00948) are discussed
in the [order chapter](../lean/book/related-work.html).
Theorems 1 and 2 allow a hypothetical disagreement and use the
new low bits it would force on a record path. Theorem 3 instead
requires a quantitative gap and thus addresses the size of an
actual decrease. Neither theorem identifies the two first times
universally.
