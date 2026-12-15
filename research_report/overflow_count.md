# A bound per overflow, and what it tells us about exact heights

[Machine chapter](../lean/book/Chapter01A.html) ·
[Exact bits](../lean/book/Chapter53.html) ·
[Core dependencies](../lean/overflow_verification.txt) ·
[Mathlib](../lean-mathlib/wide_sign_verification.txt) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#32-each-overflow)

## A loss per wrap

For the [unsigned machine](machine_words.md) take word width
$w=b+1\ge63$ and initial state $x<2^b$. Let $t$ be the
length of a trace ending in an overflow. Count $h$ odd inputs
and $q>0$ overflows, where an overflow means that the exact
numerator $3z+1$ is at least $2^{b+1}$. There is exactly one
lost modulus on such a step in the lower half. Then
$$
            W_w^t(x)< (10/11)^q (3^h/2^t)x .
$$
In particular on **any closed lap with an overflow**
$$
                 3^h/2^t > (11/10)^q .
$$
A positive-length closed lap without overflow follows exact
$T$ and has $3^h<2^t$. A cycle can always be rotated to start
just after a wrap and hence end on one. The two counts are
unchanged. The claim includes multiple traversals.
Every state of a closed lap already lies in the lower half.

Compare the [previous rotation argument](wrap_multiplier.md).
That one estimated the whole 64-bit lap at once. Here we
need no least period. The sign test alone does not rule out
the existence of a wrapping cycle at 64 bits.

## Why a first crossing helps

Start below $2^b$ and let the exact walk first reach or exceed
$2^b$ at time $n+1$. All states at times $0,\ldots,n$ are
distinct. Otherwise a later state could be reached by skipping
the repetition, contradicting the **first** crossing.
Inputs strictly before time $n$ must exceed 1. An input 0
would trap the path, and an input 1 would either lead to an
earlier crossing or stay forever below the boundary.

The exact [peak through $2^{32}$](drop_scan.md) is
$3\,562\,942\,561\,397\,226\,080<2^{62}$. If $b\ge62$,
no value through time $n$ could be in that interval.
By [the score proof](score_paths.md) the ratio of $T^n x$
to the parity prediction through time $n$ is below
$e<30/11$. Call the latter strict bound on all pieces
before a first crossing `Overflow.SmallError b`.
[OverflowArc](../lean/Collatz/OverflowArc.lean) isolates it.

Put $z=T^n x$. The wrapping step is odd and satisfies
$$
                 2W_w(z)=3z+1-2^{b+1}<z .
$$
Relative to the multiplier $3/2$ the factor is below $1/3$.
The complete block through the wrap has relative factor below
$(30/11)/3=10/11$. [OverflowPiece](../lean/Collatz/OverflowPiece.lean)
proves the integer inequality and [OverflowJoin](../lean/Collatz/OverflowJoin.lean)
concatenates these blocks by strong induction.
[WideSign](../lean-mathlib/CollatzAnalysis/WideSign.lean)
uses the native computation `DropScan.checked32` to justify
the floor. It uses no search over machine cycles.

## Visiting fixed columns

Return to **exact** arithmetic. For any $b\ge62$,
$2^b\le x<2^{b+1+k}$ forces bit $b$ to be set by time
$k+2^{b+1}$. Furthermore an exact orbit reaches at least
$2^b$ at or after time $n$ if and only if that bit is set
at or after time $n$. Use the [general bit theorem](bit_readings.md)
and the just-proved separation. A contracting projected cycle
cannot have any wrap. See [OverflowSign](../lean/Collatz/OverflowSign.lean).

## A running maximum and a bitwise OR

Let $n\ge x>0$ and $H=\max_{0\le i\le n} T^i x$.
Let $J$ be the bitwise OR of these $n+1$ exact integers.
Then
$$
 \lfloor J/2^{62}\rfloor =
 \left\lfloor (2^{1+\lfloor\log_2 H\rfloor}-1)/2^{62}\right\rfloor .
$$
In words, from position 62 through the leading position
of $H$ every bit has been set, possibly at different times.
If $H<2^{62}$ both sides vanish.

For a column $b\ge62$, if $x<2^b$ then the first crossing
of $2^b$ sets the bit, since $T$ at most doubles its input.
For $2^b\le x<2^{b+1}$ the bit is already set, and from
$2^{b+1}$ it takes one halving. For $x>2^{b+1}$ put
$k=x-2^{b+1}$. Then $x<2^{b+1+k}$, and the deadline is
$k+2^{b+1}=x$. This proves the claimed coverage by time $n$.
[OverflowBits](../lean/Collatz/OverflowBits.lean) uses Lean's
bitwise OR and the existing definition `WordShape.height`.

## Literature and scope

[Monks et al., §6](https://arxiv.org/abs/1204.3904)
and [Nashida, Theorem 4.1](https://doi.org/10.5281/zenodo.23081448)
motivate the sign of closed words. [Nadir, §6](https://doi.org/10.5281/zenodo.24989605)
motivates the potential used on the exact pieces. His
Theorem 6.5 gives sharper numerical estimates in the high
range covered by his table. We use the lower floor of
$2^{32}$ from our [score calculation](score_paths.md).
The estimates per wrap and the bitwise OR application
concern this particular unsigned step and its projection
from the exact map.

The [book comparison](../lean/book/related-work.html#lit-machine)
also distinguishes [Yamamoto's 64-bit control map, §2.2](https://doi.org/10.5281/zenodo.20394402),
which complements inputs congruent to 3 modulo 4, and
[Oishi's finite circuit, §6](https://doi.org/10.5281/zenodo.24939237),
which requires the observed carry out to be zero. Neither
investigates termination with this overflow rule.

[The extension to all widths](global_residue.md) removes
the restriction on the width by including the calculation
through $2^{20}$. The present proof for large widths
needs only the single compiled height result.
