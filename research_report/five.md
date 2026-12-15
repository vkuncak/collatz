# Five missing positions in the low 64 bits

[Chapter 62](../lean/book/Chapter62.html) ·
[Guide](../guide/five.md) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#41-five-missing-positions) ·
[Lean dependencies](../lean/five_verification.txt)

## A sharp statement for the exact shortcut

Let $x>0$, with no size restriction. Form the bitwise OR
of $x,T(x),\ldots,T^t(x)$ using unbounded integer arithmetic.
Number bits from zero.

**Theorem.** If $T^t(x)>2^{128}x$, at least **59** of
positions 0 through 63 are set in the OR. If exactly
59 are set, the other positions are
$$
                          12,25,37,50,62.
$$
They can stay clear together during arbitrarily large
relative gains. We establish sharpness of the count and
uniqueness of the extremal set. The threshold $2^{128}$
is sufficient and we do not claim optimality for it.

The proof combines two observations.

1. [Two positions at distance at most eleven](two_missing.md)
   would force shifted gain at most $2^{120}$. Indeed in
   the six-place case the smaller position is at most
   57, so $b+(b+6)\le120$. Otherwise $b+33\le95$.
   As $x+1\le2x$, both contradict the stated gain.
2. Hence with five missing positions the least is at
   most $63-4\cdot12=15$. We can afford to examine
   **all** low remainders associated with that position.

The second observation is where the memory saving occurs.
A direct graph on the low 64 bits is unnecessary. See
[FiveColumns](../lean/Collatz/FiveColumns.lean) and
[FiveSharp](../lean/Collatz/FiveSharp.lean).

## Five small traces

Assume a missing position $b<16$. The remainders
$r_i=T^i(x)\bmod 2^{b+1}$ are below $2^b$ and follow
$W_{b+1}$. Test each start below $2^b$ until it first
hits zero, a value at most two with $b\ge2$, or one
of the five specific pairs $(b,r)$ shown here.

| Position $b$ | Marked $r$ | Machine period | Missing positions allowed below 64 |
|---:|---:|---:|---|
| 8 | 47 | 14 | 8 |
| 10 | 47 | 37 | 10 |
| 11 | 91 | 37 | 11 |
| 12 | 703 | 9 | 12 |
| 12 | 1471 | 7 | 12, 25, 37, 50, 62 |

The direct test has $\sum_{b=0}^{15}2^b=65535$ starts.
Each reaches a designated state within 110 steps for
$b\le12$ and 140 steps otherwise. The Lean check
[FiveTest](../lean/Collatz/FiveTest.lean) uses one
compiled axiom for these limits, with specification in
[FiveSearch](../lean/Collatz/FiveSearch.lean). The period
column is diagnostic and is calculated independently by
[the Python script](../research_directions/inverse-error-2026-12-15/check_five.py).
Neither the search nor its correctness needs these periods.

**Why a tiny remainder is impossible.** For $n\le200$,
$$
     T^n(x)+1\le(3/2)^n(x+1)\le2^{117}(x+1).
$$
So $t>200$. Once the remainder is zero, or at most two
with $b\ge2$, it follows the exact map and stays at most
two. For the rest of the segment the parities coincide
with those of the full path. The shifted ratio comparison
from [the height criterion](missing_height.md) bounds
the remaining shifted gain by three. Since
$3\cdot2^{117}(x+1)\le6\cdot2^{117}x$, this cannot
happen by time 140. See [FiveBound](../lean/Collatz/FiveBound.lean).

**Why the last column is rigorous.** From any marked
arrival there are at least 90 further steps. For each
row take one exact example with that initial remainder
and bit $b$ clear through step 90. At each $i\le31$,
the current lower $b$ bits agree with the corresponding
bits of the example since both follow the same machine.
The 56 readings of bit $b$ from $i$ through $i+55$ also
agree. By [digit reconstruction](bit_readings.md) this
determines $b+56\ge64$ bits of the value at $i$.

Take the OR through step 31 on the sample. Every bit
set there must occur on the actual path as well.
[FiveTraces](../lean/Collatz/FiveTraces.lean) verifies
the sample data by kernel reduction and proves the transfer.
Only the last row can have two or more missing positions
below 64. This forces the displayed set of five if as
many as five are missing, and excludes every larger set.

## Sharpness for arbitrarily large gains

The [family of exact starts](widths.md#one-family-of-exact-starts)
supplies the converse. For any $k\ge65$ choose $j\ge1$
with $62+7k<25j+6$ and set
$$
                 x=64\frac{2^{25j}-1}{601}-1.
$$
Then $T^{7k}(x)\ge(729/128)^k x\ge4^kx>2^{128}x$,
and the five bits stay clear. The preceding upper
bound shows that every other position below 64 occurs.
For $j=21$ and $k=65$ the starting value has 522 bits
and after 455 steps the gain is at least $2^{130}$.
[FiveIllustration](../lean/Collatz/FiveIllustration.lean)
certifies the gain and omissions. This family has
increasing starting sizes, so it gives no infinite
trajectory with these absences.

## A local 64-bit consequence

**Unsigned theorem.** Start in $[0,2^{63})$. If input
$t\ge200$ makes the next 64-bit numerator wrap, every
position from 0 to 15 appears at least once from input
$t-200$ through input $t$.

It suffices to take $t=200$ by deleting the preceding
part of the path. Lift the 201 values to an exact
trajectory matching their low 64 bits. Position 63
is always zero. If $b<16$ were absent too, the five
rows in the table would all be impossible, as none
allows position 63 as a companion. Hence the small
remainder reaches a tiny state by time 140.

After that, no two consecutive inputs are odd. Under
this restriction two machine steps send $y$ to at most
$(3y+2)/4$. Apply this three times from input 194.
The last input is at most
$(27/64)(2^{63}-1)+2<2^{62}$, which cannot cause
a wrap. This proves the assertion. The argument uses
neither the large gain hypothesis nor a final cycle.

As an example start at $1019290753913287583$. At
time 246 the value is $7293838489981773965$. Its
next numerator overflows. At time 506 the value is
one. See [FiveBefore](../lean/Collatz/FiveBefore.lean),
[LapColumns](../lean/Collatz/LapColumns.lean) and
[the kernel example](../lean/Collatz/FiveIllustration.lean).

## Preserving a lap under projection

**Theorem.** Suppose a lap of the $(B+1)$-bit machine
keeps bit $b<B$ clear. Reduction modulo $2^{b+1}$
projects it onto a lap at width $b+1$ with **exactly
the same return times**. If the larger lap has an
overflow, so does the smaller one.

Each step respects the projection because the smaller
top bit is clear at the output. Both paths have the
same parity at every time. If the larger lap returns
so does the smaller. Conversely any smaller return
forces the next full lap of parities to match the
original one, at both widths. At the larger width
this specifies a unique starting state by
[the rotation test](widths.md#testing-one-bit-at-every-rotation).
The larger path has returned too.

For overflow preservation write $x_i,r_i$ for the large
and small paths. Suppose the small one follows exact $T$.
Set $A=r_0+1$, $D=x_0+1$. Then $0<A\le D$ and
$$
                      A(x_i+1)\le D(r_i+1).
$$
At an even step each shifted value adds one and halves.
At an odd step both first multiply by $3/2$. Subtraction
of the modulus on the larger side makes the inequality
strict and strictness persists. Both paths cannot then
return. See [LapProjection](../lean/Collatz/LapProjection.lean)
and [LapTimes](../lean/Collatz/LapTimes.lean). The proof
uses no native checks or analytic estimates. Termination
at width $b+1$ forces a visit to bit $b$ on every
larger wrapping lap.

## Counting possible omissions on a lap

**Unsigned theorem.** On any 64-bit lap with an overflow,
at least **60 of the 63 usable bits** appear somewhere.
The low sixteen appear by the 201-input result and
positions 52 through 62 appear by the
[46-input result](two_missing.md#just-before-an-overflow).
Read around a short lap as many times as needed.

Two absent positions must differ by at least twelve.
Indeed project to the larger missing position.
The projected lap still has an overflow and must
show all eleven positions immediately below its
top bit. Consequently in the inclusive range
$16,\ldots,51$ at most three positions can be absent.
This argument requires no assumption on the
period or exact convergence up to any external bound.

[The earlier estimate on bit 31](digit_frequency.md)
controls its frequency over long intervals. The
present estimate gives a count of different positions.
Both are necessary conditions. We still have no
classification of 64-bit inputs beyond the bounds in
[the machine survey](machine_words.md).

## Relation to earlier work

The ingredients are the finite path lifting in
[Nashida, Lemma 2.4](https://doi.org/10.5281/zenodo.23081448)
and a deletion in a modular graph as in
[Monks et al., §6](https://arxiv.org/abs/1204.3904).
The equivalence of an initial word with a single residue
class also follows from ordinary parity coding. Here
a low absent column fixes enough higher digits to use just
five reference trajectories. The projection argument
adds exact preservation of periods and the direction
of the overflow implication. We have not found these
particular bit counts in the sources checked.
