# What a machine word changes

[Optional Chapter 1A](../lean/book/Chapter01A.html) ·
[Proofs and related work](../research_report/machine_words.md) ·
[Verification commands](../research_directions/inverse-error-2026-12-15/README.md#27-unsigned-arithmetic)

We often use a remainder to learn about an ordinary trajectory.
Here the remainder **becomes** the next input. Test the following unsigned program.

```
while x > 1:
    if x is even: x = x / 2
    else:         x = (3*x + 1) / 2
```

If the odd numerator wraps at $2^w$ before division, then
$W_w(x)=T(x)\bmod 2^{w-1}$. At nine bits $233$ goes to
$(700\bmod512)/2=94$, then to 47. Starting from 47 gives a
14-step cycle. The [six-odd, one-even pattern](widths.md)
gives a loop at exactly the widths $13,26,38,51,63,76,\ldots$.
Both are statements about the finite machine.

| Input question | Answer | Evidence |
|---|---|---|
| Do all unsigned 32-bit inputs exit? | Yes. From above 1 a strict drop always occurs within 214 steps. | [Lean, one compiled scan](../lean/Collatz/WrapNative.lean) |
| Do they all return 1? | Four inputs including 0 exit at 0. | [Kernel check](../lean/Collatz/WrapZero.lean) |
| What about 64 bits? | Exactly 52 inputs reach 0, within at most 16 steps. Every positive input through $2^{32}$ reaches 1. | Kernel count and the [exact height certificate](../lean/Collatz/WrapWide.lean) |
| Could a 64-bit cycle avoid both exits? | A search excludes periods through 64. Longer periods remain unresolved here. | [Lean reductions](../lean/Collatz/WrapCut.lean) and [C++ enumeration](../research_directions/inverse-error-2026-12-15/cyclic.cpp) |

The two 32-bit calculations in this project answer different
questions. [Chapter 44](drop_scan.md) allows arbitrarily large
intermediate values. On that clock the latest first drop
through $2^{32}$ takes 447 steps. The machine calculation
only stores unsigned words and uses its own compiled check.

## Which power of two?

If the program computes the shortcut in exact integers
and then keeps $k$ bits, write $R_k(r)=T(r)\bmod 2^k$.
Use the least nonnegative representative each time.
This gives the same step as a $(k+1)$-bit numerator.
In particular the original unsigned 64-bit program uses
$R_{63}$. What if we use $R_{64}$? For
$x=6148914691236517205$ the unsigned numerator becomes
zero and the program stops. Exact division first gives
$2^{63}$, followed by 63 halvings to one.

A positive representative can go directly to zero only
if $3x+1=2^{k+1}$. The right side must be 1 modulo 3.
So this is possible precisely for odd $k$. Of the 52
unsigned 64-bit inputs reaching zero, just **26** are
representatives for $R_{63}$, including zero. For
$R_{64}$ every positive start stays positive.
[The Lean proof](../lean/Collatz/WrapMod.lean) treats
the map even when the program would already have stopped.

Comparing every row starting with $n$ bits, the first
loss of agreement is the first **positive** date $i$
at which $M(n,i)\ge2^k$. For example, all 40-bit
starts give correct results through step 39 in the
64-bit program. The largest 40-bit start loses $2^{63}$
at step 40. [The proof](../lean/Collatz/WrapMaximum.lean)
uses the sharp initial formula for $M$.

What about the [landing search](../lean/book/Chapter02.html)?
The exact orbit of 703 reaches the marked class of 20 modulo
27 after eight steps, at 6014. The modular map $R_{12}$
instead sends 3563 to 1249 and returns to 703 after nine
steps in total. No value on the cycle is marked.
[This counterexample](../lean/book/results.html#r-wrap-section)
explains why we keep the full integer for the landing map.

## Related work

[Bannis](https://math.stackexchange.com/q/3203317) and
[Pirson](https://math.stackexchange.com/a/3204307) discuss
this convention. [Kannan and Ganesa Moorthy](https://ijmaa.in/index.php/ijmaa/article/view/971)
instead give residue zero a positive representative.
[Laarhoven and de Weger](https://arxiv.org/abs/1209.3495)
keep **both** possible arrows of a residue class. The
unsigned step chooses just the lower-half successor.
The [book comparison](../lean/book/related-work.html#lit-machine)
explains why these distinctions matter.

## Which information can go the other way?

Follow [one binary digit](digit_frequency.md) of the exact
trajectory. On a run of zero digits in position 31, the
31 low bits follow the 32-bit machine. Counting interruptions
gives a restriction on hypothetical exact cycles as well as
a separate gap bound for the 64-bit program.

For a single bit $k$, the [gain before that bit appears](missing_height.md)
can be arbitrarily large precisely when $R_k$ has an
expanding cycle. For bit 8 this follows from the example
at 47. For bit 31 all cycles through positive states are
nonexpanding. For bit 63 the question remains open here.
[Several simultaneous zeros](twelve.md) can be tested on
the smallest machine among them.

## What the parities can tell us

Suppose a 64-bit cycle takes $t$ steps and contains $h$
odd inputs. For a least-period lap avoiding the exits,
the exact parity multiplier has only two possibilities.

* $3^h/2^t<1$. The program has followed the exact shortcut
  the whole way.
* $3^h/2^t>11/10$. The program has overflowed. This same
  word cannot close an exact positive cycle.

The [proof](../research_report/wrap_multiplier.md)
charges $1/x$ at an odd input $x$. Compare the sums before
and after shifting the whole lap by one step, then by
32 steps. The total charge is less than 3. Consequently
the small additions in $3x+1$ cannot compensate even
one wrap when the multiplier is below 1.

This test holds at every period. It classifies a
**given** cycle. Existence at 64 bits remains open here.
[The Lean proof](../lean-mathlib/CollatzAnalysis/WrapSeparation.lean)
uses Mathlib and the earlier exact height check.

## Counting every overflow

Start in the lower half of a word with $w\ge63$ bits
and end just after an overflow. Count $q$ overflows and
$h$ odd inputs in $t$ steps. Multiply the starting value
by $3^h/2^t$. The endpoint is less than $(10/11)^q$
times this prediction. Consequently a lap with an overflow
has $3^h/2^t>(11/10)^q$. Read the lap starting just
after one of the overflows.

Why can we charge every wrap? The exact trajectory leading
to the next one cannot repeat. If it ever dropped to
$2^{32}$ or below, our verified height bound would
prevent it reaching the machine boundary. This is exactly
where the [error bound on a simple path](score_paths.md)
applies. It gives a factor below $30/11$. The last step
has factor below $1/3$ relative to the odd multiplier.
Their product is below $10/11$. See the
[proof](../research_report/overflow_count.md) and
[what it says about exact bits](bit_readings.md#combining-the-columns).

With [a second calculation](global_residue.md) the estimate
per overflow holds for every width. The upper bound for
the correction then works even if the exact piece visits
the checked interval.

For a different application see [testing earlier starts](inverse_sieve.md#a-caveat-at-64-bits).
A bound on the number of even steps in a competing
route lets us ensure that every intermediate value fits.

## How long can a word stay high?

[One interval, three different records](high_band.md)
explains why every 64-bit start visits $[0,2^{61})$
within 96 steps, where a least failing start could
still lie and how the high search gives a sharp
95-value record for bits of exact orbits.

[Two missing bits](two_missing.md) describes what an
overflowing 64-bit input must show together with its
45 predecessors in the lower half. Their bitwise OR
has every bit from 52 through 62 set.

For hardware using a different overflow policy see
[host replay, guard bits and saturation](../research_report/machine_words.md#three-meanings-of-overflow-in-the-literature).
In a residue sieve it is worth measuring the
[steps left after sieving](../research_report/modular_screen.md#the-cost-of-the-survivors)
as well as the number of starts left.

[Which widths admit a given loop?](widths.md)
classifies all widths for the seven-step word.
The pattern works at 63 bits and fails at 64.
The same calculation gives ordinary trajectories
growing with many particular columns always zero
for the length chosen in advance.

[Counting the positions](five.md) proves that a
wrapping 64-bit cycle must show at least 60 of the
63 usable bits. Projection to any missing bit preserves
the least period and the existence of an overflow.
