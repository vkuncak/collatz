# What a machine word changes

[Optional Chapter 1A](../lean/book/Chapter01A.html) ·
[Proofs and related work](../research_report/machine_words.md) ·
[Verification commands](../research_directions/inverse-error-2026-12-15/README.md#27-unsigned-arithmetic)

Everywhere else in the book, computing a remainder normally
tells us **about** a trajectory. Here the remainder **becomes**
the next input. Test the following unsigned program.

```
while x > 1:
    if x is even: x = x / 2
    else:         x = (3*x + 1) / 2
```

If the odd numerator wraps at $2^w$ before division, then
$W_w(x)=T(x)\bmod 2^{w-1}$. At nine bits $233$ goes to
$(700\bmod512)/2=94$, then to 47. Starting from 47 gives a
14-step cycle. In fact every width $26,51,76,\ldots$ has a
seven-step loop. Neither result concerns a cycle of $T$.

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
