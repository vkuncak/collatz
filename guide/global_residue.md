# What can wrapping arithmetic tell us about the exact map?

[Chapter 55](../lean/book/Chapter55.html) ·
[Estimates and Lean files](../research_report/global_residue.md)

Write the exact trajectory from 13 in binary. Align the
rows on the right and put a 1 at the bottom of each column
in which you have seen a 1.

| Time | Value | Binary | OR so far |
| ---: | ---: | ---: | ---: |
| 0 | 13 | `01101` | `01101` |
| 1 | 20 | `10100` | `11101` |
| 2 | 10 | `01010` | `11111` |
| 3 | 5 | `00101` | `11111` |

The leading bit tells us the size of the maximum. How
did we fill the gap in the second column from the right?
We cannot simply appeal to the growth bound. It explains
why the first value to cross 16 had to set the 16's bit,
but the missing bit was below the initial leading bit.

**The result.** For any $x>0$ and $n\ge x$, the OR of the
first $n+1$ exact rows is a full row of ones. Its length is
the bit length of the largest of those rows. On a cycle
one lap suffices. The condition on $n$ is sufficient. In
the table it took only two steps. For any fixed column
$b$ and $2^b\le x<2^{b+1+k}$ a separate deadline is
$k+2^{b+1}$ steps. These assertions are
[proved in Lean](../lean-mathlib/CollatzAnalysis/AllWidths.lean).

## Why a missing bit leads to the machine

Suppose column $b$ stays clear. The low $b+1$ bits make
the same choices and steps as the [unsigned loop](machine_words.md).
The loop has finitely many states. If the column stays
clear long enough, the [reading argument](bit_readings.md)
forces an actual repetition. On an exact positive cycle
the multiplier from the parities alone must be less than
one, since the added ones increase the result. The
projected machine cycle has the same parities. Can a
machine cycle with an overflow have multiplier below one?

## Why an overflow settles the sign

In the lower half of the word a wrap sends an odd $z$
below $z/2$. The parity predicts $3z/2$. The machine
therefore loses a factor greater than three at once.
How much could the added ones have gained in the exact
part leading up to that wrap?

They gain a factor below $e$, regardless of how long
this part lasts. The exact part **before** the wrapping
step has distinct inputs above 1. A repeat would
prevent a first crossing. We pay for the error in
[three ranges](../research_report/global_residue.md).

* Above $2^{32}$ use the [binary count](score_paths.md).
  Every odd step eliminates multiples of three from all
  later positions. This saves enough in the count to
  keep the odd reciprocal sum below two.
* In the middle a first drop pays for up to 447 steps
  of reciprocals and leaves credit for the next drop.
* Once at or below $2^{20}$ the rest of the bill is
  bounded by one short calculation. Together the low
  ranges cost at most one.

One third of the sum bounds the logarithm of the
correction. Thus each complete block through a wrap
changes the predicted gain by a factor below
$e/3<10/11$. A cycle that wraps needs a multiplier
above one. A **contracting** projected cycle is
therefore an exact cycle as well. Its parities fix
the whole start. The original cycle could not have
been a different, higher copy.

This reasoning does not decide the 64-bit program.
A projected cycle with expanding multiplier may
exist without being an exact positive cycle.
