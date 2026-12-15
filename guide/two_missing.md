# Two missing bits limit growth

[Chapter 60](../lean/book/Chapter60.html) ·
[Statements and proofs](../research_report/two_missing.md) ·
[Lean theorem](../lean/Collatz/GapGain.lean)

Choose two columns in a sequence of exact $T$ values
written in binary. Keep the units digits aligned and
include both endpoints. Suppose neither column ever
contains a one. How much can the number grow?

**Twelve places is the first separation at which the
gain can be arbitrarily large for a fixed pair.**

* If the positions are $b$ and $b+j$ for $1\le j\le11$,
  then $T^t(x)+1\le2^{b+D}(x+1)$ independently of $t$.
  One may use $D=33$ except at gap six, where $D=b+6$.
* With bits 25 and 37 clear, for each $k$ there is a
  positive start gaining a factor of at least $4^k$
  in $7k$ shortcut steps.

## Why the machine helps

When the upper bit is zero, the low digits through
that bit follow the unsigned loop for that width.
If bit $b$ is also clear, once these digits represent
a number below $2^b$ it stays below $2^b$. Any first
crossing of that threshold would set the bit. From
then on the low part moves exactly as an ordinary
number with the same parities as the original one.
The smaller number can only grow more in relative
terms if we add one to each value before comparing.

A [small graph](../research_report/two_missing.md#from-two-zero-bits-to-an-interval)
proves that this low region is reached by time $D$.
Hence the entire interval between the missing bits
is clear by that time. Take bits 20 and 29, for
example. In the last of 34 consecutive values the
whole block from 20 to 29 must be zero.

## What goes wrong at six and twelve?

At gap six, three reference fractions cycle under
multiplication by $3/2$ modulo one. A real machine
value can come very close. While following the
fractions the inputs are odd. The error after $m$
steps contains a factor of $3^m$. The
[matching bounds](../research_report/two_missing.md#the-exceptional-gap-of-six)
give a greatest possible delay of $b\log_3 2+O(1)$.
The examples are at the upper limit of growth for
ordinary $T$ at every step.

At gap twelve a **genuine machine cycle** appears.
A 38-bit lap from 49395697087 has six odd inputs
in seven steps. Bits 25 and 37 remain zero.
For any chosen length we can set higher digits
to copy that lap on an ordinary exact path. Different
lengths may require different starts.

## Back to the 64-bit loop

Take a start below $2^{63}$ and a wrapping input
at time $t\ge45$. Look back at the 46 inputs
ending there. **All bits from 52 through 62** appear
in their bitwise OR. The last 34 suffice for each
position except 57. The result follows by looking
at the gaps from bit 63. Any hypothetical cycle
with a wrap must also set each of these eleven bits.
This is a local constraint even on programs that
eventually terminate.
