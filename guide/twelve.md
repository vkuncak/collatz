# Which bits can stay clear together?

[Chapter 63](../lean/book/Chapter63.html) ·
[Proofs and computations](../research_report/twelve.md)

Imagine writing the ordinary shortcut trajectory in binary,
right aligned. Pick columns in advance. Can the last value
be arbitrarily many times the first while the chosen columns
read zero all the way down? You can pick a different positive
start and stopping time for each desired gain.

## Start the search at the rightmost chosen column

For bit $a$ the low $a+1$ digits then behave exactly like
a small machine. The odd numerator wraps at $2^{a+1}$ and
is then halved. The states after one step fit in $a$ bits.
If enough steps pass, a state repeats.

For a list starting at bit $a$, try its $2^a$ possible
states. Keep the cycles. On a cycle of length $p$ count
the odd inputs $h$. We need $3^h>2^p$. For each cycle
passing that test, take its sequence of parities. Check
whether [the very same word](widths.md) returns at
all the other widths, one larger than each bit position.

**This test is necessary and sufficient.** A sufficiently
large exact gain must have a final stretch during which
the machine repeats but the ordinary value increases
with an expanding parity word. Conversely, the ordinary
trajectory can copy as many turns of such a cycle as
we request. See [the exact theorem](../research_report/twelve.md#a-finite-test-at-the-smallest-width).

For bits 8 and 63 that is a search beginning with 256
states. For bit 63 alone it still begins with $2^{63}$.
A search for cycles that miss another position can
never eliminate a cycle showing all 63 usable bits.

## What explains the list 12, 25, 37, 50, 62?

Write six odd inputs and one even, then repeat.
This pattern returns at precisely the widths
$13,26,38,51,63,\ldots$. Subtract one from each to
get the missing positions. They alternate gaps of
thirteen and twelve.

For any two missing positions twelve apart there
is no freedom to choose a different pattern. Even
after we discard all but fifteen bits, a small
graph forces the seven phases. The only alternative
would require odd inputs forever. That cannot happen.
The [row table](../lean/book/Chapter63.html) makes
this argument independent of how high the bits are.

Thus, for example, bits 25, 37 and 62 work together.
Bits 25, 37 and 63 do not. For wider separations other
patterns are possible. The [small enumeration](../research_report/twelve.md#testing-an-actual-list)
finds a nine-step pattern for 12 and 106.

## How many zeros can there be?

In the sorted list, two more missing positions require
at least 25 more bits. The second position is at least
25 and the third at least 37. The seven-step family
attains all these lower bounds at once. For $n\ge2$,
position number $n$ must be at least
$\lfloor25n/2\rfloor$ if the gain is to be unbounded.

| Bits examined | Maximum missing for unbounded gain |
|---|---:|
| 0 through 31 | 2 |
| 0 through 63 | 5 |
| 0 through 127 | 10 |
| 0 through 255 | 20 |

All of these counts concern arbitrary-size ordinary
integers. For the **unsigned 64-bit** program, a
cycle with an overflow would omit at most three
usable positions, each between 16 and 50, with
gaps at least thirteen. The distinction arises
because width 64 does not admit the seven-step word.
