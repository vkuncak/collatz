# How much can one digit tell us?

[Chapter 53](../lean/book/Chapter53.html) ·
[Detailed results](../research_report/bit_readings.md)

Take the exact shortcut $T$. Write its successive values
in binary, aligned on the right. Cover everything except
one fixed column, say the one worth $2^{63}$. Is there
anything one can read off the resulting string?

* **A finite observation.** Starting with the 63 lower bits,
  each successive reading fixes another bit of the starting
  integer. The [algorithm](../lean/Collatz/DigitStream.lean)
  adds the next place if a reading is wrong and adjusts the
  current value by an odd multiple of $2^{63}$. It only
  remembers four growing integers.
* **A loop on a machine.** To reproduce its first $t$ steps
  in the low 64 bits, require the starting word followed
  by $t$ zeros in the chosen column. This gives one class
  modulo $2^{64+t}$. The [nine-bit example](../lean/Collatz/DigitExamples.lean)
  illustrates why following more laps can require changing
  the start.
* **A fixed infinite record.** If a column eventually repeats
  with any period, the exact trajectory itself eventually
  repeats. Look at the same phase of many periods. Two
  states agree below the column. They also agree in every
  later reading. The finite observation argument now fixes
  every bit of those states.

All three observations work for any column. A fourth uses
the special [64-bit sign test](machine_words.md#what-the-parities-can-tell-us).
Starting at or above $2^{63}$ one **must** see bit 63 set
eventually. Otherwise the exact value stays high. The
eventual repetition would give a high cycle projecting
onto a small cycle with the same parities. Its contractive
multiplier forces the small cycle to follow exact $T$,
so the two starting values would be identical.

The [Lean proof](../lean-mathlib/CollatzAnalysis/HighDigit.lean)
even gives a deadline. If $x<2^{64+k}$ then $k+2^{64}$
steps suffice. Compare the [frequency theorem for bit 31](digit_frequency.md).
There we had a numerical score for all paths on a smaller
machine. Here we need only the sign on its cycles. The
proof gives a much larger waiting time.

**Open question.** How far can this argument be made
independent of word width? A uniform bound on the error
in the parity multiplier along **arbitrary simple exact paths**
could be applied between successive wraps, even on a very
large machine.

## Combining the columns

For every $b\ge62$, the [per-wrap bound](machine_words.md#counting-every-overflow)
gives the same test for bit $b$ as for bit 63 above.
There is a consequence for the running maximum. Take the
bitwise OR of all **exact** values through time $n\ge x$
from a positive start $x$. It has no gaps from bit 62
up to the leading bit of the largest value.

A higher column than the leading one of $x$ will be set
on the first crossing of its place value, if this happens.
For a lower column, if $x>2^{b+1}$ use $k=x-2^{b+1}$
in the deadline. This gives a visit by step $x$.
The [formal proof](../lean/Collatz/OverflowBits.lean)
also handles equality and the bit already set at time zero.

[The next step](global_residue.md) establishes the sign
test at **every** width. The OR therefore has no gaps at
all. A single lap suffices on a cycle.

## Watching three columns instead

[Three bits and a sharp deadline](high_band.md) uses
the lifting rule above to give an entire progression
of maximizers. With positions 63 through 61 restricted
to 001, 010 or 011, exactly 95 consecutive readings
are possible. The proof has no upper limit on the size
of the exact start.
