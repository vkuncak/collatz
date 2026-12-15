# How many digits can stay zero during a very large gain?

[Chapter 62](../lean/book/Chapter62.html) ·
[Proofs](../research_report/five.md) ·
[Reproduction script](../research_directions/inverse-error-2026-12-15/check_five.py)

Compute with ordinary positive integers. Write the
starting value and every iterate through time $t$
in binary, aligning the units digits. Which of the
first 64 columns, counted from the right, have no
ones at all?

**If the final value exceeds $2^{128}$ times the
start, at most five are missing.** The only set
of five is $12,25,37,50,62$, numbering the units
digit zero. We give examples with precisely these
omissions for arbitrarily large gain. We make no
optimality claim about the gain threshold.

For instance take
$$
             x=64(2^{525}-1)/601-1.
$$
This has 522 bits. By step 455 it has grown by
at least a factor of $2^{130}$, with exactly these
five omissions in the low 64 bits.

## Why checking small words is enough

[Two missing bits](two_missing.md) tells us any two
must be at least twelve places apart. Five of them
need at least 48 places from first to last. So
the first missing bit $b$ is below 16.

One missing bit makes the low part follow the
unsigned recurrence at width $b+1$. There are
only 65,535 possible starts across all sixteen
small machines. A quick check leads either to
a tiny remainder, which prevents such growth,
or to one of [five particular states](../research_report/five.md#five-small-traces).

Each of those states together with the continued
absence of bit $b$ forces dozens more digits of
the exact trajectory. Four of the states force
**all other** bits below 64 to appear. The last
one comes from [the seven-step family](widths.md)
and leaves precisely the five possibilities.

## Two lessons for the actual unsigned program

* A 64-bit wrapping input with 200 preceding inputs
  in the lower half must show every bit 0 to 15
  somewhere in that 201-input window. The
  [last 46 inputs](two_missing.md) must show bits
  52 through 62. This works even on paths to an exit.
* If a machine cycle with an overflow never sets
  bit $b$, its low $b+1$ bits must also form a
  wrapping cycle with **the same least period**.
  Consequently the missing positions must be at
  least twelve places apart. There is room for only
  three of them from 16 to 51.

Thus a wrapping cycle would show at least 60 of
the 63 usable positions. The two bounds, 59 for
ordinary climbs and 60 for wrapping laps, refer
to different maps and different starting conditions.
