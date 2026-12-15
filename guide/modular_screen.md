# A modular sieve that fits in a small table

[Chapter 49](../lean/book/Chapter49.html) · [Proofs and timings](../research_report/modular_screen.md) ·
[Example program](../research_directions/inverse-error-2026-12-15/screen.cpp)

Consider the starts $11+16m$, $0\le m<8$. The first
four shortcut steps give
$$
       11+16m \to 17+24m \to 26+36m
          \to 13+18m \to 20+27m .
$$
The next six parities depend only on $20+27m\bmod64$.
Instead of eight scattered lookups, put the entry for
$27u\bmod64$ in position $u$ of a bit vector.
Since $27\cdot60\equiv20\bmod64$, the needed entries
are now **60, 61, 62, 63, 0, 1, 2, 3**.

Each entry says whether the [counter](drop_scores.md)
stays positive in the next six steps, including the
credit from the first four. Only entries 61 and 1 pass.
So at step ten only $m=1,5$, corresponding to **27 and 91**,
still need work. [Lean checks this rotation](../lean/Collatz/ScreenDeadline.lean).

## Why can we shrink the table?

A lookup for 20 further steps normally wants a million
bits per incoming odd count. Split it after nine steps.
Each low index has one of three answers.

* A failed comparison means no high bits can help.
* Enough credit to survive eleven halvings means every
  choice survives.
* Otherwise remember the new odd count and a new offset
  into a shared eleven-bit table.

This is the very same lookup a second time.
[Lean proves the equivalence](../lean/Collatz/SplitScreen.lean).
In the [comparison](../research_report/modular_screen.md#a-bounded-comparison-in-c)
on all starts through $2^{32}$, this cost 10,498 bytes
of extra lookup data. The direct tables cost 1,310,720
bytes. They ran a little faster. Both removed roughly
three quarters of the individual tail checks.

## Why this leaves a larger question

After 64 steps the [waiting count](drop_scores.md) is
about 27.54 quadrillion. Only about 0.76 quadrillion
of those low parts guarantee waiting through 73 no
matter which high bits are added. The others all admit
both outcomes arbitrarily high. To know how many
**64-bit starts** are still waiting at 73, we have to
use the actual size restriction. A larger residue
period includes many starts outside the table.

[A second sieve](inverse_sieve.md) restores some internal
path mergers within each binary block by limiting how
many ternary digits may be used on a competing route.
