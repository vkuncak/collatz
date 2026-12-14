# Can the multiplier find a smaller source?

[Guide contents](README.md) · [Statements and checks](../research_report/inverse_word.md)
· [Proofs in the book](../lean/book/results.html#r-whole-path)

When a computation stalls on one starting value, it can help to find
a smaller value that reaches the same checkpoint. Work backwards
from the checkpoint. Prescribe the parities first. A zero just
before $y$ asks for its even predecessor $2y$. A one asks for
$(2y-1)/3$, which might fail to be an integer.

## One congruence, one size comparison

Take a reference number $A-1$ with $A\ge2$. The checkpoint is
$y=3^h A-1$. Given a string of $t$ bits in forward order,
let $q$ count its ones. At an odd step, the shifted value
$x+1$ is multiplied by $3/2$. At an even step, it is halved
and then $1/2$ is added. Compose these rules to obtain
$$
  2^t(y+1)=3^q(x+1)+C.
$$
You can compute the correction $C$ from the string alone.
Start it at zero, multiply it by 3 on a one, and add $2^i$
on a zero at position $i$, starting the numbering at zero.

1. Compare $C$ with $2^t(y+1)$ modulo $3^q$. Agreement is
   exactly the condition that an integral source exists. All
   the parities then work and the source is positive.
2. Compare $3^q$ with $2^t3^h$. A larger power on the left
   guarantees a smaller source. A smaller power on the left
   rules one out within the range below.

If $2^L\le A$, the test is exact for the **given** string
whenever $1\le t\le L+h$ or $t>0$ and
$37t+1000\le100(L+h)$. At $A=2^{71}$ and $h=0$, a separate
short calculation covers all 173 initial lengths. The earlier
test in the report covered 71. The proof still leaves the
congruence to be solved.

## A longer search can have a different witness

Try the shortcut from 884. In 46 steps, 29 odd, we arrive at
911. The multiplier $3^{29}/2^{46}$ is less than one. The
correction took us past the starting value. Discard the
first nine steps. We start at 47 and reach 911 in 37 steps
with 26 rises. This time $3^{26}>2^{37}$, so the multiplier
alone certifies a smaller source. This is a small example of
the distinction, below the large-size hypothesis that follows.

When $A\ge2^{71}$, a path of 1 through 114,208,327,603 steps
from any $x\le A-1$ to $3^h A-1$ has a **suffix** with
multiplier greater than $3^h$. The suffix might be the entire
path. If we only ask whether some smaller source exists within
that horizon, we may restrict attention to multiplier witnesses.
This does not preserve the start, its residue or the prescribed
number of visits. There is no need to assume an earlier
verification of the Collatz conjecture for this result.

The proof asks what happens if every suffix fails. Each addition
of $1/2$ at a fall can then grow into at most $3^h/2$ at the end.
The total compensation is too small to make up the gap between
the two powers. [The details](../research_directions/word-growth-2026-12-13/INVERSE.md)
also give a horizon growing with the bit length.

## The minimum of a cycle cannot have a smaller start on that cycle

Set $h=0$ and take $A-1$ to be the minimum. The suffix just
found would start below the minimum, a contradiction. Hence
the path back to the minimum needs at least 114,208,327,604
shortcut steps. The [sharper argument](../research_directions/landing-period-2026-12-13/COUNTS.md)
leaves just three possible pairs before the next threshold.

| Shortcut steps | Odd inputs |
|---:|---:|
| 114,208,327,604 | 72,057,431,991 |
| 217,976,794,617 | 137,528,045,312 |
| 228,416,655,208 | 144,114,863,982 |

All other possibilities have at least 332,185,122,221 steps and
209,585,477,303 odd inputs. This is a necessary condition with
an explicit assumption on the minimum. The first and last rows
require $A<1.621\cdot2^{71}$ by the suffix estimate. The
[balanced-word argument](short_values.md) sharpens this to
$A-1<1.332\cdot2^{71}$ and counts many small values in all three rows.

[Bařina’s verification](https://doi.org/10.1007/s11227-025-07337-0)
supplies the size hypothesis for nontrivial cycles.
[Hercher’s Corollary 29](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=20)
under its verification hypothesis already excludes the first
row. The local Lean proof separates the transfer to exact
counts from these external computations. For [the jump bounds](cycle_bound.md)
we count landings at $20\bmod 27$, a different question.

**Open question** Can the shorter path be chosen to start at a
visit to the same section as the original start? The multiplier
test alone gives no such guarantee.
