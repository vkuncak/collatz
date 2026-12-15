# Can we find the exceptions without searching the whole interval?

[Chapter 51](../lean/book/Chapter51.html) · [Full argument](../research_report/stream_search.md) ·
[Reference program](../research_directions/inverse-error-2026-12-15/streams.py)

Write $N=2^k$. Take all $2\le x<N$ and follow the
shortcut map until the first time it falls strictly
below $x$. If this always happens by a proposed deadline,
strong induction proves convergence through $N$. The
endpoint $N$ drops in one step. Failure only means that
the deadline was too early.

## The calculation in three parts

1. **Count the starts still waiting.** Each parity word
   has one address modulo $2^t$. Count those addresses in
   $[0,N)$ by [modular sums](count_dates.md). Keep just
   words whose multiplier $3^h/2^i$ exceeds one at every
   positive time $i\le t$. At $2\le t\le447$ that test
   exactly identifies the waiting set. At arbitrary
   $t$ add the small-start correction below.
2. **List them if necessary.** Instead of taking the
   difference of two ranks, keep just the suffixes
   between them while both endpoints move forwards.
   Each match supplies $x$ and the constant in the affine
   formula, hence $T^t(x)$. The rest of the orbit can
   be checked immediately. Discard the pair afterwards.
3. **Check the remaining steps.** Comparing each later
   value to the original $x$ proves or refutes the
   proposed uniform deadline. No expected stopping time
   is needed for correctness. If the answer is negative,
   save one unresolved start as a witness.

### The correction is explicit

Suppose $x$ has not dropped through time $i$. Use the
[bound on the accumulated error](../lean/Collatz/WordComparison.lean)
from our work on record heights. A disagreement with
the strict multiplier test at $3^h<2^i$ requires
$$
 2(x+1)(2^i-3^h)\le (i-h)2^i .
$$
Compute the maximum integer part of
$(i-h)2^i/(2(2^i-3^h))$ over these pairs with $i\le t$.
Only starts **strictly below** this threshold can need
a correction. Count such a start exactly when the strict
test rejected it and it still has no drop at $t$.
This gives an exact count for every $t\ge\max(k,2)$.
For example the threshold at $t=122$ is 1,052. This is
a limit on where to look. The earlier 447-step theorem
already rules out any error in this example.

### How much work? [NoLean]

For a prefix with $h$ rises and $i-h$ falls, charge one
per rise and two per fall. This determines cuts so that
**each** list is small. Requiring $2^i<2\cdot 3^h$ gives
$8(2i-h)<11i+5$ because $3^5<2^8$. The number of words
within a cost budget satisfies a Fibonacci recurrence.
Lean proves both bounds, the unique cuts, the possible
size of a window and the size bound on the correction.

For a fixed set of lengths and rise counts at the cuts,
combine four lists by two streams of pair sums.
A heap needs just one next sum for each row in one list.
The following algorithmic bounds omit polynomial factors
in $k$. The rightmost column uses the two estimates
in [Jha, Theorem 1](https://doi.org/10.5281/zenodo.25202943)
as explicit assumptions. That column includes checking
any proposed polynomial deadline $D\ge t$.
The count and space columns use neither assumption.

| Choice of $t$, rounded down | Exact count | Space | Check through $D$, conditional |
|---|---|---|---|
| $1.5k$ | $N^{0.7162}$ | $N^{0.3581}$ | $N^{0.9288}$ |
| $1.5k$, one leading word at a time | $N^{0.925}$ | $N^{0.254}$ | $N^{0.9288}$ |
| $1.91k$ | $N^{0.912}$ | $N^{0.456}$ | $N^{0.9229}$ |

In all three versions the time to report the exceptions
is bounded by the count cost plus the number reported,
up to polynomial factors. A depth-first search needs
only polynomial space. The advantage of the four lists
is saving time at long cutoffs while using less space
than storing the two full lists of pair sums.

### Do these asymptotics pay at 64 bits? [NoLean]

We cannot conclude that. The hidden polynomial factors
and the ineffective constants matter, and a successful
deadline is unknown. A small [test](../research_directions/inverse-error-2026-12-15/stream_results.txt)
illustrates the choice. For $k=18$ both versions at
$t=27$ find the same 3,443 starts still waiting. Taking
one leading word at a time reduced the largest pool of
pieces from 144 to 34 and increased the number of pairs
from 78,542 to 325,908. At $t=34$ only 2,309 remain,
but our simple implementation processes 1,148,143 pairs.
In each case the last remaining start drops at step 135.
The [bitmap search](modular_screen.md) is a useful
competitor at realistic widths.
