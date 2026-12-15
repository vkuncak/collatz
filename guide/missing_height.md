# What a larger return in the low bits would tell us

[Chapter 58](../lean/book/Chapter58.html) ·
[Proofs and literature](../research_report/missing_height.md)

Take any positive integer and use the usual shortcut
with unlimited precision. Watch the low nine bits.
Here is a real calculation.

| Quantity | Start | After 14 steps |
|---|---:|---:|
| Exact value | 6,291,503 | 22,674,991 |
| Remainder modulo 512 | 47 | 47 |

The remainders never reach 256 along the way.
This single **return with a gain** guarantees exact
trajectories that grow by any prescribed factor
while bit 8 remains clear. The initial value may
change for each requested factor.

## Why does one return suffice?

If bit $b$ stays zero including at the endpoint
(`Digit.ZeroRun`), the low $b+1$ bits follow the
[unsigned loop](machine_words.md). Equal endpoint
residues give a machine cycle. If that cycle had
no overflow, the small path and the large exact
path would have the same parities until the return.
The ratio of their values after adding one to each
could only decrease. So an increase forces an overflow.

Each such cycle has **expanding** parity multiplier.
Start the cycle where the fraction of odd steps
on every prefix is at least the fraction on the lap.
For any desired number of steps, lift that finite
path to a large exact start. If a lap takes $p$
steps with $q>0$ overflows, the gain at step $i$
exceeds $(11/10)^{qi/p}$. The whole class of lifts
works. See `Quiet.Families` and `Quiet.equivalence`.

If no cycle overflows, an exact run keeping bit $b$
clear attains its peak before step $2^b$. Its best
**relative** gain over all starts can therefore be
found by a finite search (`Quiet.finite`). This
limit alone would give an impractical algorithm.

## What about the original 64-bit question?

Choose $b=63$. A single example like the one in
the table would disprove unsigned termination.
The 64-bit zero basin is irrelevant to such a
return. Once past an exit a cycle with overflow
is impossible.

Here is an equivalent way to ask the whole question
without any external interval hypothesis. Is there a
single deadline by which **every** positive exact start
above one either shows bit 63 or drops below its
start? The two tests are a disjunction. The trajectory
can satisfy either one (`Quiet.test_iff`).
A small exact cycle would defeat it at its minimum.
A wrapping cycle would defeat it through arbitrarily
long growing classes.

**Open question.** Does the deadline exist at bit 63?
The [companion proofs](../lean-mathlib/CollatzAnalysis/QuietHeight.lean)
establish the equivalence. The kernel proofs check
the nine-bit example. The published interval computation
appears only in a separate conditional corollary.
