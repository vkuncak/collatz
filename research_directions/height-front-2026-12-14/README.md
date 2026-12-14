# High values in a finite table

[Guide](../../guide/fall_clock.md#the-precise-binomial-input) ·
[Proofs](../../research_report/fall_clock.md#what-lean-needs-from-the-binomial-law) ·
[Chapter 13](../../lean/book/Chapter13.html) ·
[Earlier work](../fall-clock-2026-12-14/README.md)

Start with each $0\le x<N$ and take $0$ through $t$ shortcut steps.
Count a value only once even if several paths or several columns
contain it. We want to know how **many** very high states appear and
**when**. See [the separate record problem](../../research_report/fall_clock.md#the-64-bit-example)
for the largest single entry.

## A conditional transfer and an unconditional comparison

The inverse profile gives the limiting count at fixed time and
threshold as $N$ increases. The [finite comparison](../../lean-mathlib/CollatzAnalysis/BinomialBounds.lean)
bounds changes with time using sums of two translated functions.
The [expansion](../../lean-mathlib/CollatzAnalysis/BinomialExpansion.lean)
identifies the exact binomial probabilities. No probabilistic
hypothesis enters either proof.

[Splitting the deadline](../../lean-mathlib/CollatzAnalysis/SplitWindow.lean)
into two parts gives enough room to use the two earlier quadratic
estimates. The [transition](../../lean-mathlib/CollatzAnalysis/Transition.lean)
then uses one external theorem on the binomial distribution. The normal
limit is established mathematics. The reduction to it for overlapping
Collatz paths is the part being checked here. For scope and literature
see [the report](../../research_report/fall_clock.md#which-normal-distribution-is-this).

## Questions to separate

- How well does the profile predict the actual count with $N=2^t$?
  Rounding once for each residue modulo $3^t$ can lose more than
  the whole sample. Try rounding only for words that reach the level.
- The number of distinct values is of order $N$ in this range.
  What is their sum? Compare typical heights sampled uniformly
  and with probability proportional to height.
- Can a rising record control any one of these counts?
  Keep the same starts and the same clock in either comparison.
