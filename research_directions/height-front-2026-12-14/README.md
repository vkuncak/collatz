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

## The finite answer

[The error bound](../../research_report/fall_clock.md#high-values-in-an-actual-table)
is uniform in the height, even when the initial interval is
shorter than a binary period. [RootPath](../../lean/Collatz/RootPath.lean)
proves the endpoint formula from the permitted residue.
[FiniteLimits](../../lean-mathlib/CollatzAnalysis/FiniteLimits.lean)
covers the case $N=2^t$. See [the Lean inventory](../../lean-mathlib/README.md#estimates-for-the-actual-table)
for the intervening proofs and replay commands.

For the [worked examples](central.txt) run

```sh
python3 -I -S central.py | diff -u central.txt -
```

The [script](central.py) compares direct iteration with
insertion of the affine progression for each word, including
ties and empty samples, for 1,941 choices of cutoff,
threshold and deadline. It then uses direct iteration alone
for the five central tables. The examples test conventions.
They do not establish the limit or estimate its error.

## Questions to separate

- Can the same law hold when the deadline exceeds the bit length
  by a fixed fraction?
- The number of distinct values is of order $N$ in this range.
  What is their sum? Compare typical heights sampled uniformly
  and with probability proportional to height.
- Can a rising record control any one of these counts?
  Keep the same starts and the same clock in either comparison.
