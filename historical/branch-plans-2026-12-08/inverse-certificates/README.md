# Inverse reduction certificates

Shared exposition baseline: `49de5d35927f2e383255b6ebb1693a114618f021`.

Continuation branch: `research/inverse-certificates`.

**Objective:** construct a strictly smaller positive source whose actual
Collatz trajectory joins that of an explicitly described infinite
subfamily of

\[
L_r=2\cdot3^r+1,\qquad N_r=2^{L_r}-1\qquad(r\ge1).
\]

This is a research brief, not a new construction or proof. The existing
six-phase merger covers infinitely many Mersenne exponents but only
`r=2` in this residual family. The next milestone must cover infinitely
many residual **indices**, with all source inequalities and guards proved.

We use the shortcut map `C(n)=n/2` for even `n` and `(3n+1)/2` for odd
`n`. Words are chronological, with `1` denoting an odd step. The main
report's exact source test is the common interface for direct ancestry
and mergers at later checkpoints. Intermediate values may exceed `N_r`;
the comparison remains with the original input.

[TARGETS.md](TARGETS.md) specifies the established restrictions, an
explicit candidate language outside the fixed-description exclusions,
and the quantitative gates for algebraic approximation. The first
deliverable should be an exact family definition and its unresolved
congruence, not a larger list of isolated successful words.
The draft records why both initial single-even languages fail, proves
the necessary terminal correction `100`, and leaves varying interior
even lengths in the proposed testbed. No existence claim is made.

## Established dependencies

Use the report labels `arith:integer-test`, `arith:uniform`,
`approx:anchor-depth`, `approx:word-families`,
`approx:two-phase-classification`, `approx:yu`, and
`approx:algebraic-bands`, together with the short-cofactor theorem
`approx:cofactor`. Complete derivations and exact receipts are in
`collatz_ordinal/arithmetic_reductions/` and
`collatz_ordinal/arithmetic_rounds/`. The foundations chapter
`background_approximation.tex` proves the elementary height, valuation,
and Hensel interfaces; it does not replace Rhin's or Yu's external theorem.

## Comparative literature leads

- [Paper 1, version 3](https://rstation.ai/problems/collatz/papers/1),
  *Inverse Minima and Escape to Smaller Collatz Sources*, is a lead for
  comparing prescribed-depth obstructions with escape to later common
  futures. Audit its hypotheses and supplementary certificates before
  transferring any claimed family to `N_r`.
- [Paper 15, version 2](https://rstation.ai/problems/collatz/papers/15),
  *Height and Periodic-Dictionary Complexity for Rational Collatz
  Trajectories*, is a lead for charging both dictionary size and periodic
  pieces. A lower description-complexity restriction does not itself
  construct an inverse source.

These are **unaudited comparative leads**, not dependencies. Their
statement-level comparison is recorded in
`collatz_ordinal/expository_foundations/literature/RSTATION_REVIEW.md`.
Both use odd-step exponent words: an exponent `e` corresponds to shortcut
block `10^(e-1)`. Normalize that convention before comparing depths,
division budgets, heights, or complete phases.
