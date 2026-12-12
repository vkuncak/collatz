# Shifted runs and the transition problem

We keep the original first return to $20\bmod27$ or 1. [S40–S42](../odd-landing-2026-12-12/README.md)
introduced two compressed maps, one on the class $83\bmod128$ and
one on its subset $H$. The question now is whether local decreases
combine into a well-founded argument over actual transitions.

## Research log

1. [A shifted exponent drop](RUN.md) on arbitrarily long increasing
   runs of both maps. The switch to the next branch can raise this
   measure. This gives a reason to accelerate the run and test the
   remaining transitions. [Numerical replay](check_run.py).

2. [Exact acceleration in Lean](ACCELERATION.md). The skip removes
   any number of guarded steps, preserves the convergence and cycle
   questions, and projects the least period by counting visits.

3. [Arbitrary finite expansion choices in Lean](REPLAY.md) with
   constant shifted valuations, even after acceleration. A
   [general obstruction](OBSTRUCTION.md) applies to finitely many
   polynomial valuations and congruence guards. It concerns a
   specified class of ranks and deadlines. [Checks](check_obstruction.py).

These are partial results. Universal convergence remains open.
