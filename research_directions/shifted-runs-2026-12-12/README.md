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

4. [Exit tests](EXIT.md) give a sharp two-run descent test and a
   merger from the original threshold. Five smaller sources settle
   over half the 21-bit exits uniformly in run length, yet can all
   be delayed. [Checks](check_exit.py). The
   [joint growth theorem](TRANSITIONS.md) instead keeps the size
   of the initial integer across any fixed number of separated
   events. The Subspace Theorem and a logarithmic forms bound give
   a superlogarithmic count of section visits along any family of
   nontrivial cycles of growing period. [Checks](check_transitions.py)
   cover the elementary formulas only.

5. [Two clocks at $9n-1$](CLOCKS.md) isolate exactly two expanding
   rules. Lean verifies sharp contraction bounds for all remaining
   branches and convergence equivalence for each map. The
   [record decomposition](RECORD.md) gives the smallest inverse,
   a rotation formula for escaping trajectories and the exact
   cycle correspondence. [Direct checks](check_record.py).

6. [The joint binary and ternary estimate](JOINT.md) bounds the sum
   of the logarithms of the $2,3$-parts, including at the entries
   of separated guarded runs. [Checks](check_joint.py). The fixed
   event count includes hidden events. Separately, Lean now verifies
   [the canonical suffix](../../lean/Collatz/Canonical.lean),
   [the least inverse and induced map](../../lean/Collatz/Induced.lean)
   and [the exact record period](../../lean/Collatz/RecordPeriod.lean).

7. The [canonical contraction and period proofs](CLOCKS.md#a-stronger-contraction-after-keeping-only-the-smallest-sources) give
   $7C(n)\le4n$ at every strict projection and preserve the least
   period. The [arithmetic estimate](DICTIONARY.md) bounds the
   length of growth described by a fixed number of powers, charging
   each distinct base only once. [Checks](check_dictionary.py).

8. [An explicit window for finite descent](WINDOW.md) gives
   $K>1+A\log_2 3$ for integers in the report's local complexity
   theorem. The starting-height threshold is still ineffective.
   [Checks](check_window.py) at the actual checkpoints $H_r$ all
   show descent for $1\le r\le9$, yet **none** meets the sufficient
   factor-count test. A [plateau argument](PLATEAU.md) gives an
   elementary alternative with a short cycle. [Checks](check_plateau.py).

9. [Rational extension](RATIONAL.md) to the report's full
   denominator range $d\le|x|^b$, with a sufficient multiplier
   $K>1+\kappa A+(3\lfloor A\rfloor+3)b$, $\kappa=\log_2 3$.
   [Graph checks](check_rational.py). Lean verifies the
   [last-copy parse](../../lean/Collatz/LastCopy.lean) and the
   arithmetic transfer of its bound, independently of the
   asymptotic estimates.

These are partial results. Universal convergence remains open.
