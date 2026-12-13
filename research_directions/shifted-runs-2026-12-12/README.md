# Shifted runs and the transition problem

We keep the original first return to $20\bmod27$ or 1. [S40–S42](../odd-landing-2026-12-12/README.md)
introduced two compressed maps, one on the class $83\bmod128$ and
one on its subset $H$. The question now is whether local decreases
combine into a well-founded argument over actual transitions.

## Where to start

[Formal statements and current checks](../../lean/README.md#sequences-and-record-predecessors)
include a short axiom check. The general counting, carry-graph and
cycle-complexity arguments below are written proofs.

* [The all-depth result](STRIP.md) bounds the deficit by 17 at
  every prefix of a least path, independent of the number of
  records. Least sources have exponentially decreasing density.
* [Two canonical predecessors](DOUBLE.md) work on the full two-step
  image. [Three records](TRIPLE.md) require a different argument.
  Five states give densities $3/19$ for outputs and $32/101$ for
  least sources.
* [How many letters must change?](MECHANICAL.md) and
  [distinct factors on a cycle](TWO_SIDED.md) use a low state
  and the earlier complexity window to rule out near-mechanical cycles.
* [Digit counts and ordinal rankings](WINDOW_RANK.md) resolves
  the earlier fixed-window question for every length. The same
  obstruction works on a single genuine landing, even in indices.
* [Exact counts in arbitrary progressions](COUNTS.md) gives the
  extension to every modulus, a counting formula and a quantitative
  estimate of residue bias.
* [Prescribed first arrivals](PASSAGE.md) strengthens the expansion
  construction. All five maps can terminate after any finite
  choice of growth branches. Lean also fixes the odd count and
  allows every sufficiently late exact physical time.

* For the new computable map, see [the two clocks](CLOCKS.md).
  It uses $9n-1$ as the physical state and admits exactly two
  growing branches. The [inverse and period formula](RECORD.md)
  are especially useful for following a candidate cycle.
* For the strongest consequence for the original $20\bmod27$
  section, see [the cycle bound](TRANSITIONS.md#a-stronger-asymptotic-bound-on-cycles).
  The number of visits grows faster than the logarithm of the
  period along any family of longer and longer hypothetical cycles.
* For pointwise descent, [the explicit window](WINDOW.md) applies
  to all sufficiently large integers under a local complexity
  hypothesis. [The estimate for unrestricted switches](SWITCHES.md)
  needs no such hypothesis, and limits concentration of odd steps.

[Later finite-prefix checkpoint](../certified-prefix-2026-12-12/README.md)
on the same PR. A separate kernel replay verifies convergence
through $2^{22}$ for the original shortcut map and its ordinary
counterpart. [The timing comparison](../certified-prefix-2026-12-12/COST.md)
uses the same cutoff and a separate native example.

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

10. [Unrestricted intervening switches](SWITCHES.md) control
    any fixed number of selected odd runs and, by a counting
    argument, all runs above a fixed macroscopic threshold.
    On any orbit from a fixed integer, the largest fixed number of
    runs together occupy at most $1-1/\log_2 3+o(1)$ of the odd
    steps. [Lean identities](../../lean/Collatz/ShiftBridge.lean)
    and [exact checks](check_switches.py) support the written
    asymptotic argument.

11. [Distributed growth on actual integers](SPREAD.md). Even with
    every sufficiently long factor distinct and both shifted
    valuations bounded, arbitrarily long specified runs of growth
    occur for the landing map and both accelerations. The horizon
    grows with the bit length of the source. [Checks](check_spread.py).

These are partial results. Universal convergence remains open.
The [last assessment](SPREAD.md#assessment) explains the main
remaining gap for high-complexity paths at a specified source.

## Reproduce

From `lean/` with the pinned Lean 4.37.0-rc1 toolchain, run

```sh
lean --version
lake build Collatz Collatz.Sparse Collatz.BinaryCount Collatz.PeriodicBounds Collatz.ThreeHalves Collatz.SingleClass Collatz.Replay Collatz.InducedBound Collatz.InducedPeriod Collatz.LastCopy Collatz.ShiftBridge
lake env lean CheckShift.lean
lake env leanchecker -v Collatz
```

[The receipt](../../lean/shift_verification.txt) covers the
66-module kernel replay. All 57 reports in
[CheckShift.lean](../../lean/CheckShift.lean) list only the standard
axioms `propext`, `Classical.choice` and `Quot.sound`.
The analytic proofs in this folder are outside that verification.

From this directory, with Python 3.12 and the standard library, run

```sh
set -e
for check in check_*.py
do
  printf '\n%s\n' "$check"
  python3 -B "$check"
done
```

[Recorded output](checks.txt) for all twelve checks. These finite
runs test the formulas and sample paths. They cannot supply the
ineffective thresholds in the Diophantine arguments.
