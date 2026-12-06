# Guarded switching integrates with the existing exact ranks

The cycle-3 structural selector is a fixed deterministic total function
returning either a valid class certificate or an explicit gap. Its direct
grammar and single actual-phase transfer are nonrecursive. Thus it meets
the hypotheses of the cycle-2 natural-ranking construction without changing
any earlier ranking code.

Both rewrite schedules reach1 from the eight previously highlighted gaps:
31,39,47,59,63,71,79,91. The previous run95→91 can consequently continue
to1. The selector still reports gaps at159 and at1819, the second member
of the unbounded local-reset family.

The replay also retains7 and27 as regression inputs. All runs stop at1;
fallback search is disabled. Every rewrite and certificate renewal is
checked under the exact work potential, the ordinal rank below omega²,
and the natural-number rank. Rightmost schedules exercise renewals with
residual administrative work.

These are selected finite replays. They do not imply universal coverage.
The general natural-ranking proof remains the one in
integration_cycle2/RESULTS.md; no new hypothesis of global termination is
introduced by using the extended selector.

Reproduce:

    python3 -m unittest collatz_ordinal.integration_cycle3.test_integrated -v
    python3 -m collatz_ordinal.integration_cycle3.experiments
