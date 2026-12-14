# Comparing the research questions

14 December 2026 · [Guide](../../guide/fall_clock.md) ·
[Report](../../research_report/README.md) · [Continuation](../../CONTINUATION.md)

The report, its supplements and the indexed results suggest three
questions with different obstructions. The [two-hour rule](../../AGENTS.md#research-goals-and-the-two-hour-rule)
also applies between sessions. No sequence of constant refinements
is active at this checkpoint.

## Which rows need to be followed?

The [counter theorem](../../research_report/fall_clock.md#one-counter-for-all-bands)
selects one time on each row of a block. A longer safe block
would still leave $2^{k-1}$ rows. To eliminate starts, use the fact
that any strict band record stays above the whole band at **every**
positive time on the way to the record. This is a stronger condition
than a large endpoint.

Combine three earlier ideas.

* [Small changes to a map](../../research_report/sections/landing_modify.tex)
  and [the ballot estimate](../../research_report/sections/landing_ballot.tex)
  explain the relevant word counts. Here the original map is fixed.
  A prefix of length $k-1$ specifies exactly one $k$-bit start.
* [The fixed-time problem](../word-growth-2026-12-13/FIRST.md)
  supplies an explicit record to beat. For a given deadline work
  backwards from that height using the maximum possible remaining
  growth. Count the allowed falls, then test the actual parities.
* [Optimal prefixes](../../research_report/sections/optimal_prefixes.tex)
  use a particular balance and a particular family of rivals.
  For the running maximum, **any earlier arrival from the same
  band** rules out a later win along that suffix. There is no
  balance constraint here.

First seek exact implications with no external verification bound.
Give both upper and lower counts for the filter when possible.
Counting possible winners in a relaxation is different from
counting winners or proving that a large exponent is attained.

## What makes high excursions possible?

[The time envelope](../../research_report/fall_clock.md#a-time-estimate-for-height-at-every-deadline)
reduces the power-gain question to excess time at a fixed fall
count. The [cost of an ordered word](../../research_report/fall_clock.md#the-cost-of-the-order-of-a-word)
explains how much height a given arrangement loses. Neither
constructs a low-valued representative with many coordinated
climbs. A [local change](../../research_report/sections/critical_reassessment.tex)
can allow arbitrarily long expanding behaviour on actual
congruence classes. The cost of specifying the start matters.
Compare results at fixed $k$, fixed time, fixed fall count and
fixed target before changing the numerical cutoff again.

## Can a trajectory escape?

A bound on how long an orbit can stay above the top of its
starting band would address another question altogether.
A divergent orbit must make a last departure across every
sufficiently large dyadic boundary. An eventual cycle cannot
make such departures at unbounded heights. Investigate this
distinction together with [the late behaviour of the fall clock](../../research_report/fall_clock.md#reading-cycles-and-escape-from-times-alone)
and [the finite tuple test](../optimal-prefixes-2026-12-13/TUPLES.md).
A proof of boundedness still needs an independent exclusion of
nontrivial cycles to yield convergence.

The [landing induction](../../research_report/sections/critical_reassessment.tex)
asks for a smaller source in a fixed residue class. A statement
about extremal heights need not supply such a source. In particular
the two-step image from $83\bmod128$ is already the whole index set.
Any application there must carry source size along with the word.