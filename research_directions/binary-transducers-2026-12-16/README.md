# Sequences of binary Collatz transducers

## 1. Two clocks, 16 December 2026

The [report](../../research_report/binary_transducers.md) proves the
exact state count in the least-significant-bit-first deterministic
model with final output. The [guide](../../guide/binary_transducers.md)
works through an example. The terminal word is part of the machine.
Excluding it, changing direction or switching to a synchronous
automaton on pairs changes the problem.

Run from this directory with Python 3.12, assertions enabled.

~~~sh
python3 -I -S machines.py
~~~

[The script](machines.py) compares raw composition of elementary
transducers with the arithmetic construction by traversing all
reachable pairs, including both outgoing transitions and the end
output. It refines partitions of the raw product by output and
successor class, through 8 shortcut or 12 ordinary steps. This is
a check of the construction. The proof allowing arbitrary delays is
in the report. Independently check every positive input below 1024
through 16 steps of each clock against integer iteration.

| Clock and horizon | Reachable product | Refined | Formula |
|---|---:|---:|---:|
| Shortcut 4 | 271 | 135 | 135 |
| Shortcut 8 | 65,791 | 9,995 | 9,995 |
| Ordinary 4 | 47 | 20 | 20 |
| Ordinary 12 | 33,065 | 1,261 | 1,261 |

## Prior work and the two models

* [Klaedtke](https://arxiv.org/abs/cs/0506008), §3, studies automata
  for Presburger formulas on aligned tuples. The graph of one step
  and that of each fixed power are Presburger-definable. A recognizer
  checks a supplied answer. To stream the answer from a single input
  we give the actual carry transitions.
* [Caucal and Rispal, On the Powers of the Collatz Function](https://doi.org/10.1007/978-3-031-81202-6_8)
  give explicit transducers for powers. Their
  [author manuscript](https://www-igm.univ-mlv.fr/~caucal/Accepte.pdf)
  §2, especially pp. 5–7, shows the five-state binary ordinary
  machine and illustrates the difficulty of describing the reverse
  binary products uniformly, including for the shortcut. Read that
  discussion as motivation for their change of representation.
  Their Theorem 1 uses direct base 3 for the shortcut and Theorem 2
  includes direct base 6 for the ordinary clock. See also
  [Synchronizable functions on integers](https://arxiv.org/abs/2205.14018).
  Here we keep reverse binary, allow delayed output and a final
  word, and identify every distinct remaining function. We make no
  claim to the first transducer for Collatz or to bibliographic priority.
* [Esparza, Raskin and Welzel-Mohr](https://arxiv.org/abs/2205.03060)
  consider **length-preserving** transitions and regular initial sets.
  Their Theorem 10 and Corollary 11 in the extended version compute
  regular overapproximations by intersecting inductive invariants.
  The bound counts clauses per invariant at each length, not literals.
  This suggests a separate question. How many clauses are needed to
  rule out a chosen bad pattern at every width? One must explicitly
  track escape from a padded width or specify a wrapping machine.
  Dropping all overflowing transitions can lose a path that later returns.
* [Shallit and Wilson and Stérin](../sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md#sw92-jeffrey-shallit-and-david-wilson)
  concern inverse languages. Their fixed odd-step budgets allow varying
  numbers of falls. Here we prescribe the total clock and vary the target.

## What to keep

The part before the last clock tick measures collisions in the
[height problem](../../lean/book/Chapter16.html). Adding $2^d$ to
each residue moves it to the $(d+1)$-bit band and translates every
endpoint at fixed $h$ by $3^h$. Thus the counts there are exactly
$D_{d,h}$, with the fall count $d-h$. The expensive part after the
last tick is present even on a single long climb. Next separate
that cost from recognition of a graph, a safety property, or an
unbounded first return. No run of constant improvements is active.

## 2. A minimal list in Lean

[PR #76](https://github.com/vkuncak/collatz/pull/76) opened at
`f2a1f32f663bc5012e5cf9b64ce3dc764e08c352`. From `lean/` run

~~~sh
lake build Collatz.StreamMinimum
lake env lean CheckStream.lean
lake env leanchecker -v Collatz.StreamStep Collatz.StreamRun Collatz.StreamSlope Collatz.StreamUnique Collatz.StreamStates Collatz.StreamList Collatz.StreamCarry Collatz.StreamSize Collatz.StreamMinimum
~~~

All nine modules replayed. [Axiom receipt](../../lean/stream_verification.txt).
The book and reader checks passed with 634 modules, 713 results
and 1,318 register entries. The minimum concerns input-deterministic
machines. A graph recognizer or a nondeterministic transducer calls
for a separate argument.
