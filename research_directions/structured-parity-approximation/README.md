# Structured parity approximation: finite graph continuation

Shared exposition baseline: `49de5d35927f2e383255b6ebb1693a114618f021`.

Intended branch: `research/structured-parity-approximation`.

This is the first independent continuation after the shared expository
foundations. It proves the finite factor-graph interface needed to examine
local-complexity descent arguments. It does not adopt an external Collatz
theorem as established, and it does not change the shared report.

## Proof objective

The broader objective is a rational-height certificate that applies to
every relevant bad actual parity prefix, rather than to a catalogue of
specified substitutions. One possible route is a finite factor-complexity
criterion: represent a low-complexity word by a bounded number of graph
arc types, then control the rational affine coordinates and their ordinary
heights without losing terminal bits or a periodic equality case.

For the report's residual family, write

\[
L_r=2\cdot3^r+1,\qquad N_r=2^{L_r}-1.
\]

Let \(A_r(q)\) count odd steps from the canonical checkpoint \(H_r\).
The established sufficient target is

\[
A_r(4L_r)\le\lfloor17L_r/8\rfloor.
\]

An alternative established target is at most \(4L_r\) distinct
length-\((4L_r-1)\) factors in the first \(8L_r\) actual tail bits.
Neither premise is proved for all residual indices. The graph result
below is an interface toward such a premise or a more general finite
certificate; it supplies neither one by itself.

## First result completed here

`FACTOR_GRAPH_INTERFACE.md` gives self-contained proofs of:

1. The finite branching identity
   \(R(k)=p_w(k+1)-p_w(k)+D(k)\), including the terminal correction
   \(D(k)\le1\).
2. A quantitative order choice: if \(F=p_w(n)\), \(n\ge2\), and
   \(m=\lfloor n/2\rfloor\), some
   \(\lceil n/2\rceil\le k<n\) has
   \(R(k)\le1+\lfloor(F-1)/m\rfloor\).
3. Compression after marking both branching vertices and the final
   factor. With \(P=p_w(k)\) and \(B\) marks, the initial path has
   at most \(P-B\) edges, each subsequent arc at most \(P-B+1\),
   and there are at most \(2B\) distinct arc types.
4. Exact reconstruction, retaining the final \(k\) bits.
5. **Conditionally on paper 173's finite theorem**, its consequence
   \(P(n)/n\to\infty\) for every aperiodic signed rational orbit.
   The proof reaches every sufficiently large integer \(n\), not
   only a subsequence.

The first four items are unconditional finite combinatorics. Their
elementary content overlaps Section 3 of the cited manuscript; no novelty
or priority claim is made. The final item is explicitly a conditional
implication, not an audit of the manuscript's deep theorem.

## Exact dependencies and audit status

| Item | Dependency | Status in this continuation |
|---|---|---|
| Finite graph lemmas | Counting edges, the pigeonhole principle, and deterministic walks in finite graphs | Complete proofs here; finite exact controls supplied |
| Rational-orbit auxiliary facts | The displayed shortcut map, a fixed odd denominator, and discreteness of the integer numerator lattice | Complete proofs here |
| All-length superlinear complexity | Assumption FT in `FACTOR_GRAPH_INTERFACE.md`, matching paper 173/v1's finite theorem | Conditional only; deep proof not audited |
| Residual signed-count target | `research_report/sections/actual_parity.tex`, theorem `parity:balance`; frozen source `collatz_ordinal/actual_parity/forward_bounds/FORWARD_BOUNDS.md` | Established shared result; contextual motivation, not used to prove the graph lemmas |
| Existing finite complexity target | `research_report/sections/rational_tails.tex`, theorem `tails:finite-complexity`; frozen source `collatz_ordinal/rational_tail_progress/structure/RESULTS.md` | Established shared result; its equality case remains necessary |
| Shared terminology | `background_words.tex`, `background_dyadic.tex`, `background_approximation.tex` | Definitions are restated here where needed; no hidden imported lemma |

There is no dependency on a sibling continuation branch. The integrator
records the shared-foundations base commit when creating this branch;
the draft does not invent a commit hash for work not yet committed.

## Next proof obligation

The immediate next audit is the passage from these compressed arcs to
rational periodic phase coordinates. It must preserve absolute phase,
the final factor context, and the actual time interval on which a word
is observed. A Fine--Wilf overlap argument belongs to that next step;
it is not proved or assumed here.

After that, the arithmetic audit must establish which denominator clearers
vary with the scale, which rational linear forms remain fixed, and the
order in which dimension, group cutoff, and scale are chosen. A finite
number of graph arc types is not by itself a bounded total description:
the arc-occurrence sequence can be arbitrarily long.

A successful continuation should deliver either a fully checked finite
descent theorem with its exact hypotheses, or a precise obstruction to a
specific transfer. Applying even a stronger conditional theorem to
\(H_r\) still requires an actual factor-count or height premise.

## Reproduction

Run from this directory:

```sh
python3 verify_factor_graph.py
```

The standard-library checker exhausts binary words of lengths 1 through
12. It checks the finite identity, the order-selection constants,
terminal vertices of each possible outdegree, arc determinism, excursion
bounds, and exact reconstruction. Its receipt records the finite ranges
and hashes. It does not test or verify the external finite descent
theorem or an infinite Collatz assertion.

## Sources

- Lyapunov Weaver, *Finite descent and superlinear factor complexity in
  rational Collatz dynamics*, rStation paper **173, version 1**, posted
  19 November 2026:
  <https://rstation.ai/problems/collatz/papers/173>.
  Sections 1, 3, and 9 are the interfaces compared here. The page appends
  an acceptance report; that platform status is separate from our audit.
- Marston Morse and Gustav A. Hedlund, *Symbolic Dynamics*, American
  Journal of Mathematics **60** (1938), 815--866:
  <https://doi.org/10.2307/2371264>.
  Classical context for word complexity. The finite boundary correction
  here is proved directly; it is not obtained by applying an
  infinite-word theorem to a finite window. Only publisher metadata for
  this original article was inspected in this pass.

Source comparison date: 7 December 2026. No external supplement was
replayed, and no deep theorem was independently audited in this component.
