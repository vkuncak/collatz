# High odd density does not supply a uniform local-complexity bound

This is an elementary obstruction to a proposed inference, not an actual
residual trajectory and not a counterexample to paper 173. It explains
why the new finite descent theorem still needs arithmetic information
about its specified source.

## Proposition

For every integer K>=2 and every sufficiently large integer m, put n=3m.
There is an explicitly constructible binary word w of length Kn such that

\[
 |w|_1\ge\frac23|w|,
 \qquad p_w(n)\ge (K-1)m+1=\frac{K-1}{3}n+1.
\]

Consequently no constant A, independent of K, bounds p_w(n)/n for
all words with this high odd density. In particular a failure of the
report's odd-count bound does not, on its own, imply the local-complexity
hypothesis needed by the finite descent theorem.

## Proof from a finite graph

A binary de Bruijn cycle of order m is a cyclic list of 2^m bits in which
each binary word of length m occurs once. To construct one, take the
directed graph on the (m-1)-bit words, with each m-bit word an edge from
its prefix to its suffix. Each vertex has two incoming and two outgoing
edges, and the graph is strongly connected: appending the desired target
bits reaches that vertex. An Euler circuit therefore exists. One can
prove this last assertion directly by following unused edges until a
closed walk forms, then splicing in closed walks of unused edges; equal
in- and out-degrees prevent getting stuck away from the current start,
and connectedness ensures that every remaining edge can be spliced in.
Reading the edge bits around the circuit gives the required cycle.
This is the classical de Bruijn construction; the cited original paper
is historical background, while the existence argument needed here is
included in full.

Append the first m-1 bits of the cycle to linearize it. If
Km<=2^m+m-1, its prefix u of length Km has exactly (K-1)m+1 distinct
length-m factors. For each fixed K that inequality holds for all
sufficiently large m.

Apply the injective equal-length code

\[
 0\longmapsto110,\qquad 1\longmapsto111.
\]

The resulting word w has length 3Km=Kn and at least two ones per
three-bit block. Distinct length-m factors of u give distinct aligned
length-3m factors of w. Counting just these aligned factors proves the
claim. Choosing K>3A+1 makes the displayed lower bound exceed An.

## What this does and does not rule out

The construction uses words with at least 2/3 ones, which is larger than
the 17/32 proportion in the residual balance target. Thus high odd
frequency and many different long factors can occur together.

Every finite binary word is realized by a residue class of positive
integer starts, by the report's finite parity-cylinder theorem. That fact
does not put the realizing start at the height scale 2^n required by
paper 173: a prescribed prefix of length Kn can need about Kn binary
digits. Nor does it identify the start with the canonical checkpoint
H_r at its own growing horizon. The construction therefore rules out
only an inference based on odd counts alone.

A successful application needs a relation between source height and the
ordered parity word. It could establish an actual factor-count bound,
a stronger source-dependent compression theorem, or a different
arithmetic certificate covering complex bad words.

## Source and finite controls

N. G. de Bruijn, A combinatorial problem, Proceedings of the Section of
Sciences of the Koninklijke Nederlandse Akademie van Wetenschappen te
Amsterdam 49(7) (1946), 758--764.
Institutional record: https://research.tue.nl/en/publications/a-combinatorial-problem/
Original publisher PDF in the institutional repository:
https://pure.tue.nl/ws/portalfiles/portal/4442708/597473.pdf

verify_biased_words.py checks the explicit Euler construction through
order12, all stated factor counts at its recorded finite parameters, and
several positive-integer cylinder realizations. The arbitrary-parameter
claim rests on the written proof, not on these finite checks.
