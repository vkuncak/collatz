# Structured parity approximation: finite descent and actual affine coordinates

Branch: research/structured-parity-approximation.
The shared exposition from PR #8 is merged into this branch.
The inverse-certificate and actual-parity continuation branches are independent.

## Established in this continuation

The ordinary mathematical audit of Lyapunov Weaver's rStation paper
173, version 1, is complete. The finite local-complexity descent theorem
is reconstructed in the report, using the published finite-rank
unit-equation and rational Subspace Theorems. No gap was found in the
audited argument. This is a written proof reconstruction and independent
component review, not a formal verification or a computation of its
qualitative constants. The theorem remains attributed to its author.

For fixed \(A>0\), \(0<\eta\le1\), and \(b\ge0\), the theorem supplies
\(K,X_0\) such that a sufficiently large signed rational start \(x\)
with reduced odd denominator \(d\le|x|^b\) descends below
\(|x|^\eta\) within \(Kn\) steps if its first \(Kn\) bits contain at
most \(An\) distinct length-\(n\) factors, where
\(n=\lfloor\log_2|x|\rfloor\).

The continuation includes:

- Self-contained finite graph and periodic-phase arguments, retaining
  the final factor and actual observed horizon.
- The finite-expression field, persistent basis, real-size adaptation,
  and fixed rational shifted forms in the two Subspace-Theorem uses.
- The all-length consequence \(P(n)/n\to\infty\) for every aperiodic
  signed rational orbit, and irrationality for nonperiodic words with
  finite lower complexity ratio.
- Exact transfers to the residual family, preferably by applying the
  theorem at \(N_r\) and accounting for the canonical prefix.
- A stronger all-prefix odd-run inequality from the established
  late-repetition theorem. This extends the older early-window
  run-count result; it is not the first run-divergence result.
- An alternative one-application Subspace-Theorem obstruction for short
  unit sums, useful beyond words with bounded run counts.
- Explicit countermodels showing why high odd density does not imply
  low factor complexity, and why small moving-coordinate heights do not
  replace a fixed finite coordinate list.

The detailed status, sources, proofs and finite checks are in
[paper173/](paper173/). The first finite graph component remains in
[FACTOR_GRAPH_INTERFACE.md](FACTOR_GRAPH_INTERFACE.md).

## The exact remaining premise

For the residual family
\[
L_r=2\cdot3^r+1,\qquad N_r=2^{L_r}-1,
\]
let \(A_r(q)\) count odd steps from the canonical checkpoint
\(H_r=(3^{L_r+2}+c_r)/64\), with \(c_r=29\) or \(13\).
The established sufficient target remains
\[
A_r(4L_r)\le\lfloor17L_r/8\rfloor.
\]
An independent explicit criterion uses at most \(4L_r\) distinct
length-\((4L_r-1)\) factors in the first \(8L_r\) actual bits.
Neither premise has been proved for all residual indices.

For the newly audited theorem, \(n=L_r-1\) at \(N_r\). Appending
the canonical prefix increases the length-\(n\) factor count by at
most \(n+6\), and hence by at most \(4n/3\) for \(r\ge2\).
An actual factor bound \(An\) on the required tail window would
therefore permit use of the theorem with \(A+4/3,\eta=1,b=0\).
The unknown \(K\) determines that window; choosing \(A\) after
seeing \(K\) would make the hypothesis vacuous.

## Strongest immediate research target

Assume a sequence of actual residual trajectories avoids the required
decrease. Derive a fixed finite list of rational affine coordinates for
actual blocks whose lengths are proportional to logarithmic input
height, with a strict weighted real-size gap and a uniform height
bound. The list and its cost must be fixed before selecting the number
of blocks used in the divisibility contradiction.

Low factor complexity supplies such a list in paper 173. A different
source-specific arithmetic identity might do so here. Uniform
coefficient heights alone do not suffice: the artificial recurrence
in paper173/subspace/NEXT_INTERFACE.md starts at the exact \(H_r\),
keeps positive integer states above it, and has the desired size and
divisibility properties, while failing the actual parity guards.
A useful next lemma must retain those guards.

The run-count bounds restrict actual prefixes unconditionally, but
give no upper bound on their odd density. The finite descent theorem
provides no numerical \(K\), \(X_0\), or finite exceptional range.
No uniform residual descent or universal Collatz coverage is claimed.

## Reproduction and proof scope

The original graph checker is:

    python3 research_directions/structured-parity-approximation/verify_factor_graph.py

The component README lists additional exact algebra, geometry, run,
and countermodel controls. Their receipts state finite ranges.
They check interfaces in the written proofs; they do not replace
infinite subsequence arguments or the imported deep theorems.
All historical research and Lean artifacts retain their original scope.

Source comparison and review date: 7 December 2026.
