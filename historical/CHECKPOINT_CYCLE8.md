# Cycle 8 checkpoint: exact ordinal heights and bounded resets

Date: 6 December 2026. This milestone identifies precisely what the
ordinal rank measures. Two internal dependency relations now have
kernel-checked intrinsic ranks, pointwise minimality, and exact heights.

## Full arbitrary-reset abstraction

The unchanged formal cycle-6 relation permits every positive setup
reset, independent of the original input. It also permits every positive
smaller drain current, without an anchor cutoff. Its exact rank is

\[
\rho(R(r,n))=\omega r,
\qquad\rho(D(r+1,N,y))=\omega r+y.
\]

Every ordinal below omega squared occurs, and the successor-rank
supremum is omega squared. The graph admits no natural-valued strict
rank and no ordinal target below omega squared. This is pointwise
minimality and equality with the intrinsic well-founded rank, rather
than only a sufficient decreasing measure.

The limit ordinal comes from a specific source: at one fixed resolver
input the abstraction allows setup children with arbitrarily large
positive current. Their finite countdown heights are unbounded.

## Retaining a quantitative setup bound

Restrict only setup to y<=n², keeping the same carrier and other edges.
The exact intrinsic rank is then a natural number:

\[
H(R(0,n))=0,
\]

\[
H(R(r,n))=n^{2^r}+2r-1\quad(r\ge1),
\qquad
H(D(r+1,N,y))=y^{2^r}+2r\quad(r\ge0).
\]

Its range and intrinsic height are exactly omega. Setup has an attained
maximum y=n². Higher drains attain their maximal predecessor rank at
the source child, and the first drain level counts down by one. These
facts prove exactness and give an explicit longest dependency path.
For example the bounded abstraction has an attained 261-edge path
from R(3,2).

Both exact graph calculations, including the bounded formulas, are
kernel checked. The paper proof additionally covers every strictly
increasing positive setup cap g by replacing n^(2^r) with g iterated r
times. That general-cap result is not part of the formal receipt.

## Relation to actual Collatz phases

For an active odd input n>=3, write n+1=2^h a. Every checkpoint after at
least one even step following the maximal odd run satisfies

\[
y\le(3^h a-1)/2<(n+1)^2/2\le n^2.
\]

This includes an initial phase clipped at the original-target crossing.
For n=3, the full phase ends at one, while clipping returns two; both
obey the bound. The companion arithmetic module checks complete and
clipped setups and all four typed edge schemes.

Consequently the ordinary arithmetic proof places actual logical
dependencies inside the bounded graph. A complete Lean refinement of
the actual maximal-phase computation and Python transitions remains
outside this milestone. Returns are not dependency edges, and these
heights do not count total runtime or Collatz stopping times.

The unbounded abstraction's omega-squared lower bound supplies no such
necessity theorem for the actual selector or for Collatz. The natural
rank likewise proves only that certificate construction finishes with
a certificate or a gap. Universal coverage remains a separate question.

## Verification

`python3 verify_cycle8.py` passed **12 new test groups** and both experiment
jobs. The independent arithmetic implementation checked 612 finite typed
edges against both exact and comparison ranks, exact heights against a
separate successor oracle, the attained 261-edge path, symbolic levels
up to 1,000,000, and nine actual-phase examples. Symbolic checking does
not materialize enormous rank values; an optional display-size limit
is not part of the mathematical selector.

The full five-module Lean replay passed **65 public declarations**:
58 theorems and seven definitions, all 65 representation-audited.
Only the standard three kernel axioms occur under the explicit ambient
SetTheory V hypothesis and documented bootstrap assumptions. All 98
hashes recorded by formal cycles 1–7 remain unchanged.

Cumulative totals: **150 Python test groups and 355 audited Lean public
declarations**, comprising 287 theorems and 68 definitions. The current
research report and plan include the exact model comparison and the
next coverage task beyond a first insufficient terminal ladder.

Component reports:

- `collatz_ordinal/formal_cycle8/FORMAL_RESULTS_CYCLE8.md`
- `collatz_ordinal/call_height/REPORT.md`
- `collatz_ordinal/bounded_call_ranks/RESULTS.md`
