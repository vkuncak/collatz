# Actual survivor constraints and the missing source cover

Date: **8 December 2026**. Baseline: merged PR #29, main at
`2276b243f2dfa5555e2abce3d4abfb1e8b108393`.

This continuation investigates the missing bridge from the proved
interrupted-envelope exclusions to the actual prescribed trajectory.
It obtains exact cover diagnostics and new necessary arithmetic
conditions for a survivor. **It does not prove an actual qualifying
cover, a contrary occupation or prime-support upper bound, or uniform
coefficient crossing.**

The complete source progression, original Mersenne descent target,
certified sixteen-valuation prefix, horizon, critical total, feasibility
conditions, and no-suffix central band remain unchanged. A band is a
range of candidate endpoints to exclude; enlarging or defining one does
not prevent descent or prove that every possible survivor lies there.

## What is proved

### 1. The actual-cover condition has an exact normal form

The [cover analysis](cover/CANONICAL_CAP_COVERS.md) treats gaps and both
parities of interval starts. A length-two block is eligible exactly when

\[
S_i\le U_{i-1}+1,\qquad S_{i+1}\le U_{i-1}+2.
\]

Every longer valid even cap splits into eligible pairs. Therefore the
maximum possible number of capped positions is twice the maximum matching
size of this path. In particular,

\[
K_{\max}\ge\max\{0,d-E_0-E_1-1\},\qquad d=\lfloor3m/4\rfloor.
\]

This links capacity directly to the existing shallow-occupation counts.
A separate linear dynamic program optimizes the published score
`108477K-1530000J-60000G`, including the final unexposed gap. Full-prefix
partitions have an optimal longest-block greedy rule when they exist,
but **one locally invalid pair can defeat every such partition**.

These algorithms certify a supplied prefix's cover condition; executing
them on an actual finite orbit is not a uniform source theorem. The
existing formal slack-one central-band family has too little cover
capacity by the cut, and every valid block has length at most ten. It
cannot meet the published restart-cost criterion. Actualness of that
formal family remains unasserted.

### 2. Coefficients determine actual state order on this horizon

The [order theorem](dynamics/ORDER_RIGIDITY_AND_RETURNS.md) proves

\[
(3N)^{10}\ge h^{10}T^{133}
\quad\Longrightarrow\quad
\operatorname{sgn}(y_j-y_i)
=\operatorname{sgn}(3^{j-i}/2^{S_j-S_i}-1)
\]

for an actual segment above `N`, with odd length at most `h` and total
valuation at most `T`. It uses the exact positive product correction and
the report's already attributed Rhin separation bound.

The budget holds throughout the retained guarded horizon because
`S_h<4L` and `2^L-1>L(4L)^14` for `L>=163`. Thus all those actual odd
checkpoints are distinct, their state order equals the lexicographic
order of `(delta_i,theta_i)`, and the preceding necessary coefficient
sign changes become actual strict extrema of the selected shallow-visit
subsequence.

An explicit consequence of the earlier substitute-source construction
shows that arbitrarily many such extrema can coexist with only the two
return types `(1)` and `(2)`. This is a limitation of a generic dynamical
argument, not a prescribed-source counterexample.

### 3. A survivor needs growing prime support at its shallow visits

Let `sigma_sh(r)` count distinct primes in the union of the factorizations
of `y_i+1` at the selected shallow visits. The
[support theorem](source/SHALLOW_PRIME_SUPPORT.md) proves

\[
\boxed{\quad
\sigma_{\rm sh}(r)\ge
\max\left\{0,\left\lfloor\frac{3r-866}{32}\right\rfloor+1\right\}.
\quad}
\]

For every nonbase certified parameter this implies
`sigma_sh(r)>=floor(r/16)`. The count concerns the union, not every
individual state. The proof uses many short nonzero-defect returns,
their now-proved distinctness, and the published Beukers--Schlickewei
two-variable unit bound. The fixed coefficient pair costs one additional
group rank; no coefficient primes are silently declared free.

If an independent source theorem bounded this union by `sigma_0`, the
condition `3r>=32 sigma_0+866` would exclude the central band. That
upper-bound premise is not established here.

### 4. Many visits escape even moderately growing prime pools

The [general escape theorem](NEAR_TARGET_PRIME_ESCAPE.md) allows a fixed
finite dictionary `C` of positive odd rational centers at least one.
A visit is covered over a prime set `S` if one shifted numerator
`v_c y+u_c` is `S`-smooth. Write `U(C,S)` for the number escaping every
center, and define the explicit rational-power constant

\[
R_C=\min\left\{k\ge1:
\left(\frac{3c_+}{3c_+-1}\right)^k\ge\frac{17c_+}{c_-}\right\}.
\]

An exact finite inequality gives a positive linear escape count after an
effective threshold. Along any sequence of actual loss failures, prime
pools may vary with the source and may be chosen after the trajectory:

\[
2^{16|S_m|}=o(m)
\quad\Longrightarrow\quad
\liminf\frac{U(C,S_m)}m\ge
\frac{233093}{9000000(R_C+1)}>0.
\]

For `C={1}`, `R_C=7`. Taking all primes up to
`floor(log_2(m)/32)` gives many near-target visits whose shifted
numerator has a larger prime for every center in the fixed dictionary.
This is conditional on actual loss failure; it does not construct an
orbit satisfying that condition.

## Why this changes the next task

The full-prefix restart corollary alone is too brittle to serve as the
unproved covering premise. The exact interrupted score or a direct
aggregate-loss estimate is the appropriate target. The matching bound
identifies which very shallow slacks limit capacity; restart cost remains
a separate condition.

On the arithmetic route, distinctness and the unit-equation degeneracy
split are now supplied. Fixed-prime coverage remains missing and is
strongly constrained: a survivor must repeatedly leave too-small pools.
The new bound gives an explicit contradiction **if** a contrary support
or escape upper bound can be proved from the special source. Equivalently,
a sufficiently strong lower bound on shifted coverage could contradict
the escape count. No such source estimate is established here.

The next useful result must exploit the prescribed source beyond these
generic guarded-orbit facts: force a score-passing interval schedule,
bound weighted occupation or actual selected extrema, or establish an
arithmetic coverage estimate incompatible with the new escape bounds.
The source's dyadic isometry realizes every fixed finite word somewhere
in the parameter class; those occurrences cannot be substituted at the
moving horizon. No fixed-word density or substitute-source control
settles this diagonal problem.

Even full critical-total central-band exclusion would leave other bands,
deficient totals, and residual parameters. A uniform crossing within the
proved safe budget and universal reduction coverage remain separate goals.

## Proof, review, and verification

The ordinary proofs retain their published inputs, listed in
[SOURCES.md](SOURCES.md), and independent internal assistant reviews in
[REVIEW.md](REVIEW.md). No external peer review or new Lean proof is
claimed. Finite checks test identities, exact algorithms, constants, and
controls; they do not prove the deep inputs or the missing source bridge.

| Suite | Exact assertions | Scope |
| --- | ---: | --- |
| [Cap covers](cover/cap_cover_receipt.json) | 362,058 | Exhaustive feasible prefixes, matching, greedy partitions, score optimization, and formal controls |
| [Actual order](dynamics/order_receipt.json) | 291,998 | Integer budgets, exact actual cylinders, guarded base prefix, and two-type extrema |
| [Shallow support](source/source_support_receipt.json) | 251,827 | Return defects, chain counting, rank bookkeeping, constants, and integer rounding |
| [Simultaneous escape](prime_escape_receipt.json) | 388,369 | Shifted identities, zero chains, path deletion, coefficient rank, and density bounds |
| **Total** | **1,294,252** | Counts may cover overlapping mathematical controls; review reruns are not counted again |

Run from the repository root:

```sh
python research_directions/source-cover-continuation-2026-12-08/validate.py
```

The [validation record](validation.json) also checks the 745 frozen
preceding report sources and 188 historical formal artifacts for byte
integrity. Historical suites and Lean were not replayed in this round.
The actual `r=4` check stops at its established barrier failure at index
216; no nonbase full trajectory was materialized.

At this research milestone the report remains the preceding 352-page
edition. Integration of these notes, if performed subsequently, has its
own report validation and preserves this research record.
