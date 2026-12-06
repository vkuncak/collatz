# Retained-target progress: smaller obligations and arithmetic restrictions

Date: 6 December 2026. Baseline: merged `main` at
`0a26e0951d5f428eea06b09563b333f4b0f678c8`.

## Established outcome

The work focuses on the exact remaining condition

\[
C^k(N)=\frac{N+z_k}{\rho_k}<N
\quad\Longleftrightarrow\quad
\rho_k>1+z_k/N.
\]

It adds genuine smaller-input reductions on new infinite classes,
strengthens the constraints on paths that do not descend, and proves
limits of complete inverse templates. The ordinary mathematical proofs
are accompanied by exact finite checks and independent cross-reviews.
No universal coverage, new Lean declaration, literature priority, or
improved contiguous verification interval is claimed.

## 1. New strictly smaller coalescing obligations

A common checkpoint `C^u(m)=C^v(N)` with `0<m<N` reduces convergence
of the original input `N` to convergence of `m`. If every input had
such a finite certificate, strong induction on the ordinary positive
integer would prove Collatz. This is also an exact way to exclude a
least nonterminating start in a certified class.

The new constructions retain the original input in every comparison:

| Original family | Parameter guard | Smaller source and common checkpoint |
|---|---|---|
| `N=2^L-1` | `L=20795329 (mod 28697814)` | `m=(33554432N-42981185)/43046721<N`, with `C^25(m)=N` along `1^16 0^9` |
| `N=2^L-5` | `L=150859871 (mod 258280326)` | `m=(268435456N-297767241)/387420489<N`, with `C^29(m)=C(N)` along `1^19 0^10` |
| `N=2^L-17` | `L=152993511 (mod 258280326)` | The same source formula and common-checkpoint word as the preceding row |
| `N=n_j=(2^(6j+2)-13)/9` | `j=158860 (mod 177147)` | `m=(131072N-103419)/177147<N`, with `C^20(m)=C^3(N)` along `1^13 0^7` |

For the reset rule, the intersection

\[
j\equiv76332070\pmod{90699264}
\]

lies in the earlier raw-grammar obstruction `j=38 (mod 512)`.
Thus an infinite portion of that obstruction now has a valid smaller
obligation, even though the old grammar still does not parse it.

These are symbolic certificates. Their large exponent guards are proved
by modular arithmetic and exact affine identities; the huge inputs are
not materialized. A finite survey supplies 12 new disjoint Mersenne
guards beyond the old catalog. More generally, every one of its 438
old Mersenne residual classes contains a strictly finer removable lift.
None of those statements says that a whole old residual class is removed.

A common-checkpoint certificate does not independently settle its smaller
source. It also does not automatically exclude a minimum *on* a positive
cycle: the smaller source might be a preperiodic entry to that cycle.
See [centers/NOTE.md](centers/NOTE.md).

## 2. Complete targeted inversion, with a proved coverage gap

For odd `N>1`, a smaller ancestor with a word `1^a0^b` exists exactly
when

\[
3^a\mid2^bN+1,\qquad 3^a>2^{a+b},\qquad
m=2^a\frac{2^bN+1}{3^a}-1.
\]

Every witness satisfies `a<=floor(log_2 N)` and `b<a`. For each
`b=0,...,floor(log_2 N)-1`, take `a=v_3(2^bN+1)` and retain the
candidate if its multiplier condition holds. The least retained value
is the exact smallest ancestor in the entire template. This needs only
`O(log N)` integer candidate tests, without a unit-cost bit-complexity claim.

For `b>=1` the word is a complete maximal phase. The case `b=0` ends
inside the initial odd run and is explicitly treated as a prefix. It
cannot occur for odd targets congruent to one modulo three.

Allowing unbounded run lengths does not make this template complete.
For odd targets `N=1 (mod 3)`, the whole covered set has a natural
density at most `79/1404`, leaving density at least `155/1404` in
that ambient residue class uncovered. The exact residue certificate
narrows the covered density to about

\[
0.0562668412891911266637844527.
\]

These densities are measured among all positive integer positions.
For Mersenne **exponents**, a separately justified counting argument
gives a lower density greater than `73/2340` for odd exponents lacking
a smaller ancestor of this template, again among all exponent positions.
The proof controls the infinite-union counting error; it does not assume
that a countable union's natural density is the sum of its class densities.

There is also an explicit surviving family:

\[
N_r=2^{2\cdot3^r+1}-1,\qquad r\ge1.
\]

It has no smaller one-phase ancestor for any run lengths. Its next
complete forward phase after the initial Mersenne phase is also
classified and still remains above the original input. This is a
precise residual for richer constructions, not a counterexample.
See [generator/NOTE.md](generator/NOTE.md) and
[centers/NOTE.md](centers/NOTE.md).

### Merger checkpoints inside a Mersenne odd run

For `n=2^L-1`, its initial odd checkpoints are
`Y_P=3^P 2^(L-P)-1`, `1<=P<L`. A smaller source `m<n` reaching
`Y_P` through one complete phase `1^a0^b` must satisfy

\[
a\ge P+A_b,\qquad 2\cdot3^{P-1}\mid b,\qquad a\le L-1,
\qquad A_b=\min\{q\ge1:3^q>2^{q+b}\}.
\]

Thus only the first `O(log L)` checkpoints can possibly work, with
necessary condition `P+A_(2*3^(P-1))<=L-1`. The valuation-based scan
inside that window is complete for this inverse template and compares
every candidate with the original `n`. Across all initial checkpoints
it requires fewer than `9L/20` integer candidate tests. The interrupted
all-odd-prefix case is separately impossible.

For `L=2*3^r+1`, the necessary window is exactly `P=1,...,r`.
The eight inputs `r=1,...,8` admit no smaller one-phase merger at
any initial odd checkpoint: all 8,606 possible pairs in their windows
were exhausted. This is a finite result for these eight inputs; it is
not a nonexistence theorem for every `r`. A positive control at
`L=53` has `P=1,a=5,b=2`, so the algorithm also finds actual smaller
mergers. See [generator/FORWARD_WINDOW.md](generator/FORWARD_WINDOW.md)
and [generator/window_receipt.json](generator/window_receipt.json).

## 3. Arbitrary inverse words require growing ternary depth

The inverse restriction extends beyond any phase grammar. If
`N=1 (mod 3^S)`, then every smaller direct ancestor of `N` requires
more than `S` odd steps, regardless of the number of even steps or phases.

The proof is a wordwise lift at one. An inverse word with `s<=S`
odd steps gives

\[
m=a+\frac{2^k}{3^s}(N-1),\qquad
C^k(a)=1,\qquad \frac{2^k}{3^s}\ge a\ge1.
\]

Its auxiliary input is an integer congruent to `m` modulo `2^k`, so
the parity word is preserved. Nonpositive integers cannot reach one.
These facts imply `m>=N`.

There is a stronger finite-certificate theorem. Fix `R>=1`, put
`c=(3/2)^R`, `K=floor(c)`, and supply first-hit paths to one for
every integer `1<=a<=K`, with lengths and odd counts `k_a,h_a`.
Set `mu=min 2^(k_a-2h_a)`. For odd `N>1`, `N=1 (mod 3^S)` and
`S>=R`, the exact inequality

\[
\mu4^S>c3^S+\frac{\max(c-2,0)}2
\]

excludes every smaller ancestor with at most `S+R` odd steps. The
finite paths are explicit proof dependencies, not an unverified
convergence premise.

The stored 656 first-hit certificates give `R=16`, `mu=1/8192`, and
the sufficient threshold `S>=54`. Consequently:

\[
\boxed{N>1\text{ odd},\quad N\equiv1\pmod{3^S},\quad S\ge54
\ \Longrightarrow\ \text{every smaller direct ancestor needs at least }S+17
\text{ odd steps}.}
\]

For the residual family `N_r`, this means at least `r+18` odd steps
when `r>=53`. These restrictions concern ancestors of `N` itself;
a smaller source merging at a later checkpoint needs its own argument.
The complete proof, threshold table, and finite dependencies are in
[ancestry/NOTE.md](ancestry/NOTE.md) and [ancestry/receipt.json](ancestry/receipt.json).

## 4. A stronger original-target inequality

After the first odd step, every later state is coprime to three. This
removes unavailable multiples of three from the earlier distinct-state
comparison product.

For odd `N>=5`, put `r_N=0,2,1` when `N=1,3,5 (mod 6)`, respectively,
and `d=2(N-r_N)-3`. Every no-descent shortcut prefix with `k` steps
and `s` distinct odd input states satisfies

\[
\boxed{d\,2^{9k}<(d+6s)3^{9s}.}
\]

The exact filtered comparison product always improves the earlier
unfiltered product. Its closed ninth-power bound is not uniformly
stronger for every small parameter, so the earlier sixth-power test
remains available. For example, the new closed test lowers the largest
permitted odd target for the count pair `(27,17)` from 131 to 125;
the exact filtered product lowers it further to 123.

For the odd accelerated orbit, write
`A_j=3^j/2^(e_0+...+e_(j-1))` and `M_t=max_{j<t} A_j`. Distinct
nonterminal integer states force

\[
5\,3^9(3t-2)^9\le(3N+1)^9(6t-7)M_t^9\quad(t\ge2).
\]

Thus an aperiodic positive integer orbit must have running multiplier
maxima growing at least as a positive constant times `t^(8/9)`.
There is a sharper target-dependent inequality while all states
remain above the original `N`. Neither bound asserts a similar
growth rate for every individual multiplier.
See [offset/NOTE.md](offset/NOTE.md).

## 5. Every fixed positive multiplier band is exited

The former requirement that a band have ratio less than six is removed.
Every band `0<m<=1<=M` has an explicit independently computed exit
bound, even allowing hypothetical nontrivial positive cycles. A stopped
orbit may instead reach one first.

A useful exact equivalence follows:

\[
\boxed{\text{eventual periodicity}
\iff (A_j)\text{ is bounded above}
\iff A_j\longrightarrow0.}
\]

An upper multiplier cap and the distinct-state product force a repeated
integer state in finite time. On any positive periodic tail the period
multiplier is strictly below one, so the cumulative multiplier tends
to zero and eventually crosses any fixed positive lower boundary.

This clarifies the remaining cases. Aperiodic integer orbits require
unbounded expansion records. A hypothetical nontrivial cycle has a
vanishing cumulative multiplier and a compensating affine offset.
Band exit does not select descent in either case. The complete bounds
and proofs are in [bands/NOTE.md](bands/NOTE.md).

## 6. The remaining proof task

The new common-checkpoint rules are valid branches of a strong-induction
proof with the original input as a natural-valued rank. The missing
statement is that **every** input has a finite certificate reducing it
to a strictly smaller input, by descent or by coalescence.

The explicit family `N_r` is a useful test for the next construction.
Its first successor phase and inverse restrictions are proved for all
parameters. A successful extension must retain the integer cofactors,
allow more than one inverse odd run or a later forward checkpoint,
and prove the new source is smaller than the original `N_r`.
An arbitrarily long single inverse phase cannot suffice.
The initial-odd-run theorem narrows possible one-phase checkpoints to
`P<=r`; for the eight tested parameters even this whole window is
excluded. Later checkpoints after the initial odd run, and paths with
several inverse odd runs, therefore remain the useful extensions.

On the forward side, a proof must use ordered arithmetic information
beyond the filtered product to convert surviving expansion records
into a smaller obligation or an original-target crossing. The exponent
`1/9` of that comparison product is already optimal under only its
spacing and nondivisibility assumptions. Both aperiodic paths and
nontrivial integer cycles remain to be excluded. The rational generator
remains an equivalent global coverage target for the same missing theorem.

## 7. Verification and reproduction

The component notes give all hypotheses, proofs, and exact finite scopes.
Separate reviewing agents checked the inverse density arguments, large
symbolic merger guards, band exit, filtered-product bounds, and arbitrary
ancestor-depth theorem. The root independently reviewed their statements
and implications.

The independent checker imports no component implementation. It replays
all 656 stored first-hit words (24,137 shortcut steps), recalculates all
16 ancestry thresholds, reconstructs the 16 finite inverse residue classes
and their rational density interval, verifies the new large symbolic guards
and 438 residual lifts, recomputes all 8,606 forward-window candidates
by direct original-source comparison, and replays all 22 stored band cases. Its exact
record is [independent_verification.json](independent_verification.json).
Counts are different, potentially overlapping kinds of checks.

From the repository root:

```sh
python3 collatz_ordinal/retained_target_progress/generator/check_inverse_barrier.py
python3 collatz_ordinal/retained_target_progress/generator/check_forward_window.py
python3 collatz_ordinal/retained_target_progress/centers/check_progress.py
python3 collatz_ordinal/retained_target_progress/ancestry/check_ancestry.py --verify-receipt
python3 collatz_ordinal/retained_target_progress/offset/check_offset.py
python3 collatz_ordinal/retained_target_progress/bands/check_bands.py
python3 collatz_ordinal/retained_target_progress/verify_independent.py
```

These commands do not replay the historical Lean builds or enlarge the
previous contiguous numerical verification interval. Frozen earlier
components and their receipts are preserved.
