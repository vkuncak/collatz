# First passage and offsets with prescribed drift

Branch: `research/first-passage-offsets`.
Base: merged PR #9, main at `04ff984bb6380143308618c1f7c0c38d94954408`.

This direction studies the same ordered numerator as the inverse-offset
approach, but retains its accumulated division total while estimating
primitive Fourier coefficients. It permits the number of offset terms to
grow. It does not assume random parities for a specified input.

## Established in this continuation

| Result | Proof and scope |
|---|---|
| Robust multiplier criterion | `DRIFT.md`; a short product proof replaces the previous large-threshold/small-case proof of the existing conditional 17/32 balance implication. |
| Exact renewal and source filters | `DRIFT.md`; actual odd counts become an exact cumulative-valuation inequality; forward and inverse offsets share the same numerator; exact integer admissibility is a dyadic congruence. |
| Uniform tilted nonnegative damping | `UNIFORM_RENEWAL_PROOF.md`; adapts Tao's Section 7 to a compact interval of means above log_2(3), using his deterministic triangle lemma and an explicit negative-binomial renewal potential. |
| Primitive Fourier decay at fixed total | Same proof; conditioning at the geometric mean costs O(sqrt(n)), and pair-total events of polynomial probability preserve the estimate. |
| Every smaller conductor and atom bounds | `CONDUCTOR_COROLLARY.md` and `CONDUCTOR_REVIEW.md`; suffix conditioning preserves primitive decay modulo every smaller power of three, and Fourier inversion bounds concentration on polynomial-size sets. |
| Cyclic bridge and buffered first passage | `PAIRED_BRIDGES.md`; bridge probability at least 2/n; a prescribed total and suitable initial allowance place first real affine descent in the final ten Syracuse steps. Integer-admissible paths are a special case. |
| Failure of full conditional smoothing | `CONDITIONAL_OBSTRUCTIONS.md`; at mean 8/5, a support-count bound makes a natural fine-scale total-variation distance tend to one. |
| Failure of primitive decay at low means | Same proof; an explicit primitive frequency has coefficient magnitude at least 1-4*pi/17 whenever n<=s<=21n/20. The result holds for every finite n. |
| Exact-source conditioning is a point mass | `DRIFT.md` and `SOURCE_FILTER.md`; a fixed source admits at most one composition with specified length and total, so its fully conditioned offset law cannot mix. |

These are new results or refinements **in this project**. No claim that the
tilted extension or the elementary deductions have priority in the literature
is made. The published geometric argument is attributed explicitly. Independent
ordinary mathematical review is recorded in `INDEPENDENT_REVIEW.md`; finite
checks and formal verification are separate notions.

## The remaining arithmetic problem

For the residual source `y0=H_r/2^v2(H_r)`, an actual composition must satisfy

    B_n = 2^s - 3^n*y0  (mod 2^(s+1)).

The new ensemble estimates do not show that this selected word has a
sufficiently large valuation total, belongs to the bridge, or avoids the
exceptional set in Tao's almost-all theorem. Full source conditioning fixes
every internal split. When the source event is nonempty and s/n stays in a
compact subset of (1,infinity), its probability in the fixed-total ensemble
is exponentially small. The next useful result must use the source congruence to exclude a
specific bad event; it cannot assert that a single deterministic word mixes.

The region of mean valuation at or below log_2(3) remains outside the positive
extension. The explicit low-mean obstruction proves that a blanket extension
of primitive decay to that whole region would be false. Likewise, primitive
decay alone cannot be promoted to full conditional total-variation smoothing.

## Proof organization

The main report gives the deterministic interfaces, fixed-total theorem,
cyclic bridge, short obstruction proofs, and exact-source restriction. The
long renewal proof is in an appendix. The final main section retains the
precise objectives for actual descent and universal reduction coverage.

The fixed-term compression target from PR #9 remains an alternative
source-specific certificate proposal. It is not assumed, and is not a
consequence of the new averaging theorem.

## Reproduce finite controls

From the repository root:

    python3 research_directions/first-passage-offsets/verify_drift.py
    python3 research_directions/first-passage-offsets/verify_uniform_renewal.py
    python3 research_directions/first-passage-offsets/verify_bridges.py
    python3 research_directions/first-passage-offsets/verify_obstructions.py
    python3 research_directions/first-passage-offsets/verify_source_filter.py

The scripts check exact identities by independent finite constructions,
including small actual trajectories, compositions, rational moments, and
marked-renewal recurrences. They do not establish the all-parameter theorems
by sampling, compute the asymptotic Fourier constants, replay historical Lean
files, or establish residual descent. No new Lean declarations are claimed.

Primary source and version information are in `SOURCES.md`.
