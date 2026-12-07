# Orbit sparsity, integer codes, and two-completion arithmetic

This component belongs to `research/orbit-code-separation`, stacked after
`research/source-height-gap`. It develops the deterministic orbit and
forward/inverse coding theory separately from the first branch's conditional
ensemble estimates. The report retains its final section of promising proof
directions after both components.

## What this component establishes

1. **An explicit uniform orbit bound.** For the distinct values of one positive
   shortcut orbit, every translated interval of length `M>=1` contains at most
   `C*M^(39/40)` values, with an explicit absolute constant. The proof uses
   finite parity classes, common endpoint intervals at a fixed odd count, and
   synchronous multiplicity at most `k+1`. It also handles finite and eventually
   periodic orbit sets. This reconstructs a classical sparsity phenomenon:
   Garcia--Tal (1999), equation (6) and Corollary 1, already imply uniform power
   sparsity and reciprocal summability for infinite orbit sets.
2. **A uniform correction bound and integer outer-code gap.** Reciprocal tails
   are bounded by `B*N^(-1/40)`. Every finite distinct inverse chain lies in one
   forward orbit, so the same constant gives a positive relative gap between
   the real value of an outer code and its nonperiodic positive odd integer
   ternary root. Exact equality in both completions characterizes the reversed
   code of a positive cycle. This reconstructs paper 19, version 2, Section 9;
   it does not exclude additional cycles.
3. **The order of a code is part of its hypotheses.** The first exponent of
   an outer code is the outermost affine map. Chronological forward valuations
   use the opposite order. For example, the actual forward list of 5 is
   `(4,2,2,...)`, but that list as an outer code has real and ternary value
   `1/4`, not 5. Reversing a finite actual segment roots it at its terminal
   value, which changes with the segment length.
4. **A chronological series characterizes nonrepeating positive orbits.**
   For an actual nonrepeating odd orbit, the rational sums
   `Q_n=sum_(i=1)^n 2^(S_(i-1))/3^i` converge to a finite positive real number
   and to the negative odd integer `-y0` dyadically. Conversely, a positive
   valuation code with these two properties reconstructs a nonrepeating
   positive orbit. The dyadic identity is the report's existing Bernstein
   inverse series; the real convergence is a deduction of classical orbit
   sparsity. The explicit error estimate uses the unknown future minimum,
   not a known rate in the prefix length.
5. **The natural approximation test has an exact obstruction.** Positivity of
   the first omitted real summand gives
   `(alpha-Q_n)*|Q_n+y0|_2 >= 3^(-n-1)`. The reduced denominator is `3^n`.
   For the six displayed real, dyadic and ternary linear forms, the product
   is at least `1/3`. Those forms on these partial sums cannot satisfy a
   small-product hypothesis, even if algebraicity of the real limit were
   separately proved. Different forms, different approximants, or additional
   arithmetic tied to the source are not excluded.

These statements do not decide whether a divergent orbit exists, prove the
all-index residual valuation target, establish universal convergence, or
enlarge a contiguous verified Collatz interval. No novelty claim is made for
classical sparsity or the integer-code separation reconstructed from paper 19.

## Reading order and dependencies

- [UNIFORM_ORBIT_SPARSITY.md](UNIFORM_ORBIT_SPARSITY.md) gives the elementary
  interval count, reciprocal tails, and the distinctness restrictions in a
  forward correction product.
- [INTEGER_CODE_GAP_RECONSTRUCTION.md](INTEGER_CODE_GAP_RECONSTRUCTION.md)
  proves inverse integrality, the uniform nonperiodic gap, cycle equality,
  and the actual-forward ordering example.
- [FORWARD_TWO_COMPLETIONS.md](FORWARD_TWO_COMPLETIONS.md) gives the
  chronological converse, the future-minimum estimate and the exact
  approximation barrier.
- [SOURCES_19_SCOPE.md](SOURCES_19_SCOPE.md) distinguishes the reconstructed
  integer-code statement from fixed-root Cesaro conditioning and quotient
  claims that do not supply the missing forward transfer.
- [SOURCES.md](SOURCES.md) records the primary Garcia--Tal source, the existing
  Bernstein background, Brofferio's random affine framework, and paper 19's
  separate audit statuses.

Brofferio's Poisson-boundary theorem provides context for random rational
affine products. It is not needed by the deterministic proofs. Neither the
canonical trace, atom-floor nor inverse-selection claims of paper 19 are
imported as premises. The exact-source results from the preceding branch
remain the interface with the residual family.

The component proof review is indexed by
[proof_review.json](proof_review.json). These are ordinary mathematical
proofs with independent assistant checks, not external peer review or new
Lean declarations.

## Reproduce the finite arithmetic controls

From the repository root, run:

```sh
python3 research_directions/orbit-code-separation/check_orbit_code_interfaces.py
```

The retained [receipt](orbit_code_interface_receipt.json) records 55,459 exact
integer/rational checks. Its controls include all 2,047 binary words of
lengths 0--10, 127 closed sample orbit sets at synchronous depths 0--12,
56 inverse paths with 762 positive-length prefixes, the source 5 ordering
example, and 128 odd sources at forward depths through 33. These are overlapping
checks of several formulas, not 55,459 separately verified Collatz inputs.

In the forward-tail audit, the real comparison target is the finite value
`Q_33`. No infinite real limit is assumed or tested numerically. Infinite
claims rest on the written proofs. The test's semantic review also checked
that complete sampled orbit sets were closed before multiplicity was measured.

## Immediate research use

The direct residual objective remains the joint arithmetic event from the
preceding branch: partial source congruence, ordinary height, deficient total,
actual path guards and the original descent target. Near coefficient crossing,
the exact terminal-carry window is the most concrete finite exclusion task.
The new orbit theory supplies a uniform correction bound before repetition;
it does not force the cumulative division count across that target.

For a separate global investigation, the chronological series gives an exact
criterion to investigate. A useful approximation advance must add an actual
arithmetic restriction beyond the two-completion convergence and must state
its height and error estimates before applying an approximation theorem.
The natural six-form calculation is a precise test of one proposed route,
not a restriction to a particular method. Any inverse-law literature
application must also prove the forward relation, the required root/depth
uniformity, and the precision needed after exact source selection.
