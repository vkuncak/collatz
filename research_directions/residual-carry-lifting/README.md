# Residual carry pruning and exact source lifting

This direction continues `research/orbit-code-separation` at
`414e3d2091256d04c2d472742b7e3b8c0ae123d6`. It keeps the original residual target,
the prescribed odd source, every actual path guard, and the deficient total.
It proves a smaller possible carry window and exact tests for its remaining
members. Uniform residual descent is still open.

## Established results

For `r>=4` and at most `3L-2` tail valuations, the existing first-crossing
theorem makes survival equivalent, on the exact source cylinder, to an
integer floor barrier on every cumulative valuation. At a fixed terminal
total, a coordinatewise maximal composition gives an exact formal upper
offset. The maximum need not be selected by the prescribed source.

A twelve-term rotation calculation gives the simpler strict cap
`F_n < Gamma_n (n/4+5/27)`. Near the last noncrossing total this reduces the
leading upper carry count by a quarter. Four exact candidate-window examples
shrink from 109, 321, 522, 1770 to 79, 231, 376, 1277. These are possible
carry counts, not counts of actual surviving trajectories.

An already integral endpoint in a window of `M` carries is determined by
the last `k` valuations whenever `3^k>=M`. The selected odd endpoint has an
exact backward suffix lift. Matching that predecessor to the original
source's prefix remains necessary.

A formal word satisfying only `h` source bits has a finer dyadic endpoint
grid. Ternary depth `k` and a real window of diameter `W` force exact lifting
when `h+k log_2(3)>s+log_2(W)`. A concrete positive composition attains the
first nonzero grid spacing while keeping every formal height guard; it is
not an actual residual survivor. Thus carry decoding after integrality and
proving integrality require different precision.

## Files and reproducibility

- `BEATTY_CARRY_PRUNING.md`: the source-specific floor barrier, exact maximum,
  rotation bound, carry counts, and actual zero-carry prefixes.
- `CARRY_PRECISION_AND_FINITE_LIFTING.md`: suffix decoding, backward lifting,
  joint precision, and the sharp formal countermodel.
- `BEATTY_REVIEW.md`, `PRECISION_REVIEW.md`, `ROOT_REVIEW.md`: ordinary proof
  reviews. These are assistant reviews, not external peer review.
- `proof_review.json`, `artifact_manifest.json`: scope and integrity records.

Run the finite controls from the repository root:

```sh
python research_directions/residual-carry-lifting/verify_beatty_carry_pruning.py
python research_directions/residual-carry-lifting/verify_carry_precision.py
```

The drivers use exact integer and rational decisions. Their receipts identify
finite ranges and do not replace the universal written proofs. No earlier
formal artifact is changed, and no historical Lean replay is claimed.

## Remaining task

Exclude the joint set at the prescribed growing horizon: full source
congruence, all floor barriers, a deficient total, and a carry in the reduced
window. Short-suffix reconstruction makes each local candidate explicit but
does not prove that the actual suffix or its prefix match is impossible.

This branch should follow the orbit-code branch. The separate chronological
approximation direction follows this report revision to keep manuscript
changes in a consistent merge order.
