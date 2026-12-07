# Short source-conditioned carry exclusions

This residual continuation applies the previous sharp extrema to a retained
carry. Its mathematics depends on PR #17 and earlier results. For report
integration it is stacked after `research/finite-phase-units`, report commit
`10c8ff69607a6fd6bc0a8ee05b73a4d216cbac07`, on branch
`research/separated-block-arithmetic`.

## Established finite exclusions

At the existing `r=4`, `n=346`, `s=639`, `J=71` candidate:

| Condition retained | First actual prefix excluding Y | Source precision | Positive exclusion margin |
|---|---:|---:|---|
| Fixed nine-step suffix | 19 | 56 bits | Between 0.175428320893 and 0.175428320894 |
| Every possible suffix | 32 | 83 bits | Between 0.280532995893 and 0.280532995894 |

The prefix-18 and prefix-31 intervals still contain the endpoint in their
respective classes. The first certificate uses only the additional actual
valuations `(2,1,1)` beyond prefix 16: four more source bits. It excludes
every guarded middle for that endpoint and suffix, not only the displayed
formal near-word. The second removes the endpoint regardless of suffix at
the same horizon, total, source, and original target.

The source-conditioned maximum yields an exact nonnegative loss budget.
Comparing it to the required center defect cancels the center-dependent
term because length and total are fixed. This reformulates established
extrema; it is not an independent inequality. J71 is near the upper
extremum. The earlier bulk of retained carries and uniform residual
descent remain open.

## A limited modular control

An exact switch construction preserves the actual 16-step prefix, fixed
suffix, total and all barriers, while its formal endpoints have diameter
less than `5.565e-20`. Its numerators cover all residues for every modulus
at most 161 coprime to 6; exact controls also cover 385, 5005, and 85085.
The last saturates after 26 pair slots.

The entire interval lies about 141.299 below J71. It does not demonstrate
saturation in that prescribed carry cell. Its nearby zero-carry endpoint
is excluded by the prefix-16 interval **with the fixed J71 suffix**, and
fails the suffix congruence. The broader prefix-16 interval **without** a
suffix retains that endpoint. These classes remain distinct. The modular
limitation is therefore placed in an appendix.

## Files and validation

- [SEPARATED_BLOCK_ARITHMETIC.md](SEPARATED_BLOCK_ARITHMETIC.md): proofs,
  exact cases, block-order identity and modular-saturation limitation.
- [r4_j71_short_certificates.json](r4_j71_short_certificates.json): exact
  maximizing words and positive integer exclusion certificates.
- [separated_blocks_receipt.json](separated_blocks_receipt.json): finite
  control scopes, exact enclosures and residue-matching witnesses.
- [ROOT_REVIEW.md](ROOT_REVIEW.md),
  [CROSS_REVIEW_OF_BLOCKS.md](CROSS_REVIEW_OF_BLOCKS.md), and
  [J0_SCOPE_REVIEW.json](J0_SCOPE_REVIEW.json): proof and scope reviews.

Run from the repository root:

    python research_directions/separated-block-arithmetic/verify_separated_blocks.py --repo .

The final production driver passes 31,744 overlapping exact assertions.
The independent reviewer replayed 31,741 before the final three J0 scope
checks and verified those three separately. Root replayed all 31,744 after
integration. Counts are not numbers of distinct inputs. No new Lean proof,
historical formal replay, general descent theorem, or Collatz proof is claimed.
