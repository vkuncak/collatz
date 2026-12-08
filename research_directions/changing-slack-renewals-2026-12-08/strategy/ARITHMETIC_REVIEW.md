# Independent internal review: source windows and capacity

Date: 8 December 2026. Reviewer: strategy-recovery task, separate from
this arithmetic contribution's author.

## Result

**Pass.** I read the reconstructed ordinary proof, complete checker,
report fragment, receipt, and the relevant preserved mathematical input
statements. The fresh receipt's eight source hashes match the files.
No material mathematical, indexing, or claim-scope discrepancy was found.
This is an internal assistant review; it is not external peer review,
a Lean proof, or a byte-for-byte recovery of the unavailable checkpoint.

## Mathematical checks

- The actual prehistory has exactly `L+2` odd transitions and total
  `L+7`: `L-1` valuation-one steps followed by `2,3,3`. The three final
  positive odd states and all exact valuation checks are consistent.
  The last valuation uses `r=4 mod32`, the order of three modulo256,
  and `3^37=115 mod256`; it is not inferred from integrality alone.
- Negative state indices only name actual prehistory states. Neither
  the original source clock nor `S_i,U_i,Gamma_i` is redefined there.
- The original expensive set is retained. Terminal levels are bounded
  by `ceil(ell*kappa)+4-ell`, giving `4,5,6,6`; there is no assertion
  that every shallow state is an expensive terminal.
- Levels zero through six use one combined open strip. Its width,
  `k_D=ceil(12(L+D)/19)`, and `k_D<=L+2` have the correct strict
  inequalities for D5 and D6. The actual prehistory supplies every
  early window, including terminals immediately afterP.
- Equal past words imply ternary divisibility of the difference of
  their odd endpoints, hence divisibility by `2*3^k`. The combined
  strip and inherited actual distinctness prove one global injection.
  The inherited distinctness theorem retains its existing Rhin
  attribution and source-access limitation.
- The weighted dictionary is exactly the original level0..5 charge.
  The optional m/29 count can omit level6 because those terminals
  already need no excess charge. The count premise remains unproved.
- The two-sided CRT cell uses modulus `3^k*2^(v+1)`, including the
  future terminal-oddness bit. For the converse, the past congruence
  gives an integral odd predecessor, and terminal oddness recovers
  every exact intermediate valuation. Sufficiently large centers
  ensure positivity. These generic realizations are not claimed to
  satisfy the prescribed source, its guards, or its endpoint band.
- An open interval of widthV gives at most `ceil(V/M)` representatives,
  including integralV/M. The capacity sum can overcount intersections,
  which preserves its upper-bound direction.
- The fixed-prefix source isometry gives endpoint isometry with its
  exact extra oddness bit. Future cylinders refine at total depthK+v;
  overlapping completed-prefix constraints are nested and use maximum
  depth, not summed depths. A fixed ternary suffix adds no independent
  parameter-frequency factor. Moving prehistory lengths are expressly
  excluded from that fixed-suffix argument.

## Checker and fresh receipt

I read the full checker and verified every receipt hash. Its finite
counts distinguish generic actual centers from the one fully materialized
prescribed source r4. The200 actual source controls stop at guarded
cuts16..215, rather than claiming the full declared cutq. Fixed finite
modular precision for nonbase parameters never materializes a full
nonbase source. The nested-power reduction, inverse bit-lifting depths,
modular division, past-window slices, and open-interval enumeration
match their statements.

The author's fresh suite records **91,440** assertions. I did not rerun
that complete suite. I independently checked the small prehistory and
strip constants and600 actual past/future word pairs generated from odd
starts below300, using the closed ordered numerator sum instead of the
author's recurrence. All passed. These review controls are not added to
the author's count or represented as a uniform proof.

## Reviewed bindings

The adjacent JSON file gives exact source hashes for this review.
