# Independent internal review: original-scale renewal budgets

Date: 8 December 2026. Reviewer: the parallel precision researcher.
Baseline: `4a8096f4d986e6d04879616b3adec24a1005d384`.

## Verdict and scope

**Pass after one terminal-symbol clarification.** I read the complete
proof note, driver, and report fragment, and verified all eight final
receipt bindings. The carry ledger and its constants required no
correction. I requested inclusion of the final known oddness symbol
in the post-stop parity-run bound; that endpoint clarification is now
consistent in the proof, driver, and report fragment.

This is an internal mathematical, code, and transcription review.
It is not a new verification of the imported Yu/Rhin estimates or a
claim of a prescribed-source short-renewal count.

## Mathematical checks

1. A block contains visits `a,...,b-1`, hence its carry is `e_b-e_a`.
   The final truncated block has the same indexing and requires no
   valuation or guard at `b`. Positive valuations give
   `delta>=u+ell`, with equality `u=delta` when `ell=0`.
2. At a completed crossing, the exact entry is
   `Gamma_b=3^(ell+1)/(f_a*2^Omega)` and its slack is
   `U_b-U_a-Omega`. The original coefficient is retained, and the
   entry contribution belongs to `e_(b+1)-e_b`. Interior guards
   follow from the anchor's static cumulative bound.
3. Backward positivity gives the sharp cumulative bounds needed for
   `Q(a,b)`. The displayed attaining formal word has the correct
   total and preserves the stopping condition. The relaxation to
   `f_a*2^(-u)*phi_ell` uses exactly `delta>=u+ell`.
   The formula, monotonicity, and values of `phi_ell` check out.
4. The partition covers `d+1` visits `p,...,q`. It therefore first
   telescopes from `e_p`, and the subtraction of `1/(3Gamma_p)`
   is necessary to obtain `e_(q+1)-e_(p+1)`. The separate post-stop
   ledger begins at `tau` and does not subtract an extra entry there.
5. Long blocks have per-visit cost at most
   `lambda=phi_4/5=211/19440`. Short blocks require at most the
   additional charge `1/3-lambda`. Substitution of `40B_4<=m`
   gives the exact margin `(361m-8440)/777600`, positive for every
   integer `m>=24`. The inherited loss contradiction is invoked
   only with its stated additional hypotheses and threshold `m>=2593`.
6. If `u+ell>=5`, the relaxed per-visit cost is at most `1/96`,
   strictly below `lambda`. Thus the smaller count `B_*` correctly
   omits those short but inexpensive blocks. Neither count bound is
   asserted as a proved property of the prescribed source.
7. After the first stop, the scalar Yu inequality is numerically
   weaker than the retained guarded cumulative ceiling. For parity
   runs, the final version explicitly allows the terminal oddness
   symbol: `v+k-1<=1+S_n`, so the left side is at most
   `S_n+8<=4L+4`. The much larger lower bound for the right side
   still proves redundancy. The scalar recursion keeps its separate
   correct `S_(i+1)+7<=4L+3` bound. Runs beginning before the first
   stop are expressly excluded from this assertion.
8. Constant-slack sharpness examples are correctly labeled formal.
   They test the renewal optimization alone and do not contradict
   the sibling actual residence exclusion. The original normalization,
   incoming carry, declared horizon, and source-congruence obligation
   remain explicit.

## Driver, transcription, and evidence count

The driver uses exact rational phases and exhaustive small positive
words for block maxima. Whole-profile tests independently form the
cofactor recurrence, then compare it with the partitioned carry ledger.
They include final truncation, the initial-anchor subtraction, both
short-block charges, formal constant-level equality cases, and a guard
failure that must be exposed at an anchor. The updated run control
includes the terminal symbol. Formal examples are not presented as
actual nonbase trajectories.

The report fragment faithfully transcribes the complete and truncated
block bounds, both ledgers, thresholds, stronger `B_*` criterion, and
the corrected run-clock scope. The receipt reports **182,784
author-run exact assertions** with **eight current dependency bindings**.
I verified the bindings without rerunning or double-counting the suite.
The separate precision component owns the base stopping replay; the
renewal driver does not count that replay again.

## Bound artifacts

All paths below are relative to
`research_directions/post-stopping-carry-2026-12-08/renewal/`.

| Artifact | SHA-256 |
|---|---|
| `ORIGINAL_SCALE_RENEWAL_BUDGETS.md` | `9e940d61b45388c165ef0c30b97d7a195a636aaf3e7f56c96cd66cf7fa494467` |
| `verify_renewal.py` | `0044213a7e810e978fe83e8a453b025d879b1b6be05022b3c4f326f83ceb34a7` |
| `report_fragment.tex` | `0fc6a2a3e0c90360e09e3f4917079337e17786b58b4fed0a32f362d5a9412e98` |
| `validation.json` | `4fecb82d2c4de1fd49e75fcce79bc062ee87baec502d80df6da9fc192670fcfd` |

The root aggregate binds this review. It is not added to the reviewed
suite's receipt, so the review and receipt hashes do not form a cycle.
