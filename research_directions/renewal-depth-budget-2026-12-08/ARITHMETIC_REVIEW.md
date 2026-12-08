# Independent internal arithmetic review: terminal-depth budget

Date: 8 December 2026. Reviewer: source-switching arithmetic task,
separate from the lead author and renewal reviewer.

## Result

**Pass.** I read the full ordinary proof, its frozen renewal dependency,
the checker, and the finite receipt. No material mathematical or scope
discrepancy was found. I independently recomputed the six rational excess
maxima and both direct-comparison thresholds with exact fractions.
This is internal assistant review, not external peer review or a Lean proof.

## Checks of the reasoning

- The carry block contains visits `a,...,c`, including a possible truncated
  final block. Positivity gives the backward reciprocal-coefficient bound
  without resetting the incoming coefficient or asserting a guard at `b`.
- The phase identity `U_c-U_a=ceil(ell*kappa-theta_c)` gives minimum terminal
  levels `0,1,3,4` for `ell=0,1,2,3`. At the lower phase branch it gives
  `f_c<=2^sigma/3^ell`; the uniform bound with denominator
  `max(2^sigma,3^ell)` follows.
- The six maximizing lengths are `0,1,1,2,2,3`. In particular the level-four
  excess is maximized by `ell=2`, even though `ell=3` has the larger total
  cost. All six numerators over 311040 match the stated values.
- The inherited definition of the expensive set is retained. Blocks outside
  it are cheap by the frozen long-block or large-undershoot bound. Among
  short blocks ending at level six or higher, the additional gap is exactly
  `lambda-65/6144=683/2488320>0`. No new definition silently treats all
  shallow terminals as charged blocks.
- The lengths sum to `d+1`; subtracting `1/(3Gamma_p)` gives precisely
  `e_(q+1)-e_(p+1)`. The two weighted m/60 criteria and the m>=24 implication
  from the earlier m/40 criterion have the correct constants and signs.
- Direct comparison under `29B_*<=m` has slope difference
  `3353/176175000` and intercept `329784481/48600000`. At m=356538 the
  positive margin is `25363/1409400000`. This proves a strict-loss
  contradiction in that range, not the stronger m/60 estimate.
- The optional `W<=3400m` comparison has slope difference
  `5053/24300000`; its threshold is
  `m>329784481/10106`, so m>=32633 suffices, with margin `19/200000`
  at that integer. The nonbase size argument uses only monotonicity and
  the finite r=12 comparison; it does not materialize a nonbase source.
- All prescribed-source count estimates remain explicitly unproved. The
  complete central-band contract, other bands/totals, and universal
  coverage remain separate obligations.

## Checker and receipt scope

The checker retains exact rational arithmetic and distinguishes formal
block controls from the r=4 orbit. The base replay stops at first odd
checkpoint216 below the original target and checks 200 guarded truncated
prefixes. Its exposed carry slice and initial subtraction are correct.
The recorded 23,028 assertions cover the declared finite checks; they
are not a count of uniform theorem proofs. I checked all receipt hash
bindings. I did not rerun the author's full suite, and the independent
arithmetic comparisons above are not added to its assertion total.

## Reviewed file bindings

- `research_directions/renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md`: `f0d82aaad5e049d9ecfc6a8535bbe2482ee7fa50c05e3a0834b3b2fff36b4b53`
- `research_directions/renewal-depth-budget-2026-12-08/verify_terminal_budget.py`: `b178c28fdbfc714bea28a76cd133680226930c52b18b717509136c0830257f67`
- `research_directions/renewal-depth-budget-2026-12-08/validation.json`: `b7a6269a835e0483c6175cbabeec718cee8fbdc3506515d61ef4670af788ba17`
- `research_directions/post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md`: `9e940d61b45388c165ef0c30b97d7a195a636aaf3e7f56c96cd66cf7fa494467`
