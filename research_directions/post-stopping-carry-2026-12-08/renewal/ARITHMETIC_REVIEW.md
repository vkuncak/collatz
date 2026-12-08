# Independent review of constant-slack residence

Date: 8 December 2026. Reviewer: renewal/dynamics agent, distinct from
the arithmetic author. Baseline:
`4a8096f4d986e6d04879616b3adec24a1005d384`.

**Result: pass.** No mathematical correction was requested. The complete
proof note, verifier, report fragment, and receipt were read. This is
internal assistant review, not external peer review or formal verification.

## Reviewed bindings

Paths below are relative to
`research_directions/post-stopping-carry-2026-12-08/arithmetic/`.

| File | SHA-256 |
|---|---|
| `CONSTANT_SLACK_RESIDENCE.md` | `eebd7c7c89f82eadeaf654e39955e95c56c8ee22cd5509e55e71992d0d0c0cb8` |
| `verify_slack_residence.py` | `34ff8abfc994ef8767c4b776438389899892a8f217e2f2a7b31147f9893a0f89` |
| `report_fragment.tex` | `9c04e1a9e658036ed9789ba5e6905cb51525aec9ad956932f7a48b6517132f92` |
| `validation.json` | `a98a937efc2d294d09f803918e1a53a15195e32bf0e117dd7a539c16d7d18fa5` |

All ten receipt dependency hashes were independently checked against
the current files. The category counts sum to **91,221** assertions.
This review inspected the code and receipt without rerunning the suite.

## Strip, factors, and arithmetic separation

The initial carry estimate and guarded increments imply
`0<e_i<1+n/3<L+1`. The fixed-level strip uses the same original
normalization at every checkpoint. Its diameter is strictly less than
`2^sigma(2^L+2E_*)`, and `2L+2<2^L` establishes the stated further
upper bound. No small carry is silently reassigned at an interval entry.

The mechanical-factor count is correct, including its endpoint convention.
There are exactly `k` distinct possible cuts of the intercept, and each
cut takes the right-hand word; it produces no extra isolated factor.
The resulting upper count is `k+1` over all starting positions.

Equal past valuation words make the odd endpoint difference divisible
by `3^k`; oddness gives the independent factor two. If the difference
has absolute value less than `W_sigma<=2*3^k`, it is zero. The proof
then explicitly invokes the inherited actual distinctness theorem in
its retained guarded horizon. It does not infer distinctness for a
formal real trajectory.

The exact inequality `3^12>2^19` proves
`3^ceil(12(L+sigma)/19)>2^(L+sigma)`, so the displayed integer cutoff
is valid with a strict strip margin. The attributed logarithmic-form
input behind the inherited distinctness theorem is not re-audited here.

## Residence and carry accounting

An interval of `v` visits contains `v-k` eligible endpoints whose
preceding `k` transitions lie entirely in the interval. This yields
`v-k<=k+1`, with the short `v<=k` case handled separately.
The resulting bound counts visits, not transitions.

At constant slack the carry is exactly
`sum f_i/(3*2^sigma)`. The phase bound and residence count therefore
give the stated upper estimate. The endpoint `e_(b+1)` uses the
coefficient at `b` and does not assert the next state's guard.
The post-stopping version adds the incoming actual carry; it does not
reset the coefficient at the stop. Its leading level-one upper bound
is honestly stated to remain above `m/60`.

For disjoint intervals at the same level, all eligible endpoints use
the same mechanical dictionary and the same state strip. Their total
number is bounded by `k+1`, not by a separate dictionary for each
interval. Adding at most `k` discarded endpoints per interval proves
the displayed shared count. Applying the phase estimate separately
gives the correct remainder `3R/5`. No uniform bound on the number
of intervals is inferred.

## Transfer to the frozen formal ramp

The conservative slack-one tail has visits from `p+a+1` through
`n-1`, hence length `m-a-1`. The recorded inequalities give

    v > 35L/24 - 18,
    v < 24(L+1)/19 + 3.

Their difference is `(89L-10152)/456`, positive throughout the
frozen construction's `L>=3500` range. The contradiction requires
actualness through the tail, which is assumed only for this exclusion
argument; the earlier formal construction is not invalidated.

The boundary is at least one, so the counted visits start no earlier
than `p+2`. With `U_(p+2)-U_p>=3`, their slack-one totals exceed
`U_p`, correctly placing the excluded tail at or after the adaptive
stop if its prefix were actual. The theorem does not exclude arbitrary
changing-slack paths or establish a favorable next entry.

## Code and report transcription

The verifier builds complete finite mechanical dictionaries using exact
rational intercept powers, checks the right-hand factor at every cut,
and compares source phases with independent integer floor differences.
Its small actual integer orbits and complete word cylinders genuinely
test the doubled ternary spacing. The formal ramp controls test the
rejected length profile without asserting its actualness.

The base checks stop at the first odd-checkpoint barrier failure and
test fixed-level runs only on the guarded prefix. The carry value at
the following index is used with the correct contribution convention.
These controls neither compute a nonbase full source nor establish the
imported uniform distinctness theorem numerically.

The full report fragment agrees with the note on hypotheses, visit
counts, strict strip cutoff, integer constants, shared dictionary,
carry indexing, and the scope of the actual ramp exclusion. No rendered
PDF inspection is claimed in this review record.
