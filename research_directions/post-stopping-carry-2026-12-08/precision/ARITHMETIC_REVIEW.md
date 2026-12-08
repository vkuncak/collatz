# Independent internal review: actual constant-slack residence

Date: 8 December 2026. Reviewer: the parallel precision researcher.
Baseline: `4a8096f4d986e6d04879616b3adec24a1005d384`.

## Verdict and scope

**Pass.** I read the complete proof note, its report fragment, and its
exact-control driver. I checked the inherited order-rigidity statement
in its retained guarded horizon and checked all ten receipt bindings.
No mathematical correction was requested. This is an internal proof,
code, and transcription review, not external peer review or a new audit
of the inherited logarithmic-form input.

## Proof checks

1. The strip estimate uses the original carry: `e_0<1` and guarded
   increments below `1/3` give `e_i<1+n/3<L+1`. At fixed slack
   `sigma`, the difference between the displayed lower and upper state
   bounds is exactly `2^sigma(2^L+2E_*)`, strictly below
   `2^(L+sigma+1)`. The diameter is global over the guarded prefix,
   so it also applies to disjoint intervals at the same level.
2. The mechanical-factor argument has `k` distinct interior cut points
   and at most `k+1` words. Its right-continuous endpoint convention
   introduces no extra isolated factors. Constant slack on the full
   visit interval makes the preceding `k` valuations at indices
   `a+k,...,b` exactly those mechanical factors.
3. Subtracting two equal-word affine identities gives divisibility by
   `3^k`; endpoint oddness supplies the relatively prime factor two.
   This remains valid for overlapping occurrences. With the strict
   diameter bound, equal words force equal endpoint states whenever
   `2*3^k>=W_sigma`.
4. The inherited Corollary 2.1 in
   `ORDER_RIGIDITY_AND_RETURNS.md` applies to every actual guarded
   prefix through `b<=n`; it supplies the distinctness needed here,
   including across separate constant-level intervals. No future
   critical total or central-band endpoint is needed for residence.
5. There are `v-k` eligible endpoints, giving `v<=2k+1`. The exact
   comparison `3^12>2^19` validates the integer choice
   `k=ceil(12(L+sigma)/19)`. Across disjoint intervals, the same
   factor dictionary gives `sum(v_j-k)_+<=k+1`, rather than a separate
   dictionary charge per interval.
6. The carry sums use visits `a,...,b` and therefore end at `e_(b+1)`.
   They do not assert a guard at checkpoint `b+1`. Adding the stopped
   incoming carry keeps the original normalization. The phase-error
   term is charged once per disjoint interval, as required.
7. For the frozen delayed ramp, the conservative tail length is
   `m-a-1>35L/24-18`; the residence upper bound is strictly below
   `24(L+1)/19+3`. Their difference is
   `(89L-10152)/456`, positive throughout `L>=3500`.
   The counted visits have indices at least `p+2`, so slack one puts
   them after the initial static barrier. The conclusion excludes
   the entire actual realization of that tail, while preserving the
   validity of the earlier formal construction and its protected prefix.

## Driver and transcription

The driver constructs complete mechanical dictionaries from exact
rational cut points, checks actual small-integer affine occurrences,
retains terminal oddness, and separates formal ramp controls from the
materialized base source. Its base run stops at the first barrier
failure, checkpoint 216; residence and shared-dictionary checks use
only the guarded prefix through 215. The report fragment carries the
same constants, factor count, divisibility, guard scope, endpoint carry
indexing, and full-ramp exclusion.

The author-run receipt reports **91,221 exact assertions**. I did not
rerun the suite or count those controls as additional independent
assertions. I independently checked that all **10** dependency hashes
in the receipt matched the current files.

## Bound artifacts

All paths below are relative to
`research_directions/post-stopping-carry-2026-12-08/arithmetic/`.

| Artifact | SHA-256 |
|---|---|
| `CONSTANT_SLACK_RESIDENCE.md` | `eebd7c7c89f82eadeaf654e39955e95c56c8ee22cd5509e55e71992d0d0c0cb8` |
| `verify_slack_residence.py` | `34ff8abfc994ef8767c4b776438389899892a8f217e2f2a7b31147f9893a0f89` |
| `report_fragment.tex` | `9c04e1a9e658036ed9789ba5e6905cb51525aec9ad956932f7a48b6517132f92` |
| `validation.json` | `a98a937efc2d294d09f803918e1a53a15195e32bf0e117dd7a539c16d7d18fa5` |

This review is bound by the root aggregate, not by the reviewed suite's
own receipt, avoiding a review/receipt hash cycle.
