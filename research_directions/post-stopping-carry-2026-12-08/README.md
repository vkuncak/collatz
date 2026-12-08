# Carry after the adaptive stop

Date: 8 December 2026. Parent main:
`4a8096f4d986e6d04879616b3adec24a1005d384`, after merged PR #32.
Branch: `research/post-stopping-carry-2026-12-08`.

This continuation advances the later-carry task while preserving the
prescribed source, original target, coefficient normalization, clock,
guards, and horizon. It proves an actual constant-slack residence bound
that excludes the preceding full delayed-ramp family, extends the small
carry certificate through successful source refinements, and supplies
a quantitative original-scale renewal criterion.

**The uniform upper bound `e_(q+1)-e_(p+1)<=m/60` remains unproved.**
No unrestricted central-band exclusion or new actual nonbase descent
is claimed.

## Results and limits

| Result | Conclusion | Remaining premise or limit |
|---|---|---|
| Constant-slack residence | Any constant-slack interval at level `c` in a guarded actual prefix has at most `2*ceil(12(L+c)/19)+1` visits. | This does not bound arbitrary changing-slack occupation. |
| Full delayed-ramp exclusion | The slack-one tail in the previous bounded-ramp family is too long to be actual, for every `L>=3500` in that construction. | The formal construction remains valid, and other actual candidate families remain. |
| Original-scale renewal ledger | The carry is bounded by exact entry, length, and undershoot prices, including the last truncated block. | The source must still control the expensive renewals. |
| Short-renewal certificate | At most `m/40` blocks of four visits or fewer suffices for carry below `m/60`. | This count bound is a sufficient source obligation, not a proved property of the source. |
| Enlarged source budget | An extra `floor(31J_r/53)+1` source bits preserve the prior total bound `2^(-J_r)` to the enlarged stop. | One unresolved valuation may consume the entire additional precision without a new completed step. |
| Exact refinement credit | A finite, deterministic decoder can extend the certificate while retaining an explicit carry budget and the original guards. | It may halt at an unresolved overshoot; its base example is a finite control on a known trajectory. |
| Scalar Yu limitation | After the first stop, the inherited pointwise scalar envelope is automatic under the retained guards. | A stronger joint source estimate could still supply information; this is not an impossibility claim for Diophantine methods. |

## Reading route

1. [Synthesis and the remaining upper-bound task](POST_STOPPING_SYNTHESIS.md).
2. [Original-scale renewal budgets](renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md).
3. [Post-stopping source precision](precision/POST_STOPPING_PRECISION.md).
4. [Constant-slack residence and delayed-ramp exclusion](arithmetic/CONSTANT_SLACK_RESIDENCE.md).
5. [Provenance](PROVENANCE.md), [internal review](REVIEW.md), and
   [verification record](validation.json).

The exact source, original target, carry identity, and necessary lower
bound are recalled in the synthesis. The frozen preceding
[upper-bound component](../source-carry-upper-bound-2026-12-08/README.md)
and [source-carry component](../source-occupation-2026-12-08/README.md)
retain their proofs and earlier scopes.

## Verification

From the repository root:

    python research_directions/post-stopping-carry-2026-12-08/validate.py

The aggregate driver runs only the three new exact-control suites and
checks all 821 frozen parent research-source hashes, along with the 188
historical formal-artifact hashes and the recorded scope of 464 public
declarations. Uniform claims use the ordinary proofs; finite controls
exercise formulas, finite decoders, examples, and arithmetic constants.
Repeated executions are not counted as additional evidence.

The actual base source is used for finite controls. Nonbase controls use
finite modular precision, not a full source or trajectory. The inherited
Yu, rotation, and Rhin inputs retain their prior attribution and scope.
No historical research suite, Lean proof, or external peer review is
replayed or claimed. The report build, frozen source URLs, preservation,
and rendered-page checks are recorded separately after integration.
