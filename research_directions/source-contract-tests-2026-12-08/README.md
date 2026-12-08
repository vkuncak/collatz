# Source-contract tests: aggregate occupation and finite switch cylinders

Date: 8 December 2026.
Baseline: `abc7ae71ba8f1faf64fef0bebf50321d7aca5ab6` (merged PR #26).
Branch: `research/source-contract-tests-2026-12-08`.

This component carries out the next decision in
[`CONTINUATION.md`](../../CONTINUATION.md) and the contract and decoder
subsections of the report's
[`critical_reassessment.tex`](../../research_report/sections/critical_reassessment.tex).
It proves quantitative restrictions on those two proposed mechanisms.
It does **not** prove a uniform crossing, exclude every critical-total
central carry, or establish universal Collatz termination.

## Results and their scope

| Result | What is established | What remains missing |
| --- | --- | --- |
| Aggregate-loss calibration | A uniform, effective rotation estimate turns failure of the declared loss test into a positive linear count of shallow-slack checkpoints. Those actual checkpoints lie in `[N,17N)`. | A source-dependent upper bound on that count, or another sufficient exclusion. |
| Finite switch cylinders | Every fixed finite `(1,2)/(2,1)` pattern after the certified prefix occurs on one exact residual-parameter class. The union of the length-`q` patterns has relative natural density `4^(-q)`. | A restriction with growing slot length, fixed outside valuations and endpoint, or an exhaustive family covering every relevant middle. |
| Exact base-case check | At `r=4`, the actual prefix first fails the coefficient barrier at odd index 216, before the declared cut 263. | This finite certificate does not settle the other members of the parameter progression. |

The two proof notes are:

- [Aggregate loss, shallow slack, and narrow-range occupation](AGGREGATE_LOSS_CALIBRATION.md).
- [Finite decoder cylinders and their exact parameter density](FINITE_DECODER_OBSTRUCTION.md).

All hypotheses are inherited explicitly from the declared test:

    r = 4 + 2^54 j, j >= 0;
    L = 2*3^r + 1; N = 2^L - 1;
    b = 1; z = (3^(L+2) + 13)/128;
    p = 16; t = 51; k = 9;
    n = floor(17L/8); s = U_n;
    m = n-p; q = p+floor(3m/4).

The loss test fixes no suffix; `k=9` defines the retained central band.
Its feasibility conditions, original target, and exact source remain in
force. The aggregate note uses a different letter for the number of
exposed coordinates when needed; the decoder note's slot count is a
separate variable, not the loss cut.

## Consequence for the workplan

The aggregate route now has a concrete sufficient target: rule out the
necessary linear occupation of `[N,17N)` on the feasible branch, using
the prescribed source. A new occupation estimate must retain the same
horizon and band and must not merely count a replayed finite trajectory.
The original aggregate lower bound and broader safe-budget crossing
objective remain open.

For the switch route, a uniformly forbidden fixed initial pattern is
unavailable across the entire parameter progression. Every such pattern
occurs, with original-target guards at every such pair-prefix occurrence.
This is a statement about finite prefixes, not an actual bad
completion at the fixed horizon. The remaining arithmetic target must
use growing length, the unexposed outside word, exact endpoint equality,
or another substantive relation. Rejecting a chosen family still needs
an exhaustive-cover theorem before it can imply descent.

Even an eventual critical-total central-band exclusion would leave
other carries, every compatible suffix, all other deficient totals,
and the remaining residual parameters. Descent of each residual below
its own starting value remains distinct from universal reduction coverage.

## Reproduction and provenance

The component uses Python's standard library and exact integer or rational
arithmetic. Run its three verifiers from the repository root:

```sh
python research_directions/source-contract-tests-2026-12-08/verify_rotation.py
python research_directions/source-contract-tests-2026-12-08/verify_decoder.py
python research_directions/source-contract-tests-2026-12-08/verify_contract.py
python research_report/check_sources.py
```

The first three commands check this component's finite arithmetic controls;
their receipts give their actual scope. The last command checks the frozen
report sources and historical formal-artifact hashes. It does not replay
the historical Python suites or Lean proofs. No new formal verification
or external peer review is claimed.

Read [REVIEW.md](REVIEW.md) and [validation.json](validation.json) for the
completed internal review and verification record. The report PDF and
its frozen research sources retain their existing edition; this component
is a separately recorded continuation.
