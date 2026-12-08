# Approximation changes with the source cost retained

This direction follows the shared benchmark in
[approximation-benchmark](../approximation-benchmark/README.md). It is based
on merged PR #20 and keeps the interior-block investigation separate.

The main result is a sharp limitation, proved in
[APPROXIMATION_CHANGES.md](APPROXIMATION_CHANGES.md): actual positive
prefixes can retain their original target while two fixed reduced
completions, of heights 1 and 11 and primitive determinant 8, support
independently varying precision and cofactor parameters. The exact source
identity accounts for both. This refutes a source-independent gain from
these completion data; it does not refute a theorem with additional
residual-source, horizon, or carry-cell hypotheses.

The note also proves reduced determinant and cofactor identities for
arbitrary actual prefixes, including centers with denominator divisible
by three. Equal completions, changes of completion, and distinct labelled
state edges remain separate notions.

## Reproduction

From the repository root:

```sh
python3 research_directions/approximation-height-diagnostics/verify_approximation_changes.py --benchmark research_directions/approximation-benchmark/benchmark_records.json
```

The saved run passes 340,660 overlapping exact assertions. It covers all
positive odd sources below 128 through sixteen odd transitions and all
ordered pairs from the fixed dictionary `{1,5,7,5/3}`, ninety two-parameter
reset examples, and the shared benchmark's 75 actual records. Four formal
records are explicitly excluded from actual-orbit tests. The receipt
retains the input path supplied on the command line, so using another path
spelling changes that provenance field without changing the calculations.

The mathematical statements for all parameters have proofs in the note.
Finite sampling is not their proof. Ordinary assistant review is recorded
alongside the source and is not described as external peer review or
formal proof-assistant verification.

## Integration

This branch supplies the shared controls and this approximation direction.
The subsequent `research/interior-block-phase-defects` branch contains the
separate carry-cell result, its source-precision calibration, and the
combined expository report update. Merge this branch before that branch.
The compiled report is intentionally integrated once in the second PR.

The next useful approximation lemma must charge source height and specify
what additional restriction it imposes on the actual residual middle
problem. No new uniform descent or integer coverage theorem is claimed.
