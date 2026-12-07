# Residual slack profiles

This branch develops only the first residual-carry task. It adds no global
chronological-series result and makes no report edit.

- `SLACK_OCCUPATION_AND_CARRY.md` contains the proofs, limitations, exact
  controls, and recommendation for prefix-match exclusion.
- `slack_profiles.tex` is an integration fragment, with labels `slack:*`.
- `verify_slack_profiles.py` is the exact integer/rational driver.
- `slack_profiles_receipt.json` records its scoped finite checks.
- `REVIEW_PARAMETER_CYLINDERS.md` records the independent sibling review.
- `review_parameter_witnesses.py` independently decodes and verifies all
  seven stored parameter-cylinder witnesses without importing their driver.
- `parameter_witness_review_receipt.json` records that replay and hashes
  the reviewed inputs and reviewer script.

Run the controls with:

```sh
python research_directions/residual-slack-profiles/verify_slack_profiles.py
python research_directions/residual-slack-profiles/review_parameter_witnesses.py
```

The reviewer uses the integrated `residual-parameter-cylinders` directory
when present, otherwise the sibling workspace checkout. An explicit
`--source-dir` and an optional `--receipt` path are also supported.
The main receipt records 3,639 exhaustive formal words, 72,780 occupation
assertions, 1,485 binary-clipping cases, 170 exact dynamic-program maxima,
actual residual controls, and 512 sampled formal spike words. These
computations audit the written identities and constructions; the universal
statements rely on their proofs.

## Main results

The exact weighted slack occupation determines the carry offset and gives
both near-barrier visit bounds and long-excursion bounds. At the last
noncrossing total, a binary slack dynamic program gives the sharp formal
loss for a specified off-barrier count. A refined finite-word height
argument proves that an actual survivor at `n=floor(17L/8)` has at least
two off-barrier interior checkpoints, giving a strict extra loss greater
than `Gamma_n/6` from the formal maximum.

The improvement is limited: the simple new cap removes one additional
integer candidate at `r=7` and none at `r=4,5,6`. The exact source match
remains open. This is a uniform cap without additional observed prefix
information; two off-barrier positions in an already retained actual
prefix subsume its count premise, and the strongest conditioned maximum
can be stronger. The argument refines the existing finite
periodic-approximation method; no general complexity or priority claim is
made.

A complementary formal construction preserves partial source bits, all
formal height guards, a fixed suffix, and offsets below `4/3`, while
allowing independent slack spikes, high factor complexity, and every
fixed numerator/endpoint residue modulo a modulus coprime to six. It
does not impose the complete source congruence or the exact carry lattice.
This scopes which relaxed tests still leave the arithmetic gap.

The root continuation owns the separate cap retaining the entire known
prefix. The residual-carry bridge continuation owns exact backward
middle-word matching. The slack tests are intended as necessary
constraints for those source-specific branches, not substitutes for them.

The parent owns isolated source commits, reconciliation, and any report
integration. This component makes no commit or push.
