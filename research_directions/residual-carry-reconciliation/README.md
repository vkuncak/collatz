# Residual carry reconciliation

This continuation focuses only on the first task: actual residual-family
carry exclusion at the fixed objective, retaining the original target and
the complete source condition. It branches across parameter arithmetic,
exact bridges, and slack profiles, then reconciles them with exact
source-conditioned extrema.

Read [RECONCILIATION.md](RECONCILIATION.md) for the comparison, the selected
continuation, and the precise remaining obligation. Read
[SOURCE_CONDITIONED_EXTREMA.md](SOURCE_CONDITIONED_EXTREMA.md) for the
independent fourth angle. The main continued result is the quantitative
bounded-suffix frontier in
[PREFIX_SUFFIX_BRIDGES.md](../residual-prefix-suffix/PREFIX_SUFFIX_BRIDGES.md).

The separate supporting components are:

- [residual-parameter-cylinders](../residual-parameter-cylinders/README.md);
- [residual-prefix-suffix](../residual-prefix-suffix/README.md);
- [residual-slack-profiles](../residual-slack-profiles/README.md).

Run the local exact controls with:

```sh
python research_directions/residual-carry-reconciliation/verify_source_conditioned_extrema.py
```

The receipt distinguishes exact finite controls from the proved symbolic
statements. It exhausts 73,560 small source-cylinder classes and checks
the rotation constants and finite phase partitions. The sibling drivers
independently check the exact bridge recursion, formal near-completions,
source precision, slack loss, and finite actual-survivor controls.

The proof review is ordinary mathematical and implementation review, not a
new Lean verification. No all-index residual descent, universal carry
exclusion, or proof of the Collatz conjecture is claimed.

The reconciled PR contains all reviewed components and the updated report.
The exploratory branches preserve the separate directions and need not be
merged again after that PR.
