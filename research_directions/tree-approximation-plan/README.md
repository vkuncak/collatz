# Tree approximation and the subsequent research plan

This component records an expository research plan after the finite-phase
and separated-block results merged in PRs #18 and #19. It starts from main
at `b9315c1901743ca78f9b036f2690071509a0a28c`.

The plan keeps exact exclusion of the prescribed residual middle numerator
as the primary finite objective. It proposes a common actual-prefix record,
two separate investigations of approximation heights and interior block
arithmetic, and a reconciliation against the same carry cells. These future
work packages are not claimed to have been completed by this component.

## Supporting notes

- [TREE_APPROXIMATION.md](TREE_APPROXIMATION.md) gives the least compatible
  index, its three terminal anchors, exact update and cancellation laws,
  the finite-hit equivalence, and the full odd-checkpoint precision rule.
- [LITERATURE.md](LITERATURE.md) identifies the classical rational
  reconstruction and inverse-tree counting inputs, with short transfer
  proofs and their exact scope.
- [PLAN.md](PLAN.md) gives the staged work packages, an interior-band
  theorem target, controls, dependencies, and explicit decision rules.

The report places the definitions next to rational coverage, reconstruction
next to the height background, and the staged plan at the end of the final
main section, before the appendices. The new identities are elementary
consequences of existing conjugacy and affine arithmetic. The imported tree
count is a historical published theorem, not a new counting result.

## Finite interface checks

From the repository root run:

    python3 research_directions/tree-approximation-plan/verify_interfaces.py

The driver compares the recursive generator with direct affine inversion
and actual rational iterations for every binary word through length ten.
It checks the source identities on 128 finite integer prefixes, and compares
Euclidean rational reconstruction with exhaustive primitive-pair enumeration
for every residue modulo powers of two through 1024. The exact ranges and
overlapping assertion counts are recorded in
[interface_checks.json](interface_checks.json).

These checks validate finite examples and implementations. The infinite
stabilization statements have ordinary mathematical proofs; finite testing
does not establish them. The published tree-counting computation is not
replayed here. No historical Lean replay, new stopping-time bound, residual
descent theorem, or Collatz proof is claimed.
