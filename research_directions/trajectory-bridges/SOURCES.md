# Source roles and proof status

The new finite identities and short consequences are proved in the notes
and the report. They reorganize the repository's existing arithmetic and
combine existing estimates. No literature-priority claim is made, and no
new deep external theorem is imported in this continuation.

## Internal dependencies

All prior research artifacts are preserved. The baseline manuscript is
`46d484dc99523c9af2bcb424ccb5f0e3d0482efb`, merged into main as
`3fecd2c5b21ea98dc9d45d02ca678e6a75ae9999`.

- `cert:parity`, `cert:inverse`, `red:induction`: finite parity cylinders,
  actual positive inverse paths, and reduction coverage.
- `approx:crossing`, `carryprune:budget`, `carryprune:barrier`: the affine
  first-crossing bound, its residual threshold, and exact guarded-source
  equivalence. The first bound is combinatorial for formal words.
- `slack:identity`, `bridgefront:recursion`, `paramcarry:defect`: ordered
  slack occupation, complete middle decoding, and parameter precision.
- `forward:real-limit`, `chrono:sharp-tail`, `chrono:product`: real
  convergence for a nonrepeating positive orbit, normalized tail >1,
  and the exact reduced local approximation product with its boundary case.
- `bgwords:commutation`, the structured-word classification: common
  primitive roots of commuting words and explicitly periodic anchors.
- `p173geo:anchors`, `p173int:interface`: the report's reconstructed
  phase-anchor and fixed-coordinate interface, with all its hypotheses.
- `sunits:exit`, `chrono:positive-center-units`: fixed-center arithmetic
  restrictions obtained from the published unit-equation theorem.

The J71 input receipt is pinned by SHA-256
`9e7696fa37c729b185529f0add11af4f4a41a685a2122cd6a23f9904220fb22d`.
It is the existing file
`research_directions/residual-parameter-cylinders/receipt.json`.
The new drivers do not replace or rewrite that archived receipt.

## Primary literature checked for scope on 7 December 2026

- J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt,
  *Linear equations in variables which lie in a multiplicative group*,
  Annals of Mathematics 155 (2002), 807–836.
  <https://annals.math.princeton.edu/2002/155-3/p04>
  The publisher's statement gives finiteness and a rank/dimension bound
  for nondegenerate solutions in a finite-rank multiplicative group.
  The full fixed-center application and checks are already in the baseline
  report. A phase-dependent center does not inherit its fixed-coefficient
  application without a separate argument.
- Terence Tao, *Almost all orbits of the Collatz map attain almost bounded
  values*, Forum of Mathematics, Pi 10 (2022), e12; arXiv:1909.03562v7.
  <https://arxiv.org/abs/1909.03562v7>
  The author's current abstract states the logarithmic-density result for
  every function tending to infinity and describes the first-passage and
  ternary Fourier approach. This has different quantifiers from a
  restriction on one prescribed least counterexample. The repository
  already uses and records version 7 in its first-passage component.

The existing published empirical verification bound is not updated here.
Exact large-input controls, the terminating r=4 example, and a symbolic
finite-survivor family do not extend a contiguous verified interval.
