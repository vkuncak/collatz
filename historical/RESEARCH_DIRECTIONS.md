# Research directions and branch boundaries

The integrated foundation through PR #16 is on `main`. The common-trajectory
comparison is PR #17, with report commit
`26c321103b81bb3ec3edb2148248a322162c15f3`.

The current global continuation is `research/finite-phase-units`, based on
PR #17. It proves finite-dictionary unit restrictions and source-height
budgets. The separate residual continuation is
`research/separated-block-arithmetic`, with exact short carry certificates
and a limited modular-saturation control. It is stacked after the phase
report commit `10c8ff69607a6fd6bc0a8ee05b73a4d216cbac07` for report
integration; its mathematical dependencies are PR #17 and earlier extrema.

Merge PR #17 first if pending, then the phase-dictionary branch, then the
residual block-arithmetic branch. Their source components and proof scopes
remain separate.

The table below records the enduring direction boundaries. Historical
branch names may be removed after their commits have been integrated; the
component entry points remain the source of the mathematical results.

| Branch | Entry point | Next decisive result |
|---|---|---|
| [research/inverse-certificates](https://github.com/vkuncak/collatz/tree/research/inverse-certificates) | research_directions/inverse-certificates/README.md | An integral smaller-source merger for a proved infinite residual subfamily, outside the fixed descriptions already excluded. |
| [research/actual-parity-balance](https://github.com/vkuncak/collatz/tree/research/actual-parity-balance) | research_directions/actual-parity-balance/README.md | A source-dependent proof of the growing-endpoint odd-count bound, stronger excess bound, or another sufficient actual crossing. |
| [research/structured-parity-approximation](https://github.com/vkuncak/collatz/tree/research/structured-parity-approximation) | research_directions/structured-parity-approximation/README.md | An approximation certificate covering arbitrary bad prefixes, or a proved actual finite-complexity premise. |
| [research/first-passage-offsets](https://github.com/vkuncak/collatz/tree/research/first-passage-offsets) | research_directions/first-passage-offsets/README.md | A source-dependent bound on a bad event under exact dyadic admissibility, using drift-preserving offset estimates where applicable. |
| [research/source-conditioned-offsets](https://github.com/vkuncak/collatz/tree/research/source-conditioned-offsets) | research_directions/source-conditioned-offsets/README.md | An exact arithmetic incompatibility or a source-dependent count bound fine enough to exclude one bad residual word; the partial-source laws and ordinary-source estimates are established. |
| [research/source-height-gap](https://github.com/vkuncak/collatz/tree/research/source-height-gap) | research_directions/source-height-gap/README.md | Exclude the exact height-selected bad word, or the finite terminal-carry window under actual no-descent guards; positive linear-slack Fourier extension remains an auxiliary open input. |
| [research/orbit-code-separation](https://github.com/vkuncak/collatz/tree/research/orbit-code-separation) | research_directions/orbit-code-separation/README.md | Add source arithmetic to the exact chronological real/dyadic formulation, or prove the forward and moving-root transfer needed by inverse-code laws; the natural six-form test is obstructed. |

## Shared foundation

The expository branch contains the updated report, classical background
with short proofs, worked examples, and the selected rStation review.
It changes no earlier research artifact and makes no new universal
coverage claim. Its new finite controls have their own explicit scope.

The inverse and actual-parity branches begin with focused quantitative
research briefs. The structured approximation branch now contains a
complete ordinary audit of paper 173/v1, exact residual transfers,
an all-prefix odd-run refinement, and explicit obstructions to
weakening the missing actual-word premise. Its report update is
independent of the other two branches. The source theorem and its
classical inputs retain their attribution; no formal verification
of those arguments is claimed.

## Integration order

The current order is stated above. Shared source snapshots and report
integration are recorded separately from the mathematical direction of
each branch. New established results stay in their own component directories
and cite their precise dependencies when entering the report.

When a result becomes a dependency of another branch, record its
precise theorem and supporting commit. Do not treat a proposed lemma,
a finite experiment, or a platform acceptance report as a proved
premise. Keep source-specific balance, structured-word restrictions,
and universal reduction coverage as distinct conclusions.

Branches can be deleted once their commits are reachable from main.
Retain any unmerged continuation until it is merged or deliberately abandoned.
