# Research directions and branch boundaries

The common expository revision was merged into main in PR #8, and the
finite-complexity audit and structured-parity continuation in PR #9.
The first-passage offset analysis was merged in PR #10 and the source-conditioned
continuation in PR #11. The current source-height work starts from main at
`2a4ca74f9cdd9ba2f9597ccfec531d0c6ff0a672`.

The source-height and orbit-code continuations are separate, stacked branches.
Merge source height first; orbit-code separation then adds the literature
reconstruction, chronological real/dyadic equivalence and its approximation
barrier. The latter branch starts from the source-height report commit
`a4a0c1ea9ccebd1fc66b1132eead3e958451e510`.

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

The common exposition, paper 173 continuation, first-passage results, and
source-conditioned results are already merged. Merge research/source-height-gap
onto main first. The separate research/orbit-code-separation continuation is
stacked after it. The inverse and actual-parity research briefs remain
independently reviewable. Future established results should remain in their
own component directories until report integration.

When a result becomes a dependency of another branch, record its
precise theorem and supporting commit. Do not treat a proposed lemma,
a finite experiment, or a platform acceptance report as a proved
premise. Keep source-specific balance, structured-word restrictions,
and universal reduction coverage as distinct conclusions.

Branches can be deleted once their commits are reachable from main.
The source-height and orbit-code branches should be retained until their work is
merged or deliberately abandoned; the same rule applies to any
unmerged inverse or actual-parity notes.
