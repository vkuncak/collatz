# Research directions and branch boundaries

The common expository revision was merged into main in PR #8, and the
finite-complexity audit and structured-parity continuation in PR #9.
This first-passage continuation starts from main at
04ff984bb6380143308618c1f7c0c38d94954408.

The directions share the merged foundations and do not depend on an
unmerged sibling continuation.

| Branch | Entry point | Next decisive result |
|---|---|---|
| [research/inverse-certificates](https://github.com/vkuncak/collatz/tree/research/inverse-certificates) | research_directions/inverse-certificates/README.md | An integral smaller-source merger for a proved infinite residual subfamily, outside the fixed descriptions already excluded. |
| [research/actual-parity-balance](https://github.com/vkuncak/collatz/tree/research/actual-parity-balance) | research_directions/actual-parity-balance/README.md | A source-dependent proof of the growing-endpoint odd-count bound, stronger excess bound, or another sufficient actual crossing. |
| [research/structured-parity-approximation](https://github.com/vkuncak/collatz/tree/research/structured-parity-approximation) | research_directions/structured-parity-approximation/README.md | An approximation certificate covering arbitrary bad prefixes, or a proved actual finite-complexity premise. |
| [research/first-passage-offsets](https://github.com/vkuncak/collatz/tree/research/first-passage-offsets) | research_directions/first-passage-offsets/README.md | A source-dependent bound on a bad event under exact dyadic admissibility, using drift-preserving offset estimates where applicable. |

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

The common exposition and paper 173 continuation are already merged.
The first-passage continuation can be merged directly after PR #9;
it has no unmerged dependency. The inverse and actual-parity research
briefs can be reviewed independently in either order.
Neither is a prerequisite of the first-passage results. Future continuations should
stay in their own directories until an established result is ready
for report integration.

When a result becomes a dependency of another branch, record its
precise theorem and supporting commit. Do not treat a proposed lemma,
a finite experiment, or a platform acceptance report as a proved
premise. Keep source-specific balance, structured-word restrictions,
and universal reduction coverage as distinct conclusions.

Branches can be deleted once their commits are reachable from main.
The first-passage branch should be retained until this continuation is
merged or deliberately abandoned; the same rule applies to any
unmerged inverse or actual-parity notes.
