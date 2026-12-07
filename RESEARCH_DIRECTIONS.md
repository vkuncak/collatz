# Research directions and branch boundaries

The common expository revision was merged into main in PR #8.
This continuation includes main at
eae9d9f78382eb7172c7b44b17863ab80697eb20.

The three continuation branches inherit that common revision. They do
not depend on each other's unmerged work.

| Branch | Entry point | Next decisive result |
|---|---|---|
| [research/inverse-certificates](https://github.com/vkuncak/collatz/tree/research/inverse-certificates) | research_directions/inverse-certificates/README.md | An integral smaller-source merger for a proved infinite residual subfamily, outside the fixed descriptions already excluded. |
| [research/actual-parity-balance](https://github.com/vkuncak/collatz/tree/research/actual-parity-balance) | research_directions/actual-parity-balance/README.md | A source-dependent proof of the growing-endpoint odd-count bound, stronger excess bound, or another sufficient actual crossing. |
| [research/structured-parity-approximation](https://github.com/vkuncak/collatz/tree/research/structured-parity-approximation) | research_directions/structured-parity-approximation/README.md | An approximation certificate covering arbitrary bad prefixes, or a proved actual finite-complexity premise. |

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

The common exposition is already merged. Review the paper 173
continuation next: it completes the requested literature task and
integrates its results into the report. The inverse and actual-parity
research briefs can be reviewed independently in either order.
Neither is a prerequisite of this audit. Future continuations should
stay in their own directories until an established result is ready
for report integration.

When a result becomes a dependency of another branch, record its
precise theorem and supporting commit. Do not treat a proposed lemma,
a finite experiment, or a platform acceptance report as a proved
premise. Keep source-specific balance, structured-word restrictions,
and universal reduction coverage as distinct conclusions.

The earlier branches can be deleted once their commits are reachable
from main. These new continuation branches contain their own unmerged
notes and should be retained until those contents are merged or
deliberately abandoned.
