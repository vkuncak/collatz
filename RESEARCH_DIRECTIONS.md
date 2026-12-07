# Research directions and branch boundaries

The report's common expository revision is on
[docs/expository-foundations](https://github.com/vkuncak/collatz/tree/docs/expository-foundations),
based on merged main at 93b82bca7f1807dd99fbf640a0cddbb70168fb26.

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
research briefs. The structured approximation branch additionally
records the finite factor-graph interface checked during the literature
review. That elementary interface does not establish the external
Subspace-Theorem argument.

## Integration order

Review and merge the common exposition first. Thereafter each research
branch can be reviewed independently against main. A continuation
should change its own directory until an established result is ready
to integrate into the report.

When a result becomes a dependency of another branch, record its
precise theorem and supporting commit. Do not treat a proposed lemma,
a finite experiment, or a platform acceptance report as a proved
premise. Keep source-specific balance, structured-word restrictions,
and universal reduction coverage as distinct conclusions.

The earlier branches can be deleted once their commits are reachable
from main. These new continuation branches contain their own unmerged
notes and should be retained until those contents are merged or
deliberately abandoned.
