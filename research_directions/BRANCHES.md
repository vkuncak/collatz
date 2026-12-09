# Consolidated branch map

Updated: **9 December 2026**, after PR #44 was merged and the report
and post-report work were assessed together.

## One active research point

| Branch | Exact base or imported head | Current role |
|---|---|---|
| `main` | `4bab7cae93b9d7c131695c373714846a388629e5` | Canonical merged research; includes PRs #42, #43 and #44. |
| `research/strategy-assessment-2026-12-09` | Based directly on that main head | **The active assessment branch, published in [PR #45](https://github.com/vkuncak/collatz/pull/45).** New notes and bounded controls are additive. |
| `integration/consolidated-research-2026-12-08` | Published research head `95abeae77084b9ba9130c5ee426ea4e5318d18b1` | Merged through [PR #44](https://github.com/vkuncak/collatz/pull/44); no longer an active assignment. |
| `research/annulus-forward-mergers-2026-12-08` | `5ae2173839d11f38928b01261a225ab634b884cd` | Preserved original source checkpoint; now contained in main. |

PR #44 was merged on 9 December 2026 at 05:59:35 UTC (06:59:35 CET).
Its published head is an ancestor of main, and the main merge tree
matches that research tree. PRs #42 and #43 were already merged.
No older branch has an outstanding identified research import.

PR #45 initially publishes research head 3cf0b4995805b8acac2ec4691361cede47eeb138.
Publication and scope-clarification commits remain on this same branch.

Keep one active branch and one PR to main. Do not recreate the previous
stack merely because archived instructions name it. After a checkpoint
is merged, fetch main, verify the published head's ancestry, and resume
from the consolidated baseline.

## Disposition of the six older live branches

| Branch | Audited tip | Where its work is preserved |
|---|---|---|
| `docs/latex-research-report` | `a0429c2205563efcdc3a82da491707f5dc763bb7` | Ancestor of main; no branch-only commits. |
| `research/residual-parameter-cylinders` | `1f3a7ddfa7d38180f1b1930a6c19c6041b48533c` | Ancestor of main; no branch-only commits. |
| `research/residual-prefix-suffix` | `526ad71a935d89fa34966a92b2b82598bfac1aa5` | Equivalent patch in main at `611907724da3254a81dcdf8cff60b395e276e99d`; all 12 added files remain identical. |
| `research/residual-slack-profiles` | `9fc28e24a411a052a33624361e6ddc2ca38aa6be` | Equivalent patch in main at `4f081e6010b1348ce2a95c03b423429dbc9aa596`; all 9 added files remain identical. |
| `research/actual-parity-balance` | `8e6f2b8feac2a7503ccf3a09090ddcd7527d16ac` | Its only two branch-specific files are exact copies in the historical import directory. |
| `research/inverse-certificates` | `08973ac0b045b1217e6f0a92a235c10bc2725fb4` | Its only two branch-specific files are exact copies in the historical import directory. |

These are retained historical references. No missing research was found
on them. Ancestry alone was not used to dismiss the four nonancestor
tips: equivalent patches and final file blobs, or exact import hashes,
were checked separately. See the [older-branch audit](../historical/branch-consolidation-2026-12-08/OLDER_BRANCH_AUDIT.md)
and [four-file import manifest](../historical/branch-plans-2026-12-08/IMPORT_MANIFEST.json).

## Ownership and preservation

The lead owns Git, PR publication, shared guidance, the report and
integration checks. Parallel mathematical work uses distinct directories
on the active research branch. The current source task and proof
status are in [CONTINUATION.md](../CONTINUATION.md).

All inherited mathematical components remain frozen at their recorded
snapshots. The current assessment is in its own additive directory.
The 484-page PDF remains the verified #42 report edition;
the later recursive proofs and forward calibration are in the same
repository and linked from its reading guide. Branch integration itself
preserves the earlier mathematical content and makes no report-build claim.
The subsequent [sequence-existence supplement](sequence-existence-literature-2026-12-08/README.md)
is already merged into main: it generalizes fixed-word certificates
and records a fresh primary-source search, without asserting universal coverage.

No remote historical branch was deleted, and no published commit was
amended or force-pushed. Prior branch instructions are preserved in
[the consolidation archive](../historical/branch-consolidation-2026-12-08/README.md)
as historical data. The latest root instructions govern current work.
