# Consolidated branch map

Updated: **8 December 2026**, following the user's request to consolidate
work across GitHub branches.

## One active integration point

| Branch | Exact base or imported head | Current role |
|---|---|---|
| `main` | Audited at `48d96a493c08018ba1cd3fdc7e0f92150a0c2901` | Canonical merged research; includes PRs #42 and #43. |
| `integration/consolidated-research-2026-12-08` | Starts at that main head; merge `0c3ee04fe796841eb12fa1d7d6a7627ba2095079` imports `5ae2173839d11f38928b01261a225ab634b884cd` | **The active branch and one PR to main.** All currently identified research is represented here. |
| `research/annulus-forward-mergers-2026-12-08` | `5ae2173839d11f38928b01261a225ab634b884cd` | Preserved source checkpoint; imported intact into the integration branch. Continue on the integration branch. |

The previous stack is complete: [PR #43](https://github.com/vkuncak/collatz/pull/43)
was merged into the #42 branch, and [PR #42](https://github.com/vkuncak/collatz/pull/42)
was then merged into main. The original published heads `36ef132` and
`77fb8e8` are verified ancestors of main. Their deleted remote branches
may still appear as stale local tracking references; those are not live
work assignments.

Keep this consolidation on one active branch. The work is published in [PR #44](https://github.com/vkuncak/collatz/pull/44)
to main, initially at `4049b4e970a6a492b73863a1bfcc632018cf68db`.
Do not create another stack merely because an archived instruction says to do so. After its
PR is merged, fetch main and verify the integration head's ancestry
before resuming from the consolidated baseline.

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
on the active integration branch. The current source task and proof
status are in [CONTINUATION.md](../CONTINUATION.md).

All existing mathematical components remain frozen at their recorded
snapshots. The 484-page PDF remains the verified #42 report edition;
the later recursive proofs and forward calibration are in the same
repository and linked from its reading guide. Branch integration itself
preserves the earlier mathematical content and makes no report-build claim.
The subsequent [sequence-existence supplement](sequence-existence-literature-2026-12-08/README.md)
is additive work on this same branch: it generalizes fixed-word certificates
and records a fresh primary-source search, without asserting universal coverage.

No remote historical branch was deleted, and no published commit was
amended or force-pushed. Prior branch instructions are preserved in
[the consolidation archive](../historical/branch-consolidation-2026-12-08/README.md)
as historical data. The latest root instructions govern current work.
