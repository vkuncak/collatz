# Branch policy and current scope

Updated: 8 December 2026, after the user requested consolidation on main.

## Canonical work and one integration branch

**main is the canonical home of completed research.** The current temporary
branch `research/changing-slack-renewals-2026-12-08` starts at main commit
`e731a87a42f0c29361c10958a13299b836807c8e`, the merge of PR #34. Its focus
is the reconstructed changing-slack/source-word checkpoint, the report,
and the following bounded-entry continuation. [PR #35](https://github.com/vkuncak/collatz/pull/35)
targets main directly.
The reviewed research snapshot `29954f07112df5041d64955940ec773968b32b8e`
is a preserved commit on that integration branch. The bounded-entry
component is frozen at `ce24e17e00c842717728ec060a246727d5655d84`;
both checkpoints are on this single branch.

Parallel tasks share this branch with distinct owned directories:

| Owner | Paths and focus |
|---|---|
| Lead/integration | Root guidance, report, aggregate receipts, branch registry, commits and publication. |
| Renewal/dynamics | Frozen dynamics component: short-cluster grammar and capacity limits. Subsequent source-dependent charge work belongs in a new component directory on this same branch. |
| Arithmetic | Frozen arithmetic component: weighted deep carry, bounded-entry target and source precision. Next focus: the moving inverse-source implication. |
| Strategy/formal controls | Frozen strategy component: marked formal family and overlapping-window proof. Next focus: independent source-target review and global proof gates. |

Both mathematical components are frozen at the snapshots above; subsequent
tasks must not edit their files. Use a new component directory for further
work while retaining this single integration branch. Reviewed checkpoint commits can continue on the
same integration branch while its PR is open. After a user merge, fetch
main and create the next temporary integration branch from that baseline.
Do not continue committing on a branch whose PR was already merged.

If a separate branch becomes necessary for isolation, record its exact
base, focused task, owned paths, dependencies and integration order here
and in CONTINUATION.md before starting work. Do not modify shared report
or root files concurrently. Branch proliferation is not needed merely
because mathematical subtasks are independent. Merge and force-push
permissions remain governed by the current user authorization.

## Older remote tips

These are historical references, not additional active work assignments.
The ancestry check alone does not identify missing work after a cherry-pick;
patch equivalence and the changed files were checked as well.

| Remote branch | Observed tip | Disposition |
|---|---|---|
| `research/actual-parity-balance` | `8e6f2b8feac2a7503ccf3a09090ddcd7527d16ac` | Its two branch-only planning notes are preserved under `historical/branch-plans-2026-12-08/actual-parity-balance/` by this integration change. Resume future work from main. |
| `research/inverse-certificates` | `08973ac0b045b1217e6f0a92a235c10bc2725fb4` | Its two branch-only planning notes are preserved under `historical/branch-plans-2026-12-08/inverse-certificates/`. Resume future work from main. |
| `research/residual-prefix-suffix` | `526ad71a935d89fa34966a92b2b82598bfac1aa5` | `git cherry origin/main` reports its unique tip patch already represented on main. No separate continuation is assigned. |
| `research/residual-slack-profiles` | `9fc28e24a411a052a33624361e6ddc2ca38aa6be` | Its unique tip patch is likewise already represented on main. No separate continuation is assigned. |

See the [preserved plans](../historical/branch-plans-2026-12-08/README.md)
and [exact import manifest](../historical/branch-plans-2026-12-08/IMPORT_MANIFEST.json).
These copies preserve historical instructions as data; current
[AGENTS.md](../AGENTS.md) and [CONTINUATION.md](../CONTINUATION.md) control
new work. Remote branches are retained as historical references.
