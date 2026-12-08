# Branch policy and current stack

Updated: 8 December 2026, after the user explicitly requested stacked PRs.

## Canonical baseline and ordered checkpoints

**main is the canonical home of merged research.** PR #41 is merged at
`8042f26e96133594af5ccc49a6105df9de6989e1`; ancestry of its exact
published head was verified in the fetched main. The user's latest request
supersedes the previous single-integration-branch workflow. Publish each
coherent checkpoint, then continue immediately on a new branch based on
its verified head; PRs are intended to merge into main in dependency order.
Do not merge or force-push without the corresponding authorization.

| Branch | Exact base | Parent / intended order | Scope |
|---|---|---|---|
| `research/source-bit-forcing-2026-12-08` | `64cfc1f84133411262219cd64539f2e278fc51a1` | [PR #36](https://github.com/vkuncak/collatz/pull/36) is merged | Frozen head `d47c63095e608ea2668aef52ec867f17a90574c1`: first-block credit, source curvature and marked-family exclusion. |
| `research/entry-cutoff-envelope-2026-12-08` | `d47c63095e608ea2668aef52ec867f17a90574c1` | [PR #37](https://github.com/vkuncak/collatz/pull/37) is merged | Verified head `6146085ec1b70d95f1de7d68700fbf9e4b517b67`; frozen research `77de963bcc4f64dda544eea515426620cfcf52a3` and 443-page report integration `03eea51c6aa1f7d959f7e9055f5ff2d7737875a6`. |
| `research/source-cofactor-relations-2026-12-08` | `6146085ec1b70d95f1de7d68700fbf9e4b517b67` | [PR #38](https://github.com/vkuncak/collatz/pull/38) is merged | Verified head `0e3e9c06777035cccd206d6218cc34d20705dec0`; frozen mathematics `cba54f8743c93f79a779454a1b716afacc4784ce`: consecutive cofactors, reduced height, bounded-window gcd and explicit small-combination certificate; 454-page report integration. |
| `research/precision-constrained-lattice-2026-12-08` | `0e3e9c06777035cccd206d6218cc34d20705dec0` | [PR #39](https://github.com/vkuncak/collatz/pull/39) is merged | Verified report head `e4ab65c2c398290a80af00d5bc20d95e92cc721f`; frozen mathematics `7a4acf164a739e90bd93ccad589becfc690bde44`, integrated into the 461-page report. |
| `research/endpoint-height-selection-2026-12-08` | `e4ab65c2c398290a80af00d5bc20d95e92cc721f` | [PR #40](https://github.com/vkuncak/collatz/pull/40) is merged | Verified frozen head `b2d61acb1f47265f2baf3d47b491ecb544c8ed94`: completed 28-file component; report integration follows in the sufficient-set checkpoint. |
| `research/sufficient-set-mergers-2026-12-08` | `b2d61acb1f47265f2baf3d47b491ecb544c8ed94` | [PR #41](https://github.com/vkuncak/collatz/pull/41) is merged | Frozen mathematics `dcfa08af6feeb24627ecd65fe17a7b12a8785b8a`: 41 files, 8,960 primary and 972 independent review controls. Published report head `cf12e99a0c3d66a4ac6e58bccc695c7a2d9aad0f`; 479-page report. |
| `research/sufficient-set-residuals-2026-12-08` | `cf12e99a0c3d66a4ac6e58bccc695c7a2d9aad0f` | [PR #42](https://github.com/vkuncak/collatz/pull/42) follows merged #41 and targets main; parent ancestry verified | Verified report head `77fb8e8bf4b5afd451cbbc730577e7c3199c565e`; frozen mathematics `5cca3fd8ec9ff6c33f8fc05e6f0092652e52c146`: 28 files, 19,454 primary and 814 independent controls. Current report: 484 pages, new Section 3 on pp. 29–32. |
| `research/recursive-sufficient-set-2026-12-08` | `77fb8e8bf4b5afd451cbbc730577e7c3199c565e` | [PR #43](https://github.com/vkuncak/collatz/pull/43) targets the open #42 branch | Verified published head `36ef13203352be50d39c719149737ad2f9b93442`: 20-file mathematical component; 604 primary, 5,188 co-developer and 83 independent controls. Current 484-page report remains frozen. |
| `research/annulus-forward-mergers-2026-12-08` | `36ef13203352be50d39c719149737ad2f9b93442` | Active next branch after PR #43 | Six least-source calibrations and six exact forward-return progression extensions; 4,096 checks, 1,345 actual steps. Uniform h coverage and next report integration remain open. |

The merged `research/changing-slack-renewals-2026-12-08` remote branch
has been deleted. Its research snapshots `29954f0`, `ce24e17` and report
integration `6dd2c79` are preserved in main. A fetch requesting that
deleted branch failed with "couldn't find remote ref"; fetching main
succeeded. That observation is not evidence of a credential failure.

The completed endpoint component is published as PR #40. The
user's later priority pauses further endpoint-lattice optimization and
makes smaller mergers inside 20 mod 27 the main search. The active sufficient-set
branch starts from this checkpoint's verified published head.

Parallel tasks now have distinct ownership:

| Owner | Paths and focus |
|---|---|
| Lead/integration | Root guidance, report, aggregate receipts, branch registry, Git and PR publication; root component overview and next-source task. |
| Dynamics | `research_directions/annulus-forward-mergers-2026-12-08/`: bounded actual forward/merger calibration on the exact remaining annulus. |
| Arithmetic | Independent review as assigned; the recursive family and global review are frozen in #43. |
| Strategy | Global scope and next-source obligations; the exact source-coverage theorem is frozen in #43. |

The active component paths are relative to the repository root. Reviewers
report findings to the owner; shared report/root files remain lead-owned.
The 26-file source-bit component is frozen at d47c630 and the 22-file
entry-cutoff component at 77de963. The 32-file source-cofactor component
is frozen at cba54f8. The earlier 30-file precision component is frozen
at 7a4acf1 and must not be edited in place. The 24-file
bounded-entry and 25-file changing-slack components also remain frozen.

After each publication, record its PR URL and exact head here and in
CONTINUATION.md before opening the next stacked checkpoint. Never keep
committing on a branch whose PR the user has already merged.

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
