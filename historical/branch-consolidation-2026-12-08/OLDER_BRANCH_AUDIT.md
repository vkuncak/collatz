# Read-only audit of six older remote branches

Date: 8 December 2026. Auditor: global_bridge.

## Result

**No missing paths or research content were found among the six audited branch tips.** No content merge is needed for these branches. This is a preservation audit, not a mathematical re-verification or authorization to delete references.

All comparisons use the pinned fetched main commit `48d96a493c08018ba1cd3fdc7e0f92150a0c2901`, not the older local main branch or mutable working-tree files. No Git mutations, shared-file edits, fetches, or proof-test reruns were performed. This scratch note is the only written artifact.

## Classification

| Branch | Tip | Classification |
|---|---|---|
| `research/actual-parity-balance` | `8e6f2b8feac2a7503ccf3a09090ddcd7527d16ac` | One nonancestor commit, `git cherry +`; its only two additions are preserved byte-for-byte under the historical import directory. |
| `research/inverse-certificates` | `08973ac0b045b1217e6f0a92a235c10bc2725fb4` | One nonancestor commit, `git cherry +`; its only two additions are preserved byte-for-byte under the historical import directory. |
| `research/residual-prefix-suffix` | `526ad71a935d89fa34966a92b2b82598bfac1aa5` | One nonancestor commit, `git cherry -`; all 12 added files are still identical Git blobs at their main paths. |
| `research/residual-slack-profiles` | `9fc28e24a411a052a33624361e6ddc2ca38aa6be` | One nonancestor commit, `git cherry -`; all 9 added files are still identical Git blobs at their main paths. |
| `research/residual-parameter-cylinders` | `1f3a7ddfa7d38180f1b1930a6c19c6041b48533c` | Tip is an ancestor of main; zero branch-only commits and empty `git cherry` output. |
| `docs/latex-research-report` | `a0429c2205563efcdc3a82da491707f5dc763bb7` | Tip is an ancestor of main; zero branch-only commits and empty `git cherry` output. |

## Exact historical imports

All four source blobs, archived main blobs and recorded SHA-256 hashes agree. The import manifest itself was read from pinned main: `historical/branch-plans-2026-12-08/IMPORT_MANIFEST.json`; SHA-256 `ef491070c8026ecce491b71edcdfde95f14c83fb3279db552835e14a3a4462ae`. It was introduced by main ancestor `e5fdc6e6b1719fa95c56d07cd08390aa83325a0d`.

| Branch source path | Archived path on main | SHA-256 |
|---|---|---|
| `research_directions/actual-parity-balance/README.md` | `historical/branch-plans-2026-12-08/actual-parity-balance/README.md` | `76b2f423522af98b26b08c2e22cbc9136a6ba3441266156d4c9ab907d45c86c1` |
| `research_directions/actual-parity-balance/TARGETS.md` | `historical/branch-plans-2026-12-08/actual-parity-balance/TARGETS.md` | `910b0c1f42b6e2235a66a3038fc93cab2d5a138bb4d1e6b9e6da55e9ca25589f` |
| `research_directions/inverse-certificates/README.md` | `historical/branch-plans-2026-12-08/inverse-certificates/README.md` | `2dfb35dfdbe73e7741525bc9e0b7292cd24bc5be12b9a50609c2ffa13724c7b5` |
| `research_directions/inverse-certificates/TARGETS.md` | `historical/branch-plans-2026-12-08/inverse-certificates/TARGETS.md` | `d2127adb7abd6276c0efdd6feb4148fb7aeb0f24d8cd15c27094e01a21626a37` |

## Patch equivalence independently confirmed

| Branch commit | Matching main commit | Stable patch ID |
|---|---|---|
| `526ad71a935d89fa34966a92b2b82598bfac1aa5` | `611907724da3254a81dcdf8cff60b395e276e99d` | `ec41f7dfaa38b0b664bd355ec355d010f8c5c8b3` |
| `9fc28e24a411a052a33624361e6ddc2ca38aa6be` | `4f081e6010b1348ce2a95c03b423429dbc9aa596` | `7f3b47e2cf810a0ca6178cffedb3b176cd93c8c8` |

The matched main commits were also checked to be ancestors of the pinned main. Equality of patch IDs supplements the `git cherry -` result; equality of all 21 final changed-file blobs confirms that later main changes have not removed or altered those component files.

## Complete changed-file blob evidence

| Path | Identical branch/main Git blob |
|---|---|
| `research_directions/residual-prefix-suffix/PARAMETER_PATH_CROSS_REVIEW.md` | `b27485581d82c51037cd7e6a289939c4be3847bc` |
| `research_directions/residual-prefix-suffix/PREFIX_SUFFIX_BRIDGES.md` | `6e143285c36a46895b736975d93e9f0f09aa82ba` |
| `research_directions/residual-prefix-suffix/README.md` | `98a43f1b6c7a614a8cecac91cfd774470072e3cc` |
| `research_directions/residual-prefix-suffix/SLACK_PROFILE_CROSS_REVIEW.md` | `349c754b407a44e8284a2c0ff8cbed6025aecc1c` |
| `research_directions/residual-prefix-suffix/artifact_manifest.json` | `37d4b656ecfa9a34cbdf98654212ce03b0dd889d` |
| `research_directions/residual-prefix-suffix/parameter_path_cross_review_receipt.json` | `8d282a14ac7b9a5b29826b44da6539203093d798` |
| `research_directions/residual-prefix-suffix/prefix_suffix_frontier.tex` | `e24874cf3393848f3211391cdde159772e6a4358` |
| `research_directions/residual-prefix-suffix/prefix_suffix_receipt.json` | `433a696cf23009513b8f1ff0576c98b1cc715991` |
| `research_directions/residual-prefix-suffix/r4_J71_bridge_witness.json` | `b6df827419cfc1667055eaf741ac94339f3614e0` |
| `research_directions/residual-prefix-suffix/r4_J73_rejection_certificate.json` | `d811fb2433f4d734c9d8008344c5f32534e799a2` |
| `research_directions/residual-prefix-suffix/verify_parameter_path_review.py` | `4877bbd9bab5322c7d1f76771851562720ad32ad` |
| `research_directions/residual-prefix-suffix/verify_prefix_suffix.py` | `cf35cdf28b5357e20072e64922577e4e6702010a` |
| `research_directions/residual-slack-profiles/README.md` | `796dc5a697198f91f0cfb0976d253f4d6a1204ad` |
| `research_directions/residual-slack-profiles/REVIEW_PARAMETER_CYLINDERS.md` | `a7216963b83a9058bf4cb0dc7483e1f2b63799c1` |
| `research_directions/residual-slack-profiles/SLACK_OCCUPATION_AND_CARRY.md` | `7451165a40260776e158987506b08e0bd4267e74` |
| `research_directions/residual-slack-profiles/artifact_manifest.json` | `75a1c4912682c4107c658c93f032d8d91043af61` |
| `research_directions/residual-slack-profiles/parameter_witness_review_receipt.json` | `791ed791fe9040ab8d9ccbce428ff9ef3a936c24` |
| `research_directions/residual-slack-profiles/review_parameter_witnesses.py` | `7bb799901a1aa56320b004f43c0e9b3511daff4b` |
| `research_directions/residual-slack-profiles/slack_profiles.tex` | `fd11a01d1b642357378d570871a443c6a2d1daec` |
| `research_directions/residual-slack-profiles/slack_profiles_receipt.json` | `270c6736216fbfefc84c00608eb2485983dce7cb` |
| `research_directions/residual-slack-profiles/verify_slack_profiles.py` | `c55319c1a96b6fa2b3b172aa086ef260ebfcaec8` |

## Reproducible command evidence

For each full remote ref or pinned tip:

```sh
git merge-base --is-ancestor <tip> 48d96a493c08018ba1cd3fdc7e0f92150a0c2901
git rev-list --left-right --count 48d96a493c08018ba1cd3fdc7e0f92150a0c2901...<tip>
git cherry 48d96a493c08018ba1cd3fdc7e0f92150a0c2901 <tip>
git merge-base 48d96a493c08018ba1cd3fdc7e0f92150a0c2901 <tip>
git diff --name-status <merge-base> <tip>
git rev-parse <tip>:<changed-path>
git rev-parse 48d96a493c08018ba1cd3fdc7e0f92150a0c2901:<changed-path>
```

For each matched patch:

```sh
git show --pretty=format: --no-ext-diff --binary <commit> | git patch-id --stable
```

For each import, compare the raw bytes from `git show <source-commit>:<source-path>` and `git show 48d96a493c08018ba1cd3fdc7e0f92150a0c2901:<archived-path>`, then compare their SHA-256 against the manifest. The four nonancestor branches each have exactly one branch-only commit, and their branch-side changes relative to their merge bases consist solely of the additions listed above. No old-tree deletions or historical layouts were treated as new missing work.

## Raw ancestry and cherry observations

### `research/actual-parity-balance`

- Ancestor of pinned main: `false`.
- Merge base: `49de5d35927f2e383255b6ebb1693a114618f021`.
- `git cherry`: `+ 8e6f2b8feac2a7503ccf3a09090ddcd7527d16ac`.

### `research/inverse-certificates`

- Ancestor of pinned main: `false`.
- Merge base: `49de5d35927f2e383255b6ebb1693a114618f021`.
- `git cherry`: `+ 08973ac0b045b1217e6f0a92a235c10bc2725fb4`.

### `research/residual-prefix-suffix`

- Ancestor of pinned main: `false`.
- Merge base: `ad211f1a04e0b35d628805c34f89c1c7b7f92b58`.
- `git cherry`: `- 526ad71a935d89fa34966a92b2b82598bfac1aa5`.

### `research/residual-slack-profiles`

- Ancestor of pinned main: `false`.
- Merge base: `ad211f1a04e0b35d628805c34f89c1c7b7f92b58`.
- `git cherry`: `- 9fc28e24a411a052a33624361e6ddc2ca38aa6be`.

### `research/residual-parameter-cylinders`

- Ancestor of pinned main: `true`.
- Merge base: `1f3a7ddfa7d38180f1b1930a6c19c6041b48533c`.
- `git cherry`: `(empty)`.

### `docs/latex-research-report`

- Ancestor of pinned main: `true`.
- Merge base: `a0429c2205563efcdc3a82da491707f5dc763bb7`.
- `git cherry`: `(empty)`.

## Missing paths

None in the six audited branches. This conclusion does not cover any other branches or uncommitted files.
