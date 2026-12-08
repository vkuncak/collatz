# Historical research and verification archive

This directory preserves the earlier cycle reports, plans, checkpoints,
execution records, and replay drivers. The current research entry points
are [the repository overview](../README.md),
[the continuation checkpoint](../CONTINUATION.md), and
[the integrated report](../research_report/README.md).

The archive was relocated from the exact research milestone
[`31df963f17187c7166ee943d14595ade008cd7dc`](https://github.com/vkuncak/collatz/commit/31df963f17187c7166ee943d14595ade008cd7dc).
Every one of the **150 relocated files**, totaling **1,058,211 bytes**,
retains its original bytes. [relocations.json](relocations.json) records
each original repository-relative path, its new path, and its SHA-256.
Historical receipts, source hashes, commands, and recorded dates were
not rewritten to describe the new directory layout.

## Inventory

| Archived material | Files | Entry points |
| --- | ---: | --- |
| Earlier reports, plans, and orientation notes | 36 | [Consolidated cycle report](Collatz_Ordinal_Research_Report.md), [revised cycle plan](Collatz_Ordinal_Revised_Plan.md), [cycle-12 checkpoint](CHECKPOINT_CYCLE12.md), [cycle-13 notes](NEXT_CYCLE13_NOTES.md) |
| Frozen Python replay and packaging drivers | 13 | [Cycle 1](verify_research.py), [cycle 12](verify_cycle12.py), [cycle-3 packager](package_research.py) |
| Python verification receipts and logs | 99 | [Cycle 1](verification/python_receipt.json), [cycle 12](verification_cycle12/python_receipt.json), [cycle-12 formal preservation](verification_cycle12/formal_preservation.json) |
| Earlier one-page overview generator and PDF | 2 | [Generator](research_overview/build_overview.py), [PDF](output/pdf/Collatz_One_Page_Overview.pdf) |

The 36 Markdown files include the `Collatz_Ordinal_*` reports and plans,
`CHECKPOINT_CYCLE*` checkpoints, `NEXT_CYCLE*` notes, and these dated
orientation records:

- [Research status through cycle 12](RESEARCH_STATUS.md).
- [Historical branch and research-direction map](RESEARCH_DIRECTIONS.md).
- [Resumption record from 6 December 2026](RESUMPTION_2026-12-06.md).
- [One-page overview dated 6 December 2026](ONE_PAGE_OVERVIEW.md).
- [Counterexample-bound clarification](COUNTEREXAMPLE_BOUNDS.md).

The earlier one-page overview is a summary of the cycle-1--12 program,
not the current research report. Its generator and PDF had no active
research or report-build dependency. They are retained here together with
their source Markdown; the former top-level `research_overview/` and
`output/` directories are retired.

## Historical paths and source integrity

Paths inside frozen receipts and documents retain their meaning in the
old repository layout. For example, `verification_cycle12/python_receipt.json`
now lives at `historical/verification_cycle12/python_receipt.json`.
The relocation ledger resolves these exact logical names without changing
the records themselves. Relative links in a historical document may
therefore require the original layout; the pinned milestone above retains
that complete layout and all its source links.

The archived replay drivers are themselves hash-bound by the old receipts.
Their assumptions about `__file__`, the repository root, and output
locations remain unchanged. Do not run them directly from this archive:
use the isolated launcher below. It reconstructs the original layout from
the pinned Git commit and runs the original bytes there. Current report
source-integrity checks use the relocation ledger for the local archived
paths. This does not change which research snapshot a report cites.

## Reproduce a historical cycle without changing the archive

Run from the current repository root:

```sh
python tools/replay_historical.py --cycle 12
```

Use `--cycle 1` through `--cycle 12` to select one cycle. The launcher
exports the pinned research commit to a fresh directory next to this
checkout, verifies all 150 archived-file bindings there, and executes the
chosen historical driver. It prints the workspace path and leaves the
fresh logs and receipts there for inspection. It needs no network access
or credentials and writes no replay outputs into the current repository
or this archive.

To choose a new output directory or prepare the original layout without
running tests:

```sh
python tools/replay_historical.py --cycle 12 --workspace /absolute/path/to/new-directory
python tools/replay_historical.py --prepare-only
```

The destination must not already exist. The frozen cycle-3 packager is
available through `python tools/replay_historical.py --package`; its bundle
scope remains cycles 1--3 and is not a package of the full current project.
The archived one-page generator can likewise be run inside a prepared
snapshot if its ReportLab and font dependencies are available.

These commands replay Python evidence or rebuild historical artifacts.
They do not rebuild the external Lean toolchain, establish new uniform
theorems, or imply a replay of all earlier suites. Formal source modules,
their original receipts, and the component implementations remain in
[`collatz_ordinal/`](../collatz_ordinal/).

## Validation of this relocation

Run `python tools/check_historical.py` from the repository root for the
integrity-only check. [integrity_validation.json](integrity_validation.json)
records all 150 original Git-blob comparisons, 1,143 primary Python receipt
hash bindings, and 2,181 available file bindings across the archived JSON
records. These overlapping counts are not additive, and no tests are run
by this integrity checker.

[replay_validation.json](replay_validation.json) records a fresh cycle-12
replay used to validate the isolated launcher: 31 test groups and three
experiment jobs passed, and all 150 archived files retained their hashes.
The driver also checked 188 historical formal artifacts by hash; it did
not rebuild Lean. The record binds the generated receipt, logs, result
files, launcher, and relocation ledger.

This replay occurred after the research milestone cited above. The
research milestone's statements about its own verification scope remain
unchanged, and this cleanup check does not claim a replay of every cycle.
