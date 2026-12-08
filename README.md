# Collatz research

This repository studies finite reduction certificates, actual source
arithmetic and routes toward universal Collatz coverage. The goal is a
complete proof, with every source, endpoint and coverage implication
accounted for. The required uniform source bound remains open.

## Current checkpoint: bounded-entry carry

The [430-page report](research_report/collatz_ordinal_report.pdf) integrates
the latest proofs in **Section 9, pp. 98–108**. The new mathematical
component is frozen at **ce24e17e00c842717728ec060a246727d5655d84**.
[PR #35](https://github.com/vkuncak/collatz/pull/35) contains this checkpoint,
the preceding reconstruction, the report and branch consolidation.

- **Deep entries now have a proved carry budget.** Retaining their exact
  incoming coefficient gives a sharper charge against downward slack
  variation, in the original normalization.
- **A fixed-depth source target remains.** The weighted bound
  `W_(<=7)<=512m`, or the sufficient count `196 B_(<=7)<=m`, would
  contradict retained nonbase strict-loss failure. Neither source
  premise has been proved.
- **The symbolic restrictions alone are insufficient.** Exponentially
  many formal completions retain the real band, short residence and
  many expensive renewals; an exponential subfamily also has all
  specified long past words distinct. No actual source realization
  is asserted.
- **The next positive task is exact source arithmetic.** A precise,
  explicitly unproved high-inverse-bit assertion at the first overweight
  prefix would supply the target. Its sufficient reduction includes
  the last block without assuming an extra guard.

The new component has complete ordinary proofs, independent internal
review and **228,481 fresh exact assertions**. The preceding changing-slack
component remains frozen at 29954f0 with 147,643 fresh assertions. The
workspace rollback's lost local receipts are not reused as evidence.
Only the actual base source is materialized; formal examples and finite
inequalities are not nonbase full trajectories or a proof of Collatz.

## One canonical branch

**Main is the canonical home of completed work.** Use one temporary PR
integration branch, with parallel directions in separate owned directories.
Keep coherent checkpoints on that branch while its PR is open; after a
user merge, continue from updated main. The [branch registry](research_directions/BRANCHES.md)
records scope, ownership and the disposition of older remote tips.
Additional branches need explicit focus, exact base, paths, dependencies
and integration order. No separate active research branch is needed now.

[CONTINUATION.md](CONTINUATION.md) records the original source, target,
clock, horizon, guard conditions and exact next task. The ultimate goal
and autonomous continuation policy are recorded in [AGENTS.md](AGENTS.md).
Other bands, totals, parameter classes, actual crossing and exhaustive
smaller-source coverage remain open even after the retained band task.

| Read | Purpose |
|---|---|
| [Report and reading guide](research_report/README.md) | Integrated proofs, compiled locations and verification scope |
| [Continuation checkpoint](CONTINUATION.md) | Published baseline and exact next source obligation |
| [Bounded-entry component](research_directions/bounded-entry-carry-2026-12-08/README.md) | Hybrid carry ledger, local grammar and marked formal family |
| [Next source target](research_directions/bounded-entry-carry-2026-12-08/NEXT_SOURCE_TARGET.md) | Unproved bit-forcing assertion and its proved sufficient reduction |
| [Changing-slack component](research_directions/changing-slack-renewals-2026-12-08/README.md) | Actual family exclusion, exact prehistory, source windows and global closure |
| [Terminal-depth budget](research_directions/renewal-depth-budget-2026-12-08/README.md) | Six terminal prices and sufficient m/29 count |
| [Historical archive](historical/README.md) | Earlier reports, verification cycles and isolated replay instructions |

## Repository layout

| Directory | Contents |
| --- | --- |
| `research_report/` | Current LaTeX report, compiled PDF, source manifest, build and validation records |
| `research_directions/` | Focused research components, ordinary proofs, exact computations, and internal reviews |
| `collatz_ordinal/` | Certificate implementations, earlier arithmetic research, and internal Lean modules with frozen receipts |
| `complex-explorer/` | Local real/complex interpolation explorer and its documented numerical limits |
| `historical/` | Earlier root-level reports/plans, cycle drivers, verification records, and the dated one-page overview |
| `tools/` | Relocation-aware integrity checks and isolated historical replay support |

The former root `research_overview/` and `output/` directories were
used only for the older one-page summary. They have no current report-build
dependency and are retired into the archive. All 150 relocated files retain
their original bytes; the [relocation ledger](historical/relocations.json)
preserves their logical paths and hashes. Four additional branch-only
planning notes are preserved with a separate [import manifest](historical/branch-plans-2026-12-08/IMPORT_MANIFEST.json);
the original relocation ledger is unchanged.

## Verify the current work

Use Python 3.10 or newer. The research and integrity drivers below use the
standard library:

```sh
python research_directions/bounded-entry-carry-2026-12-08/validate.py
python research_report/check_sources.py
python tools/check_historical.py
```

The new mathematical component records **228,481 finite exact assertions**,
with separate written uniform proofs and independent internal assistant
reviews. The report checker verifies its frozen source dependencies and
historical formal-artifact hashes; it does not run Lean. The archive checker
verifies the moved files against the pinned Git snapshot and checks the
historical receipt bindings.

Build the report with Tectonic or a complete TeX Live/MiKTeX installation
with `latexmk`:

```sh
bash research_report/build.sh
```

The [report validation record](research_report/report_validation.json)
identifies the actual build, reference checks, and visual inspection.

## Earlier certificate program and reproducibility

The completed cycle-1--12 program establishes guarded reduction
certificates, terminating partial selectors, strict hierarchy separations,
explicit infinite coverage classes, and internal formal interfaces.
Its [consolidated report](historical/Collatz_Ordinal_Research_Report.md),
[cycle-12 checkpoint](historical/CHECKPOINT_CYCLE12.md), and
[archived overview](historical/ONE_PAGE_OVERVIEW.md) retain their historical scope.

The recorded cycle suites contain **246 Python test groups** in total.
The eleven formal receipts record **464 audited public declarations**:
378 theorems and 86 definitions. These totals do not assert that the
current endpoint theorems have been formalized or that the concrete
Python implementation and universal coverage are kernel checked.
See the [formal scope report](collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md).

The earlier drivers are themselves hashed in historical receipts.
Run them through the isolated launcher, which exports the original layout
and leaves new results outside the current checkout:

```sh
python tools/replay_historical.py --cycle 12
```

Choose `--cycle 1` through `--cycle 12`; see the
[archive guide](historical/README.md) for options.
The preceding cleanup validation freshly replayed cycle 12: all 31 test groups and
three experiment jobs passed. This is recorded separately from the
original research milestone and does not imply a new replay of every
historical suite or the external Lean toolchain.

The current certificate API remains
`collatz_ordinal.connector_tails.parser.select_certificate`. It returns
a certificate, a terminal result, or an explicit coverage gap and retains
the earlier selector as a fallback. Its complete arithmetic scope is in the
[component report](collatz_ordinal/connector_tails/REPORT.md).

Read [AGENTS.md](AGENTS.md) before continuing the research.
