# Collatz research

This repository studies finite reduction certificates, actual source
arithmetic, and routes toward universal Collatz coverage. The goal is a
complete proof, with every source, endpoint and coverage implication
accounted for. The required uniform source bound remains open.

## Current checkpoint: changing-slack renewals and source words

The [418-page report](research_report/collatz_ordinal_report.pdf) integrates
the published terminal-depth ledger and the reconstructed changing-slack
checkpoint in **Section 8, pp. 88–98**. The research is frozen at
**29954f07112df5041d64955940ec773968b32b8e**. Start with
[CONTINUATION.md](CONTINUATION.md) for the exact source, original target,
clock, guards, horizon and next proof obligation.

- **Weighted renewal budget.** Six terminal levels have unequal excess
  prices. At most m/29 expensive blocks would contradict retained strict-loss
  failure throughout the nonbase progression. The source count is unproved.
- **Changing-slack family exclusion.** An actual mechanical valuation word
  confined to adjacent slack levels has a bounded residence. This excludes
  a full switching-tail family throughout L>=900. More general switching
  words remain possible in the formal relaxation.
- **Exact source-word interface.** The actual prehistory supplies long past
  words at early endpoints. One injective dictionary and a two-sided CRT
  capacity formula identify a quantitative source task; injectivity alone
  does not bound the dictionary's size.
- **Complete-proof obligations.** Exhaustive smaller-source certificates
  would prove convergence by strong induction. Small carry alone need not
  force coefficient crossing. Other bands, totals, parameter classes,
  crossing and universal coverage remain open.

The workspace rollback lost unpublished local files. Published work was
recovered from GitHub; this continuation has fresh written proofs,
independent internal reviews and **147,643 exact finite assertions**.
The [recovery record](research_directions/changing-slack-renewals-2026-12-08/RECOVERY.md)
distinguishes reconstruction from byte-identical recovery. Lost receipts
and failed earlier image reads are not current verification.

## One canonical branch and the next task

**Main is the canonical home of completed work.** Use one temporary PR
integration branch, with parallel directions in separate owned directories.
Keep coherent checkpoints on that branch while its PR is open; after a
user merge, continue from updated main. The [branch registry](research_directions/BRANCHES.md)
records current scope and the disposition of older remote tips. Additional
branches need explicit focus, paths, dependencies and integration order.

The next bounded-entry continuation is in
`research_directions/bounded-entry-carry-2026-12-08/` on that same branch.
Its task is to charge deep entries to the variation budget, then isolate
the genuinely source-dependent shallow-entry bound. It is subsequent work,
not an input to the current frozen PDF. The ultimate goal and authorized
continuation policy are recorded in [AGENTS.md](AGENTS.md).

| Read | Purpose |
|---|---|
| [Report and reading guide](research_report/README.md) | Integrated proofs, compiled locations and exact review scope |
| [Continuation checkpoint](CONTINUATION.md) | Current baseline, mathematical contract and next obligation |
| [Changing-slack component](research_directions/changing-slack-renewals-2026-12-08/README.md) | Residence, formal-family exclusion, exact source words and proof-completion contract |
| [Terminal-depth budget](research_directions/renewal-depth-budget-2026-12-08/README.md) | Six terminal prices and direct sufficient m/29 count |
| [Carry after the adaptive stop](research_directions/post-stopping-carry-2026-12-08/README.md) | Constant residence, renewal partition and exact source refinement |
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
python research_directions/changing-slack-renewals-2026-12-08/validate.py
python research_report/check_sources.py
python tools/check_historical.py
```

The new mathematical component records **147,643 finite exact assertions**,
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
