# Collatz research

This repository studies finite reduction certificates, actual source
arithmetic, and routes toward universal Collatz coverage. The current
work bounds carry after an adaptive stop and excludes the full delayed
constant-slack ramp as an actual trajectory. The sufficient upper bound
over the whole exposed interval remains open.

## Current checkpoint: terminal-depth renewal budget

The [new proof](research_directions/renewal-depth-budget-2026-12-08/README.md)
charges the excess renewal carry only at six terminal slack levels, with
explicit unequal prices. Comparing directly with the necessary lower
bound relaxes the sufficient nonbase count to `29*B_*<=m`; the required
source count remains unproved. The checkpoint passes 23,028 exact finite
assertions and has independent internal proof/checker review.

The ultimate goal is a full Collatz proof through this strategy. The user
has authorized autonomous continuation with stacked PR checkpoints;
[CONTINUATION.md](CONTINUATION.md) records the proof gates and next task.
The current compiled report remains the PR #33 edition below; integration
of the new proof is planned in the next stacked checkpoint.

## Last compiled research: carry after the adaptive stop

The [406-page report](research_report/collatz_ordinal_report.pdf) integrates
the new proofs in **Section 7, pp. 75–86**. Start with
[CONTINUATION.md](CONTINUATION.md) for the original source, target,
clock, guards, horizon, and next proof obligation.

- **Actual residence bound.** A guarded actual interval at constant
  integer slack c has at most `2*ceil(12(L+c)/19)+1` visits. This
  excludes the full long slack-one tail in the previous delayed-ramp
  construction throughout its range L>=3500. The formal construction
  remains valid; its complete actualness is now ruled out.
- **Original-scale renewal upper bound.** The whole carry is priced
  by block length and undershoot, without resetting the coefficient.
  At most m/40 blocks with four visits or fewer would suffice for
  the desired upper bound m/60. That source count is not yet proved.
- **Extended source-precision certificate.** A growing extra bit
  budget preserves the earlier exponentially small carry bound at an
  enlarged stop. An unresolved valuation can consume the extra bits,
  so a uniform number of additional odd steps is not asserted.
- **Finite continuation control.** On the base source, exact-credit
  refinement adds 66 actual checkpoints while retaining total carry
  below 2^(-37), then stops. Nonbase controls use modest fixed modular
  precision, not a full trajectory or its moving-barrier stop.

The original target remains N=2^L-1. A retained feasible loss failure
requires carry greater than (34703m-12194703)/1800000. Proving the
uniform upper bound m/60 would contradict it for m>=2593. The next
source task is to restrict expensive changing-slack renewals or force
enough successful precision refinements. The full upper bound,
unrestricted central-band exclusion, other bands and totals,
coefficient crossing, and universal coverage remain open.

| Read | Purpose |
|---|---|
| [Report and reading guide](research_report/README.md) | Integrated proofs, exact compiled locations, and current limits |
| [Continuation checkpoint](CONTINUATION.md) | Fixed contract and the remaining quantitative source obligation |
| [Carry after the adaptive stop](research_directions/post-stopping-carry-2026-12-08/README.md) | Actual residence, delayed-ramp exclusion, renewal prices, and exact refinement |
| [Earlier actual carry upper bounds](research_directions/source-carry-upper-bound-2026-12-08/README.md) | Initial estimates, full-window gap, and conditional cofactor certificate |
| [Source carry and delayed entry](research_directions/source-occupation-2026-12-08/README.md) | Preserved formal ramp, exact carry, source precision, and rank criteria |
| [Actual survivor constraints](research_directions/source-cover-continuation-2026-12-08/README.md) | Exact covers, actual distinctness, prime support and escape |
| [Historical archive](historical/README.md) | Earlier reports, verification cycles, and isolated replay instructions |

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
preserves their logical paths and hashes.

## Verify the current work

Use Python 3.10 or newer. The research and integrity drivers below use the
standard library:

```sh
python research_directions/post-stopping-carry-2026-12-08/validate.py
python research_report/check_sources.py
python tools/check_historical.py
```

The new mathematical component records **275,437 finite exact assertions**,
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
