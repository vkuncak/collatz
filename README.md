# Collatz research

This repository studies finite reduction certificates, actual source
arithmetic, and routes toward universal Collatz coverage. The current
work proves upper bounds for the prescribed source's early carry;
the sufficient upper bound over the whole exposed interval remains open.

## Current research: actual carry upper bounds

The [394-page report](research_report/collatz_ordinal_report.pdf) integrates
the new proofs in **Section 6, pp. 65–75**. Start with
[CONTINUATION.md](CONTINUATION.md) for the exact source, original target,
horizon, guards, and next proof obligation.

- **Actual cumulative upper bound.** The entire known initial window
  has exponentially small normalized carry in L. An integer certificate
  gives 259,555,656,054,285 further odd steps at the first nonbase
  parameter. Its length is still Theta(r/log r)=o(m).
- **Adaptive stopped bound.** Carry remains small until the cumulative
  valuation first exceeds the initial barrier. All earlier guards follow.
  Exact modular source precision determines this prefix and its carry,
  retaining the terminal-oddness bit.
- **The full-window gap.** Propagating the initial bound gives leading
  coefficient 0.181705m. The full central-band endpoint gives
  0.16151555...m. Neither reaches the sufficient target m/60.
- **Conditional arithmetic certificate.** An injective adjacent-cofactor
  unit equation gives a full-cut upper bound under explicit group/coset
  coverage. The required source coverage is not proved.

The original target remains N=2^L-1. A full critical central-band survivor
would require carry greater than (34703m-12194703)/1800000.
Proving an upper bound m/60 would contradict this for m>=2593.
The new early estimates and conditional certificate do not establish
that uniform upper bound or an unrestricted central-band exclusion.
Other bands, lower totals, coefficient crossing, and universal coverage
remain separate obligations.

| Read | Purpose |
|---|---|
| [Report and reading guide](research_report/README.md) | Integrated proofs, exact compiled locations, and current limitations |
| [Continuation checkpoint](CONTINUATION.md) | Fixed contract and the remaining later-carry problem |
| [Actual carry upper bounds](research_directions/source-carry-upper-bound-2026-12-08/README.md) | Early and adaptive upper bounds, finite precision, full-window gap, and cofactor certificate |
| [Source carry and delayed entry](research_directions/source-occupation-2026-12-08/README.md) | Preserved formal controls, carry target, source precision, rank and shifted-state coverage |
| [Actual survivor constraints](research_directions/source-cover-continuation-2026-12-08/README.md) | Exact covers, actual order/distinctness, prime support and escape |
| [Historical archive](historical/README.md) | Earlier reports, verification cycles, overview, and isolated replay instructions |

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
python research_directions/source-carry-upper-bound-2026-12-08/validate.py
python research_report/check_sources.py
python tools/check_historical.py
```

The new mathematical component records **274,985 finite exact assertions**,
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
