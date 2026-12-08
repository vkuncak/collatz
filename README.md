# Collatz research: source carry and the remaining contradiction

Start with the [integrated research report](research_report/README.md)
([PDF](research_report/collatz_ordinal_report.pdf)) and the
[current continuation checkpoint](CONTINUATION.md).
The research remains incomplete: **uniform original-target coefficient
crossing and universal Collatz termination are unproved**.

## Current results

The newest [research component](research_directions/source-occupation-2026-12-08/README.md)
pursues source arithmetic, interval covers, and occupation in parallel.
The exact source progression, original target, certified prefix, horizon,
critical total, central band, and every guard are retained.

- **Actual initial restriction.** A source-sensitive theorem gives a growing
  initial window with no shallow visits, of size `Theta(r/log r)`. An integer
  certificate at the first nonbase parameter gives 243,437,817,695,702 additional
  odd steps after the certified prefix. This is still `o(m)` at the full horizon.
- **Delayed formal obstruction.** Any feasible prefix of up to `floor(L/6)`
  additional positions can be preserved by a formal continuation with all
  later valuations in `{1,2,3}`, a real central-band endpoint, and failure of
  the optimal published cap score. Its complete source congruence is not
  asserted. The direct-after-prefix version also satisfies all individual
  run inequalities as constraints on its encoded formal parity word.
- **Exact carry target.** The normalized source carry satisfies
  `e_(i+1)-e_i=1/(3 Gamma_i)`. Loss failure forces
  `e_(q+1)-e_(p+1)>(34703m-12194703)/1800000`. The unproved upper bound
  `e_(q+1)-e_(p+1)<=m/60` would exclude the band for `m>=2593`.
  A precise formal countercontrol rules out some sublinear carry potentials.
- **More flexible arithmetic coverage.** Intrinsic multiplicative rank
  replaces prime-support size, and the escape theorem permits arbitrary
  cosets. Covering more than seven eighths of selected `y_i+1` within the
  stated rank/coset budget would give another contradiction. No such source
  coverage theorem is supplied.

The most relevant next estimate must use the **joint growing source
congruence** to control cumulative carry or occupation. Individual run bounds,
a small initial cofactor, and a short formula for the source do not supply it.
The unrestricted critical central band, other bands and totals, uniform
crossing, and universal coverage remain open.

| Read | Purpose |
| --- | --- |
| [Report and reading guide](research_report/README.md) | Integrated proofs, background, and current proof priorities |
| [Continuation checkpoint](CONTINUATION.md) | Exact contract, established results, remaining estimate, and next task |
| [Source-carry continuation](research_directions/source-occupation-2026-12-08/README.md) | Growing actual restriction, delayed formal ramps, carry target, and rank/coset escape |
| [Actual survivor constraints](research_directions/source-cover-continuation-2026-12-08/README.md) | Exact cover algorithms, actual order and distinctness, prime support, and simultaneous escape |
| [Interrupted envelopes](research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md) | All-completion endpoint exclusions and explicit restart costs |
| [Historical archive](historical/README.md) | Earlier reports, cycle drivers and receipts, overview, and isolated replay instructions |

The report's opening technical part retains the earlier endpoint exclusions
and adds the source-carry proofs in Section 5. A complete central-band exclusion
would still need the broader descent and universal-coverage transfer.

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
python research_directions/source-occupation-2026-12-08/validate.py
python research_report/check_sources.py
python tools/check_historical.py
```

The new mathematical component records **224,740 finite exact assertions**,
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
