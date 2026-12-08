# Collatz research: endpoint exclusions and the source problem

Start with the [integrated research report](research_report/README.md)
([PDF](research_report/collatz_ordinal_report.pdf)) and the
[current continuation checkpoint](CONTINUATION.md).
The research remains incomplete: **uniform original-target coefficient
crossing and universal Collatz termination are unproved**.

## Current results

The newest [research component](research_directions/switch-defect-continuation-2026-12-08/README.md)
extends the earlier initial-pair endpoint exclusion to arbitrary
cumulative valuation caps and interrupted or delayed capped intervals.
The exact source progression, original Mersenne target, certified prefix,
horizon, critical division total, central band, and every guard are retained.

For a declared collection of capped intervals, the proof computes an
attained maximum over every permitted outside word and suffix. An explicit
cost per restart yields a useful consequence: for `m>=3049`, the first
`2 floor(3m/8)` remaining odd positions may be partitioned into at most
`floor(m/200)` adjacent even blocks, **provided every block obeys its
cumulative cap**. The whole formal family then lies below the central band.
The condition applies to every nonbase member of the prescribed progression;
membership of the actual word in such a partition remains open.

A second result strengthens the necessary four-level occupation profile
and coefficient sign-change count of a survivor. A formal counterfamily
shows why the old initial-block threshold cannot be transferred to the
same count of scattered pairs. A final-only division bound also cannot
replace a cap required at every prefix.

| Read | Purpose |
| --- | --- |
| [Report and reading guide](research_report/README.md) | Integrated statements, proofs, foundations, and current proof priorities |
| [Continuation checkpoint](CONTINUATION.md) | Exact current contract, established results, remaining obligations, and next task |
| [Initial cumulative envelopes](research_directions/switch-defect-continuation-2026-12-08/family/ENVELOPE_EXCLUSION.md) | Arbitrary valuation patterns with a source-sized cumulative allowance |
| [Interrupted envelopes](research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md) | Attained maxima, restart costs, and all-completion exclusions |
| [Occupation and return span](research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md) | Stronger necessary survivor conditions and their exact exclusion transfer |
| [Historical archive](historical/README.md) | Earlier cycle reports, plans, receipts, overview, and isolated replay instructions |

The next decisive result must prove actual membership in a qualifying
interval cover, control its required violations or restarts, or contradict
the strengthened occupation/return conditions using the prescribed source.
Other bands, deficient totals, and residual parameters also remain.
A family exclusion is a uniform theorem with its stated hypotheses; it is
not an exhaustive source-coverage theorem.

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
python research_directions/switch-defect-continuation-2026-12-08/validate.py
python research_report/check_sources.py
python tools/check_historical.py
```

The new mathematical component records **56,877 finite exact assertions**,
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
The cleanup validation freshly replayed cycle 12: all 31 test groups and
three experiment jobs passed. This is recorded separately from the
original research milestone and does not imply a new replay of every
historical suite or the external Lean toolchain.

The current certificate API remains
`collatz_ordinal.connector_tails.parser.select_certificate`. It returns
a certificate, a terminal result, or an explicit coverage gap and retains
the earlier selector as a fallback. Its complete arithmetic scope is in the
[component report](collatz_ordinal/connector_tails/REPORT.md).

Read [AGENTS.md](AGENTS.md) before continuing the research.
