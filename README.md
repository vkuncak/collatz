# Collatz research: actual survivor constraints and the source problem

Start with the [integrated research report](research_report/README.md)
([PDF](research_report/collatz_ordinal_report.pdf)) and the
[current continuation checkpoint](CONTINUATION.md).
The research remains incomplete: **uniform original-target coefficient
crossing and universal Collatz termination are unproved**.

## Current results

The newest [research component](research_directions/source-cover-continuation-2026-12-08/README.md)
studies the missing bridge from interrupted-envelope exclusions to the
actual trajectory. It proves exact cover diagnostics, actual state-order
rigidity, and necessary growth of the prime support of near-target visits.
The exact source progression, original Mersenne target, certified prefix,
horizon, critical division total, central band, and every guard are retained.

The existing exclusion applies whenever capped intervals achieve
`108477K-1530000J-60000G >= 72682(m-1)+2950000`. The new analysis gives an
exact linear dynamic program for that score, a matching characterization
of maximum capped capacity, and a greedy rule for full-prefix partitions.
One locally invalid pair can prevent every full-prefix partition; the
more flexible interrupted criterion remains available. None of these
algorithms proves that the prescribed source passes the score uniformly.

For an actual guarded candidate, the multiplicative coefficients determine
the strict order of all states on the retained horizon. The required
shallow visits are therefore distinct. Combining short returns with the
Beukers--Schlickewei unit-equation theorem forces the union of primes in
their shifted states `y_i+1` to have size greater than `(3r-866)/32`.
A general theorem forces a positive fraction of visits to escape every
center in a fixed finite dictionary, even when the allowed prime pool
grows moderately. These are necessary survivor conditions; no contrary
source-specific upper bound is proved.

| Read | Purpose |
| --- | --- |
| [Report and reading guide](research_report/README.md) | Integrated statements, proofs, foundations, and current proof priorities |
| [Continuation checkpoint](CONTINUATION.md) | Exact current contract, established results, remaining obligations, and next task |
| [Actual survivor constraints](research_directions/source-cover-continuation-2026-12-08/README.md) | Cover algorithms, actual state order, prime-support growth, and simultaneous escape |
| [Initial cumulative envelopes](research_directions/switch-defect-continuation-2026-12-08/family/ENVELOPE_EXCLUSION.md) | Arbitrary valuation patterns with a source-sized cumulative allowance |
| [Interrupted envelopes](research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md) | Attained maxima, restart costs, and all-completion exclusions |
| [Occupation and return span](research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md) | Stronger necessary survivor conditions and their exact exclusion transfer |
| [Historical archive](historical/README.md) | Earlier cycle reports, plans, receipts, overview, and isolated replay instructions |

The next decisive result must force a qualifying interrupted score, or
contradict the necessary occupation, actual extrema, or prime-support
conditions using the prescribed source.
Other bands, deficient totals, and residual parameters also remain.
A family exclusion is a uniform theorem with its stated hypotheses; it is
not an exhaustive source-coverage theorem.

The current **367-page report** integrates these proofs in Section 4,
including a high-level explanation of how the endpoint bands could feed
a complete descent proof. The source component remains separately frozen.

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
python research_directions/source-cover-continuation-2026-12-08/validate.py
python research_report/check_sources.py
python tools/check_historical.py
```

The new mathematical component records **1,294,252 finite exact assertions**,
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
