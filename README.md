# Collatz research

This repository studies finite reduction certificates, actual source
arithmetic and routes toward universal Collatz coverage. The goal is a
complete proof, with every source, endpoint and coverage implication
accounted for. Universal smaller-source merger coverage remains open.

## Main research direction

The current priority is a smaller-source merger proof inside
`S={x>0:x=20 mod27}`. Monks et al.,
[Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22), proves that every
divergent positive orbit and every nontrivial positive cycle meets this
set. A certificate for the proposed induction must reach one or merge
with a strictly smaller **member of S**; an arbitrary smaller predecessor
outside S is insufficient. The repeated first-return word 111100 is the
uniform stress test. The new [sufficient-set component](research_directions/sufficient-set-mergers-2026-12-08/README.md)
proves an unbounded one-run reduction family of relative natural density
1/6, five additional endpoint merger families, and exact remaining classes.
It passes 8,960 primary and 972 separate independent review controls.
Universal smaller-S merger coverage remains open.

The next [residual component](research_directions/sufficient-set-residuals-2026-12-08/README.md)
proves an unbounded inverse family inside the earlier remainder and a
descending refinement for every one of the 63 ways to exit the repeated
return word. It also proves necessary growth of certain certificate
lengths and retains an explicit common remainder with arbitrarily long
finite no-descent prefixes. Its 19,454 primary controls and 814 separate
independent review controls accompany ordinary uniform proofs. The
current 484-page report integrates them in Section 3, pp. 29–32.

Further generic endpoint-lattice optimization is paused. The completed
[endpoint component](research_directions/endpoint-height-selection-2026-12-08/README.md)
records a full-preterminal conditional carry criterion and exact height
limitations. Its source bound remains open. Its 28 files pass 8,648 primary
and 500 independent review controls. The current **484-page report**
preserves this completed work and the preceding sufficient-set continuation.

## Current research checkpoints

[Merged PR #36](https://github.com/vkuncak/collatz/pull/36) publishes the frozen
source-bit checkpoint at **d47c63095e608ea2668aef52ec867f17a90574c1**.
[Merged PR #37](https://github.com/vkuncak/collatz/pull/37), verified at
**6146085ec1b70d95f1de7d68700fbf9e4b517b67**, was based directly on that
head and adds the general-cutoff carry theorem and the 443-page report.
The consecutive-cofactor [PR #38](https://github.com/vkuncak/collatz/pull/38)
is merged; its published head **0e3e9c06777035cccd206d6218cc34d20705dec0**
was verified in fetched main.
It is based on that exact PR #37 head and targets main, whose ancestry
was verified after the parent merge. The next precision checkpoint is
based on the verified PR #38 head and now targets main after its merge.

The [precision-constrained component](research_directions/precision-constrained-lattice-2026-12-08/README.md)
now proves that four suitably weighted endpoint rows generate every
relation allowed by one binary congruence, with a constructive converse
and exact odd-factor reduction. The universal odd-coefficient height
bound is sharp, and the ordinary short-vector construction has explicit
parity and precision effects. A direct arithmetic certificate and an
early-anchor count make the remaining actual-source selection task exact.
Heavy charge has still not been shown to force a sufficiently small pair.
These sources are frozen and remotely verified at
**7a4acf164a739e90bd93ccad589becfc690bde44** and integrated into the
preceding **461-page report**, Section 13, pp. 131–137, in
[merged PR #39](https://github.com/vkuncak/collatz/pull/39), whose published
head **e4ab65c2c398290a80af00d5bc20d95e92cc721f** was verified as an
ancestor of fetched main at **9281b553bbea980ccf8f33e5884be8e8e1c863d1**.
[Merged PR #40](https://github.com/vkuncak/collatz/pull/40) preserves the completed
endpoint continuation at verified head
**b2d61acb1f47265f2baf3d47b491ecb544c8ed94**. [PR #41](https://github.com/vkuncak/collatz/pull/41) starts from that head,
with mathematics frozen at **dcfa08af6feeb24627ecd65fe17a7b12a8785b8a**.
Its 479-page report puts the sufficient-set proofs first (pp. 22–28)
and integrates the endpoint continuation on pp. 146–154.
The residual checkpoint starts from that report's verified published
head **cf12e99a0c3d66a4ac6e58bccc695c7a2d9aad0f**, on
**research/sufficient-set-residuals-2026-12-08**, and is intended to follow
merged PR #41 in the merge order. That exact parent head is verified in
fetched main at **8042f26e96133594af5ccc49a6105df9de6989e1**.
The 28-file residual mathematics is frozen and remotely verified at
**5cca3fd8ec9ff6c33f8fc05e6f0092652e52c146**. Its report preserves
1,467 prior labels, 439 statements and 418 proofs and binds 1,107 sources.
[PR #42](https://github.com/vkuncak/collatz/pull/42) publishes the
484-page report at verified head
**77fb8e8bf4b5afd451cbbc730577e7c3199c565e**. The active recursive
continuation starts from that exact head; it remains separate from
the current report's established results.

The new [recursive continuation](research_directions/recursive-sufficient-set-2026-12-08/README.md)
supplies smaller ancestors on selected classes at every ternary depth,
including sources with arbitrarily long prescribed no-descent prefixes.
Its complete eligible-run search reduces to one test at the input's exact
depth and misses the entire class `v_3(x−20)=17`. A separate argument
shows why a complete system with finitely many base inputs must also
use forward paths or genuine two-arm mergers. These new proofs are recorded in the component;
the 484-page report remains the preceding published edition.
[PR #43](https://github.com/vkuncak/collatz/pull/43) publishes this
mathematical checkpoint at **36ef13203352be50d39c719149737ad2f9b93442**,
stacked on #42. Work continues on
**research/annulus-forward-mergers-2026-12-08** from that exact head.
Its [initial calibration](research_directions/annulus-forward-mergers-2026-12-08/README.md)
records six actual smaller-S forward returns and their exact infinite
progression extensions. Those six refinements do not provide coverage
uniform in the expanding repetition depth.

The [consecutive-cofactor component](research_directions/source-cofactor-relations-2026-12-08/README.md)
adds an exact normalized-height dichotomy, a guarded-window theorem
removing odd lattice divisors, and an explicit small-combination rejection
certificate. It retains both the reduced coefficient height and the
guaranteed dyadic precision, including the exact-zero exception. Heavy
charge has not been shown to force such a certificate, so the source
weight bound remains open. Its mathematics is frozen at
**cba54f8743c93f79a779454a1b716afacc4784ce** and integrated into the
preceding **454-page report**, Section 12, pp. 123–131.

- **The first block contributes a linear variation credit.** For the same
  depth-seven charged class, the sufficient source budget is now
  `W_(<=7)<=1500m`, or `67 B_(<=7)<=m`.
- **The entry cutoff can be optimized exactly.** Keeping the common phase
  yields the alternative `W_(<=9)<=2100m`, or `48 B_(<=9)<=m`.
  This counts a larger class; both source bounds remain open.
- **Source curvature and inverse lifts are proved.** The exact source has
  optimal affine precision on every cylinder and a common 55-bit slope.
  Short-word lifts are explicit, but the number of zero lifts is unbounded
  by the present argument.
- **The entire marked formal family is excluded as actual.** Its common
  long initial valuation-three run violates the inherited source repetition
  bound. More complicated initial segments remain outside this exclusion.
- **The next source task has precise endpoint scope.** It can use the full
  actual feasible endpoint and the exact last charge. Direct late-word
  logarithmic targets have a proved cofactor-height cost after heavy charge.

See the [source-bit component](research_directions/source-bit-forcing-2026-12-08/README.md)
and [general-cutoff component](research_directions/entry-cutoff-envelope-2026-12-08/README.md)
for complete ordinary proofs, checkers, internal reviews and scope. The
[report README](research_report/README.md) identifies the actual compiled
snapshot and final-page inspection. Source counts, unrestricted band
exclusion and universal Collatz coverage are not proved.

## Stacked PR workflow

**Main is the canonical home of merged work.** The user's latest request
is for stacked checkpoints: publish a coherent PR, then continue immediately
on a new branch based on its verified head, with the next PR targeting its
parent. PRs #36 through #41 are merged. The residual checkpoint follows
the exact verified PR #41 head and will target main; ancestry was
verified without a rebase or force-push.
Parallel directions use separate owned directories on the current branch.
The [branch registry](research_directions/BRANCHES.md) records exact bases,
heads, dependencies and ownership. Merging or force-pushing requires the
corresponding authorization.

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
python research_directions/recursive-sufficient-set-2026-12-08/validate.py
python research_report/check_sources.py
python tools/check_historical.py
```

The recursive component reports primary controls, co-developer
reconstruction controls and author-independent review controls separately,
with ordinary uniform proofs: **604**, **5,188** and **83**, respectively,
with 22 review bindings. The preceding residual checkpoint has
19,454 primary and 814 independent controls. The report checker verifies its frozen source dependencies and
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
