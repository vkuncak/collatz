# Collatz research

This repository studies exact reduction certificates and actual-source
arithmetic toward a complete Collatz proof. **Universal smaller-source
merger coverage remains open.** Proved families, conditional implications
and finite experiments keep their separate scopes.

## Consolidated working state

The active integration branch is
**`integration/consolidated-research-2026-12-08`**, published as
[PR #44](https://github.com/vkuncak/collatz/pull/44) to main.
It combines fetched main at
`48d96a493c08018ba1cd3fdc7e0f92150a0c2901` with the complete latest
annulus continuation at `5ae2173839d11f38928b01261a225ab634b884cd`.

[PR #42](https://github.com/vkuncak/collatz/pull/42) and
[PR #43](https://github.com/vkuncak/collatz/pull/43) are already merged
into main. All six older live branches were audited; their work is
already merged, patch-equivalent, or preserved exactly in the archive.
The [branch map](research_directions/BRANCHES.md) identifies every branch's
disposition. Historical references remain available.

Continue from [CONTINUATION.md](CONTINUATION.md). This consolidation
supersedes the automatic creation of another stacked research branch.
After the integration PR is merged, main is the canonical resume point.

## Current proof direction

The main search is smaller-source mergers inside
`S={x>0:x=20 modulo 27}`. Monks et al.,
[Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22), places every
divergent positive orbit and nontrivial positive cycle in S. A valid
induction step reaches one or merges with a strictly smaller **member
of S**. An arbitrary smaller predecessor outside S does not suffice.

The repeated first-return word `111100` is the uniform stress test.
The current explicit remainder has `v_3(x−20)=17` and prescribed
prefix `(111100)^h0000011`, with `h>=15`. A finite-prefix failure
to descend is not nonconvergence. A complete system with finitely many
convergent bases also needs forward paths or genuine two-arm mergers;
pure smaller-ancestor descent cannot cover infinite S.

| Read | Established content and scope |
|---|---|
| [Report and reading guide](research_report/README.md) | Verified 484-page PDF, its frozen sources, and links to the later components. |
| [Sufficient-set merger program](research_directions/sufficient-set-mergers-2026-12-08/README.md) | Exact induction bridge, an unbounded one-sixth family, additional merger classes, and explicit remaining inputs. |
| [Residual reductions](research_directions/sufficient-set-residuals-2026-12-08/README.md) | Uniform inverse and forward-return refinements, scoped length barriers, and a common remainder. |
| [Recursive families and exact coverage](research_directions/recursive-sufficient-set-2026-12-08/README.md) | Selected reductions at every ternary depth; the full eligible constructor collapses to one exact source test and misses annulus 17. |
| [Annulus forward calibration](research_directions/annulus-forward-mergers-2026-12-08/README.md) | Six actual smaller-S returns and six proved infinite progression extensions; no uniform h cover. |
| [Sequence-existence generalization and literature review](research_directions/sequence-existence-literature-2026-12-08/README.md) | Complete arithmetic for fixed word pairs, exact exit coordinates, and a primary-source plan for ancestor languages, exhaustive covers and termination certificates. |
| [Preserved endpoint criteria](research_directions/endpoint-height-selection-2026-12-08/README.md) | Conditional full-exposure charge bounds and exact height limitations; the actual-source premise remains open. |

Generic endpoint-lattice optimization is paused pending a source-specific
charge-to-small-pair mechanism. The prescribed long-initial-ascent
relative-density problem remains a secondary direction.

## Report status

The compiled PDF is the **484-page PR #42 edition**, with residual
results in Section 3, pp. 29–32. Its compiled sources, PDF, manifest and
build receipt are unchanged by this consolidation. The completed
recursive proofs from #43 and the subsequent forward calibration are
available in the same source tree and linked from the reading guide;
they are not yet integrated into the PDF.

The report pins 1,107 sources and verifies 411 compiled source URLs.
Its receipt records exact proof preservation and the pages actually
viewed. The component receipts distinguish primary, co-developer and
author-independent controls. Ordinary proofs establish uniform claims;
finite checks do not establish universal coverage.

## Verify

Use Python 3.10 or newer. From the repository root:

```sh
python tools/check_consolidation.py
python research_report/check_sources.py
python research_directions/recursive-sufficient-set-2026-12-08/validate.py
python research_directions/annulus-forward-mergers-2026-12-08/calibrate_annulus.py
python research_directions/sequence-existence-literature-2026-12-08/validate.py
python tools/check_historical.py
```

The consolidation check verifies source preservation and the disposition
of the audited branch heads. The other drivers reproduce their declared
mathematical or integrity scopes. No historical research-suite or Lean
replay is implied. Build the report separately with Tectonic or a full
TeX installation:

```sh
bash research_report/build.sh
```

## Repository layout and history

| Directory | Contents |
|---|---|
| `research_report/` | Compiled PDF, LaTeX sources, reading guide, source manifest and build receipt. |
| `research_directions/` | Focused research proofs, exact computations, reviews and current branch map. |
| `collatz_ordinal/` | Certificate implementations and historical formal modules with frozen receipts. |
| `complex-explorer/` | Local real/complex interpolation explorer and its numerical limits. |
| `historical/` | Prior reports, verification cycles, archived branch plans and consolidation evidence. |
| `tools/` | Preservation checks and isolated historical replay support. |

The former root `research_overview/` and `output/` directories are
retired into the historical archive. All 150 relocated files retain
their original bytes under the [relocation ledger](historical/relocations.json).
The four older branch-specific planning notes retain their separate
[import manifest](historical/branch-plans-2026-12-08/IMPORT_MANIFEST.json).

The [consolidation archive](historical/branch-consolidation-2026-12-08/README.md)
preserves the previous reading guide, 765-line continuation record,
branch policy and instructions exactly. These historical copies are
context, not competing current workflows.

Earlier cycle results and formal scope remain in the
[consolidated historical report](historical/Collatz_Ordinal_Research_Report.md)
and [formal scope record](collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md).
The recorded 246 Python test groups and 464 audited Lean declarations
retain their original scope. For an isolated historical replay use
`python tools/replay_historical.py --cycle 12`; see
[historical/README.md](historical/README.md).
