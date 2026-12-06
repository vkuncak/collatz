# Collatz and ordinals: executed research, cycles 1–5

**Latest checkpoint:** [Cycle 5](CHECKPOINT_CYCLE5.md) adds an independently
total adaptive grammar parser, input-derived successful tiers, compressed
proof programs, and kernel-checked parity guards and descent throughout
dyadic progressions. Its combined Python replay is `python3 verify_cycle5.py`.
The [cycle-4 checkpoint](CHECKPOINT_CYCLE4.md) contains the repeated-transfer
hierarchy and its strict separation theorem. See [research status](RESEARCH_STATUS.md)
for active continuation tasks. The overview below preserves the cycle-3
bundle instructions; the checkpoint reports contain the newer results while
the next consolidated report is prepared.

Date: 6 December 2026.

Read **Collatz_Ordinal_Research_Report.md** for the current results and
**Collatz_Ordinal_Revised_Plan.md** for the revised milestones and acceptance
criteria. The historical reports are preserved as
**Collatz_Ordinal_Cycle1_Report.md** and **Collatz_Ordinal_Cycle2_Report.md**;
the preceding plan is **Collatz_Ordinal_Cycle2_Plan.md**. The main remaining obligation is
universal coverage or a justified global progress argument through unresolved
inputs; the existing bounded certificate machine has now been ranked in
the natural numbers for any fixed independently total partial selector.

## Reproduce the Python evidence

Use Python 3.10 or newer; no third-party packages are required. From the
directory containing this README:

```sh
python3 verify_research.py
python3 verify_cycle2.py
python3 verify_cycle3.py
```

The first command replays the original 22 test groups and bounded experiments,
writing `verification/`. The second runs 22 additional test groups and the
cycle-2 experiments, writing `verification_cycle2/` with source/result hashes.
It checks transport certificates, the extended structural selector, exact
compressed rankings, local expanding-block valuations, and window-frequency
counterexamples. The third runs 22 additional test groups and four experiment
replays, writing `verification_cycle3/`. It checks uniform actual-phase
pullbacks, suffix transfer, polynomial-feature collisions, common-centre
switching and resonance, and the integrated extended selector. There are
66 test groups across the three recorded cycles.
The arithmetic test suite uses its own working directory;
the original driver handles this automatically. Finite checks do not establish
universal Collatz coverage. All computations stop at 1 when used as executions;
unrestricted affine identities are explicitly distinguished in the reports.

## Reproduce the Lean results

See `collatz_ordinal/formal/FORMAL_RESULTS.md`,
`collatz_ordinal/formal_cycle2/FORMAL_RESULTS_CYCLE2.md`,
`collatz_ordinal/formal_cycle3/FORMAL_RESULTS_CYCLE3.md`, and their build scripts.
The modules use the pinned Jech formal companion and Lean 4.36.0, without mathlib. The source
archive contains our new research modules and verification records, rather
than a second copy of the upstream repository or a bundled Lean toolchain.
The SetTheory V interface is an explicit hypothesis of the internal theorems.
The three receipts record 92, 42, and 21 audited public declarations, for
155 in total. The second cycle identifies the exact internal basin rank and
height and proves a conditional checkpoint-transfer theorem. The third
proves internal affine endpoint and original-target composition soundness,
with a concrete even-family application. General parity-word and residue
checking, full Python-checker correctness, and universal coverage remain open.

## Contents

| Location | Contents |
|---|---|
| `collatz_ordinal/formal/` | Kernel-checked internal dynamics, equivalences, basins, histories, and power-of-two calibration |
| `collatz_ordinal/formal_cycle2/` | Kernel-checked exact basin rank/height and explicit ordinal checkpoint interface |
| `collatz_ordinal/formal_cycle3/` | Kernel-checked affine endpoint and composition soundness; actual even-family application |
| `collatz_ordinal/arithmetic/` | Affine residue certificates, unbounded odd-block family, proofs, exact experiments |
| `collatz_ordinal/rewriting/` | Rewrite semantics, symbolic all-context checker, exact finite ranks, proofs, peer review |
| `collatz_ordinal/ordinals/` | Finite Cantor-polynomial implementation, exact copy-rank proofs, bounded-copy control |
| `collatz_ordinal/integration/` | Annotated checkpoint machine with rank below omega cubed; exposed coverage gaps |
| `collatz_ordinal/transport/` | Original-target affine composition, new uniform families, extended partial selector |
| `collatz_ordinal/integration_cycle2/` | Exact work potential, rank below omega squared, natural flattening, combined traces |
| `collatz_ordinal/obligations/` | Exact expanding-block valuation rank and pointwise collapse; switching remains open |
| `collatz_ordinal/rewrite_cycle2/` | Semantic quotient, conditional rank lifting, full window-collision traces through order 5 |
| `collatz_ordinal/switching_families/` | Uniform actual-phase pullbacks, generic suffix transfer, extended selector and density union |
| `collatz_ordinal/switching_geometry/` | Finite-polynomial-valuation barrier, exact bridge geometry, unresolved-target resets |
| `collatz_ordinal/switching_barriers/` | Common-centre switching, prefix-free resonance and dictionary counterexamples |
| `collatz_ordinal/integration_cycle3/` | Full extended-selector traces with the unchanged exact-work and compressed ranks |
| `verification/` | Combined Python execution receipt and logs |
| `verification_cycle2/` | Additional Python execution receipt, source/result hashes, and logs |
| `verification_cycle3/` | New execution receipt, source/result hashes, baseline-preservation and package checks |

Paper proofs and executable checkers are explicitly distinguished from
kernel-checked Lean theorems. No result in this bundle proves universal
Collatz termination, supplies its proof-theoretic ordinal, or claims a new
numerical verification record. The derived improvements are relative to the
attached plan's baseline; priority in the research literature is not claimed.
