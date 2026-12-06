# Collatz and ordinals: verified research through cycle 9

The current [research report](Collatz_Ordinal_Research_Report.md) consolidates
all nine completed cycles. The [revised plan](Collatz_Ordinal_Revised_Plan.md)
sets the next proof obligations. The [cycle-9 checkpoint](CHECKPOINT_CYCLE9.md)
records strict new coverage through a second contracting burst and a
conditional internal phase bound; the
[research status](RESEARCH_STATUS.md) identifies active continuation work.

**Universal Collatz termination remains unproved.** The project establishes
sound guarded certificates, independently terminating partial selectors,
strict hierarchy separations, input-derived successful tiers on explicit
grammars, and internal formal interfaces. Coverage gaps remain explicit.

## Current results

- Original-target recursive transfer with exact source guards. The full
  arbitrary-reset graph has exact height omega squared; adding the actual
  quadratic setup bound yields an exact natural rank and height omega.
  Both abstract intrinsic-rank calculations are kernel checked.
- A frozen hierarchy that is strictly incomplete at every finite level,
  with relative completeness for inputs already known to have first descent.
- Arbitrary expanding phase lists followed by contracting ladders, with
  sharp terminal threshold three and exact minimum tier equal to the
  preliminary phase count plus one.
- A total adaptive parser with a proved original-input bit budget and an
  S_3 fallback preserving earlier successes. The newest extension permits
  at most two bursts, with a complete full-word bound below 14B.
- Exact natural-density accounting, a finite rational gain over the
  previous adaptive selector, and a parameter proof of the least newly
  covered grammar input outside S_3: 305,147. Arbitrary terminal tails
  replace the former q=2h rule, with exact cutoffs and word length below6B.
- Complete new two-burst classes, including every input congruent to
  9,709,639 modulo 2^24, and a disjoint infinite family requiring
  arbitrarily high frozen tiers. Their union gives a rigorous strict-gain
  lower-density bound of 8033/132623892480 over the preceding selector.
- Kernel-checked internal parity-word semantics, dyadic class guard
  transfer, an actual internal ranked dependency graph, and normalized
  residue/cutoff certificate soundness from the least representative.
- A kernel-checked conditional implication from closed-phase identities
  to y<n² and the natural setup-rank decrease. Constructing those phase
  identities from actual internal execution remains the next formal task.

## Reproduce the Python evidence

Use Python 3.10 or newer; no third-party Python packages are needed.
Run from the repository root:

```sh
python3 verify_research.py
python3 verify_cycle2.py
python3 verify_cycle3.py
python3 verify_cycle4.py
python3 verify_cycle5.py
python3 verify_cycle6.py
python3 verify_cycle7.py
python3 verify_cycle8.py
python3 verify_cycle9.py
```

The recorded suites contain 22, 22, 22, 25, 13, 14, 20, 12, and 15 test groups,
respectively: **165 in total**. Each driver records commands, logs,
source/result hashes, and exact experiment output. Newer drivers check
preservation of their recorded prior source dependencies. Finite tests
support implementations; uniform mathematical claims have separate proofs.

The original arithmetic suite has a special working directory handled by
its driver. Running component tests directly should follow their component
report. The historical `package_research.py` belongs to the cycle-3 bundle;
use the Git checkout for the complete current source collection.

## Reproduce the Lean results

The modules use Lean 4.36.0 and the Jech companion repository
https://github.com/vkuncak/jech-formal at revision
`d1e620e5f5ba43c73579f1689542a2fde6886944`. The external toolchain and upstream
checkout are not vendored. Each formal directory contains its own report,
build script, source manifest, audit, and verification receipt. For example:

```sh
bash collatz_ordinal/formal_cycle9/build.sh /absolute/path/to/jech-formal /absolute/path/to/lake
```

Use the documented build script for each cycle when replaying that cycle.
The nine receipts record 92, 42, 21, 42, 22, 40, 31, 65, and 15 audited public declarations:
**370 total, comprising 302 theorems and 68 definitions**. The mathematical
objects are internal to V. The explicit SetTheory V hypothesis and the
upstream bootstrap assumptions remain; the receipts report only propext,
Classical.choice, and Quot.sound as kernel axioms.

The complete Python checker, concrete interpreter refinement, and universal
coverage are not yet kernel checked. Read each theorem's formal scope.

## Source map

| Location | Main contents |
|---|---|
| `collatz_ordinal/arithmetic/`, `transport/` | Exact parity cylinders, affine descent, source composition, earlier families |
| `collatz_ordinal/rewriting/`, `ordinals/`, `rewrite_cycle2/` | Rewrite ranks, exact work potential, quotient and feature barriers |
| `collatz_ordinal/switching_families/`, `switching_geometry/`, `switching_barriers/` | Actual-phase pullbacks, suffix bank, resonance, valuation-feature obstructions |
| `collatz_ordinal/repeated_transfer/` | Frozen recursive hierarchy, original-target witnesses, dependency ranks |
| `collatz_ordinal/recursive_families/`, `recursive_dependencies/` | Initial hierarchy separation families and exact guard pullbacks |
| `collatz_ordinal/adaptive_families/`, `adaptive_dependencies/` | Preserved cycle-5 variable-phase theorem, bounded parser, compressed programs |
| `collatz_ordinal/sharpened_families/`, `sharpened_dependencies/` | Sharp threshold, full base audit, exact densities, minimum new input |
| `collatz_ordinal/terminal_ladders/`, `terminal_ladder_arithmetic/` | General exact-cutoff tails, logarithmic parser bound, exact densities, independent minimum proof |
| `collatz_ordinal/call_height/`, `bounded_call_ranks/` | Exact full/capped call heights, generic cap theorem, symbolic edge checks, actual phase bound |
| `collatz_ordinal/two_burst/`, `two_burst_arithmetic/` | Two-burst grammar, complete 14B parser, uniform strict gains, exact special-family tiers, remaining even-connector obstruction |
| `collatz_ordinal/integration*` | Certificate-machine and selector integration with explicit gaps |
| `collatz_ordinal/formal/`, `formal_cycle2/` through `formal_cycle9/` | Internal Lean sources, scope reports, audits, manifests, receipts |
| `verification/`, `verification_cycle2/` through `verification_cycle9/` | Combined exact Python replay records |

The cycle-1, cycle-2, and cycle-3 reports and plans preserve historical
claims and evidence. Later checkpoint reports record subsequent advances.
No literature-priority claim, numerical verification record, or Collatz
proof-theoretic lower bound is claimed.
