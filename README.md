# Collatz and ordinals: verified research through cycle 10

The current [research report](Collatz_Ordinal_Research_Report.md) consolidates
all ten completed cycles. The [revised plan](Collatz_Ordinal_Revised_Plan.md)
sets the next proof obligations. The [cycle-10 checkpoint](CHECKPOINT_CYCLE10.md)
records adaptive burst coverage, exact density bounds for named subsets,
and actual internal maximal phases; the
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
  S_3 fallback preserving earlier successes. The newest extension admits
  a supplied finite count R, with complete word bound
  K<18*((4/3)^R-1)*B. A separate adaptive API uses R=max(3,B).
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
- Every fixed public burst cap is strictly weaker than its successor.
  The adaptive selector covers the entire named expanding-burst subclass,
  with minimum bursts R, exact frozen tier M, and M+R<=2B-3. Exact density
  sums quantify strict gains beyond cap two and beyond fixed three.
- Actual internal maximal odd/even phases, all guards and iterate identities,
  and endpoint<n² are now kernel checked. Their actual setup edges decrease
  the natural call rank; an actual-reset dependency interface is well founded.
  Concrete Python refinement and original-target clipping remain separate.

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
python3 verify_cycle10.py
```

The recorded suites contain 22, 22, 22, 25, 13, 14, 20, 12, 15, and 21 test groups,
respectively: **186 in total**. Each driver records commands, logs,
source/result hashes, and exact experiment output. Newer drivers check
preservation of their recorded prior source dependencies. Finite tests
support implementations; uniform mathematical claims have separate proofs.

The original arithmetic suite has a special working directory handled by
its driver. Running component tests directly should follow their component
report. The historical `package_research.py` belongs to the cycle-3 bundle;
use the Git checkout for the complete current source collection.

## Use the current selectors

```python
from collatz_ordinal.multi_burst.parser import select_certificate, select_adaptive

fixed = select_certificate(10444635)  # Default: at most three bursts.
adaptive = select_adaptive(10444635)  # Cap derived from original bit length.
print(fixed.status, adaptive.status)  # certified certified
```

Both return a certificate, terminal result, or explicit coverage gap.
The adaptive accepted set is not proved to include the union of all
possible generic fixed-cap languages. The current named subclass and
its complete input-bound theorem are described in the component reports.

## Reproduce the Lean results

The modules use Lean 4.36.0 and the Jech companion repository
https://github.com/vkuncak/jech-formal at revision
`d1e620e5f5ba43c73579f1689542a2fde6886944`. The external toolchain and upstream
checkout are not vendored. Each formal directory contains its own report,
build script, source manifest, audit, and verification receipt. For example:

```sh
bash collatz_ordinal/formal_cycle10/build.sh /absolute/path/to/jech-formal /absolute/path/to/lake
```

Use the documented build script for each cycle when replaying that cycle.
The ten receipts record 92, 42, 21, 42, 22, 40, 31, 65, 15, and 55 audited public declarations:
**425 total, comprising 344 theorems and 81 definitions**. The mathematical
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
| `collatz_ordinal/multi_burst/`, `multi_burst_arithmetic/`, `multi_burst_density/` | Finite/adaptive burst counts, exact named tiers, strict count hierarchy, exact subset densities |
| `collatz_ordinal/integration*` | Certificate-machine and selector integration with explicit gaps |
| `collatz_ordinal/formal/`, `formal_cycle2/` through `formal_cycle10/` | Internal Lean sources, scope reports, audits, manifests, receipts |
| `verification/`, `verification_cycle2/` through `verification_cycle10/` | Combined exact Python replay records |

The cycle-1, cycle-2, and cycle-3 reports and plans preserve historical
claims and evidence. Later checkpoint reports record subsequent advances.
No literature-priority claim, numerical verification record, or Collatz
proof-theoretic lower bound is claimed.
