# Collatz research: reduction certificates and the source problem

Start with the current [report and reading guide](research_report/README.md)
([PDF](research_report/collatz_ordinal_report.pdf)) and
[CONTINUATION.md](CONTINUATION.md) for the workplan.

The latest [research continuation](research_directions/switch-defect-continuation-2026-12-08/README.md)
extends the endpoint exclusion to arbitrary cumulative valuation caps
and interrupted capped intervals, with an explicit restart budget. It
also strengthens the necessary occupation and coefficient sign-change
counts. The proofs, finite exact checks, internal reviews, and remaining
coverage obligations are in that component. These new results are not
yet integrated into the unchanged 337-page report.

The report's principal new result is a uniform exclusion of a growing
initial-switch family from the critical central band, over every pair
pattern and every permitted remaining completion. Its sharp formal
one-third threshold and the remaining candidate-cover problem now lead
the exposition. The [research component](research_directions/occupation-and-switch-extensions-2026-12-08/README.md)
contains the complete original proofs and verification records.
Uniform coefficient crossing remains open.

For the earlier certificate program, see the [one-page overview](ONE_PAGE_OVERVIEW.md) ([PDF](output/pdf/Collatz_One_Page_Overview.pdf)) and the [counterexample-bound clarification](COUNTEREXAMPLE_BOUNDS.md).

The historical [cycle report](Collatz_Ordinal_Research_Report.md) consolidates
the twelve completed cycles. Its [plan](Collatz_Ordinal_Revised_Plan.md)
records that stage's proof obligations. The [cycle-12 checkpoint](CHECKPOINT_CYCLE12.md)
records direct post-connector tails, strict new complete classes, exact
subset densities, and an infinite residual requiring another connector; the
[research status](RESEARCH_STATUS.md) identifies active continuation work.

**Universal Collatz termination remains unproved.** The project establishes
sound guarded certificates, independently terminating partial selectors,
strict hierarchy separations, input-derived successful tiers on explicit
grammars, and internal formal interfaces. Coverage gaps remain explicit.

## Established certificate results through cycle 12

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
  and endpoint<n² are kernel checked. The least crossing of any retained
  target N<=n is now constructed internally, with full guards and the same
  endpoint bound. Original-target clipped setup decreases the natural rank.
- A maximal even connector capped by original bit length, with complete
  word bound K<39B and the full earlier adaptive selector as fallback.
  Three new complete 27-bit cylinders have exact frozen tier four.
- Exact density of a named strict new connector subset, approximately
  2.664177719825044e-8, proved by combinatorial counting and infinite-tail
  bounds. No density for the full public selector is asserted.
- An independent closed clipping adapter using integer division and bit
  length. Its formula has an arithmetic proof and finite execution checks;
  equivalence with the internal Lean definition remains separate.
- A direct tail after the connector, with the complete 39B bound and
  an essential nonterminal-entry guard. Arbitrary preliminary phase
  lists yield exact frozen tier m+1; m>=3 gives strict new public gain.
- A whole new class n congruent to 7,571,451 modulo 2^24, with cutoff 17
  and a uniform 24-step certificate. The broad named new subset has
  natural density approximately 9.279408135690534e-8.
- Named bridges with unbounded connector lengths and necessary tail work
  at a fixed hierarchy tier. These strengthen the proved cycle-11 domain.
  A further infinite raw reset obstruction remains explicit.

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
python3 verify_cycle11.py
python3 verify_cycle12.py
```

The recorded suites contain 22, 22, 22, 25, 13, 14, 20, 12, 15, 21, 29,
and 31 test groups, respectively: **246 in total**. Each driver records commands, logs,
source/result hashes, and exact experiment output. Newer drivers check
preservation of their recorded prior source dependencies. Finite tests
support implementations; uniform mathematical claims have separate proofs.

The original arithmetic suite has a special working directory handled by
its driver. Running component tests directly should follow their component
report. The historical `package_research.py` belongs to the cycle-3 bundle;
use the Git checkout for the complete current source collection.

## Use the current selectors

~~~python
from collatz_ordinal.even_connector.parser import select_certificate as previous
from collatz_ordinal.connector_tails.parser import select_certificate
from collatz_ordinal.phase_clipping.clipping import clip_odd_even_phase

old = previous(7571451)
new = select_certificate(7571451)
print(old.status, new.status)  # coverage_gap certified
clipped = clip_odd_even_phase(15, 4)  # Retained target 4 stays open.
print(clipped)
~~~

The newest wrapper returns a certificate, terminal result, or explicit gap
and retains the entire earlier public selector as fallback. It permits at
most two tails with a maximal even connector capped by the original input
bit length. A second expanding list may be empty when its tail starts
above one. Earlier fixed/adaptive multi-burst APIs remain available.

The clipping adapter is separate from the frozen hierarchy and from
the connector parser, which retains its full maximal connector output.
The complete arithmetic and formal scopes are in the component reports.

## Reproduce the Lean results

The modules use Lean 4.36.0 and the Jech companion repository
https://github.com/vkuncak/jech-formal at revision
`d1e620e5f5ba43c73579f1689542a2fde6886944`. The external toolchain and upstream
checkout are not vendored. Each formal directory contains its own report,
build script, source manifest, audit, and verification receipt. For example:

```sh
bash collatz_ordinal/formal_cycle11/build.sh /absolute/path/to/jech-formal /absolute/path/to/lake
```

Use the documented build script for each cycle when replaying that cycle.
The eleven receipts record 92, 42, 21, 42, 22, 40, 31, 65, 15, 55, and
39 audited public declarations: **464 total, comprising 378 theorems and
86 definitions**. Cycle 12 adds no Lean declarations and preserves
all 188 recorded earlier formal artifacts by hash; it does not claim a
new Lean build. The mathematical objects are internal to V. The explicit SetTheory V hypothesis and the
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
| `collatz_ordinal/even_connector/`, `even_connector_arithmetic/`, `even_connector_density/` | Guarded maximal connectors, complete 39B parser, strict whole-class gains, exact tiers and densities |
| `collatz_ordinal/phase_clipping/` | Closed retained-target clipping with the complete maximal-run guard |
| `collatz_ordinal/connector_tails/`, `connector_tail_arithmetic/`, `connector_tail_density/` | Direct post-connector tails, nonterminal-entry guard, strict gain and exact densities, variable bridge theorem |
| `collatz_ordinal/cycle12_review/` | Independent source-catalog, implementation, and proof review |
| `collatz_ordinal/integration*` | Certificate-machine and selector integration with explicit gaps |
| `collatz_ordinal/formal/`, `formal_cycle2/` through `formal_cycle11/` | Internal Lean sources, scope reports, audits, manifests, receipts |
| `verification/`, `verification_cycle2/` through `verification_cycle12/` | Combined exact Python replay records |

The cycle-1, cycle-2, and cycle-3 reports and plans preserve historical
claims and evidence. Later checkpoint reports record subsequent advances.
No literature-priority claim, numerical verification record, or Collatz
proof-theoretic lower bound is claimed.
