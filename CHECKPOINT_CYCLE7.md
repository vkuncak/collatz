# Cycle 7 checkpoint: arbitrary terminal ladders and internal certificates

Date: 6 December 2026. The generalized grammar removes both the fixed
tail length q=2h and the conservative amplitude budget, while preserving
the frozen selector hierarchy and all earlier public successes.

## Main arithmetic result

For

\[
W=\left(\prod_i1^{a_i}0\right)1^h0(10)^q,
\quad a_i\ge2,\quad h\ge3,\quad q\ge4,
\]

admit the exact parity cylinder above the strict affine cutoff

\[
\max(2,\lfloor b/(2^k-A)\rfloor+1),\qquad A<2^k.
\]

Every admitted input has original-target descent and exact minimum frozen
tier t+1. The independent compressed and flat implementations agree on
all certificate fields. A complete total parser uses only a 5B pre-tail
budget, where B=bitlength(n). Every accepted full word has k<6B and
successful tier t+1<2B. The proof uses the exact comparison 3^12>2^19,
the growing phase multipliers, and the actual tail endpoint below n.

The maximal available tail is complete because all its compatible
endpoints decrease with tail length. An insufficient first tail ends
the allowed grammar and is returned as a gap. The wrapper retains S_3.

## Proved least new input and exact target handling

The least newly covered input relative to the full cycle-6 public selector
is **305,147**, with preliminary list (2,2,2), final h=4, q=5, and exact
tier four. Its five source endpoints are

\[
824833,\ 618625,\ 463969,\ 347977,\ 260983.
\]

The first four are still above the original 305147. The last closes the
target, after 24 total shortcut steps. The old grammar requires eight
tail pairs here, while only five are available.

Minimality is a finite parameter proof: 7,582 contracting classes with
q=4,...,11 are enumerated, and n>3^q excludes q>=12 from improving the
candidate. Independent ordered-composition counts confirm the enumeration.
The raw grammar's least member is 303, already accepted at tier one.

## Rigorous coverage accounting

Nested tail cylinders are counted once, at their first contracting tail.
Each group's exact cutoff removes a finite set. A uniform no-00 prefix
argument proves that the entire infinite union of those exceptions has
upper natural density zero. Exact rational summation and a proved
generating-function tail give:

| Quantity | Natural density, rounded |
|---|---:|
| Raw generalized grammar | 0.0004513453034365605 |
| Accepted portion outside S_3 | 9.069968726582341e-7 |
| Gain over the previous public selector | 8.723272568591133e-7 |

No density of S_3 itself is required. These are mathematical density
calculations, not sampled frequencies. The reset family remains outside
the raw grammar by a new stronger proof: even its longest compatible
terminal tail stays above its original input. Some members remain
certified through the preserved S_3 fallback.

## Internal formal certificate theorem

Three new Lean modules construct normalized internal quotient/remainder,
the least eligible member of a residue/cutoff class, and equivalence of
that class with the representative's dyadic progression. A mathematical
validity predicate checks the finite word only at that representative
and proves actual nonzero finite descent throughout the entire class.

The exact affine cutoff is also formalized: if D=A+delta with delta>0
and Dx=An+b, then x<n exactly when succ(quotient(delta,b))<=n. Arithmetic,
classes, and indices are internal to V. The least representative is
choice-defined by internal leastness; Python refinement and executable
extraction remain outside the theorem.

## Verification and scope

The complete `python3 verify_cycle7.py` replay passed **20 new test groups**
and all three experiment jobs. Independent reviewers checked the parser,
maximal-tail completeness, exact-tier theorem, finite minima, reset
obstruction, and natural-density calculation. All prior recorded Python
source and result hashes are preserved.

The formal replay passed **31 new public declarations**: 24 theorems and
seven definitions, all 31 representation-audited. Only the standard three
kernel axioms occur under the explicit ambient SetTheory V hypothesis and
documented bootstrap assumptions. All 79 hashes recorded by prior formal
cycles are unchanged.

Cumulative totals: **138 Python test groups and 290 audited Lean public
declarations** (229 theorems, 61 definitions). Universal coverage, a
universally successful input-derived tier, and Collatz termination remain
unproved. See the current consolidated report and revised plan, plus
`terminal_ladders`, `terminal_ladder_arithmetic`, and `formal_cycle7` for
the complete claims and limits.
