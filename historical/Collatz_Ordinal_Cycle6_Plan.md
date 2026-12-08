# Collatz and ordinals: revised plan after cycle 6

Date: 6 December 2026. The operative goal remains a sound universal
progress argument for Collatz. The plan now builds on an independently
total recursive certificate hierarchy, a sharp adaptive grammar, and an
internal well-founded call graph. Earlier plans are preserved as history.

## 1. Governing decision

Retain the ordinal viewpoint as a way to organize genuine recursive
dependencies and resets. Increase ordinal complexity only when a proved
dependency requires it. The present call structure fits below omega
squared; the certificate interpreter for each fixed total partial
selector also has a natural flattening. Neither strict syntactic tiers
nor a complicated trajectory establish a large proof-theoretic ordinal.

The missing theorem is coverage or another independently justified
global progress principle. A total procedure returning gaps, a finite
audit, a local valuation countdown, or an unbounded search for a
successful tier cannot substitute for that theorem.

## 2. Four contracts to preserve in every extension

| Contract | Required evidence |
|---|---|
| Original target | Every accepted composite reaches below the input that created the obligation; local source descent alone is insufficient |
| Exact guards | Actual parity, residue precision, least representative, lower bound, and maximal-phase endpoint bits survive every pullback |
| Reset control | Any admitted increase of phase size, valuation, or finite parameter occurs under a proved decrease of a higher dependency component |
| Independent termination | Every parser and selector returns using a measure whose decrease is proved without Collatz termination or universal first descent |

These contracts are established for the current constructions, but must
be checked again whenever the grammar or its acceptance predicate changes.
Success on a class never upgrades its complement to a theorem.

## 3. Completed milestones

1. Exact affine certificates and guarded transport close the original
   target and expose coverage gaps. Actual maximal phases and suffix
   transfers are computed in closed arithmetic.
2. The repeated-transfer hierarchy S_r is independently total, supports
   original-target clipping and recursive sources, and preserves all
   guards. Its accepted sets are monotone and strictly separate at every
   finite tier. Their union equals the first-descent set, without a
   universal membership theorem.
3. Variable preliminary odd-run lists followed by a terminal contracting
   ladder have exact minimum tier t+1. The terminal threshold is now the
   sharp h>=3. An input-derived precision bound makes recognition total;
   the public wrapper retains all S_3 acceptances.
4. Exact combinatorial counting proves natural-density statements for
   these grammars and an exact finite rational gain over the previous
   public selector. A finite parameter proof gives the least new grammar
   member outside S_3.
5. Internal Lean developments construct actual finite-word coefficient
   graphs, transfer representative guards to dyadic progressions, and
   prove a total internal call-rank graph below omega squared and the
   well-foundedness of its dependency graph.

The full statements and verification counts are in
[the research report](Collatz_Ordinal_Research_Report.md).

## 4. Next arithmetic milestone: arbitrary terminal ladders

The current tail length 2h and amplitude budget are sufficient conditions.
Investigate the broader word

\[
\left(\prod_i1^{a_i}0\right)1^h0(10)^q,
\qquad a_i\ge2,\quad h\ge3,\quad q\ge4,
\]

using its exact contracting affine slope and original-target cutoff.
The four-pair condition retains the finite-bank separator. The cutoff
must be derived from the exact offset, not guessed from a sample.

Acceptance criteria:

- Prove strict original-target descent on every admitted cutoff class,
  and independently check its actual maximal-phase guards.
- Reprove every base exclusion and the exact-tier induction. The old
  amplitude budget must not be silently retained in a proof that has
  removed it from the algorithm.
- Derive a parser bound from the original input and the language's
  semantics. Testing a maximal finite alternating tail must be proved
  complete for the allowed shorter tails.
- Preserve the previous public selector's entire acceptance set and
  exhibit a specific strict gain.
- If calculating density, handle nested tail cylinders, cutoff
  exceptions, and natural-density existence explicitly.
- Revisit the reset family. Its previous valuation obstruction depended
  on q=2h, so a new exact-descent argument is required.

This work is active in the current session. Its results belong in a new
cycle, leaving all cycle-6 files and receipts unchanged.

## 5. Next formal milestone: connect the executable guard interface

The kernel already proves descent on progressions n=m+2^d t, and proves
parity stability from a representative. The next bridge should relate
that interface to normalized residue and lower-cutoff records.

Acceptance criteria:

- Construct the least eligible internal representative and prove it has
  the specified normalized residue, lies above the cutoff, and is least.
- Prove equivalence between the encoded class and the representative's
  nonnegative dyadic progression.
- Transfer the existing finite-word and strict-threshold theorem through
  this equivalence.
- Keep arithmetic and index objects internal to V; record all ambient
  hypotheses, kernel axioms, representation audits, and source hashes.
- State exactly which wire-format checks and executable implementation
  refinements remain outside the formal theorem.

The full Python interpreter-to-internal-call refinement is a separate
milestone. Formalizing a broad structural overapproximation does not by
itself verify every concrete transition.

## 6. Coverage frontier after the next local extensions

The explicit reset family is a useful stress test because it creates
unbounded new expanding phases while the original target remains open.
If the next grammar still excludes it, identify the exact obstruction
and design a successor grammar around that obstruction. Do not repeatedly
add isolated successful inputs to a seed bank and mistake that for a
uniform theorem.

Candidate directions include a second guarded transition after an
insufficient terminal ladder, recursive grammar substitution with exact
target pullbacks, or a progress theorem for the residual language. Each
requires a separately proved finite recognition bound or an independently
well-founded dependency rule. A grammar that simply follows an orbit
until a useful pattern appears has an unresolved termination premise.

A successful universal theorem would have to show either that every
input belongs to some independently recognized successful grammar, or
that a total function supplies a successful hierarchy level for every
input, or that a different well-founded progress relation covers the
remaining obligations. No current checkpoint asserts any of these.

## 7. Permanent negative controls

- A source may descend below its checkpoint while remaining above the
  retained original input. That is a continuing obligation.
- Maximal-phase guards need their endpoint bit even when descent clips
  the returned word earlier.
- Equal-valuation cancellation can cause arbitrarily large resets;
  subtracting unequal valuations is not valid in the resonant case.
- Finite polynomial-valuation, residue, and bit-length features cannot
  supply a universally decreasing per-shortcut-step rank of that form.
- Failure of one grammar or one finite tier is not a divergent orbit.
- A complete fixed-input finite proof is different from a universal
  level bound. Relative completeness cannot make an unbounded search
  independently total.
- Test counts, numerical agreement, and a small compressed program are
  evidence about implemented contracts, not proof of global coverage.

## 8. Execution and checkpoint policy

Work in new component directories for each mathematical extension.
Preserve completed source files, reports, and verification receipts.
Use independent implementations or reviews for substantive arithmetic,
guard, dependency, and counting claims. Replay meaningful checks and
record exact integer witnesses, commands, and source/result hashes.

Commit and push each completed, reviewed milestone to the existing
research branch. The user's authorization already covers these research
checkpoints. Use the configured credential helper without inspecting or
copying credentials into source artifacts. Do not force-push.

An hourly continuation is configured. Before continuing, inspect the
latest status and any active reservations to avoid duplicate work. Use an
isolated worktree for genuinely concurrent edits. Keep the report, plan,
and status current so the next run starts from a concrete verified result.
