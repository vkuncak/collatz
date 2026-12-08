# Collatz and ordinals: revised plan after cycle 8

Date: 6 December 2026. The operative goal remains a sound universal
progress argument for Collatz. The plan now builds on an independently
total recursive certificate hierarchy, a sharp adaptive grammar, and an
internal well-founded call graph and exact residue/cutoff certificate interface. Earlier plans are preserved as history.

## 1. Governing decision

Retain the ordinal viewpoint as a way to organize genuine recursive
dependencies and resets. Increase ordinal complexity only when a proved
dependency requires it. The unrestricted reset abstraction has exact height omega squared;
retaining the actual quadratic reset bound gives a natural-valued
intrinsic rank. The fixed-selector interpreter also has a natural flattening. Neither strict syntactic tiers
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
   ladder have exact minimum tier t+1. The sharp terminal threshold is
   h>=3. Cycle 7 permits arbitrary q>=4 with an exact affine cutoff; its
   complete parser has pre-tail budget5B and full accepted length below6B,
   where B is the input bit length. The wrapper retains all prior successes.
4. Exact combinatorial counting proves natural-density statements for
   these grammars and an exact finite rational gain over the previous
   public selector. A finite parameter proof gives the least new grammar
   member outside S_3.
5. Internal Lean developments construct actual finite-word coefficient
   graphs, transfer representative guards to dyadic progressions, and
   prove a total internal call-rank graph below omega squared and the
   well-foundedness of its dependency graph. Normalized residue/cutoff
   classes now have a least representative and a full internal mathematical
   certificate soundness theorem, including the exact affine cutoff.

6. Exact intrinsic ranks and pointwise minimality now distinguish two
   formally checked graphs: arbitrary setup resets have heightomega²;
   adding only y<=n² to setup gives heightomega and an explicit natural
   formula. The actual phase inclusion, including clipped checkpoints,
   has an independent arithmetic proof and executable checks.

The full statements and verification counts are in
[the research report](Collatz_Ordinal_Research_Report.md).

## 4. Next coverage milestone: continue after an insufficient tail

The one-burst generalized grammar is complete for its stated language,
but stops when its first maximal contracting tail remains above the
original input. The next extension permits at most two such bursts.
Each burst consists of a nonempty list of expanding one-even phases
1^a0 with a>=2, followed by a compatible alternating tail(10)^q,q>=1.
The first tail may fail the original target. A second burst may close it.

A reviewed candidate bound gives total word length K<14B, whereB is the
original input bit length. If ell counts all expanding-phase bits andQ
all terminal pairs, global descent gives2ell<15Q. For one tail, entryu
and endpointx satisfyu³<x⁴. Across two bursts this gives3^(3Q)<n^7;
combined with3^12>2^19 it gives19Q<28B and thereforeK<14B.

Acceptance criteria:

- Prove this bound with exact inequalities, including positive tail
  coefficients, the complete word, and every actual phase guard.
- Prove greedy recognition complete: a nonfinal tail must be maximal to
  leave a next odd run of at least two, and taking the final maximal
  tail preserves any shorter-tail descent.
- Use the original-input14B budget to make every parse independently
  finite, with at most two bursts and explicit gaps.
- Keep the exact final cutoff and original target. A fixed class may
  contain lifts that already close the target in its first burst;
  record that distinction rather than requiring universal first-tail
  failure without proof.
- Preserve the entire previous public selector as fallback and exhibit
  a concrete strict gain, with a uniform certificate class.
- Reassess reset-family coverage and identify exact remaining blockers,
  including an even tail endpoint that ends this one-even-phase language.
- Do not reuse the previous exact minimum-tier theorem for the new grammar
  without a separate complete frozen-base exclusion and dependency proof.

This work is active in new cycle9 directories. Its results will be recorded
as a separate checkpoint after review and exact replay.

## 5. Next formal implementation milestone

Cycle 7 completed the internal normalized residue/cutoff bridge, the
least eligible class representative, and class-wide certificate
soundness from representative guards. Its exact cutoff theorem is the
subtraction-free internal form of floor(b/(D-A))+1.

A focused arithmetic bridge can first formalize the conditional quadratic
phase bound from its internal closed-phase identities. It must not claim
to extract maximal-run parameters or verify a concrete implementation.

The broader implementation bridge remains distinct: identify the executable
checker and compiler with those mathematical predicates. Quotient,
remainder, and least representative currently use internal division,
leastness, and classical choice. No extracted executable is claimed.

Acceptance criteria:

- Specify the serialization and finite acyclic proof-program record.
- Prove its arithmetic summaries and residue guard agree with the actual
  represented parity word, including intermediate integrality.
- Connect the executable least-representative calculation to the internal
  mathematical leastness specification.
- Preserve lower bounds, maximal-phase endpoint bits, and retained targets
  when certifying recursive source provenance.
- Audit any concrete interpreter-to-call-graph refinement separately from
  a structural well-foundedness theorem about a larger graph.

Keep mathematical objects internal to V, record ambient assumptions and
kernel axioms, and state exactly which computational interfaces remain
outside each completed theorem.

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
