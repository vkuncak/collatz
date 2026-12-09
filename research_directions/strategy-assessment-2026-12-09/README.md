# Which directions remain most promising?

Date: **9 December 2026**. Comparison baseline: consolidated main
[4bab7cae](https://github.com/vkuncak/collatz/commit/4bab7cae93b9d7c131695c373714846a388629e5),
after [PR #44](https://github.com/vkuncak/collatz/pull/44) was merged.
This is a focused mathematical and strategic assessment of the report
and subsequent components. It does not claim a new universal cover,
a proof of Collatz, a new report build, or an external peer review.

Published checkpoint: [PR #45](https://github.com/vkuncak/collatz/pull/45), based directly on consolidated main.

## 1. Recommendation

**Keep source-preserving forward and two-arm mergers on a proved
sufficient set as the main proof direction.** The useful next advance
is a rule for an unbounded family, with every remaining case explicitly
retained, followed by a well-founded mechanism that resolves the
remaining cases. Increasing the percentage solved at one fixed depth
does not discharge that obligation.

Use the newer certificate compiler as a verification engine and
bounded inverse searches as a discovery tool. Do not make building a
large regular expression the research objective. Keep the relative
long-ascent problem as an independent analytic project, with a
sample-specific parity-tail estimate as its precise next target.
Retain actual Mersenne descent under the broad crossing budget as a
secondary pointwise project. Generic endpoint-lattice optimization
remains paused.

The later results change the strategy principally by identifying what
the existing constructions cannot cover and by exposing useful exact
source information. They do not show that only a short final
contradiction remains.

Detailed assessments:

- [Results already in the report](REPORT_ROUTES.md): endpoint exclusion,
  source occupation, height limitations, Mersenne crossing and ranks.
- [Results after the report](POST_REPORT.md): exact source coverage,
  calibration versus coverage, fixed-word compilation and arithmetic
  centers.
- [Global induction and relative density](GLOBAL_AND_DENSITY.md):
  sound generalizations, least-counterexample constraints, and proved
  sufficient criteria for the next analytic estimate.
- [Review and reproducibility](REVIEW.md): audit scope, new bounded
  controls, preservation and the precise meaning of internal review.

## 2. What is in the PDF, and what is later

The compiled report is the **484-page PR #42 edition**. Its mathematical
sources, PDF and frozen-source manifest remain the audit baseline.
The later work is already consolidated into main, but is not integrated
into that PDF. A late directory name does not by itself establish that
its mathematics is outside the report.

| Component | Relation to the PDF | What it establishes | What it does not establish |
|---|---|---|---|
| Sufficient-set and residual results | In the report | Global induction contract; exact dyadic normalization; real two-arm examples; inverse families; descending refinements of 63 exits; length barriers | A smaller-source merger for every remaining input |
| Endpoint, source-charge and lattice work | In the report | Uniform exclusion of specified growing families; actual initial-window constraints; precise sufficient transfers and height obstructions | Membership of every actual survivor in an excluded family |
| Long-ascent transfer assessment | In the report | Exact free-digit threshold and a quantitative obstruction to one ambient-density route | Relative descent by time twice the input bit length |
| Recursive inverse constructor and exact coverage | After the PDF, PR #43 | Certificates at arbitrarily deep ternary neighborhoods; exact fixed-source decision; a whole annulus missed by the eligible constructor | Independent new chances for one source merely by increasing constructor depth |
| Six annulus forward calibrations | After the PDF, PR #44 | Six actual smaller-S returns, each extended to an infinite progression | Uniformity in the expanding-run count, or complete coverage of its other refinements |
| Generalized fixed-word compiler and literature synthesis | After the PDF, PR #44 | All solutions for any supplied word pair; exact repeated-block/exit coordinates; relevant primary techniques | Existence of suitable words for every source, a completed ancestor automaton, or a well-founded residual resolver |
| This assessment | New additive checkpoint | Comparison, derived conditional criteria and a ranked continuation plan | A new universal merger family or a solved analytic estimate |

The report already contains genuine two-arm examples. For example,

\[
x=128+1296t,\quad y=20+216t,\quad
T^4(x)=T^3(y),\qquad t\ge0.
\]

The later compiler makes fixed-pair arithmetic systematic and complete;
it does not introduce the two-arm idea for the first time.

## 3. The post-report findings that change the research plan

### Exact coverage is more informative than an expanding list of families

For the EE-seeded recursive inverse constructor, the choices of eligible
construction depth for one input collapse to one exact test at

\[
M=v_3(x-20).
\]

Where several eligible descriptions pass, they produce the same word
and target. The entire annulus

\[
v_3(x-20)=17
\]

fails this eligible constructor. Each prescribed finite binary word
still occurs on two nonempty CRT progressions inside this annulus.

This is a substantive negative result about one construction, not a
failure of all mergers. It means that extending that same recursion
cannot solve the annulus. It also explains why a growing collection of
depth-indexed families was not evidence of eventual coverage for each
fixed integer.

A separate elementary obstruction has wider strategic force. Suppose
a reduction system has finitely many independently convergent bases
and all other reductions are direct smaller ancestors,

\[
T^d(y)=x,\qquad y<x.
\]

Induction would place every source into the union of the forward orbits
of those bases. Those orbits are finite, so they cannot contain an
infinite sufficient set. A complete scheme of that kind must therefore
introduce forward reductions, genuine two-arm mergers, or an infinite
base family proved separately. This does not rule out inverse
arithmetic as one part of a mixed system.

Source: [exact source coverage](../recursive-sufficient-set-2026-12-08/global/EXACT_SOURCE_COVERAGE.md).

### The six forward successes are useful calibration

The six least-source samples use expanding-run counts 15, 16 and 53,
with both ternary units. Their first smaller-S returns occur at
shortcut clocks 120, 128, 117, 123, 397 and 460. The proofs extend each
sample to a whole progression, but fix 14–135 additional binary digits.
All six have an empty target arm.

These are genuine infinite families. The missing step is a rule
uniform in the run count and a treatment of every complementary
refinement. The experiments neither establish a shrinking exceptional
fraction nor imply that the first return is bounded at the same rate
for all sources.

Source: [annulus calibration](../annulus-forward-mergers-2026-12-08/TWO_ARM_ANNULUS_CALIBRATION.md).

### The coordinate formulas reveal useful source information

Let the expanding word be \(w=111100\), with affine map
\(F(x)=(81x+65)/64\). After \(h\) repetitions and exit \(0000011\),
the stress sources have exact coordinates

\[
x=\frac{81\cdot64^h r-65}{17},\qquad
z_h=\frac{3^{4h+6}r+2135}{2176},\qquad3\nmid r,
\]

with the complete residue guards retained in the
[generalized-certificate note](../sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md).
Thus \(v_3(2176z_h-2135)=4h+6\).

The repeated-block affine center and exit center are useful, but they
discard part of the prescribed source congruence. Retaining the
reference source 20 gives the stronger exact identities

\[
v_3(F^c(x)-F^c(20))=4c+17,
\]

\[
v_3(G(F^h(x))-G(F^h(20)))=4h+19,\qquad
G(z)=\frac{9z+160}{128}.
\]

These are formal affine evaluations at 20; they do not assert that
20 follows the specified parity word. Relative to the fixed centers,
they retain **13 additional ternary digits**. That extra precision is
directly relevant to uniform inverse guards and should be used before
undertaking larger generic searches.

For example, an inverse word \(J\) with \(k\) odd inversions at the
early clock \(6c\) has uniform terminal S-membership on the entire
source class if

\[
k\le4c+14,\qquad J(F^c(20))\equiv20\pmod{27}
\]

in the rationals with denominator coprime to 3. If its total length
is \(d\), set

\[
\rho=2^{d-6c}3^{4c-k},\qquad s=J(F^c(20)).
\]

The proposed target is exactly

\[
y=\rho(x-20)+s.
\]

When \(\rho<1\), checking \(y<x\) at the least source in each retained
CRT progression proves the inequality for its entire ray. Final
integrality also certifies every intermediate inverse guard and
positivity. A successful fixed early-clock word would handle all
longer stress prefixes containing that clock, so meeting only after
the long exit is an unnecessary restriction. Existence of a successful
word is still a separate requirement; the detailed assessment records
the bounded probes and their exact scope.

The focused pilot retained the full source precision and checked the
first five early clocks through inverse length 30. It found no
strictly contracting word; the equal-slope records returned the
original source unchanged. This rules out only that small uniform-word
search. It supports moving to source partitions or a justified
parameterized transition, rather than presenting the center formulas
as an already discovered merger mechanism.

## 4. Ranked directions and concrete success criteria

| Priority | Direction | Why it is promising | Meaningful next result | Reason to stop or redirect |
|---|---|---|---|---|
| 1 | Source-preserving forward/two-arm reductions on S | Every possible counterexample is connected to the objective; arithmetic certificates and exact source guards are available | A uniform rule on an unbounded residual family, with complete complementary cases and a proved transition toward smaller obligations | Only more least representatives, fixed-depth percentages, or additional versions of the failed recursive constructor |
| 1, enabling work | Guarded residual resolver with the original target retained | Turns independent certificates into a possible induction; can exploit least-counterexample restrictions | Every state closes with a smaller-S merger, or moves under a proved well-founded order; all splits are exhaustive | A rank proves termination of an incomplete search, or a residue cycle is mistaken for an actual positive orbit |
| 2 | Relative long-ascent parity tails | A precise analytic question about actual integers, with a sufficient estimate now isolated | A progression-specific tail or exponential-moment estimate beyond the free-digit window | Ambient density without adequate progression uniformity, or resetting the sample as fresh independent parity bits |
| 3 | Actual Mersenne crossing or smaller-source merger | Pointwise arithmetic on explicit difficult sources; a generous transfer budget is already proved | Original-target descent or a valid smaller-source merger on an explicit unbounded parameter set | Another excluded formal language without actual-source membership, or pursuit of the old rigid deadline as a requirement |
| Conditional | Prescribed-source occupation, high source bits or arithmetic compression | Could bridge an identified endpoint gap using information lost by generic congruences | A strong full-horizon carry bound, a heavy-charge-to-small-pair theorem, or fixed-complexity compression forced by actual survival | Repeated encoding of source constraints without a quantitative consequence |
| Paused | Generic fixed-anchor lattice optimization and feature-only rank templates | Their present limitations are already proved | New source information or a changed transition relation that escapes those limitations | More dependent rows, a new basis, ordinary square-root-scale height, or a larger ordinal codomain on the same finite features |

### A least counterexample supplies stronger guards

For a positive integer \(z\) coprime to 3, remove its powers of two and
multiply its odd part by the unique power \(2^j\), \(0\le j\le17\),
that places it in S. Call the resulting least representative
\(\pi(z)\). If \(x\) were the least nonconvergent member of S, then

\[
\pi(x)=x,\qquad
\pi(T^t x)\ge x,\qquad
\operatorname{oddpart}(T^t x)\ge x/2^{17}.
\]

The same restriction applies to every actual merging ancestor coprime
to 3.
This is stronger than testing only whether an orbit has revisited S
below its start. A useful residual resolver should incorporate these
guards and the exclusion of every already proved smaller merger.

They do not supply negative drift automatically. The complete
elementary derivation and an additive-term-corrected drift criterion
are in [GLOBAL_AND_DENSITY.md](GLOBAL_AND_DENSITY.md).

### Ancestor languages are a tool with a real size limit

Stérin proves exact regularity at fixed endpoint and fixed odd count,
allowing arbitrarily many even steps. This is an attractive way to
avoid an arbitrary total-depth cutoff. His stated expression has

\[
2^k3^{k(k-1)/2}
\]

branches. The post-exit budget lower bound already requires at least
25 odd steps for the run count \(h=53\) when no additional forward
extension is allowed. The full expression at that budget is not a
practical default. This is a limitation of the published explicit
representation, not a lower bound on every possible algorithm.

Prefer an exact small-budget pilot, compressed or height-pruned
representations, early meeting clocks, and source-dependent guards.
Scale an implementation only if it produces a reusable mathematical
pattern or a simpler complete remainder. The exact fixed-word compiler
can then verify each discovered family's whole domain.

Primary source: [Stérin, Theorem 1](https://arxiv.org/pdf/1907.00775).
The inherited budget inequality and its scope are in the
[inverse-language review](../sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md).

## 5. A precise independent analytic project

For \(h=\lfloor b/3\rfloor\), let \(N=2^{b-h}\), write the sample as

\[
n_a=2^h a-1,\qquad N<a\le2N,
\]

and let \(R_a\) count odd steps during the \(q=2b-h\) steps after the
initial forced ascent to \(3^h a-1\).

A new elementary implication established in this assessment is that
failure to descend below the original source by time \(2b\) forces

\[
R_a-q/2\ge
\left(\frac2{\log_2 3}-\frac76\right)b-o(1)
=0.0951928404\ldots b-o(1).
\]

The proof uses non-descent itself to bound every additive correction;
it does not assume random or independent future parity bits.
A relative upper-tail estimate above any fixed smaller positive
linear margin would therefore prove the proposed density theorem.

One explicit stronger target is

\[
\frac1N\sum_{a=N+1}^{2N}
\exp\{0.2(R_a-q/2)\}\le C e^{0.01b},
\]

with C independent of b. It would give an exponentially decreasing
failure fraction, with rate approximately \(0.0090385681b\).
**The tail and exponential-moment estimates are not proved.**

This replaces an unavailable off-the-shelf ambient-density transfer
with an exact sample-specific obligation. The report already shows
that the needed growth precision is \(\epsilon<0.1262583\), whereas
single-translate ambient counting would require \(D>0.4421141\).
Any corresponding all-time uniform good growth set must instead have
\(D\le2\epsilon/\log_2 3<0.1593203\). Thus better unspecified constants
in the same all-time ambient statement cannot close this approach.

The possible mechanism is an averaged estimate over exact, weighted
affine pushforwards of surviving prefix cylinders. Cutting earlier
retains useful free digits and exact intervals, but those digits still
end at time b. A new estimate must use relationships among the
resulting translates to go beyond that boundary. Neither an ambient
almost-all theorem nor the exact free-digit law alone proves it.

Sources and full proofs: [global and density assessment](GLOBAL_AND_DENSITY.md);
[inherited long-ascent analysis](../sufficient-set-mergers-2026-12-08/ascent/LONG_ASCENT_TRANSFER.md);
[Inselmann, Lemma 2.13](https://arxiv.org/html/2402.03276v3#S2).

## 6. What to retain from the older endpoint program

The report's strongest endpoint exclusions are uniform over specified
growing families. What is missing is a theorem placing all relevant
actual source trajectories in an excluded family. The later source
occupation bounds are useful but do not yet provide the needed
whole-horizon bound.

The four-row saturation theorem means that adding more rows at one
eligible anchor and precision does not shrink the congruence lattice.
The required odd-pair bit height is approximately

\[
\frac{B}{1.672\cdot10^{15}(r+2)},
\]

while generic lattice/residue reasoning yields a height of order
\(B/2\). Heavy charge on the prescribed orbit has not been shown to
force the tiny pair. That is a missing source-dependent theorem, not
a small implementation or basis-reduction improvement.

The broad first-crossing transfer is a more attractive surviving
interface. For \(N=2^L-1\), a first coefficient crossing with odd count
at most

\[
K_{\rm safe}(L)=2^{\lfloor(10L-133)/143\rfloor},\qquad L\ge14,
\]

already implies descent below the original N. Any fixed polynomial
bound in L eventually fits. The unresolved task is to force the actual
crossing, not to improve the offset transfer or insist on the much
stronger original linear deadline. Its finite exceptional cases must
still be handled, and the old carry estimates cannot simply be
extended beyond their proved time range.

Even descent for all members of the Mersenne family would need a
closure or coverage argument before implying Collatz. In contrast,
convergence of every member of S has a published global bridge.
More generally, Monks's progression-sufficiency theorem makes a
self-contained convergence proof on any whole nonconstant positive
progression sufficient. A smaller merger into another as-yet-unproved
class is not such a self-contained convergence proof.

Sources: [report-route assessment](REPORT_ROUTES.md);
[report critical reassessment](../../research_report/sections/critical_reassessment.tex);
[precision-constrained lattice](../precision-constrained-lattice-2026-12-08/NEXT_SOURCE_STEP.md);
[Monks et al., Theorem 6.4](https://arxiv.org/pdf/1204.3904);
[Monks 2006, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf).

## 7. Next checkpoint

The next main checkpoint should address **a uniform smaller-source
obligation**, rather than a larger generic search budget. Retain the
full annulus congruence, the original size bound, early as well as late
meeting clocks, and the canonical survivor guard. Compile every
successful word pair to its complete domain and retain its complement.

A useful advance would be either a new complete unbounded family with
an explicit reduction mechanism, or a structural theorem showing why
one precisely specified proposed mechanism cannot work. Neither should
be presented as universal coverage until all remaining branches are
resolved under a sound induction domain.

In parallel, pursue the sample-specific parity-tail criterion above
if an estimate genuinely addresses the time beyond b. Keep the broad
Mersenne crossing task available for a source-sensitive idea. Reopen
the endpoint lattice only when a new argument uses the prescribed
source to meet its exact sufficient threshold.

The assessment should guide a later report integration: place the
recursive coverage obstruction, calibration scope and compiler
quantifiers near the current sufficient-set material. Do not append
them as an apparent accumulation of proof progress without stating
which universal obligation each does or does not reduce.
