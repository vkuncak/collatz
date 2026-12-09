# Research continuation checkpoint

Date: **9 December 2026 — comparative assessment of the report and later work**.

## Current repository state

PRs [#42](https://github.com/vkuncak/collatz/pull/42),
[#43](https://github.com/vkuncak/collatz/pull/43), and
[#44](https://github.com/vkuncak/collatz/pull/44) are merged.
The verified consolidated main baseline is

`4bab7cae93b9d7c131695c373714846a388629e5`.

It contains the original published research head
`95abeae77084b9ba9130c5ee426ea4e5318d18b1`, and its merge tree matches
that research tree. PR #44 was merged at 06:59:35 CET on 9 December.
There is no outstanding identified branch-only research import.

The active branch for the present assessment is
`research/strategy-assessment-2026-12-09`, based directly on that
consolidated main head. The checkpoint is published in [PR #45](https://github.com/vkuncak/collatz/pull/45),
with initial verified research head 3cf0b4995805b8acac2ec4691361cede47eeb138.
Keep one active branch and one PR to main.
After its checkpoint is merged, fetch main, verify ancestry and resume
there. Do not recreate the previous automatic stack.

The [branch registry](research_directions/BRANCHES.md) retains the exact
older-branch audit. Historical branch references are not work assignments.
The lead owns Git and shared guidance; parallel work uses distinct owned
directories.

## Latest user request and completed assessment

The user asked to analyze results both inside and outside the report
and identify the most promising directions. The complete response is
recorded in the
[strategy assessment](research_directions/strategy-assessment-2026-12-09/README.md),
with separate notes on
[the report](research_directions/strategy-assessment-2026-12-09/REPORT_ROUTES.md),
[post-report results](research_directions/strategy-assessment-2026-12-09/POST_REPORT.md),
and [global induction and density](research_directions/strategy-assessment-2026-12-09/GLOBAL_AND_DENSITY.md).

The main recommendation remains **source-preserving forward/two-arm
mergers inside a proved sufficient induction domain**. Fixed-budget
ancestor languages and the exact word-pair compiler are enabling
tools. The next mathematical objective is a uniform family or a
well-founded resolver with a complete remainder, not construction of a
large generic regular expression.

## Established global contract

Use the shortcut map T and S={x>0:x=20 modulo27}. Monks et al.,
Theorem 6.4, places every divergent positive orbit and nontrivial
positive cycle in S. Strong induction within S closes the proof if
every nonbase S-member either is independently known to converge or
merges with a strictly smaller S-member.

An arbitrary smaller predecessor outside S does not close that
induction. It is usable only with an independently established
convergence result or a size-preserving transfer to the induction
domain. A different sufficient domain or rank is legitimate if all
new obligations and rank decreases are actually proved.

The complete universal certificate target remains unproved. Its
equivalence to Collatz is not, by itself, a reduction in difficulty.

## What the consolidated source tree establishes

| Component | Established result | Remaining obligation |
|---|---|---|
| Sufficient-set and residual report material | Exact global bridge, dyadic normalization, one-sixth and genuine two-arm families, unbounded inverse families, descending exit refinements and scoped length barriers | Coverage of every remaining source, with original target retained |
| Recursive constructor, PR #43 | Selected families at every ternary depth; fixed-source search collapses to one exact test; every source in exact annulus 17 fails the eligible EE-seeded constructor | Other certificates on that annulus; more eligible depth is not a new attempt |
| Annulus calibrations, PR #44 | Six actual returns at h=15,16,53 and six whole-progression extensions | Uniformity in h and treatment of every complementary refinement |
| Fixed-word compiler, PR #44 | Complete arithmetic for each supplied word pair, exact source intersections, original-size inequalities and normalized block coordinates | A successful word family for every remaining source |
| Endpoint and lattice report material | Uniform exclusions of specified growing families, source-window bounds, full-exposure interfaces and height diagnostics | Actual-source membership/charge bounds and the charge-to-small-pair implication |
| Current assessment | Precise priorities, derived guard/drift/tail criteria, modest exact bounded nonfindings | The merger-family existence and relative tail estimates remain open |

A complete system with finitely many convergent bases cannot use only
smaller direct ancestors. It would place infinite S in a finite union
of finite base orbits. Forward or genuine two-arm steps must occur,
unless an infinite base family is proved separately.

## Main residual target and improved source information

The current explicit stress class is

\[
v_3(x-20)=17,\qquad
\text{initial word }(111100)^h0000011,\qquad h\ge15.
\]

For every h it contains two nonempty CRT progressions. The prescribed
prefix stays above its original start through time 6h+7; this is a
finite-prefix statement, not nonconvergence.

With F(x)=(81x+65)/64 and G(z)=(9z+160)/128, the existing coordinates are

\[
x=(81\cdot64^h r-65)/17,\qquad
z_h=(3^{4h+6}r+2135)/2176,\qquad3\nmid r.
\]

Retain the full r guards from the
[generalized certificate note](research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md).
Residue guards repeat in h; ordinary size factors do not.

The new assessment derives the stronger source-preserving identities

\[
v_3(F^c(x)-F^c(20))=4c+17,\qquad
v_3(z_h-G(F^h(20)))=4h+19.
\]

These keep thirteen ternary digits discarded by the fixed affine
centers. Evaluations at 20 here are formal affine reference values,
not actual parity words of the integer 20.

For an inverse word J of total length d and odd count k, uniform S
guards follow from k<=4c+14 and J(F^c(20))=20 mod27. The exact target is

\[
y=\rho(x-20)+J(F^c(20)),\qquad
\rho=2^{d-6c}3^{4c-k}.
\]

For rho<1, check strict size at the least actual source of each
retained progression. A fixed early-clock certificate or exhaustive
partition would handle all longer stressed prefixes containing that
clock. The criterion is proved; a successful word or partition is not.

The bounded exact pilot checked c=1,...,5 through inverse length 30
with those uniform guard budgets. Its 9,973 terminal-S state records
contained no rho<1 record, so no intercept test was reached. Equality
records give the original reverse word and return x unchanged.
The coarse-center pilot likewise found no contraction. These results
do not exclude finer source partitions, larger clocks, longer words,
later meetings, or parameterized residual transitions.

The [probe and receipt](research_directions/strategy-assessment-2026-12-09/REVIEW.md)
record the complete finite scope. Do not expand these bounds without
a structural reason or treat these nonfindings as a universal barrier.

## Use the least-counterexample hypothesis

The report's canonical dyadic normalizer pi(z) is the smallest
S-member on the entire dyadic ray of z. For a least nonconvergent
x in S, the assessment derives

\[
\pi(x)=x,\quad v_2(x)<18,\quad
\pi(T^t x)\ge x,\quad \operatorname{oddpart}(T^t x)\ge x/2^{17}.
\]

The same condition holds for every actual merging ancestor coprime to 3.
Retain
this original-source-dependent guard and all previously certified
smaller mergers in the unresolved-state system.

A sound resolver needs complete initial coverage, exhaustive splits,
actual terminal certificates and a well-founded progress argument.
Finite parity realizability or a compatible 2-adic branch does not
supply a positive integer nonterminating orbit. Feature-only ordinal
ranks already covered by the report's obstruction are not new routes.

## Independent analytic target

For h=floor(b/3), N=2^(b-h), sample n_a=2^h a-1 with N<a<=2N,
and q=2b-h, let R_a count odd steps in the q-step tail from 3^h a-1.
Failure to descend below n_a by time 2b forces

\[
R_a-q/2\ge(2/\log_2 3-7/6)b-o(1)
=0.0951928404\ldots b-o(1).
\]

A sample-specific upper-tail estimate above any fixed smaller
positive linear threshold would prove the proposed relative descent
theorem. A sufficient stronger target is

\[
N^{-1}\sum_a e^{0.2(R_a-q/2)}\le C e^{0.01b},
\]

with C independent of b. It would give exponential failure decay.
The implication is proved; neither statistical estimate is proved.

The report already shows incompatible exponents for transferring an
all-time ambient growth estimate to this sample. Use a deadline-only,
survivor-specific or progression-specific estimate instead. Exact
weighted affine pushforwards after an earlier cut are a candidate
framework; their remaining free bits still end at time b.

## Preserved secondary and paused directions

A first actual Mersenne coefficient crossing with odd count at most
2^floor((10L-133)/143) already yields descent below N=2^L-1 for L>=14.
Any polynomial bound in L eventually fits. A crossing or smaller
merger on an explicit unbounded parameter set is a substantive next
pointwise target; its global closure remains separate.

Generic endpoint-lattice optimization remains paused. Four rows
already generate the full lattice at a fixed eligible anchor and
precision. Reopen with a theorem connecting actual excessive charge
to the required tiny odd pair, a sufficiently strong full-horizon
source carry bound, or a new source-forced compression theorem.
More rows or a different basis alone do not meet this condition.

## Report, review and next checkpoint

The PDF remains the **484-page PR #42 edition**. Its mathematical
sources, manifest, build receipt and PDF are unchanged. The reading
guide links all later work and this assessment separately. No new
PDF build, 484-page visual review, historical-suite replay or Lean
verification is claimed.

The current checkpoint uses three internal assistant assessment
lanes, lead synthesis, focused independent checks of the derived
criteria, and an independent integer-numerator reproduction of the
small center probes. It is not external peer review. See
[REVIEW.md](research_directions/strategy-assessment-2026-12-09/REVIEW.md).

The next main research task is a complete early-clock partition or an
explicit unbounded source-preserving transition on the annulus,
retaining its whole complement and original target. The analytic
parity-tail criterion is the parallel secondary task. Later report
integration should put the exact coverage failures next to the family
constructions, with their quantifiers and proof status preserved.

The previous complete continuation checkpoint is available at the
[consolidated baseline](https://github.com/vkuncak/collatz/blob/4bab7cae93b9d7c131695c373714846a388629e5/CONTINUATION.md).
Earlier archived instructions retain historical scope and do not
override the current branch policy.
