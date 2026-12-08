# Integration review of the interrupted-envelope continuation

Date: 8 December 2026. Baseline:
`b0234f391236798f318f0de75df55c8f0448aee7`.

## Outcome

This continuation extends deterministic endpoint exclusion to arbitrary
initial cumulative envelopes and to interrupted or delayed capped
intervals. It also strengthens the necessary occupation profile and
coefficient sign-change count, and establishes a formal limitation of
scattered-slot counting. Every new positive result preserves the declared
source progression, original target, prefix, horizon, critical total,
central band, and all guards. No complete candidate cover or source
occupation upper bound has been proved.

The separate authors, independent reviewers, and integrator checked the
arguments described below. These are internal assistant reviews. Finite
checks do not replace uniform proofs; source hashes do not certify
mathematical correctness; no new Lean or external peer-review claim is
made.

## 1. Initial cumulative envelopes

The integrator rederived the coordinatewise maximum. The pointwise
minimum of the barrier and cumulative cap has positive successive
increments and joins the free upper suffix. Thus it is a feasible
maximizer, including the clipped case. In the closed domain
`0<=D<=Delta-1`, the alternating one/two cap increments lie below every
barrier; the first increment is `D+2`. Summing its exact contributions
gives `20 Lambda 2^D (1-rho)/3` in addition to the fixed boundary term.

At `D=0` the maximizing profile agrees with the earlier pair-family
maximum, but the admissible word class includes immediate exits. At
`D=Delta-1`, `2^D/Gamma_p<1/2` bounds the cost uniformly despite a
source-sized allowance. The normalized band threshold is strictly below
`89/3`; the rounded explicit threshold makes the rotation lower bound
at least that number. Strictness is retained at equality in the integer
threshold. The domain, cut cutoff, base-only calibrations, and formal
near-completion qualifications were checked separately.

The independent record is [ENVELOPE_REVIEW.md](review/ENVELOPE_REVIEW.md).

## 2. Interrupted and delayed envelopes

The root author and a separate reviewer rederived the local cap
`U_a-1+ceil(3h/2)`. It joins from any preceding sum at or below `U_a`,
even when that preceding sum is on the barrier. Inside an interval the
increments are positive; after it the free barrier or the next cap
joins positively. Thus every scheduled coordinate can be maximized at
once, including adjacent restarts. The argument does not assume that
the actual entry lies on its barrier.

The exact normalized contribution per interval is
`10 f_a(1-(8/9)^q)<10`. The rotation error charges the actual numbers
of controlled intervals and nonempty complementary gaps. This yields
the sufficient condition with costs `153J/5+6G/5+59`, and its two
convenient integer specializations. When the cut is partitioned into
adjacent even blocks, there is only one complementary gap. The integer
cut and restart estimates leave the exact positive margin
`(4103m-12508611)/200000` for `m>=3049`.

The twelve-position first block gives a strict new formal-coverage
witness at position thirteen, using `3^12>2^19`. Its scope is additional
coverage by the collection of families; it does not claim inclusion
for every fixed choice of lengths and schedules. For the asymptotic
extension, uniform rotation errors sum to `eta*m+M_eta*J`. The final
statement consequently fixes a sequence with `J/m->0`, or a specified
sublinear envelope for `J`, before asserting an eventual cutoff. It
does not assert a common cutoff for all unspecified little-o sequences.

The independent reviewer inspected the new driver and reran its 7,528
assertions. This rerun is recorded in
[INTERRUPTED_ENVELOPES_REVIEW.md](family/INTERRUPTED_ENVELOPES_REVIEW.md)
and its separate receipt; it is not additional disjoint finite evidence.

## 3. Four-level occupation and all-return variation

The integrator checked the occupation decomposition: slack zero through
three has weights `15,7,3,1`, equivalent to `8E_0+4E_1+2E_2+E_3`.
Bounding the exposed and remaining rotation intervals separately avoids
the old overlap loss. The strict upper bound on the normalized band
constant makes the necessary inequality strict, so the integer count
uses `floor(lower_bound)+1`, including an exactly integral lower bound.
The interval interpretation counts visits with multiplicity and uses
only the established original-target guard and offset estimate.

The affine return bound is uniform for all positive lengths. On an
expanding return its numerator is the positive integer `65D-41w`.
For contracting returns the stated exact rational comparisons check
lengths one through 61 explicitly, while the right side is negative
from length 62 onward. The two equality pairs
establish the precise affine-accounting optimality statement, without
claiming that an actual path realizes equality throughout.

Summing every return charges total span, including long returns. Each
constant-sign coefficient run has variation strictly below four, since
the endpoint logarithms stay in `(0,4)`. The floor rounding, empty and
one-visit cases, rational replacement of the logarithmic constant, and
new linear sign-change bound were checked. These are necessary conditions
for a survivor and sufficient exclusion gates given contrary upper
bounds; they do not provide those missing upper bounds.

The independent record is
[OCCUPATION_SPAN_REVIEW.md](review/OCCUPATION_SPAN_REVIEW.md).

## 4. Scattered slots and final-only caps

The independent reviewer authored the formal scattered-slot limitation;
the integrator checked its proof separately. At `S_i=U_i-1`, every free
nonterminal offset term is halved and the resulting real endpoint lies
inside the band once `m>=349`. Positivity of the band width alone is
insufficient for that upper comparison; the proof explicitly uses
`H>248`. Interior barrier increments form pairs of total three or four,
and `3^5<2^8` supplies enough disjoint switch slots to exceed the old
initial-block threshold.

The example is formal. Endpoint integrality and full prescribed-source
congruence are not asserted. It rules out only the relaxed
formal extension based on scattered counts. The separate frontloading
control likewise explains why every cumulative cap, rather than only
the last one, is a theorem hypothesis.

## 5. Verification and preservation

The current-round driver replays the four new finite suites, checks every
receipt binding, and records 56,877 assertions without double-counting
the interrupted-suite rerun. It checks relative links, absence of
credential markers in deliverables, and the bytes of the preceding
report's frozen research dependencies. Explicit archival relocations,
when present, change their locations without changing the required bytes.
Its manifest distinguishes historical frozen-source hash checks from
new finite execution. Repository reorganization has a separate audit.

The existing report checker verifies 724 frozen source hashes, including
280 cited paths, and 188 formal-artifact hashes in eleven historical
receipts. The recorded 464 Lean declarations are historical evidence;
no formal toolchain or historical research suite was replayed here.
At this research checkpoint the preceding 337-page report remains
unchanged; subsequent report integration has its own versioned build
and review record. All complete proofs, finite controls, review
limitations, and next steps are in the new component.
