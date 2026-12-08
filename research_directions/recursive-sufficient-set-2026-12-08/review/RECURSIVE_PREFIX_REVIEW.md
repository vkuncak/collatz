# Review of the all-depth recursive inverse-prefix proof

Date: 8 December 2026.

Status: **accepted with the stated hypotheses**.

Reviewed inputs: the complete final-path proof
`../arithmetic/RECURSIVE_PREFIX_FAMILIES.md`, its driver and canonical
validation receipt. The earlier recorded candidate
`research_directions/sufficient-set-residuals-2026-12-08/FOLLOWUP_NOTE.md`
and the inherited inverse and repeated-return lemmas were also read and
bound. This final review extends the preliminary candidate audit to the
actual new full proof, including its stronger source-parameter induction
and common-remainder specialization. The dynamics direction proposed the initial recursion;
the arithmetic direction supplied the linear size budget. This is a
separate mathematical reconstruction and exact-control audit, not review
by an unrelated author or external peer review. Its controls are therefore
reported as **co-developer reconstruction controls**, separately from
the author's primary controls and the other direction's author-independent
coverage review.

## 1. Prefix guards and the actual incoming source

All three residue cases are correct. If `Z=26 mod27`, its residue
modulo 81 is 26, 53 or 80; applying `O` gives respectively 17, 8 or
26 modulo 27. Multiplication by `2^12`, `2^6` or `1` returns the
endpoint to 26 modulo 27. The odd inverse input is two modulo three
and at least 26, so it is integral and positive. All intermediate
doublings are positive actual inverse steps as well.

Beginning with `EE` at 20 gives 80. After `k=N-3` recursive blocks,
the prefix has exactly `k` odd inversions and `D<=2+13k` steps.
The coefficient of its input is `2^D/3^k` and its subtracted integer
numerator constant `C` is nonnegative. Its positive base value is
`Z=27U-1`, with `U>=1`. Therefore

\[
P_N(20+3^N s)=Z+27\,2^D s=27(U+2^D s)-1
\]

for every integer `s>=0`. This is a whole source-progression identity.
The full proof now establishes every intermediate guard directly:
after stage `i` the added source term is
`2^(D_i)3^(N-i)s`, preserving the next odd inverse's residue modulo
three. This term stays integral and nonnegative through all `k` stages.
The inherited final-integrality lemma provides a consistent second
justification. No independent itinerary is assigned to a fixed source.

## 2. Final run, same-set membership and strict size

If `U+2^D s=3^(r-2)w` with `w>0`, the next `j` odd inverse states
are exactly `2^j 3^(r+1-j)w-1`, for `0<=j<=r`. These states are
positive integers and the next odd division is permitted at every
nonterminal state. At `j=r`, membership in `S` is exactly the unit
test `2^r w=7 mod9`.

The full numerator constant is correctly recorded as

\[
K=2^r C+3^k(3^r-2^r)>0.
\]

It is strictly positive for every `r>=1`, even when `C=0`. Thus the
affine map is `y=(2^(D+r)x-K)/3^(k+r)`, and the positive offset
cannot be discarded or given the wrong sign.

The sufficient requirement `r>=max(3,2D-3k)` implies
`2(D+r)<=3(k+r)`. Since `k+r>0`,

\[
2^{2(D+r)}\le8^{k+r}<9^{k+r}
\]

proves a strictly contracting slope. Together with the actual run
states and unit condition, it proves `0<y<x`, same-set membership,
and the exact forward orientation `T^(D+r)(y)=x`.

The uniform choice `r=4+23k` meets this requirement. It gives
`D+r<=6+36k` and exactly `k+r=4+24k` odd inversions. These
bounds apply to the selected source progressions. If the certificate
is instead expressed backward from `F^h(x)`, the canonical undoing
adds `6h` inverse steps; it is not an extra size gain and is not
included in the direct length bound.

The size premise cannot simply be omitted. At `N=3`, the prefix is
`EE`, and the ineligible choice `r=3` has the actual source class
`s=21 mod27`. It gives `x=587` and `y=695`, both in `S`, with
the complete actual inverse word `EEOOO`, but `y>x`. This checks
the distinction between guards, membership and contraction. The
sufficient budget is not asserted to be a necessary optimal threshold.

## 3. Exact source class, CRT and scope

The parameter class modulo `3^r` is correct. It fixes a unit
normalized residue and exact valuation `v_3(U+2^D s)=r-2`.
It contains infinitely many nonnegative `s`; since `U>=1`, the
integer `w` is positive on that entire progression. The source step
is `3^(N+r)` and the smaller-source step is `27*2^(D+r)`.

The repeated-word constraint is correctly rewritten as
`s=-405(17*3^N)^(-1) mod64^h`. Its modulus is coprime to `3^r`,
so the intersection is one nonempty positive source progression
modulo `3^(N+r)64^h`. This proves actual initial repetitions at
every prescribed `h`; it does not assert that `h` is their maximal
initial repetition count. The `N=3,r=4` calibration gives exactly
the known inverse-`F` family.

Here `N` specifies the neighborhood `x=20 mod3^N`, not necessarily
the exact valuation of `x-20`. Classes from different values of
`N` need not be disjoint. For example, `N=3,r=4` and the eligible
choice `N=4,r=3` both recover the same inverse-`F` progression.
The disjointness obtained by varying `r` is a fixed-`N` assertion.
No total density may be obtained by summing indiscriminately across
`N`. The recorded candidate makes no such inference.

The proof does not claim that every source satisfies the final
valuation and unit tests, that the union covers `S`, or that every
exit is reduced. Those are still separate obligations.

## 4. Arbitrary finite binary words and the old common remainder

The new full proof's stronger binary interface is valid. A fixed finite
parity word has one binary source cylinder. Integrality of its affine
endpoint first fixes the first parity, and induction fixes all later
parities. Its binary modulus is coprime to the complete ternary source
class. CRT therefore intersects every selected inverse family with
every such finite word in one nonempty progression. This varies the
source; it does not prescribe different trajectories at the same source.

In particular, `N>=13` and the word `(111100)^h0000011` give
selected sources in the prior common remainder and exactly `h` initial
expanding returns. The direct smaller ancestor remains actual on this
whole refinement. For `h>=15`, the proof of no descent on the specified
forward prefix is correct: `3^60>2^95` gives `F^h(x)>32x`, the five
halvings stay above `x`, and the following two odd steps increase.
Each previous expanding block likewise stays above its own start.

The two assertions coexist without conflict. The direct merger is at
the original input, before the prior post-exit arm-length theorem's
meeting-point range. Expressing the meeting at `F^h(x)` adds `6h`
steps to the smaller-source arm. For fixed `N,r`, the direct inverse
word is independent of `h`, but CRT selects a different subprogression
as `h` changes. No whole common-remainder coverage follows.

The exact fixed-`N` leftover test also checks. Of the three parameter
classes modulo three, exactly two make `U+2^D s` a unit. They give
valuation zero and fail every eligible run because `r_0(N)>=3`.
This excludes them from the single prefix's proved family; the proof
does not extend that exclusion to other prefixes or merger rules.

## 5. Controls and outcome

The separate driver reconstructs each complete certificate from its
reversed forward word. It computes the source congruence from the
forward affine equality, verifies whole source/target progressions
coefficientwise, and intersects source coordinates directly with the
binary repeated-return cylinder. It checks all three transition
cases, selected depths including `N=3,4,5,12,13,20`, both the
recorded local budget and the uniform budget, exact length bounds,
the inverse-`F` calibration, overlap across `N`, and the too-short-run
negative control.

It additionally derives binary cylinders by direct bit lifting,
checks arbitrary finite binary refinements, and verifies whole
common-remainder progressions with both a smaller ancestor and the
stated finite no-descent prefix. These tests do not import the author's
driver. The authored canonical receipt records 353 primary controls;
its five bindings were checked without replaying that suite.

The co-developer reconstruction count is recorded in
`recursive_prefix_controls.json`, separately from the author's 353
controls and any author-independent review count. The review receipt
binds the actual new proof, driver and canonical receipt, the frozen
candidate and inherited lemmas, and these review artifacts. No broad
historical rerun, current-report inclusion, formal proof replay or
completed universal proof is claimed. No mathematical correction to
the full proof was required. The exact-depth and cross-depth overlap
qualifications requested at the candidate stage are included in the
authored proof.
