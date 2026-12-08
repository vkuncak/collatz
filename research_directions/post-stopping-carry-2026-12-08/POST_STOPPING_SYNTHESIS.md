# What the new post-stopping bounds do and do not imply

Date: 8 December 2026. Parent main:
`4a8096f4d986e6d04879616b3adec24a1005d384`.

This synthesis connects the component's three ordinary proofs. It uses
the exact contract in the [preceding upper-bound component](../source-carry-upper-bound-2026-12-08/README.md):
`r=4+2^54 j`, `L=2*3^r+1`, `N=2^L-1`, the prescribed source
`z=(3^(L+2)+13)/128`, `p=16`, `S_p=51`, and the retained horizon
`n=floor(17L/8)`. Put `m=n-p`, `d=floor(3m/4)`, and `q=p+d`.
The clock, complete terminal-odd source congruence, and original target
are unchanged. Full critical-total and endpoint-band hypotheses are
added only when an endpoint conclusion needs them.

## 1. The accumulated quantity still has the same target

With the original coefficient and carry,

\[
\Gamma_i=\frac{3^{L+i+2}}{2^{L+7+S_i}},\qquad
e_{i+1}-e_i=\frac1{3\Gamma_i},\qquad
\Delta e=e_{q+1}-e_{p+1}.
\]

Every retained feasible loss failure requires

\[
\Delta e>\frac{34703m-12194703}{1800000}.
\]

Thus `Delta e<=m/60` would contradict it for `m>=2593`. The earlier
initial and adaptive estimates establish only a small first part of
this sum. A later checkpoint is not a license to reset `Gamma` or `e`.

The [renewal proof](renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md) partitions
the same sum into static-budget blocks and bounds each block at its
original scale. The entry at a new block is determined by its exact
crossing overshoot. On the retained horizon, the old scalar Yu envelope
is automatically satisfied by every guarded continuation after the
first stop. Repeating that scalar estimate cannot distinguish such
continuations; this does not rule out a stronger joint arithmetic use
of the source.

## 2. A concrete sufficient bound on short renewals

Partition the visits `p,...,q` by the renewal construction, including
its final truncated block. Let `B_4` be the number of blocks with at
most four visits. The proved original-scale ledger gives

\[
\Delta e\le\lambda(d+1)
 +\left(\frac13-\lambda\right)B_4
 -\frac1{3\Gamma_p},\qquad
\lambda=\frac{211}{19440}.
\]

Consequently the prescribed-source estimate

\[
\boxed{B_4\le m/40}
\]

would suffice. In fact the weaker bound obtained by discarding the
last negative term is at most

\[
\frac m{60}-\frac{361m-8440}{777600}<\frac m{60}
\qquad(m\ge24).
\]

The retained contract has `m>=64`. This certificate allows arbitrarily
many longer blocks within the horizon; it singles out the expensive
short renewals. **The required source bound on `B_4` is not proved.**
It is an explicit next quantitative obligation, not an estimate inferred
from the small first block. The same certificate holds for the smaller
count of blocks with `ell<=3` and `u+ell<=4`, where `ell+1` is the
block length and `u` its terminal undershoot. Short blocks with larger
undershoot are already cheap in the weighted ledger.

## 3. Source refinement extends a small carry budget conditionally

The [precision proof](precision/POST_STOPPING_PRECISION.md) resolves the
first stop by reading additional bits of the same source. It gives a
sharp bound on the carry that any successful refinement can add and an
exact certificate for the remaining overshoot branch.

In particular, with the already proved integer window `J=J_r`, a
growing extra precision budget

\[
R=\lfloor31J/53\rfloor+1
\]

preserves the same exponentially small total bound `2^(-J)` up to
the enlarged stop. Every newly completed checkpoint has the original
guard. At the first nonbase parameter, `R=151815572409111` bits.
This is a precision allowance, **not** a proved number of new odd steps.
There is at least one new completed checkpoint exactly when the first
crossing overshoot is at most `R`; otherwise that one valuation absorbs
the extra budget.

The finite credit algorithm in the proof iterates the same sharp
refinement inequality. Each successful stage retains a stated total
carry bound and all newly certified guards. It can halt at an unresolved
overshoot. Its base-source example is a consistency check on an already
known trajectory, not a new nonbase descent or a uniform success proof.

## 4. A formal obstruction is now excluded from the actual source

Write `U_i=floor((L+i+2)log2(3))-L-7` and `delta_i=U_i-S_i`.
The [residence proof](arithmetic/CONSTANT_SLACK_RESIDENCE.md) shows that
on a guarded actual prefix through `b<=n`, any interval `a,...,b`
with constant integer slack `c>=0` has length

\[
H=b-a+1\le2k_c+1,\qquad
k_c=\left\lceil\frac{12(L+c)}{19}\right\rceil.
\]

The reason is arithmetic, not a statistical model. Constant slack fixes
the valuation word to the barrier's mechanical increments. There are
at most `k_c+1` factors of length `k_c`. Two equal past factors force
the difference of their odd endpoint states to be divisible by
`2*3^k_c`. At this length that exceeds the diameter of the relevant
state strip. Equal endpoints would contradict the inherited actual
distinctness theorem. The pigeonhole count therefore bounds the number
of possible endpoints. The proof also gives a carry upper bound and a
shared factor budget for multiple intervals.

The earlier delayed-ramp construction has, conservatively, a slack-one
tail of length

\[
H>\frac{35L}{24}-18.
\]

The residence theorem would require

\[
H\le2k_1+1<\frac{24(L+1)}{19}+3.
\]

These inequalities are incompatible once `89L>10152`, in particular
throughout the construction's range `L>=3500`. Hence no complete
actual guarded source word can equal that full delayed ramp. This is
a new exclusion of a specified formal candidate family. The formal
construction itself remains correct, including its preservation of
any protected actual prefix; its later actualness was never asserted.

## 5. The remaining task

An actual survivor may change slack often, so excluding one long
constant-slack tail does not bound the sum over every possible word.
The residence bound is also too large by itself to imply `m/60`.
Likewise, finite source refinements can fail to advance, and the
original-scale renewal ledger still needs an upper bound on its
expensive blocks.

The next task is a prescribed-source restriction on **changing-slack
short renewals**, or a pointwise source theorem that forces enough
successful low-carry refinements. The explicit `B_4<=m/40` target and
the exact overshoot-cylinder obligation make those alternatives
reviewable. The adjacent-cofactor coverage criterion from the preceding
round remains another unproved route.

The full central-band exclusion, other bands and lower totals, safe-budget
coefficient crossing, and universal reduction coverage remain separate
open obligations. None is inferred from the new family exclusion.
