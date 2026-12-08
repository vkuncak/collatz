# Review of the exact-depth coverage theorem and its limits

Date: 8 December 2026. Reviewer: arithmetic direction.
Disposition: **accepted with stated hypotheses**.

## Provenance and reviewed scope

I read the final canonical `global/EXACT_SOURCE_COVERAGE.md`, its
driver and receipt, the arithmetic theorem on which it depends, and
the component README, provenance and next-task notes. The global
driver's five input bindings are verified without replaying its
251 primary assertions. The present mathematical checkpoint has no
canonical TeX fragment; no ignored draft fragment is included in this
review binding.

I participated in the earlier discussion checking the collapse algebra.
That shared discussion is not counted as a new independent authored
result or as additional verification evidence. This record reports a
subsequent reading of the final inputs and a separately implemented
exact-control suite. Its count is recorded in `global_controls.json`,
separately from the author's controls and the co-developer reconstruction
of the recursive candidate. No external peer review or formal replay
is implied.

## Proof findings

**The base valuation bound has no missing membership premise.** At
`r=r_0(N)`, the complete inverse affine map has slope below one and
negative offset, so its rational value at 20 is below 20. If
`e_N>=r-2`, the base input instead supplies an actual positive
integral run with final value at least 23. This contradiction uses
no assumption that this final value belongs to S. It proves
`e_N<=r_0(N)-3`, which is the strict inequality needed for the
later valuation subtraction.

**An accepted neighborhood label specifies an exact source depth.**
The unit condition in the accepted family makes
`v_3(H_N)=r-2>v_3(U_N)`. Hence the nonzero difference
`H_N-U_N=2^D_N s` has valuation `e_N`, yielding
`v_3(x-20)=N+e_N`. This also excludes the base input `x=20`
from every accepted class. It would be incorrect to replace this
exact depth by the neighborhood label N.

**The deepest-prefix collapse preserves both eligibility and the full
word.** When `e_N>0`, the update is `U_(N+1)=2U_N/3` and only
O is appended. For `d=e_N`, this gives
`P_M=P_N O^d`, `H_M=(2/3)^d H_N`, and `D_M=D_N+d`, where
`M=N+d`. The forced run loses exactly d, its unit gains `2^d`,
and the membership condition is unchanged. The base bound ensures
the remaining run is still at least three; the affine budget shifts
by d as well. In fact `r_0(M)=r_0(N)-d` on this block. Thus all
passing labels give the identical inverse word and target, and the
single test at `M=v_3(x-20)` is equivalent to the complete union
over admissible N and eligible r.

The final scope paragraph also rules out rescuing an eligible word by
trying it outside its declared source neighborhood. If `N>M`, then
the two terms in the numerator of
`P_N(x)+1=[3^N U_N+2^D_N(x-20)]/3^(N-3)` have different valuations,
so its valuation is `M-N+3<3`. An actual appended run of `r>=3`
ending in S would instead require valuation `r+1>=4`. Thus actual
same-set eligible words themselves force `N<=M`; this is not merely
a restriction chosen by the source-class parameterization.

This is the union over **all stated eligible runs**, not the subfamily
that fixes the convenient canonical run. The source 1154 is a useful
control: it passes at `(N,r)=(3,4)` and `(4,3)`, whereas the canonical
choice at N=4 is 27. Also, the stated sufficient budget is not an
exclusion theorem for shorter runs. A separate control below verifies
an actual smaller ancestor from the same prefix at N=13 and r=113,
one below its stated budget 114; that source correctly fails the
global note's specified constructor. This does not change its theorem
or claim a new general coverage result.

**The skipped exact depth is uniform in the prescribed binary word.**
The displayed recurrence gives
`U_17=50648833853554746743572187667=3 mod9`. Thus every source
with exact depth 17 has a unit `H_17` and forced run two, below
the minimum three. The deepest-prefix theorem excludes every
eligible earlier label too. The exact-depth condition is two classes
modulo `3^18`; CRT intersects each with any one finite actual parity
cylinder. The common prefix `(111100)^h0000011` therefore survives
as two progressions. The old no-descent statement remains restricted
to `h>=15` and the finite horizon `6h+7`.

**The finite-base obstruction has the stated direct-ancestor scope.**
If finitely many individually convergent members of S are the only
exceptions to a smaller direct-ancestor rule, strong induction places
every member of S in the union of those base forward orbit sets.
Those sets are finite because each base converges to the 1,2 cycle;
their union cannot contain infinite S. The argument allows arbitrary
or adaptive inverse-word lengths. It does not apply to general
two-arm mergers, forward descents, or infinitely many separately
handled bases. The exact two-arm control `128 -> 8 <- 20` below
illustrates why that distinction matters.

No mathematical correction was required. The synthesis files retain
the same constructor, exact remaining class, source comparison and
noncoverage qualifications. They explicitly identify the current
484-page report as the previous edition, rather than asserting that
it already contains the new mathematics.

## Focus of the separate exact controls

The controls derive selected source classes from the reversed forward
word's affine numerator and target residue, rather than calling the
author's source-class routine. They check the three-step overlap block
at depths 32 through 35, a valid depth-17 family whose sources actually
have depth 18, the canonical-run distinction, two different reasons
for rejection at a deepest prefix, and both unit branches of the
surviving depth-17 CRT class. Complete-word parity checks retain the
actual trajectories. Additional rational-prefix controls cover the
boundary between an actual larger prefix and failure of its appended
odd run outside the source neighborhood. The finite-base controls verify its positive
base example and a genuine two-arm merger outside that base's orbit.

These are focused finite checks of the final statements and their
boundaries. The universal collapse, the skipped annulus and the
finite-base impossibility are established by the ordinary arguments,
not by an exhaustive search in this review.
