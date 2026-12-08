# An incoming-state refinement of the inherited future carry minimum

Date: 8 December 2026. This compact note uses the exact source, target,
normalization, full survivor contract and original cut `q` defined in
`FULL_EXPOSURE_BUDGET.md`. Its main purpose is to preserve a proved
state-dependent boundary term separately from the stronger full-exposure
budget. It does not prove a source charge bound.

## 1. The inherited backward corridor

Let `t=n-q`, `M=U_n-S_q`, and

\[
H_{\rm tail}=\sum_{i=q+1}^{n-1}f_i,\qquad
L_q=\frac{2/3-(2/3)^t}{\Gamma_q}.
\]

The exact formal future extrema of
`research_directions/entry-cutoff-envelope-2026-12-08/arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md`
give

\[
L_q\le e_n-e_{q+1}\le H_{\rm tail}/3.
\tag{1}
\]

They are inherited extrema for positive formal completions with total
`M` and the future barriers, not new actual-source restrictions.
Writing

\[
b_-=(H-62)/9+2/(3\Gamma)+7/(9\Gamma_p),\quad
b_+=(2H-124)/9+1/(3\Gamma)+5/(9\Gamma_p),
\]

the full central band is `b_-<=e_n-e_p<=b_+`. Thus, with
`Delta=e_(q+1)-e_(p+1)`, its necessary backward corridor is

\[
b_--H_{\rm tail}/3-1/(3\Gamma_p)
\le\Delta\le
b_+-L_q-1/(3\Gamma_p).
\tag{2}
\]

The lower side is precisely the inherited strict-loss necessary
inequality after rearrangement. Equation (2) is an attribution and
accounting identity, not a new carry exclusion.

## 2. The exact incoming integer supplies one extra term

For the actual odd incoming checkpoint, put

\[
h=v_2(y_q+1)
=v_2\bigl(3^{L+q+2}+C_q+2^{S_q+7}\bigr)-(S_q+7).
\tag{3}
\]

The full incoming cofactor `C_q` is retained in (3).

### Lemma. Forced one-run correction

If `h<t`, then

\[
e_n-e_{q+1}\ge L_q+\Pi_h,\qquad
\Pi_h=\frac{(2/3)^h-(2/3)^t}{\Gamma_q}>0.
\tag{4}
\]

If `h=t`, the same statement holds with `Pi_h=0`; no positive
correction is asserted at that boundary. For the full critical contract
`M>t`, the alternative `h>t` is impossible.

**Proof.** If `v_2(y+1)>=2`, then `y=3 mod4`, the next valuation is
one, and for `y'=(3y+1)/2` one has
`v_2(y'+1)=v_2(y+1)-1`. If `v_2(y+1)=1`, then `y=1 mod4` and the
next valuation is at least two. Therefore the next `h-1` valuations
are exactly one and the `h`th is at least two.

For a transparent nonoverlapping accounting, set

\[
u_i=\Gamma_i^{-1},\qquad
J_i=u_i-\tfrac23u_{i-1}
=\frac{2^{a_i}-2}{3\Gamma_{i-1}}\ge0.
\]

Iterating this affine recurrence and summing the geometric series gives
the exact identity

\[
e_n-e_{q+1}=L_q+
\sum_{i=q+1}^{n-1}J_i\bigl(1-(2/3)^{n-i}\bigr).
\tag{5}
\]

If `h<t`, the first non-one valuation contributes
`J_(q+h)>=(2/3)^h/Gamma_q`; its single summand in (5) is at least
`Pi_h`. All other summands are nonnegative, proving (4).
If `h=t`, the first `t-1` internal valuations are one, so (1)'s lower
value is attained; the final valuation affects the endpoint but does
not appear in this carry sum.

If `h>t`, all `t` future valuations are one, giving `M=t`. In the
retained critical survivor case,
`M>=U_n-U_q>=floor(t kappa)>t`, since `t>=16` and `kappa>3/2`.
This excludes `h>t`. QED.

At the boundary `h=t`, let `v=(y_q+1)/2^t`, which is odd. Exact full
actualness still requires

\[
Y=\frac{3^t v-1}{2^{M-t}}\quad\hbox{odd},\qquad
v_2(3^t v-1)=M-t.
\tag{6}
\]

This is a specialization of the complete terminal-odd source condition,
not a new implication from real endpoint feasibility. It prevents
silently replacing the actual final valuation by a free formal one.

Combining (4) with (2) subtracts `Pi_h` from the upper side of the
backward corridor. A single correction is bounded by
`Pi_h<2/(3 Gamma_q)<2/3` under the guard. It therefore changes a
boundary term, not the asymptotic linear charge allowance.

Equation (5) also identifies a useful further requirement. At distinct
future indices with `a_i>=2` and `delta_(i-1)<=D`, one has
`J_i>1/(3*2^D)`. Their distinct summands in (5) can be added without
double counting. An actual-source theorem forcing sufficiently many
such shallow departures could give a linear improvement. No such
occupation theorem is proved here, and overlapping restarted minima
must not be added as if they were disjoint increments.
