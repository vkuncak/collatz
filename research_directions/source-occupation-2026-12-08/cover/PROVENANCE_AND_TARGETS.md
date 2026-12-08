# Preserved targets from the preceding strategic discussion

Date: 8 December 2026. This component starts from merged baseline
`913aeaf033f797d4ae8affca5af1586c51fec18e`.

## Provenance and status

The preceding assistant research discussion, after the source-cover report
integration and before this continuation branch, proposed the normalized
cover budget, the example `H<=m/100, J<=m/250`, a reciprocal-occupation
target, and the short-restart witness below. They were chat-only deductions,
not new prescribed-source theorems. This note preserves those statements
with their proofs before this component uses them. The root agent
independently checked the example's rational arithmetic in that discussion.
That check is not external review or formal verification.

The exact cover optimization and its source limitations were already frozen
in [CANONICAL_CAP_COVERS.md](../../source-cover-continuation-2026-12-08/cover/CANONICAL_CAP_COVERS.md).
The occupation input was already frozen in
[OCCUPATION_SPAN_VARIATION.md](../../switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md).
No proof of an actual qualifying cover or of a contrary occupation upper
bound is attributed to the earlier discussion or to this note.

## Retained contract

Retain the complete source, original target, actual prefix, positivity,
source-congruence and terminal-oddness requirements for actual words,
all guards, feasibility conditions, critical total, and no-suffix central
band from the frozen interrupted-envelope theorem. In particular,

\[
r=4+2^{54}j,\quad L=2\cdot3^r+1,\quad N=2^L-1,
\quad z=(3^{L+2}+13)/128,
\]
\[
p=16,\quad t=S_p=51,\quad n=\lfloor17L/8\rfloor,
\quad m=n-p,\quad d=\lfloor3m/4\rfloor,\quad q=p+d,
\]
\[
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad\kappa=\log_2 3,\quad s=U_n,
\quad B_h=U_{p+h},\quad T_h=S_{p+h}.
\]

The original-target guard equivalence is used only in its established
range `r>=4`, `n<=3L-2`. A valid cap block `(a,b]` has positive even
length and satisfies, at every position,

\[
T_{a+h}\le B_a-1+\lceil3h/2\rceil\qquad(1\le h\le b-a).
\tag{1}
\]

For schedules ending by `d`, `K` is the number of capped positions, `J`
the number of blocks, and `G` counts nonempty complementary intervals in
all `m-1` nonterminal free positions. In particular the final unexposed
gap is counted. Both start parities and adjacent blocks are allowed.

## 1. One defect budget

Put `H_def=d-K`, the uncovered positions inside the exposed cut, and
`(w,c_b,c_g)=(108477,1530000,60000)`. The published sufficient score
inequality is equivalent to

\[
wH_{\rm def}+c_bJ+c_gG
\le wd-72682(m-1)-2950000.                              \tag{2}
\]

If `epsilon_m=3m/4-d`, the right side is

\[
\frac{34703}{4}m-2877318-108477\epsilon_m,
\qquad\epsilon_m\in\{0,1/4,1/2,3/4\}.                  \tag{3}
\]

This is only an algebraic rewriting of the frozen sufficient criterion.
It does not bound the defect for an actual word. Since `G<=J+1`, a
convenient sufficient condition is

\[
108477H_{\rm def}+1590000J
\le108477\lfloor3m/4\rfloor-72682(m-1)-3010000.          \tag{4}
\]

**Conditional benchmark.** An actual feasible prefix admitting a schedule
with `H_def<=m/100` and `J<=m/250` excludes every compatible critical-total
central-band completion whenever `m>=2453`.

**Proof.** Subtract the proposed upper bound on the left of (4) from its
right, and use `floor(3m/4)>=3m/4-3/4`. The difference is at least

\[
\frac{61549}{50}m-\frac{12074703}{4}.
\tag{5}
\]

Its first nonnegative integral threshold is `2453`; at that integer it
equals `91819/100>0`. Insert the resulting schedule in the frozen theorem.
The statement does not assert existence of the schedule. QED.

More generally, `H_def<=hm` and `J<=rho m` suffice eventually when
`108477h+1590000rho<34703/4`; constant offsets can be retained in (4).
One restart costs `10000/709` uncovered-position units, before the
additional gap cost `20000/36159`. Capacity and affordable restarts
therefore remain distinct requirements.

## 2. Reciprocal and shallow-occupation benchmarks

Write

\[
f_i=2^{-\{(L+i+2)\kappa\}},\quad
\delta_i=U_i-S_i,\quad\Gamma_i=2^{\delta_i+\{(L+i+2)\kappa\}},
\]
\[
H_d=\sum_{p<i\le q}f_i,\quad
H_{\rm tail}=\sum_{q<i<n}f_i,\quad
R_d=\sum_{p<i\le q}\Gamma_i^{-1}.
\]

Every feasible strict-loss failure satisfies

\[
R_d\ge H_d/3-2H_{\rm tail}/3-C,
\quad C=62/3-2/\Gamma-4/(3\Gamma_p)<59/3.                \tag{6}
\]

The frozen phase-uniform rotation bounds have
`alpha=7159/10000`, `beta=36341/50000`, and error `3/5` per interval.
Consequently the following new presentation of a sufficient target is
valid:

\[
\boxed{\quad
R_d\le\frac{34703}{600000}(m-1)-\frac{304}{15}
      =\frac{34703}{600000}m-\frac{4064901}{200000}.
\quad}                                                   \tag{7}
\]

**Proof.** With `h=m-1-d`,

\[
H_d/3-2H_{\rm tail}/3
\ge\alpha d/3-2\beta h/3-3/5
\ge(\alpha/4-\beta/6)(m-1)-3/5.
\]

Here `d>=3(m-1)/4`, `h<=(m-1)/4`, and
`alpha/4-beta/6=34703/600000`. Subtracting (7) leaves at least `59/3`,
strictly greater than `C`. Thus the strict-loss test holds and the
established transfer excludes the central band. QED.

A simpler sufficient benchmark is

\[
E_3:=\#\{p<i\le q:\delta_i\le3\}\le m/40,
\qquad m\ge24025.                                        \tag{8}
\]

Indeed the frozen necessary bound is
`E_3>(233093/9000000)m-21603677/1000000`. Its difference from `m/40`
is positive for `m>=24025` (equal to `77/562500` at `24025`). One may
replace `E_3` in the sufficient upper bound by the number of actual visits
to `[N,17N)`, because every selected shallow checkpoint is such a visit.
No upper bound in (7) or (8) is proved for the unbounded prescribed-source
class here.

## 3. A precise short-restart witness

Suppose a valid maximal cap block starts at `a`, has even length `ell`,
and can be tested against the next complete pair inside the cut. If it
fails that extension, then at some `h` in `{ell+1,ell+2}`,

\[
\delta_{p+a+h}
\le B_{a+h}-B_a-\lceil3h/2\rceil
\le\lceil h\kappa\rceil-\lceil3h/2\rceil.                 \tag{9}
\]

The first inequality follows from failure of (1) and integrality. The
second uses the elementary upper bound on a floor difference. If
`ell<=32`, then `h<=34`, and `3^34<2^54` gives
`kappa<3/2+3/34`. For even `h` the final bound is
`ceil(h(kappa-3/2))<=3`; for odd `h` it is
`ceil(h(kappa-3/2)-1/2)<=3`. Thus this failure has a slack-at-most-three
witness. The next-pair locations of distinct disjoint nonterminal blocks
are disjoint, so these short restarts can be charged to distinct shallow
visits.

This direction yields another necessary occupation condition when many
short restarts occur. It supplies no occupation upper bound. In
particular the already proved high occupation of a survivor cannot be
combined with (9) alone to obtain a contradiction. The delayed bounded
ramp in [DELAYED_BOUNDED_RAMP.md](DELAYED_BOUNDED_RAMP.md) gives a stronger
formal limitation on attempts to deduce an affordable cover from local
valuation bounds or a growing initial compatible prefix.
