# Aggregate loss as a quantitative occupation requirement

## Status and dependencies

This note advances the aggregate-loss decision in
`research_report/sections/critical_reassessment.tex`,
`reassess:contract`. It proves an explicit sufficient slack-occupation
condition for the predeclared cut, and a necessary near-target occupation
condition for any actual survivor in the declared central band. It does
**not** prove that the prescribed sources satisfy the sufficient condition,
or that their near-target occupation violates the necessary condition.
No uniform coefficient crossing or residual descent is asserted.

The source snapshot is main commit
`abc7ae7` (the merged 8 December report reassessment). Definitions and
existing inputs are:

- `research_directions/residual-carry-reconciliation/SOURCE_CONDITIONED_EXTREMA.md`:
  attained no-suffix extrema and the rotation-breakpoint method;
- `research_directions/residual-prefix-suffix/PREFIX_SUFFIX_BRIDGES.md`:
  the sharp maximum after a fixed actual prefix and the depth-nine band;
- `research_directions/interior-block-phase-defects/INTERIOR_BLOCKS.md`:
  the certified parameter progression and its sixteen-step prefix;
- `research_directions/residual-carry-lifting/BEATTY_CARRY_PRUNING.md`:
  equivalence of the original-target guards and the coefficient barriers
  in the stated horizon.

The attached exact rational verifier certifies a finite set of premises in
the uniform rotation argument below. It does not sample residual orbits to
infer a uniform conclusion. No Lean replay or external review is claimed.

## 1. Keep the declared source and no-suffix test fixed

Throughout,

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,
\quad N=2^L-1,\\
z=\frac{3^{L+2}+13}{2^7},\quad
T_0=L+7,\quad \kappa=\log_2 3,\\
U_i=\lfloor(L+i+2)\kappa\rfloor-T_0,\qquad
\Gamma_i=\frac{3^{L+i+2}}{2^{T_0+S_i}}.
\end{gathered}
\]

The certified normalization exponent is `b=1`. The actual retained prefix
has `p=16`, `t=S_p=51`, endpoint `x=y_p`, and

\[
\Gamma_p\ge 3^{181}/2^{221}>24.
\]

Set

\[
\begin{gathered}
n=\lfloor17L/8\rfloor,\quad s=U_n,\quad m=n-p,
\quad d=\lfloor3m/4\rfloor,\quad q=p+d,\\
u=s-t,\quad\Lambda=3^m/2^u,\quad
\Gamma=\frac{3^{L+n+2}}{2^{T_0+s}}\in(1,2),
\quad \Lambda/\Gamma=1/\Gamma_p.
\end{gathered}
\]

The prefix through `q` must be actual from this `z`. On the feasible
branch retain every barrier `S_i<=U_i` through `q`, the original target,
and `Gamma_0>1`. Then

\[
\delta_i=U_i-S_i\ge0,\quad
\theta_i=\{(L+i+2)\kappa\},\quad f_i=2^{-\theta_i}
\quad(p<i\le q).
\]

The full no-suffix formal completion class at `(n,s)` is nonempty whenever
these barriers hold: the remaining upper profile `S_i=U_i` for `i>q`
has positive increments, joins the fixed prefix, and ends at `s=U_n`.
Thus, for this critical total and a complete actual prefix, infeasibility
comes from a failed original barrier, not an additional hidden suffix test.

Write

\[
H_d=\sum_{i=p+1}^{q}f_i,\qquad
H_{m-1}=\sum_{i=p+1}^{n-1}f_i,\qquad
R_d=\sum_{i=p+1}^{q}f_i2^{-\delta_i}.
\]

The sharp no-suffix maximum offset is

\[
A=\Lambda/3+(\Gamma/3)H_{m-1}.
\]

With the unchanged depth parameter `k=9`, put

\[
a=1+\Lambda,\quad c=62\Gamma/3,\quad W=A-c-a>0.
\]

Only the original feasible central band is under discussion:

\[
a+W/3\le Y-\Lambda x\le a+2W/3,
\]

with `Y` a positive odd endpoint at least `N`, not divisible by three,
and the stated feasibility hypotheses retained. The parameter `k`
defines this band; **no suffix is fixed in the loss calculation**.

## 2. Exact normalization of the requested loss

The existing sharp-upper loss identity gives

\[
\mathcal L_{p,q}=\frac\Gamma3(H_d-R_d).
\]

Define

\[
T=\frac{3}{\Gamma}\left(c+\frac{2W}{3}\right)
 =\frac23H_{m-1}+\frac{62}{3}
    -\frac2\Gamma-\frac4{3\Gamma_p}.                 \tag{1}
\]

Consequently the contract holds exactly when

\[
H_d-R_d>T.                                           \tag{2}
\]

This identity is an accounting reduction, not a new source restriction.
The remaining work in this note supplies proved quantitative consequences.
The bounds `1<Gamma<2` and `Gamma_p>24` give

\[
\frac23H_{m-1}+\frac{335}{18}
 <T<\frac23H_{m-1}+\frac{59}{3}.                      \tag{3}
\]

If an actual critical-total survivor ends at a `Y` in the declared band,
its endpoint is at most the sharp maximum after exposing its prefix.
Thus

\[
\mathcal L_{p,q}\le(\Lambda x+A)-Y
 \le c+2W/3,
\]

so it necessarily fails the strict loss test (2). This is the endpoint
transfer used below; it applies to the entire no-suffix completion class.

## 3. A uniform 53-term rotation calibration

Let `f(v)=2^{-{v}}`. For every real `v` and integer `h>=0`,

\[
\boxed{\quad
\alpha h-\frac35\le
 \sum_{i=0}^{h-1}f(v+i\kappa)
 \le\beta h+\frac35,\qquad
\alpha=\frac{7159}{10000},\quad
\beta=\frac{36341}{50000}.
\quad}                                                    \tag{4}
\]

**Proof.** For a fixed positive length `h`, all discontinuities as the
phase varies modulo one are the distinct points
`v={-t*kappa}`, `0<=t<h`. Distinctness follows from irrationality of
`log_2(3)`, since a rational value would imply equality of positive
powers of two and three. Between these points the sum decreases
exponentially. At each discontinuity one summand jumps upward by `1/2`.
Therefore, with

\[
W_{h,t}=\sum_{i=0}^{h-1}f((i-t)\kappa),
\]

its supremum is `max_t W_(h,t)` and its infimum is
`min_t W_(h,t)-1/2`. These are explicit rational numbers: for `e>0`,

\[
f(e\kappa)=\frac{2^{\lfloor\log_2(3^e)\rfloor}}{3^e},
\qquad
f(-e\kappa)=\frac{3^e}{2^{\lceil\log_2(3^e)\rceil}},
\quad f(0)=1.                                          \tag{5}
\]

The integer powers in (5) determine the floors and ceilings exactly.
For length 53 the extrema are

\[
\begin{aligned}
\ell_{53}
 &=\frac{490305847099575626139472877}
         {12922163778453346597864482},\\
u_{53}
 &=\frac{372554980464678748028054885}
         {9671406556917033397649408}.
\end{aligned}
\]

Their attaining breakpoint indices before the left-limit subtraction
are respectively `t=0` and `t=52`. Exact comparison gives
`ell_53>53*alpha` and `u_53<53*beta`. For remainder lengths
`0<=h<53`, define `ell_0=u_0=0`. The finite exact comparisons give

\[
\begin{aligned}
\max_{0\le h<53}(\alpha h-\ell_h)
 &=\frac{2166454034603}{3822059520000}<\frac35
 &&(h=21),\\
\max_{0\le h<53}(u_h-\beta h)
 &=\frac{442602841669}{765275040000}<\frac35
 &&(h=20).
\end{aligned}
\]

These finite rational premises are fully specified by (5);
`verify_rotation.py` recomputes every breakpoint, verifies the displayed
values, and checks all comparisons. Now split an arbitrary length into
consecutive blocks of 53 and one remainder. Apply the phase-independent
53-term bounds to each full block and the corresponding remainder bound
to the last block. This proves (4) for every length and every real phase.
The uniform conclusion comes from this decomposition, not from sampling
phases or trajectories. QED.

The 53-term calibration is sufficiently sharp for this decision because

\[
\frac23\alpha-\frac{21}{32}\beta
   =\frac{1397}{4800000}>0,\qquad
\frac{45}{64}\alpha-\frac23\beta
   =\frac{180677}{9600000}>0.                          \tag{6}
\]

The earlier twelve-term bounds do not have both positive differences.

## 4. A new quantitative occupation condition

Let

\[
E=\#\{i:p<i\le q,\ \delta_i\le3\}.
\]

All other cut coordinates have `delta_i>=4`. Since `0<f_i<1`,

\[
H_d-R_d
 =\sum_{i=p+1}^{q}f_i(1-2^{-\delta_i})
 \ge\frac{15}{16}(H_d-E).                             \tag{7}
\]

Here the shallow coordinates contribute nonnegative loss; on the others
the factor is at least `15/16`. A sharper exact version replaces `E`
by their weighted mass `sum_(delta_i<=3) f_i`.

### Theorem: explicit sufficient loss and necessary occupation

Retain every hypothesis in section 1 and suppose the actual prefix remains
feasible through `q`. A sufficient condition for the contract is

\[
\boxed{\quad
E<\frac{180677}{9000000}m
      -\frac{66073559}{3000000}.
\quad}                                                   \tag{8}
\]

Conversely, failure of the strict loss test while feasible forces

\[
E\ge\frac{180677}{9000000}m
      -\frac{66073559}{3000000}
 =0.02007522\ldots\,m-22.02451\ldots.                    \tag{9}
\]

In particular (9) is necessary for any actual critical-total survivor
whose endpoint lies in the declared central band. As `E` is an integer,
the right side can be rounded up and replaced by zero when negative.

**Proof.** Since `d=floor(3m/4)>=3m/4-3/4`, (4), (3), and (7) give

\[
\begin{aligned}
(H_d-R_d)-T
&>\left(\frac{45}{64}\alpha-\frac23\beta\right)m
 -\left(\frac{45}{64}\alpha+\frac9{16}
           -\frac23\beta+\frac25+\frac{59}{3}\right)
 -\frac{15}{16}E\\
&=\frac{180677}{9600000}m
  -\frac{66073559}{3200000}-\frac{15}{16}E.
                                                               \tag{10}
\end{aligned}
\]

The strict inequality uses the upper bound for `T`; weakening it to a
nonstrict bound would also suffice for the stated strict premise (8).
The expression in (10) is positive under (8), proving sufficiency.
Its contrapositive proves the weaker necessary inequality (9).
The endpoint transfer in section 2 then gives the survivor statement.
QED.

### Corollary: four bits of slack throughout the cut are sufficient

If every exposed coordinate has `delta_i>=4` and `m>=1098`, then
the loss contract holds. Indeed `E=0` and the right side of (10) is
positive at `m=1098` and increases with `m`.

For the prescribed progression, every `j>=1` has `r>=6`, hence
`L>=1459` and `m>=3084>1098`. The exceptional progression member
`j=0` is treated by the separate exact actual-prefix infeasibility
certificate. This corollary does not prove the four-bit hypothesis for
any unbounded class of actual prefixes.

### Corollary: three bits everywhere cannot supply the requested loss

If every exposed coordinate has `delta_i<=3`, then
`H_d-R_d<=7H_d/8`. Using the lower side of (3) and (4),

\[
T-\frac78H_d
 >\frac{1397}{4800000}m+\frac{387199}{22500}>0.
\]

Thus the aggregate contract cannot hold on that hypothesis, for any
positive `m`. This is a calibration of the loss target; it is not an
assertion that the actual source produces such a profile.

## 5. Actual near-target visits forced by failure

The occupation conclusion has a direct interpretation in the original
trajectory. At any feasible cut coordinate,

\[
\Gamma_i=2^{\delta_i+\theta_i}.
\]

Since `0<theta_i<1`, the condition `delta_i<=3` implies
`1<Gamma_i<16`. The actual odd checkpoint satisfies

\[
y_i=\Gamma_i\left(2^L+
                  \frac{13\,2^L}{3^{L+2}}\right)+F_i,
\qquad 0<F_i<\Gamma_i i/3.                              \tag{11}
\]

For the upper bound in (11), write the exact affine offset as
`sum_(h=0)^(i-1) 3^(i-1-h) 2^(S_h-S_i)`. Every retained barrier
`Gamma_h>1`, including `h=0`, bounds its corresponding summand
strictly by `Gamma_i/3`.

Consequently, for `delta_i<=3` and `i<=3L-2`,

\[
\begin{aligned}
y_i
&<16\left(2^L+\frac{13}{9}+\frac{i}{3}\right)\\
&\le16\cdot2^L+16L+\frac{112}{9}
 <17(2^L-1)=17N.                                      \tag{12}
\end{aligned}
\]

The last inequality follows from `2^L>16L+30`. This holds at `L=8`
and propagates to the next integer because its left-minus-right
difference increases by `2^L-16>0`. Here `L>=163`.
The actual retained original-target guards also give `y_i>=N`.

It follows that every actual central-band survivor in this class has
at least

\[
\boxed{\quad
\max\left(0,\left\lceil
\frac{180677}{9000000}m-\frac{66073559}{3000000}
\right\rceil\right)
\quad}                                                  \tag{13}
\]

cut checkpoints `p<i<=q` in the **original-target interval `[N,17N)`**.
This counts visits, not necessarily distinct states. No no-return,
distinctness, or occupation upper bound is assumed or proved.

## 6. The next input is now explicit

A source-dependent upper bound on the number of cut checkpoints in
`[N,17N)`, smaller than (13), would exclude the entire declared central
band. An upper bound for the more precise shallow-slack count `E` below
(8) would do so as well. Either bound must be proved from additional
arithmetic of the prescribed source, without an unbounded linear replay.

This result turns the aggregate candidate into a concrete positive-density
occupation problem. It does not establish that occupation bound, decide
the remaining carries, handle other deficient totals, or extend the
guard equivalence beyond `n<=3L-2`. In particular, it proves neither the
fixed-horizon residual theorem nor universal Collatz termination.

## Reproduction

Run from the repository root:

```sh
python research_directions/source-contract-tests-2026-12-08/verify_rotation.py
```

The receipt records every exact finite phase extremum through length 53,
the remainder bounds, the rational constants in (6)--(10), the threshold
1098, the elementary height bound, and hashes of this note and the verifier.
