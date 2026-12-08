# Exact source cofactors, occupation, and a limitation of carry potentials

Date: 8 December 2026. Baseline: merged main
`913aeaf033f797d4ae8affca5af1586c51fec18e`.

## Status and provenance

The preceding chat-only targets are preserved, with their original proof
status, in [CHAT_PROVENANCE.md](CHAT_PROVENANCE.md). This note proves new
exact cofactor reformulations and a precise obstruction to a class of
potentials. It does **not** prove the source-dependent cofactor upper bound
identified below, exclude an actual nonbase survivor, or establish a new
coefficient crossing. The positive normalized-source identity itself was
already used in the predecessor order theorem; its integral cofactor form,
quantitative loss criterion, and potential obstruction are developed here.

The obstruction uses the **formal** bounded ramp and slack-one continuation
proved in the sibling [cover note](../cover/DELAYED_BOUNDED_RAMP.md). Those
paths retain the exact starting source and real affine updates; their
later states are not asserted to be integers. In particular they do not
contradict an actual-source theorem. Every use of this distinction below
is substantive.

## 1. Retained contract and dependencies

Retain the source, original target, exact sixteen-valuation prefix, and
guard convention from the frozen source-cover component:

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
z=(3^{L+2}+13)/128,\quad p=16,\quad S_p=51,\\
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\\
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d,\\
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad\kappa=\log_2 3,\\
\delta_i=U_i-S_i,\quad\theta_i=\{(L+i+2)\kappa\},\quad
\Gamma_i=3^{L+i+2}/2^{L+7+S_i}=2^{\delta_i+\theta_i},\quad
f_i=2^{-\theta_i}.
\end{gathered}                                                    \tag{1}
\]

An actual guarded prefix uses positive exact valuations and every
`S_i<=U_i`. The strict loss test is defined for the retained critical-total
endpoint class, including `s=U_n`, the endpoint conditions, and the
no-suffix central band. An actual feasible prefix that fails this test
does not thereby assert its actual future total or actual endpoint.

The inherited occupation note is
`research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md`.
Write

\[
H_d=\sum_{i=p+1}^q f_i,\qquad
H_{\rm tail}=\sum_{i=q+1}^{n-1}f_i,\qquad
R_d=\sum_{i=p+1}^q\Gamma_i^{-1}.
\]

Its necessary inequality for loss failure is

\[
H_d-R_d\le\tfrac23(H_d+H_{\rm tail})+C_{\rm loss},\qquad
C_{\rm loss}<59/3.                                      \tag{2}
\]

For any consecutive interval of length `v`, its frozen rotation bound is

\[
\alpha v-\tfrac35\le\sum f_i\le\beta v+\tfrac35,
\qquad\alpha=\frac{7159}{10000},\quad
\beta=\frac{36341}{50000}.                               \tag{3}
\]

No new approximation theorem is being proved in this note. The real
barrier identities and the comparisons `3^2>2^3`, `3^5<2^8` will suffice
for the additional elementary claims.

## 2. The exact integral cofactor and its missing divisibility condition

For any positive valuation word, not necessarily actual, let

\[
B_i=\sum_{h=0}^{i-1}3^{i-1-h}2^{S_h},\qquad B_0=0,
\qquad C_i=13\,3^i+128B_i.
\]

### Proposition 1. Source cofactor recurrence

The real affine trajectory from the exact source `z` obeys

\[
\boxed{\quad C_0=13,\quad
C_{i+1}=3C_i+2^{S_i+7},\quad
y_i=\frac{3^{L+i+2}+C_i}{2^{S_i+7}}.\quad}              \tag{4}
\]

Every `C_i` is a positive odd integer, and `3` does not divide `C_i` for
`i>=1`. These facts hold even for a word whose real states are nonintegral.
The exact additional condition for an actual positive odd checkpoint is

\[
\boxed{v_2(3^{L+i+2}+C_i)=S_i+7.}                       \tag{5}
\]

For a complete word, condition (5) at its final index alone implies the
same condition at every earlier index, hence all its valuations are exact.

**Proof.** The standard ordered numerator satisfies
`B_(i+1)=3B_i+2^S_i`, giving the recurrence. Substitution in the affine
iterate gives the last formula in (4). Oddness follows by induction;
modulo three the last recurrence is a nonzero power of two. Formula (5)
is precisely the assertion that the positive quotient in (4) is odd.

For the terminal implication, put `M_i=3^(L+i+2)+C_i`. Then
`M_(i+1)=3M_i+2^(S_i+7)`. If
`v2(M_(i+1))=S_(i+1)+7>S_i+7`, subtracting the latter power of two gives
`v2(M_i)=S_i+7`. Induct backwards. The resulting positive odd states and
`2^a_(i+1)y_(i+1)=3y_i+1` give exactly the declared valuations. QED.

Thus integrality of the cofactor, its positivity, and its height recurrence
are substantially weaker than integrality of the trajectory. The modulus
in (5) grows with `S_i`; the cofactor does not encode a fixed finite supply
of digits inherited from the initial integer thirteen.

### Proposition 2. Exact normalized-carry telescoping

Define the positive rational normalized carry

\[
e_i=\frac{2^L C_i}{3^{L+i+2}}
=\frac{y_i}{\Gamma_i}-2^L.
\]

For actual or formal real words alike,

\[
\boxed{e_0=\frac{13\,2^L}{3^{L+2}},\qquad
e_{i+1}-e_i=\frac1{3\Gamma_i}>0.}                       \tag{6}
\]

In particular,

\[
R_d=3(e_{q+1}-e_{p+1}).                                \tag{7}
\]

For `i>=1`, the reduced denominator of `e_i` is exactly
`3^(L+i+2)`. On a guarded segment, `K_i=floor(3e_i)` has increments zero
or one.

**Proof.** Multiply the recurrence in (4) by
`2^L/3^(L+i+3)`. The remaining increment is
`2^(L+S_i+7)/3^(L+i+3)=1/(3Gamma_i)`. Summation gives (7), with the
indices shifted by one because visit `i` contributes to `e_(i+1)-e_i`.
The denominator statement follows from `3` not dividing `C_i`; the
guard gives `0<3(e_(i+1)-e_i)=1/Gamma_i<1`, proving the floor statement.
QED.

Set

\[
\omega(\delta)=(16\,2^{-\delta}-1)_+
=\begin{cases}15,7,3,1&\delta=0,1,2,3,\\0&\delta\ge4.
\end{cases}
\]

The weighted shallow mass from the inherited proof has the exact form

\[
\boxed{f_i\omega(\delta_i)
=\bigl(48(e_{i+1}-e_i)-f_i\bigr)_+.}                   \tag{8}
\]

This is an identity, not an occupation upper bound. It exposes what a
carry argument has to control: accumulated positive growth of `e`, or
its increments above the phase-dependent shallow threshold.

## 3. A concrete cofactor upper bound would contradict loss failure

### Theorem 3. Necessary normalized-carry growth

Every feasible failure of the inherited strict loss test satisfies

\[
\boxed{e_{q+1}-e_{p+1}
>\frac{34703}{1800000}m-
  \frac{12194703}{1800000}.}                            \tag{9}
\]

Consequently the **unproved source estimate**

\[
e_{q+1}-e_{p+1}\le m/60                               \tag{10}
\]

would exclude every compatible critical central-band completion for
`m>=2593`. This asserts a conditional exclusion, not (10).

**Proof.** Rearrange (2):

\[
R_d\ge\tfrac13H_d-\tfrac23H_{\rm tail}-C_{\rm loss}.
\]

Put `h=m-1-d`. Applying (3) to the disjoint intervals gives

\[
R_d>\frac\alpha3d-\frac{2\beta}3h-\frac35-\frac{59}3.
\]

Since `d>=3(m-1)/4` and `h<=(m-1)/4`,

\[
R_d>
\left(\frac\alpha4-\frac\beta6\right)(m-1)-\frac{304}{15}
=\frac{34703m-12194703}{600000}.
\]

Use (7). The difference between the right side of (9) and `m/60` is
`(4703m-12194703)/1800000`. Its numerator equals `176>0` at `m=2593`
and increases thereafter. QED.

### Separate weighted-potential benchmark

The inherited integer weighted count satisfies

\[
W=\sum_{p<i\le q}\omega(\delta_i)
>\frac{233093}{600000}m-\frac{324055155}{1000000}.        \tag{11}
\]

The chat target `W<=d/2+B(r)` would contradict (11) when

\[
\frac{8093}{600000}m
\ge B(r)+\frac{324055155}{1000000}.                     \tag{12}
\]

It remains unproved. A boundary `B(r)=C r^c` would have the right scale;
an unspecified linear-in-`L` boundary would not. Conditions (10) and (12)
are alternative sufficient research targets, not equivalent estimates.

## 4. The bounded ramp reaches slack one with bounded normalized carry

Start after the certified prefix and use the sibling bounded-ramp rule

\[
S_i=\min\{S_{i-1}+3,U_i-1\}\qquad(i>p)
\tag{13}
\]

until the first index `v` with `delta_v=1`; then keep `delta_i=1` through
`n-1` and set `delta_n=0`. Since `U_i-U_(i-1)` is one or two and
`delta_p>=49`, the ramp valuations are in `{1,2,3}`, every valuation
strictly before the first hit is three, and the hit occurs. The final
terminal valuation is two or three.

The sibling note proves that, for `L>=3500`, this is a formally feasible
real central-band continuation from the exact source and prefix, and
that `v-p<2L/3`. Its stronger theorem can preserve an arbitrary feasible
prefix of at most `floor(L/6)` additional odd steps. We use its endpoint
and cap-score results without duplicating that proof here.

### Lemma 4. Compact entry carry and linear tail growth

For the ramp starting directly after `P`,

\[
\boxed{1/32<e_v<7.}                                    \tag{14}
\]

If `H` consecutive visits `v,...,v+H-1` lie in the slack-one tail, then

\[
\boxed{H/12<e_{v+H}-e_v<H/6,\qquad
\sum_{i=v}^{v+H-1}\omega(\delta_i)=7H.}                 \tag{15}
\]

Moreover `K_i=floor(3e_i)` crosses at least `floor(H/4)` integer levels
on this tail, with each increment zero or one.

**Proof.** At the hit, `2<Gamma_v<4`; the preceding slack is at least
two, so `Gamma_(v-1)>4`. Since the hit valuation is at most three,

\[
4<\Gamma_{v-1}=2^{a_v}\Gamma_v/3<32/3.
\]

Before the hit, the coefficient ratio is exactly `3/8`. The terms in
the sum of reciprocal coefficients, counted backwards from `v-1`, are
a geometric progression of ratio `3/8`. Hence

\[
\frac1{32}<e_v-e_p
<\frac1{3\Gamma_{v-1}}\frac1{1-3/8}<\frac2{15}.
\]

The guarded prefix and (6) give
`e_p<13/9+16/3=61/9`; therefore
`e_v<61/9+2/15=311/45<7`. Its positivity gives the lower bound.

On a slack-one tail `Gamma_i=2/f_i`, so the increment in (6) is
`f_i/6`, strictly between `1/12` and `1/6`. This proves (15). The floor
increments are zero or one by Proposition 2, and their sum exceeds
`3(e_(v+H)-e_v)-1>H/4-1`; its integrality proves the stated lower bound.
QED.

In particular the positive integral initial cofactor thirteen does not
bound the number of crossings of normalized-carry levels. These levels
are the integer parts of `3e_i`; they are not being identified with
individual binary digits or binary addition carries in `C_i`.

For `H=q-v+1`, the sibling bound gives

\[
H>d-2L/3\ge89L/96-14,
\tag{16}
\]

using `m=floor(17L/8)-16` and `d=floor(3m/4)`. Thus this control contains
a positive linear-in-`L` number of exposed slack-one visits. The loose
integer rounding constant fourteen is intentional. In particular
`e_(q+1)-e_(p+1)>H/12`, far above the proposed bound (10) for sufficiently
large `L`. This is a formal obstruction, not an actual counterexample to
(10).

## 5. A precise obstruction to sublinear carry potentials

### Theorem 5. Bounded phase terms and sublinear normalized-carry terms

Fix `b<7`. Let `phi:(0,infinity)->R` be locally bounded and satisfy

\[
\lim_{x\to\infty}\frac{\phi(x)}x=0.
\]

Consider a proposed potential, on the formal ramp tail, of the form

\[
V_i=A_r(\delta_i,\theta_i)+\phi(e_i)+c_r,                \tag{17}
\]

where `c_r` is constant along the path and the oscillation of
`A_r(1,theta)` is `o(L)` uniformly over phases. A uniformly bounded
phase/slack term is a special case. This class cannot satisfy

\[
\omega(\delta_i)\le b+V_i-V_{i+1}                     \tag{18}
\]

throughout every formal bounded-ramp tail on the unbounded certified
parameter progression.

**Proof.** Use the ramp from `P` and `H=q-v+1`. By (14)--(16), the
initial `e_v` stays in the compact interval `[1/32,7]`, while
`e_(v+H)=Theta(H)` and `H=Theta(L)`. Local boundedness controls
`phi(e_v)` uniformly; sublinear growth gives `phi(e_(v+H))=o(H)`.
Both potential endpoints `v` and `q+1` remain in the slack-one range:
the retained horizon has `q+1<=n-1`. The oscillation assumption therefore
gives an `o(H)` contribution from `A_r`,
and `c_r` cancels. Thus `V_v-V_(v+H)=o(H)`.

Summing (18), however, gives
`7H<=bH+V_v-V_(v+H)`, or a potential drop at least `(7-b)H`. This
contradicts `b<7`. QED.

This rules out, on the relaxed transitions, bounded functions of a
finite phase/slack state, logarithmic functions of the normalized carry,
and fixed positive fractional powers of that carry. It does not rule
out potentials using the complete congruence (5), source reachability,
or other arithmetic data that reject the formal ramp. A singularity at
zero does not evade the theorem: the proof begins at the compact entry
interval (14), not at the exponentially small `e_0`.

For any potential at all satisfying (18) on this tail, the same sum
requires a boundary charge at least `(7-b)H`. Thus a decreasing *linear*
carry term can pay the local cost only with a linear boundary on the
control; it cannot at the same time provide an `o(m)` global boundary
on that same path. No claim about all possible source-aware potentials
follows.

### Why the inherited run bounds do not remove this control

The ramp uses valuation three until its final clipped step. In shortcut
bits these are copies of `100`; its even runs have length two and its
odd runs have length one. On the slack-one tail, valuations are one or
two, and adjacent ones are impossible because
`U_(i+2)-U_i>=3`. Thus odd shortcut runs have length at most two, and
even ones at most one. A junction can enlarge these by a fixed amount;
the certified prefix itself is fixed. The final valuation is at most
three. All runs therefore have an absolute bounded length, so the
inherited Yu single-run inequality is satisfied with ample slack.

More directly, the sibling source note's scalar consequence, with
`V=S+3` and `C=2*10^16`, is

    V_next+4 < C V (r+1+ln V).

Any new valuation at most three gives `V_next+4<=V+7`, whereas `V>=54`
and `r>=4` make the displayed right side much larger. This explains
why genuine early source restrictions cannot alone convert the real
carry growth identity into a late occupation upper bound.

## 6. What remains to be proved

The carry identities reduce a prospective source argument to an explicit
quantitative question, for example (10). They also isolate the arithmetic
condition omitted by real relaxation: the exact growing-precision
terminal-odd congruence (5). The companion
[precision and long-window note](SOURCE_PRECISION_AND_LONG_WINDOWS.md)
proves the recovered source-isometry and long-window deductions, while
retaining the distinction between a fixed cylinder and the moving horizon.

No current result bounds `e_(q+1)-e_(p+1)` by `m/60`, bounds the weighted
occupation as in (12), or shows that a heavy profile forces an impossible
inverse-parameter bit. Those are the remaining source-dependent bridges.

The targeted finite driver `verify_occupation.py` and its `validation.json`
record check exact cofactor identities, actual terminal-odd cylinders,
source inverse lifting, rounding constants, compact ramp entry, linear
tail growth, and the long-window controls. These checks are separate from
the uniform written proofs. They do not instantiate a nonbase full
residual trajectory, reprove Yu or Rhin, or replay historical suites.
