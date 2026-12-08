# Changing-slack mechanical tails and their actual exclusion

Date: 8 December 2026. Recovery baseline: merged PR #34,
`e731a87a42f0c29361c10958a13299b836807c8e`.

This file reconstructs the ordinary arguments preserved in the conversation
after the execution workspace reverted to an older snapshot. It is **not**
a byte-identical restoration of the unavailable local commit
`61b44857a0f48291e390d610b0877e582c88dbf0`. The accompanying verifier and
receipt are new; no assertion count from the lost workspace is reused.

## Results and scope

An actual guarded interval whose valuations form a mechanical word of
slope `log_2(3)` has slack in two adjacent integer levels. If the lower
level is `sigma`, its number of visits is at most

\[
2\left\lceil\frac{12(L+\sigma+1)}{19}\right\rceil+1.
\tag{1}
\]

This excludes a full formal completion whose tail changes between slack
zero and one. That completion retains the original positive coefficients,
critical total, real central band, and linear expensive renewal cost.
Its constant-level episodes have at most three visits, so the previous
constant-level residence conditions alone do not exclude it.

The new exclusion uses mechanical **valuations**, not merely a two-level
slack alphabet. Arbitrary changing-slack paths need not be mechanical.
The source renewal count and the full carry upper bound remain open.

## 1. Exact contract and inherited inputs

Retain the prescribed family

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,
\]

the actual prefix

\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad p=16,\quad S_p=51,
\]

and

\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d.
\]

The odd recurrence is `2^(a_(i+1)) y_(i+1)=3y_i+1`, starting at `y_0=z`.
The shortcut clock starts at `2z`; `z` is at time one and `y_i` at time
`1+S_i`. The original descent target is `N`, not `z`.

Write

\[
\begin{split}
\kappa&=\log_2 3,\qquad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\\
\delta_i&=U_i-S_i,\quad \theta_i=\{(L+i+2)\kappa\},\quad
f_i=2^{-\theta_i},\quad w_i=U_i-U_{i-1},\\
\Gamma_i&=2^{\delta_i}/f_i
=3^{L+i+2}/2^{L+7+S_i},\qquad
e_{i+1}-e_i=1/(3\Gamma_i).
\end{split}
\tag{2}
\]

The exact normalized-state identity is `y_i=Gamma_i(2^L+e_i)`.
Original-target guards and the barriers `S_i<=U_i` are equivalent in
the retained range `r>=4`, `n<=3L-2`. The actual residence theorem below
assumes a guarded actual prefix through its stated last index. It does
not infer a future critical total or endpoint.

The following frozen inputs are used without a new external audit:

- Actual distinctness through the guarded horizon, from
  [ORDER_RIGIDITY_AND_RETURNS.md](../../source-cover-continuation-2026-12-08/dynamics/ORDER_RIGIDITY_AND_RETURNS.md),
  with its inherited Rhin attribution and source-access limitation.
- The carry bound `0<e_i<E_*:=1+n/3<L+1`, doubled ternary spacing of
  equal-past-word odd endpoints, and the elementary mechanical factor
  count, proved in
  [CONSTANT_SLACK_RESIDENCE.md](../../post-stopping-carry-2026-12-08/arithmetic/CONSTANT_SLACK_RESIDENCE.md).
- The uniform phase bounds
  `alpha*v-3/5 <= sum f_i <= beta*v+3/5`, with
  `alpha=7159/10000>7/10` and `beta=36341/50000<3/4`, from
  [OCCUPATION_SPAN_VARIATION.md](../../switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md).
- The exact endpoint band and interrupted-cap score in
  [DELAYED_BOUNDED_RAMP.md](../../source-occupation-2026-12-08/cover/DELAYED_BOUNDED_RAMP.md).
- The original static-barrier renewal partition in
  [ORIGINAL_SCALE_RENEWAL_BUDGETS.md](../../post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md).

No coefficient or incoming carry is reset at a new interval or block.

## 2. Actual residence with an arbitrary mechanical intercept

### Theorem 1. Mechanical valuations on two adjacent slack levels

Let an actual prefix be guarded through `b<=n`, and suppose the interval
of visits `a,...,b`, with `p<=a`, has valuations

\[
a_{a+h}=\lfloor x+h\kappa\rfloor-\lfloor x+(h-1)\kappa\rfloor,
\qquad 1\le h\le b-a,
\tag{3}
\]

for some real intercept `x`. Its slack belongs to two adjacent integer
levels. Choose a nonnegative integer `sigma` such that all these levels
belong to `{sigma,sigma+1}`. With `v=b-a+1` and

\[
k=\left\lceil\frac{12(L+\sigma+1)}{19}\right\rceil,
\]

one has `v<=2k+1`.

**Proof.** Normalize the intercept to `xi={x}`. Subtracting cumulative
sums in (3) from the barrier gives

\[
\delta_{a+h}=\delta_a+
\lfloor\theta_a+h\kappa\rfloor-\lfloor\xi+h\kappa\rfloor.
\tag{4}
\]

The floor difference belongs to `{0,1}` if `theta_a>=xi`, and to
`{0,-1}` otherwise. Guards make the occurring levels nonnegative.

All these endpoints lie in one combined interval

\[
2^{L+\sigma}<y_i<2^{\sigma+2}(2^L+E_*),
\]

whose diameter is strictly less than

\[
V_{\sigma,\sigma+1}=2^\sigma(3\cdot2^L+4E_*)
<2^{L+\sigma+2}.
\tag{5}
\]

The last inequality follows from `E_*<L+1` and `4(L+1)<2^L` in
the present range. It is one combined strip; endpoints at different
levels are not counted in separate dictionaries.

Any length-`k` factor of a mechanical word of slope `kappa` is one of
at most `k+1` words. Indeed, its cumulative sums change only at the
`k` distinct cut points `{-h*kappa}`, `1<=h<=k`, as the intercept
ranges over `[0,1)`. At a cut the right-hand word is selected, so no
extra boundary word arises. Equal actual past words ending at odd
endpoints have difference divisible by `2*3^k`: subtract the two affine
word recurrences and retain endpoint oddness. The exact inequality
`3^12>2^19` gives `2*3^k>2^(L+sigma+2)>V_(sigma,sigma+1)`.

If `v>k`, the `v-k` states ending at `a+k,...,b` therefore have
distinct past words, by actual distinctness and the strip diameter.
Consequently `v-k<=k+1`. If `v<=k`, the claimed inequality is immediate.
QED.

This proof also gives `sum_j(v_j-k)_+<=k+1` for disjoint intervals in
one actual guarded prefix satisfying (3), possibly at different
intercepts, when their levels all belong to the same pair
`{sigma,sigma+1}`. The dictionary and strip are shared. This is not a
bound on the number of intervals, and an arbitrary two-level slack
word need not satisfy (3).

## 3. A full changing-slack formal completion

Assume `L>=900`. Start immediately after `P` with

\[
S_{p+h}=\min(51+3h,U_{p+h}-1)
\]

until the first hit of slack one, at relative index `a`; put `A=p+a`.
After that hit define

\[
\delta_i=w_i-1\quad(A<i<n),\qquad \delta_n=0.
\tag{6}
\]

Thus `S_i=U_(i-1)+1` on the nonterminal tail, and `S_n=U_n`.
The construction is a positive formal recurrence from the exact source;
after the protected prefix it asserts real states, not actual integer
odd checkpoints.

### Lemma 2. Join, positivity, and hitting window

The first hit exists and satisfies

\[
\frac L4-\frac{33}{2}<a<\frac{3L}{7}.
\tag{7}
\]

Ramp valuations strictly before the hit equal three; the hit valuation
is two or three. The first tail valuation is two. The interior tail
valuations are `a_i=w_(i-1)` for `A+2<=i<n`, and the final valuation
is `a_n=w_n+w_(n-1)-1`, which is two or three. Every barrier holds.

**Proof.** The prefix has `delta_p>L/2-32` and
`delta_p<(3L-146)/5`, using `3/2<kappa<8/5`. Until the first hit,
each valuation is three and slack decreases by one or two. At the hit
the drop is still at most two, so `2a>=delta_p-1>L/2-33`.
The original bounded-ramp hitting argument gives
`a<=ceil(5(delta_p-1)/7)<3L/7` (more precisely
`a< (3L-144)/7`). Both candidate totals increase positively and the
clipping total preserves slack at least one. The previous slack is at
least two, so the hit valuation is at least two and at most three.

Equation (6) gives the stated join and interior valuations directly.
There are no consecutive barrier increments one because `3^2>2^3`;
hence the final valuation is two or three. The horizon has
`a<d<m-1` for `L>=900`, so every part exists. QED.

### Theorem 3. Both real central-band inequalities

Let

\[
H=\sum_{p<i<n}f_i,\qquad G=\sum_{p<i<n}f_i2^{-\delta_i}.
\]

The completion satisfies

\[
G-H/3>25L/96-9/2,\qquad
2H/3-G>5L/96-61/16.
\tag{8}
\]

Its real endpoint lies strictly inside the retained central band.
All auxiliary feasibility conditions hold, including `m>=64`,
`U_n-51-m>=36`, `n<=3L-2`, and positive band width.

**Proof.** The exact phase recurrence gives

\[
f_i2^{-\delta_i}=\frac23 f_{i-1}\qquad(A<i<n).
\tag{9}
\]

The tail has `m-a-1` terms. Positivity of the omitted prefix and the
uniform phase bounds imply

\[
G-H/3>\frac{13}{60}(m-1)-\frac7{15}a-\frac35
>\frac{25L}{96}-\frac92,
\]

using `m-1>=17L/8-18` and (7). For the other edge set
`F_e=sum_(p<i<A) f_i`. Before the hit slack is at least two, so

\[
G\le\frac14F_e+\frac12f_A+\frac23\sum_{i=A}^{n-2}f_i
=\frac23H-\frac5{12}F_e+\frac12f_A-\frac23f_{n-1}.
\]

Since `F_e>(a-1)/2` and `1/2<f_i<1`, this gives
`2H/3-G>5a/24-3/8>5L/96-61/16`.

Use the original endpoint constants

\[
\begin{gathered}
\Gamma=\Gamma_n\in(1,2),\quad \Gamma_p>24,\quad
\Lambda=\Gamma/\Gamma_p,\\
A_0=\Lambda/3+(\Gamma/3)H,\quad c_0=62\Gamma/3,
\quad a_0=1+\Lambda,\\
W=A_0-c_0-a_0,\quad B_-=a_0+W/3,\quad B_+=a_0+2W/3.
\end{gathered}
\tag{10}
\]

The real offset is `C=Y-Lambda*y_p=Lambda/3+(Gamma/3)G`.
Exact subtraction yields

\[
\frac3\Gamma(C-B_-)
=G-H/3+62/3-2/\Gamma-4/(3\Gamma_p)>0,
\]

\[
\frac3\Gamma(B_+-C)
=2H/3-G-124/3+1/\Gamma+2/(3\Gamma_p)
>\frac{5L-4286}{96}>0.
\tag{11}
\]

Here `L>=900` suffices; the upper-band margin is the **scaled**
margin `(3/Gamma)(B_+-C)`. These inequalities imply `W>0`.
The horizon inequalities are immediate, and
`U_n-51-m>(L+n)/2-40>36`. Every real checkpoint is above `N`
because its original coefficient exceeds one and its carry is positive.
No endpoint integrality, oddness, nondivisibility by three, or complete
source congruence after `P` is asserted. QED.

## 4. The earlier score and residence tests do not exclude the profile

### Proposition 4. The published interrupted-cap score still fails

With the frozen optimization functional `mathcal M_d`, its weights
`w=108477`, `c_b=1530000`, `c_g=60000`, and either starting parity,

\[
\mathcal M_d=\mathcal M_a\le108477a
<72682(m-1)+2950000.
\tag{12}
\]

**Proof.** Every tail slack is at most one. Thus a valid cap block
of length `2v` ending in that tail has the same necessary last-cap
condition `U_end-U_start<=3v` as in the frozen slack-one argument.
For `v>=6`, `3^12>2^19` and `3^2>2^3` imply
`3^(2v)>2^(3v+1)`, contradicting that condition. Hence any such block,
including one crossing the join, has length at most ten. Deleting it
improves the score by at least `1530000-10*108477-60000=385230>0`,
allowing for one extra gap. Repeated deletion proves equality with
the prefix optimization and the bound `108477a`. The last strict
inequality follows from (7), `m-1>=17L/8-18`, and `L>=900`. QED.

### Proposition 5. Constant-level episodes are short

Every constant-slack episode in the completed formal word beginning at
`p` has at most three visits. Therefore the earlier single-level
residence bounds, and their shared-dictionary inequalities with these
episodes as the input intervals, hold numerically for this profile.

**Proof.** The ramp strictly decreases slack. In the switching tail,
`delta_i=w_i-1`. There are no consecutive `w_i=1`, and no three
consecutive `w_i=2`, the latter because `3^3<2^5`. Hence tail
constant-level episodes have lengths at most two. The joining visit
at `A` can add at most one; the terminal slack-zero visit can add at
most one. The previous residence cutoffs exceed three. Each summand
`(v_j-k)_+` is therefore zero when these episodes are used. This
checks the numerical restrictions and does not assert actualness. QED.

## 5. Linear short-renewal cost and actual exclusion

### Proposition 6. Every tail visit is a complete one-visit renewal

In the original renewal partition of visits `p,...,q`, every visit
`A+1,...,q` is a separate expensive block in `mathcal E`. Thus

\[
B_*\ge d-a>\frac{261L}{224}-\frac{55}{4},
\tag{13}
\]

and the original exposed carry obeys

\[
\Delta e>\frac m{60}+\frac{7L}{48}-\frac{361}{180}.
\tag{14}
\]

**Proof.** The block containing `A` ends at `A+1`, because
`S_(A+1)=U_A+1` exceeds its anchor barrier. For every later tail
anchor `i<=q`, `S_(i+1)=U_i+1>U_i`; the next crossing is immediate.
Each has `ell=0`, undershoot `u=delta_i` equal to zero or one, and
belongs to `mathcal E`. In particular the last block ends at `q+1`
by a genuine crossing: it is complete for this formal completion.
This fact does not add a `q+1` guard to the general renewal theorem.
Using `d>3m/4-1`, `m>=17L/8-17`, and (7) proves (13).

Equation (9) and the phase lower bound give
`Delta e>(7/45)(d-a)-2/15`. The same bounds imply
`Delta e>m/60+7L/48-179/90`, which is stronger than (14).
The original incoming carry and normalization have been retained.
QED.

### Theorem 7. The full changing-slack tail cannot be actual

For `L>=900`, no prescribed-source actual guarded word can agree with
the completed formal construction through its entire tail.

**Proof.** On the interval of visits `A+1,...,n-1`, the internal
valuations are a shifted mechanical barrier word, and the levels are
zero and one. Its visit count is

\[
v=m-a-1>\frac{95L}{56}-18.
\]

Theorem 1 would require

\[
v\le2\left\lceil\frac{12(L+1)}{19}\right\rceil+1
<\frac{24(L+1)}{19}+3.
\]

The lower expression exceeds the upper whenever `461L>23688`,
which holds throughout `L>=900`. Thus actualness plus the original
guards excludes this full formal family. Its formal real-band theorem
remains valid. The result does not exclude arbitrary switching words.
QED.

## 6. Deep-entry renewal count

For the original block `(a,...,c=b-1)`, write `ell=c-a`,
`u=U_a-S_c`, and retain
`mathcal E={blocks:ell<=3,u+ell<=4}`. For an integer `D>=6`, let
`J_D` count blocks in `mathcal E` whose **anchor** has
`delta_a>=D+1`.

### Proposition 8. Deep short blocks spend disjoint downward variation

\[
\boxed{(D-5)J_D\le\mathcal V:=U_q-S_p-d.}
\tag{15}
\]

One also has

\[
\mathcal V<\frac{249}{340}m-\frac{122}{5},\qquad
J_{64}<\frac{249}{9440}L.
\tag{16}
\]

**Proof.** An eligible terminal has
`delta_c=U_c-U_a+u<=ceil(ell*kappa)+4-ell<=6` for
`ell=0,1,2,3`. A counted block consequently has internal net slack
drop at least `D+1-6=D-5`. Its internal transitions are disjoint
from those of every other block. Total downward slack variation from
`p` through `q` is at most

\[
\sum_{i=p+1}^q(a_i-w_i)_+
\le\sum_{i=p+1}^q(a_i-1)
=S_q-S_p-d\le\mathcal V.
\]

This proves (15), including a last truncated block. Since `kappa<8/5`,
`mathcal V<3(L+d)/5-146/5`. Substitute `d<=3m/4` and
`L<=8(m+17)/17` for the first estimate in (16). Alternatively
`d<=51L/32-12` gives `mathcal V<249L/160-182/5`; divide by
`64-5=59` and discard the negative constant for the second estimate.
No assumption on the crossing valuation or guard at `q+1` was used.
QED.

This controls only entries deeper than a chosen threshold. It does not
bound all expensive renewals or establish the required source budget.
A weighted version and an estimate for the remaining shallow entries
are separate next tasks.

## Verification and recovery limits

`verify_mechanical_tails.py` supplies fresh exact finite controls for
mechanical factors, combined strips, actual base prefixes, the full
formal construction and both real band edges, renewal boundaries,
deep-entry variation, and rational comparison constants. Formal test
parameters are not full nonbase source trajectories. Uniform conclusions
are established by the written arguments, not by the finite controls.
The receipt binds the files actually checked in this recovered workspace.
No historical receipt, external input, or Lean proof is replayed or
silently replaced.
