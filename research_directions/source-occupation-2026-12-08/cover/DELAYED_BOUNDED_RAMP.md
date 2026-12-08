# Delayed near-barrier obstructions with bounded valuations

Date: 8 December 2026. Baseline:
`913aeaf033f797d4ae8affca5af1586c51fec18e`.

## Result and scope

The immediate formal slack-one profile uses a very large first valuation
after the certified prefix. Excluding that immediate jump does not remove
the obstruction to the current cover criterion. This note proves a
stronger formal control: preserve **any** guarded prefix through at most
`floor(L/6)` additional odd positions, then reach slack one using only
valuations in `{1,2,3}`. For `L>=3500`, the completed formal word has the
prescribed critical total and a real endpoint strictly inside the same
central band, but fails the optimized published interrupted-cover score.

The protected prefix may be the actual prefix of the prescribed source.
Its length may grow with the parameter. No subsequent valuation is
asserted actual: full source congruence, endpoint integrality, terminal
oddness, and nondivisibility by three remain absent from this formal
continuation. Thus this is a uniform obstruction to a proposed inference
from partial source information, not an actual survivor or a Collatz
counterexample.

The stronger statement below identifies exactly why a delayed slack-one
tail is invisible to the useful part of the published score. Even a cap
block starting far before that tail has length at most ten if it ends
in the tail. Its deletion improves the score after accounting for every
possible gap change. The optimized score is therefore determined entirely
by the preceding prefix.

## 1. Contract, formal profiles, and the unchanged band

Retain the definitions and formal feasibility conditions of
[INTERRUPTED_ENVELOPES.md](../../switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md):

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,
\]
\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad
p=16,\quad t=S_p=51,
\]
\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d,
\]
\[
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\kappa=\log_2 3,\quad s=U_n,
\quad B_h=U_{p+h},\quad T_h=S_{p+h}.
\]

A formal profile retains `P`, has positive integer valuation increments,
all barriers `S_i<=U_i`, length `n`, and terminal total `S_n=s`.
The affine recurrence starts from the prescribed source `z`; after a
protected actual prefix it is allowed to have real, nonintegral states.
Thus retaining the source in the real affine formula is weaker than
satisfying the complete dyadic source filter. All original-target
coefficient barriers are retained, in the established guard range
`r>=4`, `n<=3L-2`.

Let `x` be the actual endpoint of `P`, and put

\[
\Gamma=3^{L+n+2}/2^{L+7+s}\in(1,2),\quad
\Gamma_p=3^{L+p+2}/2^{L+7+t}>24,
\quad\Lambda=3^m/2^{s-t}=\Gamma/\Gamma_p,
\]
\[
f_i=2^{-\{(L+i+2)\kappa\}},\quad
H=\sum_{p<i<n}f_i,\quad
A=\Lambda/3+(\Gamma/3)H,
\]
\[
a_0=1+\Lambda,\quad c_0=62\Gamma/3,\quad W=A-c_0-a_0>0,
\quad B_-=a_0+W/3,\quad B_+=a_0+2W/3.
\tag{1}
\]

The endpoint band is `B_-<=Y-Lambda x<=B_+`, with the original target
`N` unchanged. For actual endpoints the additional arithmetic conditions
remain part of the contract; the conclusion here concerns only the real
band. The real guarded states are above `N`, because their multiplicative
coefficient is at least one and the affine correction is positive.

The barrier increments satisfy

\[
B_{h+1}-B_h\in\{1,2\},\quad
B_{h+2}-B_h\in\{3,4\}.
\tag{2}
\]

The second assertion follows from `3^2>2^3`; in particular there are no
two consecutive barrier increments equal to one. The frozen uniform
rotation estimate is

\[
\alpha v-3/5\le\sum f_i\le\beta v+3/5,
\quad\alpha=7159/10000,\quad\beta=36341/50000,
\tag{3}
\]

on every interval of `v` consecutive positions. No equidistribution or
independence assumption is used below.

## 2. A delayed tail preserves the real band

Fix a feasible profile through relative position `a`, with
`0<=a<=d`, which has a positive join to

\[
T_h=B_h-1\quad(a<h<m),\qquad T_m=B_m.
\tag{4}
\]

The last valuation is `B_m-B_(m-1)+1`, hence two or three. Write
`H_a=sum_{h=1}^a f_(p+h)` and
`R_a=sum_{h=1}^a f_(p+h) 2^{T_h-B_h}`. Feasibility gives
`0<R_a<=H_a` when `a>0`; use zero for both when `a=0`.

### Theorem 1. Uniform endpoint window for an arbitrary protected prefix

The delayed profile (4) has real endpoint strictly inside the original
central band whenever

\[
\boxed{\quad
35795(m-1)-108477a\ge12340000.
\quad}
\tag{5}
\]

**Proof.** Its full normalized nonterminal contribution is

\[
R=R_a+(H-H_a)/2=H/2+D_a,
\qquad |D_a|\le H_a/2.
\]

The real endpoint offset is exactly
`C=Lambda/3+(Gamma/3)R`. Direct subtraction from (1) gives

\[
\frac3\Gamma(C-B_-)
=R-H/3+62/3-2/\Gamma-4/(3\Gamma_p),
\tag{6}
\]
\[
\frac3\Gamma(B_+-C)
=2H/3-R-124/3+1/\Gamma+2/(3\Gamma_p).
\tag{7}
\]

Both `R-H/3` and `2H/3-R` are at least `(H-3H_a)/6`.
Applying (3) to the disjoint prefix and tail yields

\[
H-3H_a=H_{(a,m)}-2H_a
\ge\alpha(m-1)-(\alpha+2\beta)a-9/5.
\tag{8}
\]

Condition (5) is exactly the requirement that the final right side be
at least `245`, since `alpha=35795/50000` and
`alpha+2beta=108477/50000`. Equation (6) is then positive using
`Gamma>1` and `Gamma_p>24`. Equation (7) is strictly positive because

\[
245/6-124/3+1/\Gamma+2/(3\Gamma_p)
>-1/2+1/2=0.
\]

Thus both band inequalities are strict. This computation uses the
unchanged endpoint formula; it neither imposes integrality nor proves
source compatibility of the formal continuation. QED.

Condition (5) permits `a` up to

\[
\frac{35795}{108477}(m-1)-\frac{12340000}{108477},
\qquad \frac{35795}{108477}=0.32997778\ldots.
\]

The point is the nonzero linear window for an arbitrary prefix, not
optimality of the displayed sufficient constants.

## 3. A slack-one tail contributes no profitable published block

Use the exact frozen score functional `mathcal M_d(T)`, with arbitrary
gaps, either start parity, and the compulsory unexposed final gap. The
costs are `w=108477`, `c_b=1530000`, `c_g=60000`. Define
`mathcal M_a(T)` on the first `a` positions in the same manner, with all
later positions in one terminal complementary interval.

### Theorem 2. Exact deletion of the delayed tail from score optimization

For every feasible delayed profile (4),

\[
\boxed{\quad\mathcal M_d(T)=\mathcal M_a(T).\quad}
\tag{9}
\]

In particular `mathcal M_d(T)<=wa`; if (5) holds, the profile cannot
meet the published threshold `72682(m-1)+2950000`.

**Proof.** A valid cap block `(u,u+2v]` whose endpoint lies after `a`
has `T_(u+2v)=B_(u+2v)-1`. Its last cap condition implies

\[
B_{u+2v}-B_u\le3v.
\tag{10}
\]

If `v>=6`, then `3^12>2^19` and `3^2>2^3` give
`3^(2v)>2^(3v+1)`. The barrier difference is consequently at least
`3v+1`, contradicting (10). Thus **every block ending in the tail**
has length at most ten. This includes blocks that start before the tail;
there is no exceptional crossing block.

Delete any such block from a schedule. Its removed reward is at most
`10w`, its block charge `c_b` disappears, and its removal can increase
the number of nonempty complementary intervals by at most one. Therefore
the score increases by at least

\[
c_b-10w-c_g=385230>0.
\tag{11}
\]

This argument permits adjacent blocks, initial gaps, and either start
parity. Repeated deletion shows that an optimizing schedule has no block
ending after `a`. For any remaining schedule the complementary intervals
are exactly those counted in the definition of `mathcal M_a`, including
the single final interval, proving (9).

The empty schedule has score `-c_g`; every nonempty schedule has at most
`a` covered positions and nonnegative costs. Thus `mathcal M_d<=wa`.
Under (5), `wa<=35795(m-1)-12340000`, strictly smaller than the required
`72682(m-1)+2950000`. QED.

The theorem concerns the frozen published sufficient inequality, not
every possible improved endpoint test. It is a uniform obstruction, not
a new computation of the already frozen dynamic program.

## 4. Reaching the tail without a large valuation

Let `T_0,...,T_e` be any positive feasible prefix after `P`, and let its
entry slack be `delta_e=B_e-T_e`.

### Lemma 3. Bounded ramp and an explicit hitting bound

If `delta_e>=1`, extend by

\[
T_{e+h}=\min\{T_e+3h,\ B_{e+h}-1\}\qquad(h\ge1).
\tag{12}
\]

All these valuation increments belong to `{1,2,3}`. The profile reaches
slack one and then stays there. It reaches slack one by

\[
h_*\le\left\lceil\frac{5(\delta_e-1)}7\right\rceil.
\tag{13}
\]

If `delta_e=0`, one or two successive valuations equal to one reach
slack one; after that use the barrier increments to retain that slack.

**Proof.** Formula (12) is equivalent to the recursive choice
`T_(i+1)=min(T_i+3,B_(i+1)-1)`, because barrier increments are at most
two. When slack is at least one, both candidates exceed `T_i`, and their
minimum is at most `T_i+3`. Once slack one is reached, the barrier branch
is selected forever.

Before clipping, the slack at step `h` is
`delta_e+B_(e+h)-B_e-3h`. Since `3^5<2^8`, `kappa<8/5`; hence

\[
B_{e+h}-B_e\le\lceil h\kappa\rceil
\le\lceil8h/5\rceil,
\quad
\delta_e+B_{e+h}-B_e-3h
\le\delta_e-\lfloor7h/5\rfloor.
\]

At the integer in (13) this is at most one, proving the hitting bound.
If the initial slack is zero, a valuation one keeps it zero across a
barrier increment one and makes it one across a barrier increment two.
There are no consecutive barrier increments one, so this takes at most
two steps. QED.

### Theorem 4. A bounded-valuation obstruction after any short guarded prefix

Suppose `L>=3500` and `0<=e<=floor(L/6)`. Every feasible prefix
`T_0,...,T_e` has a positive formal completion with all of the following
properties:

1. The prefix through `e` is preserved exactly.
2. Every valuation after that prefix is in `{1,2,3}`, including the
   final valuation that sets `T_m=B_m`.
3. All barriers hold and the declared critical total is attained.
4. A slack-one tail starts at some boundary `a<=d` with `a<2L/3`.
5. Its real endpoint is strictly inside the same central band.
6. Its optimized published interrupted score fails the required threshold.

This applies to every nonbase certified progression member. If the given
prefix is actual from `z`, actualness is retained **only through that
prefix**.

**Proof.** Positivity of the protected increments gives `T_e>=51+e`.
The bound `kappa<8/5` therefore gives

\[
\delta_e
<\frac35(L+e)-\frac{146}{5}.
\tag{14}
\]

When `delta_e>=1`, Lemma 3 reaches slack one at a boundary satisfying

\[
a\le e+\left\lceil\frac{5(\delta_e-1)}7\right\rceil
<\frac{10e+3L-144}{7}
\le\frac{2L}{3}-\frac{144}{7}<\frac{2L}{3}.
\tag{15}
\]

If `delta_e=0`, use `a<=e+2<=L/6+2<2L/3`. Thereafter keep slack one
through `m-1` and set the final slack to zero. Lemma 3 and (2) verify all
positivity and valuation claims. The horizon leaves room for this
construction: `a<2L/3<d<m-1` in the stated range.

Since `m-1>=17L/8-18`,

\[
35795(m-1)-108477a
>\frac{29971}{8}L-644310.
\tag{16}
\]

At `L=3500` the right side is `12468002.5>12340000`, and its slope is
positive. Hence (5) holds. Theorems 1 and 2 give the endpoint and score
claims. Every nonbase certified parameter has `r>=8` and therefore
`L>=13123>3500`. QED.

The retained auxiliary feasibility conditions also hold in this range.
Clearly `m>=64` and `n<=3L-2`. The bound `kappa>3/2` gives
`(s-t)-m>(L+n)/2-40>36`, as required for the declared `k=9` band.
Moreover (5) gives `H>=245`, so
`W=(Gamma/3)(H-62)-1-2Lambda/3>0`, using `Gamma>1` and
`Lambda<1/12`. Thus the construction has not dropped those conditions.

For the unextended prefix `e=0`, (12) is simply
`T_h=min(51+3h,B_h-1)`. One convenient bound for its tail boundary is
`a<=max(0,ceil((3L-151)/7))`, obtained directly from `kappa<8/5`.
The arbitrary-prefix result is stronger than is needed for that example.

### Corollary 4.1. The finite word also passes every pointwise run bound

For `e=0`, encode the completed formal valuation word as shortcut bits
starting from `H_r=2z`: an initial zero, then a one and `a_i-1` zeroes
for every valuation `a_i`, and finally the terminal oddness symbol one.
Every zero-run has length at most five, and every one-run has length at
most two. Therefore the entire finite encoded word satisfies the
pointwise necessary inequality from
[EFFECTIVE_RUNS.md](../../structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md),
equation (4):

\[
t+k+6<C(t+1)(r+1+\ln(t+1)),\qquad C=2\cdot10^{16},
\tag{19}
\]

for every constant run of length `k` starting at time `t` in the word.

**Proof.** In `P`, the largest valuation is six, and valuations one
are isolated. The ramp consists of valuations three until its first
hit at slack one. That hit has valuation two or three: its previous
slack is at least two, so its valuation is
`delta_previous+(B_next-B_previous)-1>=2`. Subsequent tail valuations
are the barrier increments, in which ones are isolated. The last
valuation is two or three. Thus zero-runs have length at most five
and one-runs at most two, including both joins and the terminal symbol.
For every such run, `t+k+6<=t+11<C(r+1)(t+1)` for `r>=4`, proving
(19). QED.

This is a statement about the **finite encoded formal word**, not about
the actual parity of its generally nonintegral real intermediate states.
It shows that retaining both the zero-run and one-run consequences of
the imported source estimate does not eliminate this formal control.
The bounded-run assertion is not extended to an arbitrary protected
prefix, where a run crossing the boundary could have begun much earlier.

## 5. Growing actual prefixes and persistent occupation

The universal quantifier over the protected prefix is essential. In
particular, any separately proved actual guarded prefix of length
`e(r)=o(L(r))` is eventually within Theorem 4. An initial source estimate
of order `r/log r` therefore does not, by itself, rule out these later
formal continuations. This conclusion needs no assumption on the
valuation pattern of that actual prefix.

There are also examples with protected actual prefixes of arbitrarily
large length. The established rescaled source isometry
`h(j)=(x(j)+5)/2` is a bijection modulo every power of two. A fixed finite
positive valuation word `A` of total `w` after `P` specifies one odd
source class for `x(j)` modulo `2^(w+1)`, including terminal oddness.
It therefore specifies one class for `h(j)`, and hence for `j`, modulo
`2^w`. That class has arbitrarily large ordinary representatives. At
sufficiently large representatives, all cumulative sums of the fixed
word are below the barriers and `|A|<=L/6`, since `L` tends to infinity.
Applying Theorem 4 preserves that entire actual prefix. This proves an
arbitrarily growing-prefix statement along a sequence of parameters; it
does not substitute a fixed-word density for a moving-horizon theorem.

The tail also supplies substantial shallow occupation. With the nested
counts `E_v` through the original cut, write
`Omega=8E_0+4E_1+2E_2+E_3`. Then

\[
E_3\ge d-a,\qquad\Omega\ge7(d-a),\qquad
R_d\ge\frac\alpha2(d-a)-\frac3{10}.
\tag{17}
\]

Indeed every position strictly after `a` and at most `d` has slack one;
its occupation weight is seven and its reciprocal coefficient is
`f_i/2`. Applying (3) to this one interval proves the last bound. Using
`a<2L/3`, `L<8(m+17)/17`, and `d>=3m/4-3/4` gives

\[
d-a>\frac{89}{204}m-\frac{73}{12},\qquad
\Omega>\frac{623}{204}m-\frac{511}{12}.
\tag{18}
\]

Thus bounded future valuations and a growing actual initial prefix remain
compatible with formally large shallow occupation, a central-band real
endpoint, and complete failure of the published score. The conclusions
are not an occupation upper bound, an actual survivor construction, or
a contradiction to the newly proved actual prime-escape requirements.

## 6. Consequence for the next proof target

The immediate large-valuation profile may be excluded by source
arithmetic. The bounded ramp shows that this fact cannot be promoted to
an affordable-cover theorem, or to a shallow-occupation upper bound,
without additional use of the source. Valuations bounded by three do
not prevent the obstruction. Nor does retaining an arbitrary actual
prefix throughout a fixed positive fraction `L/6` of the subsequent
odd positions.

The useful remaining target must constrain sustained cumulative drift,
the full growing source congruence, or an equivalent global quantity.
It must either contradict a necessary occupation/escape condition or
force an actual score-passing schedule. The preserved conditional
benchmarks and the short-restart witness are in
[PROVENANCE_AND_TARGETS.md](PROVENANCE_AND_TARGETS.md).

## Verification scope

`verify_delayed_ramp.py` checks the rational constants, bounded-ramp and
zero-slack joins, full-horizon real band inequalities by exact integer
arithmetic, and deletion of the delayed tail from the published score.
It includes small independent schedule enumerations, representative
large formal profiles, and a negative cost control. Its selected `L`
values are finite algebra controls; they do not materialize a nonbase
certified source or certify a post-prefix actual trajectory. The ordinary
proofs above establish the uniform statements. `validation.json` records
the checks actually run and their source hashes; no Lean or historical
suite replay is claimed.
