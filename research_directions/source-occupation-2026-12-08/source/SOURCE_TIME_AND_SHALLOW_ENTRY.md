# Source-sensitive time bounds and a growing shallow-free prefix

Date: 8 December 2026. Baseline: merged PR #30,
`913aeaf033f797d4ae8affca5af1586c51fec18e`.

## Result and scope

An existing source-sensitive theorem of Yu, in its already audited
repository specialization, gives a uniform initial segment with **no
shallow visits** for the prescribed residual source. Its length after
the certified sixteen-valuation prefix is asymptotic to

    (ln 3) r / ln r.

The conclusion does not assume that the later original-target guards
hold: those guards follow on this initial segment. A completely integer
lower bound is also given. At the first nonbase certified parameter it
certifies 243437817695702 further odd steps without shallow visits.
This enormous absolute count remains `o(m)` at the relevant horizon
`m=Theta(3^r)`, and does not contradict the necessary linear occupation.

The immediate formal slack-one family from the preceding cap analysis
is excluded throughout the certified source progression. Delayed entry
remains open. We also isolate why the imported pointwise run estimate
cannot alone provide the missing amortized occupation bound: after a
specified elapsed-time threshold its consequence is weaker than the
existing barrier, and bounded valuation increments satisfy it
automatically.

The earlier chat announcement is preserved in
[CHAT_PROVENANCE.md](CHAT_PROVENANCE.md). This note supplies its proof and
the growing-window extension. No frozen source or historical receipt is
modified, and no new proof of Yu's theorem is claimed.

## 1. Retained source, clocks, and the imported inequality

Retain

\[
r=4+2^{54}j,\quad j\ge0,\qquad
L=2\cdot3^r+1,\quad N=2^L-1,\quad
z=\frac{3^{L+2}+13}{128},\quad H_r=2z.
\tag{1}
\]

The actual positive odd checkpoints start at `y_0=z`, with

\[
2^{a_{i+1}}y_{i+1}=3y_i+1,\quad a_{i+1}\ge1,\quad
S_i=\sum_{k=1}^i a_k.
\]

The fixed actual prefix is

    P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),
    p=16, S_p=51.

The shortcut map divides an even input by two and maps an odd input to
`(3x+1)/2`. Its clock in this note starts at `H_r`. The first step reaches
`z`, and `y_i` occurs at shortcut time

\[
t_i=1+S_i.
\tag{2}
\]

The horizon and barriers are unchanged:

\[
n=\lfloor17L/8\rfloor,\quad m=n-16,\quad
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\delta_i=U_i-S_i,\qquad\kappa=\log_2 3.
\tag{3}
\]

A shallow visit means `delta_i<=3`; in a feasible prefix its slack is
also nonnegative. The theorem below actually rules out `S_i>=U_i-3`,
including a possible barrier violation, on its stated initial segment.

**Imported theorem.** Put `C=2*10^16`. If `k>=1` equal shortcut parity
bits start at time `t` of the actual canonical source `H_r`, then

\[
t+k+6<C(t+1)\bigl(r+1+\ln(t+1)\bigr).
\tag{4}
\]

This is equation (4) of the frozen
[EFFECTIVE_RUNS.md](../../structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md).
It retains the original-source dependence and was proved there from
Kunrui Yu's *Linear forms in p-adic logarithms III*, Compositio
Mathematica 91 (1994), 241--276, introductory theorem on pp. 241--242.
That source records its primary-source audit, exact cofactor height,
nonvanishing, and integer constant. We reuse the established statement;
this round does not claim a fresh primary-source audit or numerical
verification of the imported theorem. All logarithms without subscript
in this note are natural.

## 2. The exact moving-time recursion

Define

\[
V_i=S_i+3=t_i+2.
\]

### Theorem 1. Every subsequent actual valuation obeys a scalar bound

For every `i>=p`, without an assumed later target guard,

\[
\boxed{\quad
V_{i+1}+4<C V_i\bigl(r+1+\ln V_i\bigr),\qquad V_p=54.
\quad}
\tag{5}
\]

**Proof.** If `a=a_(i+1)>=2`, the odd shortcut step at `y_i` is followed
by an even run of length `a-1`. Its starting time is
`t=S_i+2=V_i-1`. Hence `t+1=V_i`, while

\[
t+(a-1)+6=S_i+a+7=V_{i+1}+4.
\]

Equation (4) gives (5). If `a=1`, then `V_(i+1)+4=V_i+5`, which is
strictly smaller than the right side for `r>=4`, `V_i>=54`, and the
displayed `C`. Thus no empty even run is inserted into (4). QED.

### An exact integer envelope

For a positive integer `x`, write `b(x)=bit_length(x)`, so
`ln x < b(x) ln 2 < 7b(x)/10`. Define integers

\[
M_0=54,\qquad
M_{h+1}=\frac C{10}M_h
  \bigl(10(r+1)+7b(M_h)\bigr)-5.
\tag{6}
\]

Then

\[
V_{p+h}\le M_h\qquad(h\ge0).
\tag{7}
\]

**Proof.** The function `x(r+1+ln x)` is increasing for `x>=54`.
If `V_(p+h)<=M_h`, (5) and the strict logarithmic majorant imply
`V_(p+h+1)+4<J`, where `J` is the integer product in (6) before
subtracting five. Therefore `V_(p+h+1)<=J-5=M_(h+1)`. The initial
case is equality. The elementary inequality `ln 2<7/10` follows, for
example, by comparing 2 with the first five terms of the exponential
series at `7/10`. QED.

Consequently `M_h<U_(p+h)` is an exact finite certificate of
`delta_(p+h)>=4`. This recursive envelope can improve finite cutoffs;
it does not remove the moving logarithmic height charge in (5).

## 3. A uniform growing window without shallow visits

Put

\[
A_r=3^r+21,\qquad
D_r=C\bigl(r+1+\ln A_r\bigr),\qquad
H_r^{\rm early}=
\left\lfloor\frac{\ln(A_r/54)}{\ln D_r}\right\rfloor.
\tag{8}
\]

Here the superscript distinguishes the integer window length from the
canonical source `H_r` in (1). One has `A_r>54` and `D_r>1` for `r>=4`.

### Theorem 2. Source-sensitive shallow-free window

For every certified parameter and every integer
`1<=h<=H_r^early`, the actual trajectory satisfies

\[
\boxed{\quad
S_{p+h}\le U_{p+h}-4,\qquad\delta_{p+h}\ge4.
\quad}
\tag{9}
\]

In particular, the first shallow visit after `p` cannot have index
smaller than `p+H_r^early+1`. Every original-target guard holds through
this initial window. No full survivor or later guard is assumed.

**Proof.** Since `kappa>3/2`, for every `i>=17`,

\[
U_i>\frac L2+\frac{3i}{2}-5
\ge\frac L2+\frac{41}{2}=3^r+21=A_r.
\tag{10}
\]

We induct on `h`. Initially `V_p=54<A_r`. If
`h<=H_r^early`, then `54D_r^h<=A_r`. The induction hypothesis and
(5) give

\[
V_{p+h}+4
<C V_{p+h-1}(r+1+\ln V_{p+h-1})
\le D_r V_{p+h-1}\le54D_r^h\le A_r.
\]

Thus `V_(p+h)<A_r<U_(p+h)`. Since `V=S+3` and both `S,U` are
integers, (9) follows. This is an induction on the actual trajectory,
not a conditional argument requiring the future barriers in advance.

For completeness, `H_r^early<r`: one has `A_r/54<3^r` and `D_r>3`.
Thus all these indices are below the retained `n`. The fixed prefix
also obeys its barriers, since `S_i<=51` there and
`U_i>=U_0>L/2-5>51` for `L>=163`. The original-target guard theorem
therefore applies. Alternatively, use the exact positive normalized
state identity: `y_i/Gamma_i>2^L`, while
`Gamma_i=2^(delta_i+theta_i)>1` and `0<theta_i<1`. The new checkpoints
even have `Gamma_i>16`. Intermediate shortcut states cannot be below
both adjacent odd endpoints. QED.

### Corollary 2.1. An entirely integer lower bound

Let `b_r=bit_length(r)=ceil(log_2(r+1))`. The number

\[
\boxed{\quad
h_r=\left\lfloor\frac{3r-12}{112+2b_r}\right\rfloor
\quad}
\tag{11}
\]

is nonnegative and satisfies `h_r<=H_r^early`. Hence (9) holds for
every `1<=h<=h_r` without evaluating an enormous source or a real
logarithmic floor.

**Proof.** Since `3^r+21<2*3^r` and `ln2<1`, `ln3<2`,

\[
\ln A_r<2(r+1),\qquad
D_r<6\cdot10^{16}(r+1)<2^{56+b_r}.
\]

For `h<=h_r`,

\[
54D_r^h<2^{6+(56+b_r)h}
\le2^{3r/2}<3^r<A_r,
\]

where `3^2>2^3` gives the penultimate comparison. This implies the
claimed integer-floor inequality. QED.

At the first nonbase parameter `r=4+2^54=18014398509481988`, (11)
gives

    h_r=243437817695702.

Thus indices through `243437817695718` are shallow-free; the earliest
index not excluded by this integer certificate is `243437817695719`.
These are lower-bound certificates, not assertions that entry occurs
at the next index.

### Asymptotic size and its limitation

From (8),

\[
\ln(A_r/54)=r\ln3+O(1),\qquad
\ln D_r=\ln r+O(1),
\]

so

\[
H_r^{\rm early}\sim\frac{(\ln3)r}{\ln r},\qquad
\frac{H_r^{\rm early}}m\longrightarrow0.
\tag{12}
\]

This uses `m=(17/4)3^r+O(1)`. The new window comes from applying the
existing estimate to each exact next valuation and the known prefix,
not from a stronger imported logarithmic-form theorem.

Removing `o(m)` possible visits does not contradict the established
positive linear shallow-occupation lower bound. The theorem does not
prove a score-passing cap cover, a weighted occupation upper bound,
or exclusion of the critical central band.

## 4. The immediate slack-one obstruction is not actual

### Corollary 3. Exclusion of the explicit immediate profile

No certified actual trajectory satisfies
`S_(p+h)=U_(p+h)-1` for every new exposed position of the immediate
slack-one family from the preceding cap obstruction.

**Proof.** Its first new valuation would be

\[
a_{17}=U_{17}-52
=\lfloor(L+19)\kappa\rfloor-L-59>3^r-31.
\tag{13}
\]

Theorem 1 at `i=p` gives, when written in terms of `a_17`,

\[
a_{17}+58<54C(r+1+\ln54)
<1080000000000000000\,(r+5).
\tag{14}
\]

The strict bound `ln54<4` follows from the positive exponential
series at 4. At `r=42`,

\[
3^{42}-31-1080000000000000000\,(42+5)
=58658989131512359178>0.
\]

Multiplying the exponential by three dominates each subsequent linear
increment, so (13)--(14) are incompatible for all `r>=42`.
Every nonbase member of the certified progression is in this range.
For `r=4`, exact evaluation of the prescribed source and seventeen odd
steps gives `a_17=2`, whereas (13)'s equality requires 66. This checks
the only remaining parameter. QED.

This is the chat deduction recorded in `CHAT_PROVENANCE.md`, now proved
with its clocks and base case explicit. It removes one deliberately
severe formal control. It does not remove a delayed low-slack family.

## 5. Why the same pointwise bound does not amortize at late times

The difficulty is visible directly in (5), before any conjectural
distribution of valuations is introduced.

### Proposition 4. A threshold after which the scalar bound is redundant

On the retained horizon, the barriers imply `S_(i+1)<4L`. If

\[
V_i\ge\frac{4L+7}{C(r+1)},
\tag{15}
\]

then **every** positive next valuation satisfying that next barrier
automatically satisfies the inequality in (5).

**Proof.** The next barrier gives
`V_(i+1)+4=S_(i+1)+7<4L+7`. Under (15), this is at most
`C V_i(r+1)`, which is strictly less than
`C V_i(r+1+ln V_i)` because `V_i>=54`. The budget `S_(i+1)<4L`
follows from `kappa<8/5` and the fixed
`n=floor(17L/8)`, exactly as in the preceding actual-order theorem.
QED.

Thus at elapsed times of order `L`, the imported consequence allows an
`O(Lr)` height charge while only `O(L)` total valuation is available.
Reapplying it at successive entries does not yield a smaller total
budget; the already accumulated height is paid again each time.

There is also a pointwise obstruction before this threshold. Any
formal sequence with `1<=a_(i+1)<=3` and `V_i>=54` satisfies

\[
V_{i+1}+4\le V_i+7
<C V_i(r+1+\ln V_i).
\tag{16}
\]

For example, starting from the retained totals at `p`, the bounded ramp

\[
S_{i+1}=\min\{S_i+3,U_{i+1}-1\}
\tag{17}
\]

has positive increments at most three and stays within every barrier.
Once it reaches slack one it follows slack one. This observation is
about a formal profile and does not assert its source congruence. It
shows that (5) and the barriers alone admit repeated late shallow
visits; they cannot force a sublinear occupation upper bound.
The component's separate
[formal-continuation analysis](../cover/DELAYED_BOUNDED_RAMP.md) proves
stronger endpoint and cap-score properties after any protected feasible
prefix through at most `floor(L/6)` additional odd positions. Our
`o(m)` initial window eventually lies within that range. That result
still does not assert actualness after the protected prefix.

The next missing statement must control a joint source-dependent
quantity across entries or resets, rather than summing (5). A proposed
carry potential with total boundary cost `o(m)` would be relevant if
proved, but no such potential or source-dependent amortized inequality
is established here.

## Verification and dependency boundary

`verify_source_entry.py` checks the shortcut/odd clocks, exact source
base case, integer envelopes and logarithmic certificates, finite
window inequalities, the r=42 comparison and its propagation algebra,
and the pointwise redundancy controls. Its receipt binds this note,
the chat provenance, the report fragment, its driver, and frozen inputs.
These are exact finite controls; the ordinary proof supplies the
uniform statements. The imported Yu theorem is not numerically
verified, no nonbase full trajectory is constructed, and no previous
verification suite or Lean proof is replayed.
