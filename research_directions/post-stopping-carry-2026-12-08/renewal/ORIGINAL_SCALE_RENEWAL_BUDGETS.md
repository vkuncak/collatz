# Original-scale renewal budgets after the first stopping time

Date: 8 December 2026. Baseline: merged PR #32,
`4a8096f4d986e6d04879616b3adec24a1005d384`.

## Result, provenance, and remaining obligation

This note proves a quantitative upper bound for carry accumulated **after**
the first adaptive stopping time, by partitioning the remaining visits
into successive static-barrier stopping blocks. Every block retains the
original coefficient and target. Its bound depends on its length and
undershoot, and includes a truncated final block.

A concrete consequence is that at most `m/40` renewal blocks of length
at most four would give the desired `m/60` upper bound. The stronger
weighted version also permits short blocks with a sufficiently large
undershoot. The required actual-source count or weighted budget is not
proved uniformly here. These are upper estimates and sufficient
certificates, not a completed contradiction.

The root researcher first proposed in this round that a complete
static-barrier block, including its anchor, costs at most `f_a/3`.
The proofs below recover that observation and refine it by keeping the
terminal undershoot, original entry depth, and short-block cost per visit.
No earlier chat-only announcement is used as an unproved premise.

There is also a sharp limitation of the inherited early-source engine:
after the first stop, every guarded continuation in the retained horizon
automatically satisfies the numerical scalar Yu envelope and every
constant-parity-run inequality beginning after that stop. Thus reusing
those pointwise inequalities cannot supply the missing later-entry
restriction. The crossing run itself is excluded from this redundancy
statement when it begins before the stop.

## 1. Fixed source, target, normalization, and horizon

Retain

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
z=(3^{L+2}+13)/128,\qquad y_0=z,\\
2^{a_{i+1}}y_{i+1}=3y_i+1,\qquad
S_i=\sum_{k=1}^i a_k,\\
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad p=16,\quad S_p=51,\\
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d.
\end{gathered}                                                   \tag{1}
\]

The shortcut clock starts at `2z`; checkpoint `y_i` occurs at time
`1+S_i`. Put

\[
\begin{gathered}
\kappa=\log_2 3,\quad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\\
\theta_i=\{(L+i+2)\kappa\},\quad f_i=2^{-\theta_i}\in(1/2,1),\\
\delta_i=U_i-S_i,\qquad
\Gamma_i=\frac{3^{L+i+2}}{2^{L+7+S_i}}=2^{\delta_i}/f_i.
\end{gathered}                                                   \tag{2}
\]

The exact source cofactor and carry are

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\qquad
e_i=\frac{2^LC_i}{3^{L+i+2}}=\frac{y_i}{\Gamma_i}-2^L,
\qquad e_{i+1}-e_i=\frac1{3\Gamma_i}.                            \tag{3}
\]

The whole word is actual only with the full source condition, equivalently
`v2(3^(L+i+2)+C_i)=S_i+7` at a complete terminal checkpoint. Positive
integral cofactors alone do not imply it. The actual original-target
guard equivalence is used only in its established range
`r>=4, n<=3L-2`; our horizon lies in that range.

The carry upper estimates through `q` require guards through `q` but
no assumed future critical total or central endpoint. The inherited
feasible loss-test hypotheses, and then the full endpoint contract,
are retained when invoking the ensuing contradiction transfer.

## 2. Static-barrier blocks and exact entry data

At a guarded anchor `a`, define

\[
\tau(a)=\min\{i>a:S_i>U_a\}.
\tag{4}
\]

Positive valuations ensure existence. For a complete block put
`b=tau(a)`. For a block cut off at the exposed horizon put
`b=min(tau(a),q+1)`. In either case set

\[
\ell=b-a-1,\qquad t=\ell+1,\qquad
u=U_a-S_{b-1},\qquad \delta=U_a-S_a.
\tag{5}
\]

The block consists of the `t` visits `a,...,b-1`; its carry increment
is `e_b-e_a`. It satisfies `u>=0` and `delta>=u+ell`. When `ell=0`,
one has `u=delta` exactly. No valuation or guard at `b` is needed to
determine this block's carry.

### Lemma 1. Automatic interior guards and the original next entry

Every checkpoint inside the block is guarded. If `b=tau(a)`, define the
positive overshoot

\[
\Omega=S_b-U_a=a_b-u\ge1.
\tag{6}
\]

Then, with the original normalization unchanged,

\[
\boxed{
\Gamma_b=\frac{3^t}{f_a2^\Omega},\qquad
\delta_b=U_b-U_a-\Omega.}
\tag{7}
\]

Consequently the next entry is guarded exactly when
`Omega<=U_b-U_a`. Original coefficient guards along the whole partition
need only be checked at its anchors.

**Proof.** For `0<=h<=ell`, one has `S_(a+h)<=U_a<=U_(a+h)`.
Thus `Gamma_(a+h)>1`; (3) gives
`y_(a+h)>2^L Gamma_(a+h)>N` for an actual word. Intermediate shortcut
states stay above the smaller adjacent odd endpoint.

At a completed stop, `S_b-S_a=delta+Omega`, so

\[
\Gamma_b=\Gamma_a\frac{3^t}{2^{\delta+\Omega}}
=\frac{3^t}{f_a2^\Omega}.
\]

Subtract `S_b=U_a+Omega` from `U_b` for the second identity. The
guard statement follows. If an actual renewal anchor first violates
the barrier within the retained horizon, the previously established
first-crossing implication supplies an original-target descent; this
note does not reprove its logarithmic-form input. QED.

The entry carry contribution is therefore exactly

\[
e_{b+1}-e_b=\frac{f_a2^\Omega}{3^{t+1}}.                         \tag{8}
\]

This formula displays the overshoot cost explicitly. An upper bound for
the preceding block does not replace the factor `2^Omega` by one.

## 3. A sharp block upper bound

### Theorem 2. Length and undershoot budget

For the complete or truncated block in (5),

\[
\boxed{
e_b-e_a\le Q(a,b):=
\frac{f_a}{3}\left[
2^{-\delta}+2^{1-u-\ell}\bigl(1-(2/3)^\ell\bigr)
\right].}
\tag{9}
\]

Define

\[
\phi_\ell=2^{-\ell}-\frac2{3^{\ell+1}}
=2^{-\ell}\bigl(1-(2/3)^{\ell+1}\bigr).
\tag{10}
\]

Then

\[
\boxed{
e_b-e_a\le Q(a,b)\le f_a2^{-u}\phi_\ell
\le f_a/3<1/3.}
\tag{11}
\]

The first bound is sharp given the entry data, length, and terminal
undershoot among formal positive words. The first three relaxed costs
`phi_0,phi_1,phi_2` are `1/3,5/18,19/108`.

**Proof.** Write `w_h=S_(a+h)-S_a`. Positivity of the remaining
`ell-h` valuations gives

\[
w_h\le\delta-u-\ell+h\qquad(1\le h\le\ell).
\]

The anchor contributes `f_a2^(-delta)/3`. The remaining visits contribute

\[
\frac{f_a2^{-\delta}}3
\sum_{h=1}^{\ell}\frac{2^{w_h}}{3^h}
\le\frac{f_a2^{1-u-\ell}}3\bigl(1-(2/3)^\ell\bigr),
\]

proving (9), including the empty sum at `ell=0`. Since
`delta>=u+ell`, the bracket in (9) is at most
`3*2^(-u)*phi_ell`. Also

\[
\phi_\ell-\phi_{\ell+1}
=2^{-\ell-1}-4\,3^{-\ell-2}>0,
\]

because `(8/9)(2/3)^ell<1`. Hence `phi_ell<=phi_0=1/3`,
and (11) follows.

For `ell>=1`, the interior word
`(delta-u-ell+1,1,...,1)` attains all the cumulative upper bounds.
It has total `delta-u`. For a complete block, append valuation
`u+Omega` to stop at `U_a+Omega`; choosing `Omega=1` even preserves
the next formal guard. For `ell=0`, the anchor contribution is exact.
These are formal sharpness examples, not claims of source reachability.
QED.

All coefficients in (7)--(11) are the coefficients in (2). No new target,
initial carry, or local coefficient one has been introduced.

## 4. The whole-cut and post-stop renewal ledgers

Start with `a_0=p`. While `a_j<=q`, set

\[
b_j=\min\{\tau(a_j),q+1\};
\]

if `b_j<=q`, let `a_(j+1)=b_j`; otherwise stop. This partitions exactly
the `d+1` visits `p,...,q`. Let `K` be the number of blocks, and attach
`ell_j,u_j,delta_j` as in (5) to each, including the final truncated block.
Assume the actual source remains guarded at all those anchors, equivalently
through `q` by Lemma 1 and the inherited guard equivalence.

### Theorem 3. Original-scale weighted renewal upper bound

The desired exposed carry satisfies

\[
\boxed{
\mathcal E:=e_{q+1}-e_{p+1}
\le\sum_{j=0}^{K-1}Q(a_j,b_j)-\frac1{3\Gamma_p}
\le\sum_{j=0}^{K-1}f_{a_j}2^{-u_j}\phi_{\ell_j}
 -\frac1{3\Gamma_p}
<\frac K3.}
\tag{12}
\]

Thus `K<=m/20` is one sufficient certificate for `mathcal E<=m/60`.
The weighted bounds in (12) can pass when this crude count condition fails.

**Proof.** The blocks telescope from `e_p` to `e_(q+1)`. Subtract the
single initial anchor contribution `e_(p+1)-e_p=1/(3Gamma_p)`, then
apply Theorem 2. Strictness of `f_a<1` gives the last comparison. QED.

### Corollary 3.1. Carry after the first source stop

Let `tau=tau(p)`. The frozen source theorem proves `tau<q` and

\[
0\le e_\tau-e_{p+1}<\eta_r:=2^{-J_r},\qquad
J_r=\left\lfloor
\frac{\lfloor84r/53\rfloor-6}
{\operatorname{bitlength}(6\cdot10^{16}(r+1))}
\right\rfloor.
\tag{13}
\]

The blocks `j>=1` in (12) begin at this stop. If they remain guarded,

\[
\boxed{
0\le e_{q+1}-e_\tau
\le\sum_{j=1}^{K-1}Q(a_j,b_j)
\le\sum_{j=1}^{K-1}f_{a_j}2^{-u_j}\phi_{\ell_j},}
\tag{14}
\]

and hence

\[
\mathcal E<\eta_r+
\sum_{j=1}^{K-1}f_{a_j}2^{-u_j}\phi_{\ell_j}.
\tag{15}
\]

**Proof.** Telescope only the blocks beginning at `tau` and use the
previous actual-source estimate for the disjoint initial contribution.
No guard at `q+1` is asserted: its carry is determined by the visit at
`q`. The initial bound alone does not control the sum in (14). QED.

## 5. A concrete certificate allowing many long blocks

Let `B_4` count blocks of length at most four in the partition of
`p,...,q`; the final truncated block is counted according to its actual
length. Put

\[
\lambda=\frac{\phi_4}{5}=\frac{211}{19440}.
\tag{16}
\]

### Theorem 4. Short-renewal upper certificate

Under the same actual guard hypotheses,

\[
\boxed{
\mathcal E\le\lambda(d+1)
 +\left(\frac13-\lambda\right)B_4
 -\frac1{3\Gamma_p}.}
\tag{17}
\]

In particular, `40 B_4<=m` gives

\[
\boxed{
\mathcal E\le\frac m{60}
 -\frac{361m-8440}{777600}
 -\frac1{3\Gamma_p}<\frac m{60}\qquad(m\ge24).}
\tag{18}
\]

The retained `m>=64` satisfies this range. For `m>=2593`, the stated
condition therefore contradicts a feasible failure of the inherited
strict loss test and excludes any compatible full critical central-band
completion. No estimate `40 B_4<=m` is proved for the actual source here.

**Proof.** Both `phi_ell` and `1/(ell+1)` are positive and strictly
decreasing, so their product decreases. A block of length `t=ell+1>=5`
costs at most `phi_ell<=lambda t`. A block of length at most four costs
at most `1/3<=lambda t+(1/3-lambda)`. Summing over the `d+1` visits
and subtracting the initial anchor contribution proves (17).

Since `d<=3m/4`, the proposed short-block budget gives

\[
\lambda(3m/4+1)+(1/3-\lambda)m/40
=m/60-(361m-8440)/777600.
\]

The remainder is positive at every integer `m>=24`. The frozen
necessary condition for loss failure is
`mathcal E>(34703m-12194703)/1800000`; its right side exceeds `m/60`
for `m>=2593`, with numerator margin `176` at that threshold. The full
endpoint hypotheses are retained for the ensuing band conclusion. QED.

### Corollary 4.1. Short blocks with large undershoot are cheap too

In (17)--(18), one may replace `B_4` by the smaller count

\[
B_*:=\#\{j:\ell_j\le3,\ u_j+\ell_j\le4\}.
\tag{19}
\]

**Proof.** Blocks with `ell>=4` already have the stated per-visit
bound. If `u+ell>=5`, then, for `t=ell+1`,

\[
\frac{2^{-u}\phi_\ell}{t}
=2^{-(u+\ell)}\frac{1-(2/3)^t}{t}
\le\frac1{32}\cdot\frac13=\frac1{96}<\lambda.
\]

Here `(1-(2/3)^t)/t<=1/3` follows by averaging a decreasing geometric
series. Only the blocks counted in (19) need the exceptional charge.
QED.

The condition concerns a renewal pattern, not a claim that the ordinary
parameter is randomly distributed among source residue classes. It
allows arbitrarily many longer blocks. The unproved task is an actual
source estimate for (12), (14), `B_4`, or the sharper `B_*`.

## 6. Why the previous pointwise source envelope stops filtering

The frozen actual-source result, imported from the already audited Yu
estimate, states

\[
V_{i+1}+4<C V_i(r+1+\ln V_i),\quad
V_i=S_i+3,\quad C=2\cdot10^{16},
\tag{20}
\]

and for a shortcut parity run of length `k>=1` beginning at clock time
`v`,

\[
v+k+6<C(v+1)(r+1+\ln(v+1)).
\tag{21}
\]

### Proposition 5. Numerical redundancy after the first stop

Let `tau=tau(p)`. Every positive valuation continuation with
`S_i<=U_i` through `n` satisfies (20) at every `tau<=i<n`, regardless
of whether that continuation is actual. Every constant-parity run
contained in this finite continuation and beginning at or after time
`1+S_tau` also satisfies (21) numerically.

**Proof.** The comparisons `3/2<kappa<8/5` give

\[
U_p>L/2+19,\qquad
U_n<4L-19/5,\qquad U_n\le4L-4.
\tag{22}
\]

After the stop, `S_i>=S_tau>U_p`, so `V_i>L/2+22`. Guards give
`V_(i+1)+4=S_(i+1)+7<=4L+3`. Since `r>=4` and `L>=163`,

\[
C V_i(r+1+\ln V_i)>5\cdot10^{16}L>4L+3.
\]

Thus (20) is automatic. For a run as specified, include the known
terminal oddness symbol at time `1+S_n` if it belongs to the run.
Then `v+1>L/2` and `v+k-1<=1+S_n`, so its left side is at most
`S_n+8<=4L+4`,
while its right side again exceeds `5*10^16 L`. This proves (21).
QED.

This proposition does not discard the source congruence, establish
actualness of a formal path, or handle a long run that begins before
the first stop. It says exactly that these already available numerical
inequalities add no restriction to guarded later entries in this horizon.
An improved or amortized source theorem could still do so.

## 7. Sharpness controls and the scope of a later-entry claim

A large entry coefficient does not by itself protect the next interior
visit. At an anchor with `delta>=1`, the formally allowed next valuation
`a_(a+1)=delta` gives `S_(a+1)=U_a` and

\[
\Gamma_{a+1}=3/f_a,\qquad
e_{a+2}-e_{a+1}=f_a/9.
\tag{23}
\]

This contribution does not decay with the original entry depth. A
source-aware restriction on that valuation is needed to infer more.

The renewal upper bound is exactly attained on formal constant-slack
zero and one tails. For slack zero every block has length one and costs
`f_a/3`. For slack one, write `v_i=U_(i+1)-U_i`, which is one or two.
If `v_a=2`, the block has length one, `u=1`, and exact cost `f_a/6`.
If `v_a=1`, the next increment is two because `kappa>3/2`; the block
has length two, `u=0`, and exact cost `5f_a/18`. A truncated final
block also has equality in (9).

For a slack-one tail of `T` visits, its exact carry is

\[
\frac16\sum f_i\ge\frac16\left(\frac{7159}{10000}T-\frac35\right).
\tag{24}
\]

It therefore has linear renewal cost and at least `ceil(T/2)` blocks.
All the post-stop numerical run inequalities in Proposition 5 can hold
for such formal tails. These controls do not assert actual reachability
for the prescribed source; the separate arithmetic work in this round
imposes further restrictions on long constant-slack actual segments.
No source-independent iteration of the sharp budget inequality alone
can turn (24) into a sublinear bound.

## 8. Dependencies and finite verification scope

The imported identities, original guard transfer, initial source bound,
phase estimate, and run inequality are in the frozen files:

- `research_directions/source-occupation-2026-12-08/occupation/CARRY_TELESCOPING_AND_OBSTRUCTIONS.md`;
- `research_directions/residual-carry-lifting/BEATTY_CARRY_PRUNING.md`;
- `research_directions/source-carry-upper-bound-2026-12-08/precision/PRECISION_STOPPED_CARRY.md`;
- `research_directions/source-occupation-2026-12-08/source/SOURCE_TIME_AND_SHALLOW_ENTRY.md`;
- `research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md`.

The companion `verify_renewal.py` checks exact small positive block
optimizations, undershoot and entry formulas, whole-word partition and
carry indexing, the short-block charge and threshold constants,
formal constant-slack sharpness controls, and numerical redundancy of
the source envelope. All rational comparisons are exact. Formal controls
are not claimed to be actual nonbase trajectories; the precision agent
owns this round's separate actual base stopping certificate.

Written proofs establish the uniform statements. Finite checks do not
verify Yu or Rhin, replay Lean, establish the missing source renewal
budget, or prove the full `m/60` bound.
