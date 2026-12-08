# Endpoint exclusion with interrupted cumulative envelopes

Date: 8 December 2026. Baseline: `b0234f391236798f318f0de75df55c8f0448aee7`.

## Result and scope

The initial-envelope theorem in [ENVELOPE_EXCLUSION.md](family/ENVELOPE_EXCLUSION.md)
allows arbitrary early exits from the old pair language, provided every
exposed cumulative total obeys one cap. This note permits that cap to
restart at any number of declared positions. Valuations outside the capped
intervals remain arbitrary. The result is an attained maximum over a full
formal family, followed by an explicit exclusion of the unchanged central
band. Every actual word in that family is included, but membership of the
prescribed actual trajectory is not proved.

An especially simple consequence is available for every nonbase member
of the certified progression: partition the first
`K = 2 floor(3m/8)` remaining odd positions into at most `floor(m/200)`
consecutive blocks of positive even lengths. If each block satisfies its
own cap (2), no completion with the critical total and all barriers reaches
the central band. Thus exits from an earlier cap are allowed at the block
boundaries. The restart budget is proved, not an estimate from sampled
orbits. It does not assert that the actual word admits such a partition.

## 1. Unchanged source and endpoint contract

Use the definitions and all feasibility hypotheses of
[LONG_SWITCH_EXCLUSION.md](../occupation-and-switch-extensions-2026-12-08/LONG_SWITCH_EXCLUSION.md),
Sections 1--3, and the report's `grow:contract`:

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
z=(3^{L+2}+13)/2^7,\quad T_0=L+7,\quad\kappa=\log_2 3,\\
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad p=16,\quad t=51,\\
U_i=\lfloor(L+i+2)\kappa\rfloor-T_0,\quad
n=\lfloor17L/8\rfloor,\quad s=U_n,\quad m=n-p,\\
\Lambda=3^m/2^{s-t},\qquad
\Gamma=3^{L+n+2}/2^{T_0+s}\in(1,2),\qquad
\Gamma_p=3^{L+p+2}/2^{T_0+t},\qquad\Lambda/\Gamma=1/\Gamma_p,
\qquad\Gamma_0=3^{L+2}/2^{T_0}.
\end{gathered}
\]

Write `x` for the actual odd endpoint of `P`,
`f_i = 2^{-{(L+i+2)kappa}}`, and

\[
H=\sum_{i=p+1}^{n-1}f_i,\quad
A=\Lambda/3+(\Gamma/3)H,\quad a=1+\Lambda,\quad c=62\Gamma/3,
\quad W=A-c-a>0.
\]

The band remains

\[
B_-=a+W/3\le Y-\Lambda x\le a+2W/3=B_+,
\tag{1}
\]

with `Y` odd, `3` not dividing `Y`, and `Y>=N`. Retain
`Gamma_0>1`, `m>=64`, and `s-t-m>=36`. A formal completion has
positive integer valuations, prefix `P`, length `n`, total `s`, and
every barrier `S_i<=U_i`. The complete source congruence, including the
terminal oddness bit, is an additional condition for actualness. The
target stays `N`, and the original guard equivalence is used only in its
established range `r>=4`, `n<=3L-2`.

The frozen rotation estimate is

\[
\alpha h-3/5\le\sum_{i=0}^{h-1}2^{-\{v+i\kappa\}}
\le\beta h+3/5,\qquad
\alpha=7159/10000,\quad\beta=36341/50000.
\]

Its proof and exact finite premises remain in
[AGGREGATE_LOSS_CALIBRATION.md](../source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md).

## 2. Declared intervals and their attained maximum

Choose `J>=1` disjoint intervals of odd-step indices

\[
I_j=\{a_j+1,\ldots,b_j\},\qquad
p\le a_1<b_1\le a_2<b_2\le\cdots\le a_J<b_J\le n-1,
\quad b_j-a_j=2q_j,\quad q_j\ge1.
\]

Adjacent intervals (`b_j=a_{j+1}`) are allowed. Put
`I = union I_j`, `K = |I| = 2 sum q_j`. Let `G` be the number of
nonempty consecutive components of the complement
`{p+1,...,n-1} \ I`. Then `G<=J+1`; if `a_1=p`, then `G<=J`.

The interval constraints are, **at every position of every interval**,

\[
S_{a_j+h}\le V_{a_j+h}:=U_{a_j}-1+\lceil3h/2\rceil,
\qquad 1\le h\le2q_j.
\tag{2}
\]

An endpoint-only bound on each interval is insufficient. Its initial
value is the barrier `U_{a_j}`, not a reset of the original target or an
assertion that the actual entry is on that barrier. No fixed outside
word or suffix is imposed.

### Theorem 1. Exact maximum with arbitrary interruptions

The formal family satisfying (2) is nonempty. Its exact maximum endpoint
is `Lambda x + C_I`, where

\[
\boxed{\quad
C_I=A-\frac\Gamma3\left[H_I-
10\sum_{j=1}^J f_{a_j}\bigl(1-(8/9)^{q_j}\bigr)\right],
\qquad H_I=\sum_{i\in I}f_i.
\quad}
\tag{3}
\]

It is attained by taking `S_i=V_i` on `I` and `S_i=U_i` at every
other free position `p<i<=n`.

**Proof.** The barrier differences satisfy

\[
U_{a+h}-U_a=\lfloor\{(L+a+2)\kappa\}+h\kappa\rfloor
\ge\lfloor3h/2\rfloor.
\]

Since `ceil(3h/2)-1 <= floor(3h/2)`, the proposed cap never exceeds
the barrier. Inside an interval its successive increments are one or
two. At its first position the cap is `U_a+1`, strictly larger than
any possible preceding cumulative sum at `a`. After an interval the
next free barrier is strictly larger than its last cap. These arguments
also cover adjacent intervals, whose next cap may jump upward. At
`p` the preceding sum is the fixed `t<=U_p`; at `n` the fixed terminal
sum is `U_n`. Thus the proposed profile has positive increments, joins
the actual prefix, and has exactly the prescribed length and total.

Every nonterminal cumulative sum contributes the increasing term
`3^{n-1-i}2^{S_i-s}` to the offset. The proposed profile simultaneously
maximizes every permitted coordinate, proving attainment and global
maximality. Its normalized contribution on one interval is

\[
\begin{aligned}
\sum_{h=1}^{2q} f_{a+h}2^{V_{a+h}-U_{a+h}}
&=f_a\sum_{h=1}^{2q}\frac{2^{\lceil3h/2\rceil-1}}{3^h}\\
&=f_a\sum_{v=0}^{q-1}\left(\frac23+\frac49\right)(8/9)^v\\
&=10f_a\bigl(1-(8/9)^q\bigr).
\end{aligned}
\]

Subtract these contributions from the unrestricted ones in `A` to get
(3). In particular, the entire normalized contribution of each capped
interval is strictly less than ten. The estimate does not reset a
source-height cost or rely on a fixed prime dictionary. QED.

## 3. An explicit cost per restart

### Theorem 2. Central-band exclusion for a declared interval cover

Retain the complete contract above. If

\[
\boxed{\quad
(\alpha+2\beta)K-2\beta(m-1)
\ge\frac{153}{5}J+\frac65G+59,
\quad}
\tag{4}
\]

then `C_I<B_-`. Thus no completion in the entire family reaches the
declared band, including any exact-source subfamily or compatible suffix.

In particular, a convenient position-independent sufficient condition is

\[
\boxed{\quad
108477K\ge72682(m-1)+1590000J+3010000.
\quad}
\tag{5}
\]

If the first interval starts at `p`, replace `3010000` in (5) by
`2950000`. For a given schedule, (4) retains the actual number of gaps
and can be stronger.

**Proof.** Put
`R_I=10 sum_j f_{a_j}(1-(8/9)^{q_j})<10J`. The exact central-band
exclusion from (3) is

\[
H_I-R_I-\frac23H>
\frac{62}{3}-\frac2\Gamma-\frac4{3\Gamma_p}.
\tag{6}
\]

The right side is strictly less than `59/3`. Apply the rotation lower
bound separately to the `J` capped intervals and the upper bound to
the `G` complementary intervals. With `H=H_I+H_{I^c}`, this gives

\[
\begin{aligned}
H_I-R_I-\frac23H
&=\frac13H_I-\frac23H_{I^c}-R_I\\
&>\frac{(\alpha+2\beta)K-2\beta(m-1)}3
 -\frac{51}{5}J-\frac25G.
\end{aligned}
\tag{7}
\]

Condition (4) puts the last line at least at `59/3`, proving the strict
inequality (6). Substituting `G<=J+1` or `G<=J` and multiplying by
`50000` gives (5) and its initial-interval version. QED.

When all `b_j<=p+floor(3m/4)`, the loss forced by (2) is already
exposed at the predeclared cut. Its other coordinates have nonnegative
loss. Therefore (4) proves the original aggregate-loss contract for
this class without imposing any trailing valuations.

### Corollary 2.1. Linearly many restarts fit inside the declared cut

For every integer `m>=3049`, put

\[
K=2\lfloor3m/8\rfloor.
\]

Partition the first `K` positions after `p` into `J` adjacent blocks
of positive even lengths, where

\[
1\le J\le\lfloor m/200\rfloor.
\tag{8}
\]

If each block obeys (2), the entire critical-total central band is
excluded. All blocks end by the declared cut. In particular, this
applies to every nonbase certified progression member, for which
`m>=3084`. The base member remains covered by its earlier actual
barrier-failure certificate; no new uniform partition claim is made
at that member.

**Proof.** The complement is one nonempty final interval, so `G=1`.
For integer `m`, `K>=3m/4-7/4`; also `K<=floor(3m/4)` and `K<m-1`
in the stated range. Subtract the right side of (4) from its left
side and use `J<=m/200`. The result is at least

\[
\left[\frac34(\alpha+2\beta)-2\beta-\frac{153}{1000}\right]m
 +2\beta-\frac74(\alpha+2\beta)-\frac{301}{5}
=\frac{4103m-12508611}{200000}.
\]

This is positive for every `m>=3049`, because
`4103*3049=12510047>12508611`. The block partition is permitted
whenever declared: the theorem does not construct it for an actual
word. QED.

### Corollary 2.2. The extension includes exits from every allowed initial cap

For a nonbase member, choose the two-block partition in Corollary 2.1
whose first block has length twelve. Its attained upper profile violates
the maximal initial cap of `ENVELOPE_EXCLUSION.md` at position `p+13`.
Indeed `3^12>2^19` implies `U_{p+12}>=U_p+19`, so that position is
at least `U_p+20`. The initial cap there is
`U_p-1+ceil(39/2)=U_p+19`. The two-block family nevertheless satisfies
the exclusion theorem.

This gives excluded formal words outside every initial envelope in the
allowed range whose constrained positions include `p+13`. The collection
of initial-envelope exclusions together with the new interval exclusions
therefore has strictly more formal coverage. It does not assert inclusion
between every fixed pair of length/schedule parameters or realization of
the maximizing profile by the prescribed source.

## 4. The formal coverage threshold when restarts are sparse

For completeness the exact asymptotic boundary extends to interval
schedules. Consider any sequence of progression members tending to
infinity and schedules on those members with `J=o(m)`. For every fixed
`epsilon>0`, along that sequence:

1. If `K>=(2/3+epsilon)m`, the whole family is below the band eventually.
2. If `K<=(2/3-epsilon)m`, there is an admissible odd `Y` in the band
   and a formal member with endpoint `X` satisfying
   `0<=X-Y<Gamma/6<1/3`.

The second assertion is a near-completion, not exact source congruence,
odd intermediate values, or an actual survivor. The estimates are uniform
in interval positions at fixed `(m,J)`, hence uniform over any specified
bound `J<=j_max(m)=o(m)`. There is no single cutoff common to all possible
sequences described only by `J=o(m)`, and neither assertion supplies an
effective cutoff for an unspecified such sequence.

**Proof.** The uniform rotation-average lemma in
`LONG_SWITCH_EXCLUSION.md`, Section 4, gives, with
`mu=1/(2 log 2)`, for each `eta>0` a constant `M_eta` such that every
interval of length `h` has rotation-sum error at most
`eta h+M_eta`. Summing over `J=o(m)` intervals yields
`H_I=mu K+o(m)`. Also `H=mu m+o(m)` and `R_I<10J=o(m)`.
Consequently (3) and (1) imply

\[
C_I-B_-=\frac{\Gamma\mu}{3}\left(\frac{2m}{3}-K\right)+o(m).
\]

The error is uniform in phases and schedules in the stated sense;
`1<Gamma<2`. The negative linear margin proves the first assertion.
For the second choose the least odd nonmultiple of three `Y` at least
`Lambda x+B_-`. Its excess over this bottom is less than four, and the
band width tends to infinity. The source term gives `Lambda x>N`.
The positive linear margin places the attained maximum above `Y`.

The lower profile `S_{p+h}=t+h` for `1<=h<m`, with terminal total
`S_n=U_n`, is feasible under every interval cap. To see this at
`a_j+h`, use `U_{a_j}>=t+(a_j-p)+1` and `ceil(3h/2)>=h`.
Its offset is `Lambda(1-(2/3)^m)<Lambda<1<B_-`, so it is below `Y`.
Lower the nonterminal coordinates of the attained maximum in increasing
index order, one unit at a time, to reach this minimum. Positive
increments, all upper caps, all barriers, the initial prefix, and the
terminal total are preserved. Each unit changes the endpoint by
`3^{n-1-i}2^{S_i-1-s}<Gamma/6`. Stopping at equality or just before
crossing `Y` gives the stated near-completion. QED.

## 5. What remains to be proved

An actual critical central-band survivor cannot have a declared interval
cover satisfying (4). In particular it cannot admit the consecutive-block
partition (8) with every cap valid. It must violate at least one local
cap in every such proposed partition. This is a quantified necessary
condition, not a theorem constructing or excluding all actual partitions.

A source-specific bound on the number or placement of these violations,
or a further family cover, is the next missing input. Arbitrarily many
restarts cannot be declared free: their exact positive endpoint cost is
visible in (3). Scattered occurrences of the old pairs alone cannot
replace the cumulative caps; the separate
[formal counterfamily](review/SCATTERED_SWITCH_LIMITATION.md) proves this.
Other carry bands, deficient totals, other residual parameters, and a
uniform actual crossing within the safe budget remain unresolved.

## 6. Verification

`verify_interrupted.py` independently enumerates small positive
compositions to check the cap profile, exact maximum, and block
contributions. It separately checks the rational threshold arithmetic,
cut bounds, and a strict-extension example. Its receipt records the
actual finite scope and hashes. Uniform statements rest on the written
proofs, with internal independent review recorded separately. No earlier
receipt is rewritten and no Lean replay is asserted.
