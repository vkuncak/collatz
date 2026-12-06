# Arbitrary multiplier bands, periodicity, and retained-target alternatives

Date: 6 December 2026. This component strengthens the finite band-exit
argument in `collatz_ordinal/coverage_continuation/bands/NOTE.md` using the
distinct-odd-state product inequality from
`collatz_ordinal/rational_bridge/rational_dynamics/REPORT.md`. It changes
neither earlier component. The arguments are elementary paper proofs with
exact finite checks, not new Lean declarations or literature-priority claims.

## 1. Results and scope

For the positive odd accelerated Collatz orbit, the cumulative forward
multiplier has three newly combined consequences:

1. **Every fixed positive multiplier band is exited in finite time.** The
   former restriction that the ratio of its endpoints be less than six is
   removed. Explicit bounds use only rational arithmetic and integer roots.
2. **Bounded cumulative multipliers are equivalent to eventual periodicity.**
   In that case the multipliers tend to zero. Consequently every aperiodic
   positive integer orbit has an unbounded running multiplier maximum,
   with a quantitative lower bound growing as the five-sixths power of
   the number of distinct odd checkpoints.
3. **Keeping the original target gives a sharper finite alternative:**
   descent, an upper-multiplier exit, or a repeated odd state. Combining
   this with the cycle argument gives descent or band exit within another
   explicit bound, for bands of arbitrary ratio.

None of these statements forces the exit to be downward. A downward
multiplier exit also need not pass the offset-sensitive original-target
test. Eventual periodicity permits a hypothetical nontrivial positive
integer cycle. Thus these results do not prove universal convergence,
universal first descent, or a new contiguous numerical verification bound.

## 2. Coordinates and the integer-spacing product

Let `N` be a positive odd integer. Use the unrestricted odd map

\[
X_{j+1}=U(X_j)=\frac{3X_j+1}{2^{e_j}},\qquad
e_j=v_2(3X_j+1),\qquad X_0=N,
\]

including `U(1)=1`. Put

\[
E_j=\sum_{i<j}e_i,\qquad
A_j=\frac{3^j}{2^{E_j}},\qquad A_0=1.
\]

At these odd checkpoints, `A_j` is the reciprocal of the earlier
normalized coordinate `rho`. Multiplying step ratios gives the exact
identity

\[
X_j=N A_j P_j,\qquad
P_j=\prod_{i<j}\left(1+\frac1{3X_i}\right).
\tag{1}
\]

The equivalent additive identity is

\[
X_j=A_j\left(N+\frac13\sum_{i<j}\frac1{A_i}\right).
\tag{2}
\]

Thus the retained offset at this checkpoint is
`z_j=(1/3) sum_{i<j} 1/A_i`, and `rho_j=1/A_j`.

The improvement comes from using integer spacing in the product (1),
instead of bounding every summand in (2) by the same lower multiplier cap.

For every real `x>1`, the finite polynomial identity

\[
\begin{aligned}
&(x+1)(3x)^6-(x-1)(3x+1)^6\\
&\quad=243x^5+675x^4+405x^3+117x^2+17x+1>0
\end{aligned}
\]

proves

\[
\left(1+\frac1{3x}\right)^6<\frac{x+1}{x-1}.
\tag{3}
\]

Suppose `X_0,...,X_{j-1}` are distinct odd integers at least an odd
integer `L>=3`. Sorting them bounds them below by `L,L+2,...,L+2j-2`.
The factors in (1) decrease with their arguments, so for `j>=1`,

\[
P_j^6
\le\prod_{i=0}^{j-1}\left(1+\frac1{3(L+2i)}\right)^6
<\prod_{i=0}^{j-1}\frac{L+2i+1}{L+2i-1}
=\frac{L+2j-1}{L-1}.
\tag{4}
\]

For `j=0`, the corresponding non-strict inequality is equality.
Taking `L=3` yields `P_j^6<=j+1`, strictly for `j>=1`. No statistical
assumption about parities or ordering of the visited states is involved.

## 3. An upper multiplier cap forces a finite event

**Theorem 1 (distinct-state upper-cap bound).** Suppose the first `t>=1`
odd states `X_0,...,X_{t-1}` are distinct and none is one. Let

\[
M_t=\max_{0\le j<t}A_j.
\]

Then

\[
\boxed{(2t+1)^6\le N^6\,t\,M_t^6.}
\tag{5}
\]

**Proof.** Every state is a positive odd integer at least three. The
largest of `t` distinct such integers is at least `2t+1`. For `j<t`,
(1) and (4) give

\[
X_j^6\le (N A_j)^6(j+1)\le (N M_t)^6t.
\]

Apply this to the largest state. ∎

Let `M>=1` be any rational upper cap. Define

\[
T=\left\lfloor\left(\frac{(MN)^6}{64}\right)^{1/5}\right\rfloor+1,
\qquad
B=\left\lfloor\bigl((MN)^6 T\bigr)^{1/6}\right\rfloor.
\tag{6}
\]

These are exact integer roots; floating-point evaluation is not needed.
By construction,

\[
64T^5>(MN)^6,\qquad
(2T+1)^6>(MN)^6T.
\tag{7}
\]

**Corollary 2 (finite upper-cap alternative).** Before index `T`, at
least one of the following occurs: `A_j>M`; `X_j=1`; or an odd state
repeats. This holds also for `N=1`, where the second event occurs at
index zero.

**Proof.** Otherwise the first `T` states satisfy the hypotheses of
Theorem 1 and their multipliers are at most `M`, contradicting (7). ∎

The bound is not claimed to be optimal. The integer condition
`(2T+1)^6>(MN)^6 T` can sometimes give a smaller admissible `T` directly.
The closed formula (6) is chosen for transparency and exact computation.

## 4. Every fixed positive band is exited, with no ratio restriction

Fix rational boundaries `0<m<=1<=M` and let `R=M/m`. Use `T,B` from
(6), and set

\[
q=\lfloor3B(R-1)\rfloor+1,\qquad J=T+q.
\tag{8}
\]

**Theorem 3 (arbitrary-ratio finite band exit).** For every positive odd
integer `N`, some index `1<=j<J` satisfies `A_j<m` or `A_j>M`.
There is no restriction on `R` other than finiteness.

**Proof.** If one of the first `T` multipliers is outside the band,
the result already follows. Assume all are inside. Corollary 2 gives a
visit to one or a repeated odd state.

First suppose there is no visit to one among those states. Choose the
first repeated state `X_u=X_v`, with `0<=u<v<T`, and set `p=v-u`.
The states before `v` are distinct and at least three. Equations (1)
and (4) therefore bound every state on this cycle by

\[
X_i\le MN(i+1)^{1/6}\le MN T^{1/6},
\]

so every cycle state is at most the positive integer `B`. Determinism
makes the same cycle repeat thereafter. Its exact multiplier
`gamma=A_v/A_u` satisfies

\[
1=\gamma\prod_{i=u}^{v-1}\left(1+\frac1{3X_i}\right),
\qquad
0<\gamma\le\left(1+\frac1{3B}\right)^{-p}<1.
\tag{9}
\]

Choose `r=ceil(q/p)`. Since `rp>=q>3B(R-1)`, Bernoulli's inequality
gives

\[
A_{u+rp}=A_u\gamma^r
\le\frac{M}{(1+1/(3B))^{rp}}
\le\frac{M}{1+rp/(3B)}<\frac MR=m.
\tag{10}
\]

Also `rp<=q+p-1`, so
`u+rp<=q+v-1<=q+T-2<J`.

If instead `X_u=1` for some `u<T`, use its actual period-one cycle,
whose multiplier is `3/4`. Its only state is at most `B`, since `B>=1`.
The same argument applies with `p=1`, giving an exit at `u+q<J`.
This case includes the terminal initial input `N=1`. The argument
does not assume that the known cycle is the only positive integer cycle.
∎

For stopped execution, the operational conclusion is reaching one or
exiting the band before the bound. For unrestricted arithmetic, even
the known cycle eventually exits below every fixed positive lower
boundary. Nothing requires the intervening orbit to remain in the band
after the first repetition: an earlier exit would already suffice.

The former ratio-six result may have a smaller numerical bound for some
narrow bands. The present strengthening concerns the removed hypothesis,
not a claim that every new numerical bound dominates its predecessor.

## 5. Periodicity is exactly boundedness of cumulative multipliers

**Corollary 4.** For a positive odd integer orbit, the following are
equivalent:

1. The odd orbit is eventually periodic.
2. The sequence `A_j` is bounded above.
3. `A_j` tends to zero.

**Proof.** If the multipliers are bounded above, choose a rational cap
`M>=1` for all of them. Corollary 2 forces a visit to one or a repeated
state in finite time. Either makes the deterministic orbit eventually
periodic.

On any positive periodic tail, (9) gives a period multiplier strictly
between zero and one. At corresponding positions in successive periods,
the cumulative multiplier is multiplied by that same factor. There are
only finitely many positions in the period, so the entire sequence
`A_j` tends to zero. A sequence tending to zero has bounded supremum
after adjoining its finite initial segment. ∎

In particular, every aperiodic positive integer orbit satisfies

\[
\boxed{\max_{0\le j<t}A_j\ge\frac{2t+1}{N\,t^{1/6}}
       >\frac2N t^{5/6}\quad(t\ge1).}
\tag{11}
\]

Such an orbit can never visit one or repeat a state, so Theorem 1
applies for every `t`. Its cumulative multipliers have unbounded
limsup. This excludes an aperiodic itinerary with forever bounded
cumulative expansion; it does not exclude itineraries with increasingly
large expanding excursions.

In terms of the odd-step exponent sum, some index `j<t` must satisfy

\[
j\log3-E_j\log2
\ge\log\frac{2t+1}{N}-\frac16\log t.
\]

The exact algebraic statement (5) is preferable for a checker. These
conclusions are consistent with a hypothetical nontrivial cycle, whose
cumulative multiplier tends to zero rather than becoming unbounded.

The companion [modulo-three analysis](../offset/NOTE.md) uses the additional
fact that every postinitial odd state is coprime to three. It strengthens
the running-maximum exponent from `5/6` to `8/9` and supplies a separate
eighth-root upper-cap test. Its exact filtered comparison product improves
the unfiltered product pointwise, although its convenient closed
ninth-power formula is not uniformly stronger at every small parameter.
The simpler fifth-root band bounds here remain independently valid and
require only distinctness and odd-integer spacing.

## 6. A sharper alternative retaining the original target

Now let `N>=3` be odd. Suppose the first `t` states are distinct and
all are at least the original `N`. The same proof with `L=N` in (4)
gives, on setting `Y=N+2(t-1)`,

\[
\boxed{(N-1)Y^6\le(NM_t)^6(Y-1).}
\tag{12}
\]

The left side uses the fact that `t` distinct odd integers at least
`N` have maximum at least `Y`. The right side uses
`j<=t-1` in (4). This condition is stronger than (5) while the
original target has not been met.

For an upper cap `M>=1`, define exact integers

\[
\begin{aligned}
U_*&=\left\lfloor\left(\frac{(MN)^6}{N-1}\right)^{1/5}\right\rfloor,\\
T_*&=\left\lfloor\frac{U_*-N}{2}\right\rfloor+2,\\
B_*&=\left\lfloor\left(
        (MN)^6\frac{N+2T_*-3}{N-1}\right)^{1/6}\right\rfloor.
\end{aligned}
\tag{13}
\]

Here `U_*>=N` and `T_*>=2`. For `Y_*=N+2(T_*-1)`, one has
`Y_*>U_*`, hence

\[
(N-1)Y_*^5>(MN)^6,
\qquad
(N-1)Y_*^6>(MN)^6(Y_*-1).
\]

**Theorem 5 (retained-target finite alternatives).** Before index
`T_*`, the orbit either descends below its original `N`, has `A_j>M`,
or repeats an odd state. For a band `0<m<=1<=M`, define

\[
q_*=\lfloor3B_*(M/m-1)\rfloor+1,\qquad J_*=T_*+q_*.
\tag{14}
\]

Before index `J_*`, it either descends below `N` or exits that band.

**Proof.** If none of the first three events occurs, (12) with
`t=T_*` contradicts the displayed strict inequality. For the band
statement, assume there is neither descent nor band exit among the
first `T_*` states. Choose the first repetition. Its cycle states are
bounded by `B_*`, using (4) with lower state bound `N`. Repeat the
argument (9)--(10) to obtain a lower exit before `J_*`. An earlier
descent or either earlier band exit also satisfies the conclusion. ∎

The target is not reset at any intermediate checkpoint. The result is
a finite alternative, not a theorem selecting its descent branch.
In particular, merely knowing `A_j<1` loses the additive factor in
(1) or the offset in (2). The exact descent condition remains
`A_j(N+z_j)<N`, equivalently `rho_j>1+z_j/N`.

## 7. Exact implementation and finite evidence

`check_bands.py` provides `cap_bounds`, `target_cap_bounds`, and
`band_bounds`. A rational root is evaluated by first taking the
integer floor of its radicand and then using integer bisection. This
is exact because an integer power is an integer: for `a,b>0`,
the returned `r` satisfies `b*r^d<=a<b*(r+1)^d`.

The independent checks use literal odd Collatz steps and exact fractions.
They reconstruct the polynomial identity, test fifth- and sixth-root
boundaries, compare observed finite events with the proved bounds, and
check the running-maximum inequalities on distinct prefixes. The
selected bands include ratio exactly six, ratios far above six, both
exit directions, the terminal start, and lower exits after repetition
of the known cycle. The original-target alternatives are checked
separately. No complete interval is searched.

Run from the repository root:

```sh
python collatz_ordinal/retained_target_progress/bands/check_bands.py
```

`receipt.json` records the exact cases, inequalities, bounds, events,
invalid-input rejections, and source hashes. All new files are confined
to this directory; no frozen component is imported or modified.

## 8. Remaining obstacle

Every fixed band is now excluded as a permanent home for cumulative
multipliers. That still allows an aperiodic orbit to make ever larger
expanding excursions, as (11) in fact requires. A full retained-target
argument must turn additional integer arithmetic into descent, or rule
out those expanding excursions and nontrivial cycles. The results here
neither assume parity statistics nor provide that missing implication.
