# Arbitrary valuation prefixes under a cumulative envelope

Date: 8 December 2026. Research baseline:
`b0234f3` (main after the growing-switch report integration).

## Result and scope

The long initial-pair exclusion extends to **arbitrary positive valuation
prefixes satisfying a cumulative upper envelope**. The valuations may leave
the `(1,2)/(2,1)` language immediately. The envelope permits spending almost
all the source's initial coefficient slack, an allowance growing linearly
with `L`; it imposes no finite alphabet, switch-run bound, or suffix.

The central-band exclusion still has asymptotic threshold `m/3` pairs of
positions. At the largest allowance proved here, an effective sufficient
threshold is

\[
q_{\rm env}(m)=\left\lceil
 \frac{36341(m-1)+2270000}{108477}\right\rceil.                 \tag{1}
\]

This is a strict extension of the earlier excluded family, not an
exhaustive cover of actual paths. A critical-total central-band survivor
must violate this envelope by position `2 q_env(m)`. An envelope
violation is an additional necessary prefix condition, not descent.

## 1. Exact retained contract

Retain every hypothesis and the time convention of
[the frozen long-switch theorem](../../occupation-and-switch-extensions-2026-12-08/LONG_SWITCH_EXCLUSION.md).
In particular,

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
z=(3^{L+2}+13)/2^7,\quad T_0=L+7,\quad\kappa=\log_2 3,\\
U_i=\lfloor(L+i+2)\kappa\rfloor-T_0,\qquad
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\\
p=16,\quad t=51,\quad n=\lfloor17L/8\rfloor,\quad s=U_n,\quad m=n-p.
\end{gathered}
\]

The actual prefix `P` ends at odd `x`. Define

\[
\Lambda=3^m/2^{s-t},\quad
\Gamma=3^{L+n+2}/2^{T_0+s}\in(1,2),\quad
\Gamma_p=3^{L+p+2}/2^{T_0+t},\quad
\Delta=U_p-t\ge1.
\]

Write `theta_p={(L+p+2) kappa}`. The exact identities

\[
\Gamma_p=2^{\Delta+\theta_p},\quad 0<\theta_p<1,
\qquad \Lambda/\Gamma=1/\Gamma_p                         \tag{2}
\]

are particularly useful here. The frozen estimates give `Gamma_p>56`
and `Lambda<1/12`.

The formal completion has positive integer valuations, cumulative sums
`S_i`, the retained prefix, terminal sum `S_n=s`, and all barriers
`S_i<=U_i`. Its endpoint expression at the `n`th odd checkpoint is
`Lambda*x+C`. If the full
prescribed-source filter also holds, the frozen carry/guard theorem makes
these the actual original-target guards; its range `r>=4, n<=3L-2` is
retained. Formal attainment never implies that source filter.

For `f_i=2^{-{(L+i+2) kappa}}`, put

\[
H=\sum_{i=p+1}^{n-1}f_i,\quad
A=\Lambda/3+(\Gamma/3)H,\quad
a=1+\Lambda,\quad c=62\Gamma/3,\quad W=A-c-a>0.
\]

The unchanged central band is

\[
B_-\le Y-\Lambda x\le B_+,\qquad
B_-=a+W/3,\quad B_+=a+2W/3.                               \tag{3}
\]

The original candidate conditions `Y>=N`, oddness, nondivisibility by
three, and every earlier band feasibility hypothesis remain in force.
No suffix is fixed. Set

\[
\alpha=7159/10000,\quad\beta=36341/50000.
\]

The frozen, proved uniform rotation bound is

\[
\alpha h-3/5\le\sum_{i=0}^{h-1}2^{-\{v+i\kappa\}}
 \le\beta h+3/5                                            \tag{4}
\]

for every phase `v` and every integer `h>=0`. Its separate proof and finite
calibration are in
[AGGREGATE_LOSS_CALIBRATION.md](../../source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md).

## 2. An attained maximum for the broader family

Let

\[
1\le q\le\lfloor(m-1)/2\rfloor,\quad d=p+2q,\quad
\rho=(8/9)^q,\quad D\ge0\text{ an integer}.
\]

The **envelope family** imposes, at every position, the condition

\[
S_{p+h}\le t+D+\lceil3h/2\rceil\qquad(1\le h\le2q).        \tag{5}
\]

An upper bound just at the last position is insufficient and is not what
(5) means. All intermediate positions are part of the hypothesis.

### Proposition 1. General exact maximum, including barrier clipping

For arbitrary `D>=0`, define

\[
V_h=\min\{U_{p+h},\ t+D+\lceil3h/2\rceil\}
 \quad(1\le h\le2q).                                      \tag{6}
\]

The family is nonempty. Its maximum is attained at `S_{p+h}=V_h`
through `h=2q`, followed by `S_i=U_i` for `d<i<=n`. The exact
maximum offset is

\[
C_{q,D}=\frac\Lambda3+
 \sum_{h=1}^{2q}3^{m-1-h}2^{V_h-t-(s-t)}
 +\frac\Gamma3\sum_{i=d+1}^{n-1}f_i.                       \tag{7}
\]

**Proof.** Each of the two upper profiles in (6) increases by at least
one at each position, so their pointwise minimum does too. Its first
entry is at least `t+1`. The join to `U_{d+1}` is strictly increasing,
and the last cumulative sum is `U_n=s`. Thus these positions define a
positive valuation word retaining every barrier and (5). The nonterminal
ordered-numerator contribution at index `i` is
`3^(n-1-i) 2^(S_i-s)`, strictly increasing in `S_i`. All coordinates are
simultaneously maximal in the displayed profile. The fixed `i=p` term
is `Lambda/3`; the others yield (7). ∎

### Theorem 2. Closed maximum with source-sized allowance

Suppose

\[
0\le D\le\Delta-1.                                        \tag{8}
\]

There is no clipping in (6), and the exact maximum is

\[
\boxed{\quad C_{q,D}=\frac\Lambda3+
 \frac{20\Lambda}{3}2^D(1-\rho)
 +\frac\Gamma3 H_{\rm tail},\qquad
 H_{\rm tail}=\sum_{i=d+1}^{n-1}f_i.\quad}                  \tag{9}
\]

It is attained by valuations

\[
(D+2,1,2,1,\ldots,2,1)
\]

through the `2q` declared positions, followed by the full upper barrier
profile. Put `H_pre=sum_{i=p+1}^d f_i`. Its exact loss is

\[
A-C_{q,D}=\frac\Gamma3 H_{\rm pre}
 -\frac{20\Lambda}{3}2^D(1-\rho).                          \tag{10}
\]

**Proof.** `U_{i+1}-U_i>=1` and `U_{i+2}-U_i>=3`. At even `h=2v`,
`U_{p+h}>=U_p+3v>=t+D+3v+1`. At odd `h=2v+1`,
`U_{p+h}>=U_p+3v+1>=t+D+3v+2`. Thus each envelope entry lies
below its barrier. Proposition 1 gives attainment and maximality.

For one pair of indices,

\[
\frac{2^{\lceil3(2v+1)/2\rceil}}{3^{2v+1}}
 +\frac{2^{\lceil3(2v+2)/2\rceil}}{3^{2v+2}}
 =\frac{20}{9}(8/9)^v.
\]

Summing the geometric progression gives
`sum_{h=1}^{2q}2^(ceil(3h/2))/3^h=20(1-rho)`.
Substitute in (7) to get (9), then subtract from `A` to get (10). ∎

At `D=0`, (9) is exactly the frozen pair-family maximum, but its domain
is already strictly larger. For example, repeating `(1,1,3,1)` satisfies
(5) with `D=0` and leaves the pair language in its first two valuations.
Its cumulative sums in a four-position block are `(1,2,5,6)`, below
`(2,3,5,6)`; the block increments both profiles by six.

The maximal allowance is

\[
D_{\max}=\Delta-1
 =\lfloor(L+18)\kappa\rfloor-L-59\ge(L-65)/2.              \tag{11}
\]

Here `L` is odd and `kappa>3/2`. In particular `D_max` grows linearly
with `L`; it is 64 at the base `r=4`. In this form the envelope becomes

\[
S_{p+h}\le U_p-1+\lceil3h/2\rceil.                         \tag{12}
\]

It allows a first valuation as large as `Delta+1`, arbitrary later
increments consistent with (12), and arbitrary combinatorial complexity.

## 3. Explicit uniform central-band exclusion

### Theorem 3. Effective exclusion for every allowance in (8)

Retain the contract, (5), (8), and at least one trailing valuation. If
`q>=q_env(m)` from (1), then every completion in the envelope family
satisfies

\[
X-\Lambda x\le C_{q,D}<B_-.
\]

Here `X` denotes the formal endpoint, which need not be an integer.

Thus no formal or exact-source member reaches the central band. Every
compatible suffix is included.

**Proof.** By (3) and (10), `C_{q,D}<B_-` is equivalent to

\[
H_{\rm pre}-\frac23H>
 \frac{62}{3}-\frac2\Gamma+
 \frac{20\,2^D(1-\rho)-4/3}{\Gamma_p}.                     \tag{13}
\]

Equations (2) and (8) give `2^D/Gamma_p<1/2`. Since `Gamma<2`
and `rho>0`, the right side is strictly less than

\[
62/3-1+10=89/3.                                           \tag{14}
\]

Split the overlapping sums before applying (4):

\[
\begin{aligned}
H_{\rm pre}-\frac23H
 &=\frac13H_{\rm pre}-\frac23H_{\rm tail}\\
 &\ge\frac23\bigl[(\alpha+2\beta)q-\beta(m-1)\bigr]-\frac35.
\end{aligned}                                             \tag{15}
\]

The choice (1) makes the bracket at least `227/5`; the final lower
bound is `89/3`. This is strictly above (14), including at a ceiling
equality. Hence (13) holds. ∎

The source-specific intermediate certificate

\[
(\alpha+2\beta)q-\beta(m-1)\ge
 \frac{152}{5}+\frac{30\,2^D-2}{\Gamma_p}                  \tag{16}
\]

is also sufficient: use `Gamma<2` in (13), omit the strictly negative
`rho` term, and apply (15). At `D=0`, `Gamma_p>56` recovers the
frozen sufficient threshold with numerator constant `1545000`.
Thus that earlier threshold also excludes the larger `D=0` envelope
family. Formula (1) works for the whole source-sized allowance interval.

### Corollary 3.1. A survivor must cross the cumulative envelope

If the actual critical-total trajectory retains every original-target
guard through `n` and its endpoint lies in (3), there is an integer
`h` with

\[
1\le h\le2q_{\rm env}(m),\qquad
S_{p+h}\ge U_p+\lceil3h/2\rceil.                           \tag{17}
\]

Otherwise (12) holds at every such position and Theorem 3 excludes it.
This is a necessary condition conditional on the full survivor contract.
It does not say that reaching (17) is impossible or that (17) is a
coefficient crossing.

### Corollary 3.2. The exclusion precedes the declared cut off the base

For every integer `m>=550`,

\[
2q_{\rm env}(m)\le\lfloor3m/4\rfloor.                     \tag{18}
\]

Also `q_env(m)<=floor((m-1)/2)` for every `m>=330`. Every nonbase
member of the certified progression has `m>=3084`, so (18) applies.
The base `m=330` has `q_env=132`; no claim that this uniform threshold
fits its declared cut is made. Its separate actual early-infeasibility
certificate remains unchanged.

**Proof.** Write `q_env=ceil(a_0*m+b_0)`, where

\[
a_0=36341/108477,\qquad b_0=2233659/108477.
\]

The sufficient affine inequality
`2(a_0*m+b_0+1)<=3m/4-3/4` holds whenever

\[
m\ge\frac{2b_0+11/4}{3/4-2a_0}
 =\frac{19062519}{34703}<550.
\]

Use `ceil(y)<y+1` and `floor(3m/4)>=3m/4-3/4`.
The separate domain inequality
`a_0*330+b_0+1<329/2` holds exactly and persists because `a_0<1/2`.
The frozen nonbase calculation gives `m>=3084`. ∎

## 4. The formal asymptotic boundary remains one third

Fix `epsilon>0`. As the source parameter grows, uniformly for every
`D` satisfying (8) and `q` in its declared range:

1. If `q>=(1/3+epsilon)m`, the whole envelope family lies below the band.
2. If `q<=(1/3-epsilon)m`, the envelope family has a formal completion
   and an admissible odd `Y` in the band with
   `0<=X-Y<Gamma/6<1/3`.

The second assertion is about a family member; it does not quantify over
each fixed prefix inside the envelope. It asserts neither an exact
endpoint nor the complete prescribed-source filter.

**Proof.** By (2) and (8), `Lambda*2^D<Gamma/2<1`. Thus the
non-tail term in (9) is uniformly bounded. The frozen uniform rotation
average lemma, whose proof applies to every starting phase and every
subinterval, yields

\[
C_{q,D}=\frac{\Gamma\mu}{3}(m-2q)+o(m),\quad
B_-=\frac{\Gamma\mu}{9}m+o(m),\quad
\mu=1/(2\log2).
\]

Hence `C_{q,D}-B_-=(2 Gamma mu/9)(m-3q)+o(m)`, uniformly in
the stated parameters. The negative margin proves the first claim.
Below one third, select the first odd nonmultiple of three at least
`Lambda*x+B_-`; its displacement is less than four, the growing band
width eventually includes it, and `Lambda*x>N` by the retained source
calculation. The family maximum is above it by a linear margin.

The minimum profile has every nonterminal valuation equal to one and
lets the final valuation absorb the remaining total. It satisfies the
envelope and the barriers and has offset
`Lambda*(1-(2/3)^m)<Lambda<B_-`. Starting at the maximizing profile,
lower the free cumulative positions in increasing order, one unit at a
time, to this minimum. Positivity, all upper caps, and the terminal
total persist. A unit step at `i` changes the endpoint by
`3^(n-1-i)2^(S_i-1-s)<Gamma/6`, exactly as in the frozen interpolation
lemma. Stop at equality or immediately before passing `Y`. ∎

This identifies the boundary of this formal relaxation. It provides no
effective cutoff in the asymptotic assertion and no claim at
`q=m/3+o(m)`. The effective certificate is Theorem 3.

## 5. Verification and remaining coverage

The companion [verify_envelope.py](verify_envelope.py) independently
enumerates small positive compositions, computes their ordered numerators
by affine recurrence, and compares their extrema with (6)--(9). It also
checks barrier clipping outside (8), all-prefix versus final-only scope,
the exact threshold constants and cut cutoff, and the complete base
`r=4` rational endpoint calculation. Its generated receipt records
what was checked. Finite tests support these formulas and examples;
the uniform results rest on the proofs above.

The completed verifier records **13,768 exact assertions**. It enumerates
19,305 compositions, of which 9,327 satisfy the barriers, and checks 252
envelope families, including 81 clipped families. Membership counts across
those overlapping families include 71,344 non-pair occurrences; this is
not a count of distinct words or a density claim. At `r=4`, the exact
thresholds are:

| Allowance `D` | First exclusion of admissible odd endpoints (`q`) | First exclusion of the real band (`q`) |
| --- | --- | --- |
| 0 | 123 | 124 |
| 1 | 123 | 124 |
| 64 (`D_max`) | 127 | 128 |
| 65 (clipped formula) | 131 | 131 |
| 66 (clipped formula) | 136 | 137 |

Here `q` counts pairs of positions; it imposes no pair-language
restriction. The admissible odd endpoint calculation uses the first odd
nonmultiple of three in the fixed central band. The uniform closed
theorem covers `D<=64` and conservatively gives `q_env=132`.
The last two rows test the general clipped optimizer, not an extension
of Theorem 3 outside its allowance range. No row asserts exact-source
realizability or actual survival.

Neither the old pair language nor the present envelope is proved to cover
all actual survivors. The new necessary crossing (17) may occur. Words
violating it early, other central/carry bands, lower totals, other residual
parameters, and the uniform coefficient-crossing objective remain open.
No historical source or receipt is changed; no Lean replay or external
peer review is claimed.
