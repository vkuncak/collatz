# An exponentially small actual-source carry bound on a growing window

Date: 8 December 2026. Baseline: merged PR #31,
`d0f5c28f4d1c4d38492347faa4603fc5eb983255`.

## Result and scope

This note proves an **upper bound** for the normalized carry accumulated
by the prescribed actual source on its entire source-certified early
window. It strengthens the preceding statement that the window merely
contains no shallow visits: the total carry is exponentially small in
`L`, with an additional factor exponential in the window length.
The window length grows as `(ln 3)r/ln r`. An entirely integer certificate
is given without materializing the enormous source. Reciprocal-state
moments and the nonlinear logarithmic correction obey corresponding
upper bounds.

This does not establish the desired bound `Delta e<=m/60` through the
much later declared cut. The source estimates control a growing but
sublinear portion of that horizon. The sibling transport analysis treats
the remaining tail explicitly. A final actual substitute-source control
shows why actualness and a small initial normalized carry alone cannot
justify that missing extension.

## 1. Source, original target, and the inherited actual envelope

Retain the complete source and clock convention:

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
z=(3^{L+2}+13)/128,\quad y_0=z,\quad
2^{a_{i+1}}y_{i+1}=3y_i+1,\quad S_i=\sum_{k=1}^i a_k,\\
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad p=16,\quad S_p=51,\\
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad d=\lfloor3m/4\rfloor,
\quad q=p+d,\\
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad\kappa=\log_2 3,\\
\delta_i=U_i-S_i,\qquad
\Gamma_i=3^{L+i+2}/2^{L+7+S_i}.
\end{gathered}                                                    \tag{1}
\]

The original target is always `N`. The coefficients in (1) are never
reset at a new checkpoint. No later guard or central-band survivor is
assumed for the early-window theorem below.

The frozen actual-source note
`research_directions/source-occupation-2026-12-08/source/SOURCE_TIME_AND_SHALLOW_ENTRY.md`
proves, from the already audited Yu estimate, that

\[
V_{i+1}+4<C V_i(r+1+\ln V_i),\qquad
V_i=S_i+3,\quad V_p=54,\quad C=2\cdot10^{16}.             \tag{2}
\]

This applies to every subsequent actual valuation without an assumed
future target guard. We import this exact theorem, not a new version of
Yu or a fresh primary-source audit. The first even shortcut from `2z`
and the complete certified prefix have already been charged in (2).

Put

\[
A=3^r+21=(L+41)/2,\qquad D=C(r+1+\ln A),\qquad
H=\left\lfloor\frac{\ln(A/54)}{\ln D}\right\rfloor.
\tag{3}
\]

Here `H` denotes a number of odd steps, not the canonical starting
integer sometimes denoted `H_r`. It can be zero, in particular at the
base parameter. Every sum over an empty window below is zero.

### Lemma 1. A stronger terminal budget inside the source window

For every integer `J` with `1<=J<=H`,

\[
\boxed{S_{p+J}\le A-8.}                                \tag{4}
\]

Consequently, for every `1<=k<=J`, positivity of the intervening exact
valuations gives

\[
\boxed{S_{p+k}\le A-8-J+k.}                            \tag{5}
\]

**Proof.** The actual induction underlying the frozen window theorem
gives the slightly stronger inequality

\[
V_{p+J}+4<54D^J\le A.
\]

For completeness, start with `V_p=54<A`. As long as `54D^h<=A`,
the increasing function in (2) gives
`V_(p+h)+4<D V_(p+h-1)<=54D^h`. All earlier values remain below `A`,
so the induction is valid without future guards. Since `V=S+3`, the
strict inequality says `S_(p+J)+7<A`; both sides are integers, proving
(4). There are `J-k` intervening positive valuations, giving (5).
QED.

The positivity step (5) is important. Replacing every earlier sum by
the same terminal upper bound would lose the extra decay in `J`.
It is the source-window specialization of the cumulative-budget
optimization in Theorem 1 of
`precision/PRECISION_STOPPED_CARRY.md` in this component; the displayed
proof is independent and complete.

## 2. Upper bounds for carry and reciprocal moments

Use the exact positive integral cofactor and its normalized carry from
the frozen occupation component:

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\qquad
e_i=\frac{2^L C_i}{3^{L+i+2}}=\frac{y_i}{\Gamma_i}-2^L,
\qquad e_{i+1}-e_i=\frac1{3\Gamma_i}.
\tag{6}
\]

For a certified window `0<=J<=H`, set

\[
\Delta e_J=e_{p+J+1}-e_{p+1}
=\frac13\sum_{k=1}^J\Gamma_{p+k}^{-1},
\]

and define

\[
\boxed{\varepsilon(L,J)=
\frac{2^{L+A-J}}{3^{L+19}}
\left(1-\left(\frac23\right)^J\right).}                \tag{7}
\]

Thus `epsilon(L,0)=0`. Although the last carry has index `p+J+1`,
its increment is determined by the already certified state `p+J`.
We do not assert a guard at the next state solely from this indexing.

### Theorem 2. Exponentially small whole-window carry

For every prescribed actual source and every `0<=J<=H`,

\[
\boxed{0\le\Delta e_J\le\varepsilon(L,J).}              \tag{8}
\]

For `J>=1`, the useful elementary bounds are

\[
\boxed{\varepsilon(L,J)
<\min\left\{2^{-(L+139)/12},\,
             2^{-(L+115)/12-J}\right\}.}              \tag{9}
\]

In particular the full early-window carry, not merely each individual
increment, is exponentially small. There is no factor `H` multiplying
the right side.

**Proof.** Equation (5) gives

\[
\Gamma_{p+k}^{-1}
\le Q_J\left(\frac23\right)^k,
\qquad Q_J=\frac{2^{L+A-J-1}}{3^{L+18}}.
\tag{10}
\]

Sum the geometric series in (6). Its sum is
`2 Q_J(1-(2/3)^J)/3`, which equals (7), proving (8).

For comparison, the weaker bound (4) applied separately at each index
gives

\[
\Delta e_J\le
\frac{2^{L+A-2}}{3^{L+19}}(1-3^{-J}).                   \tag{11}
\]

The bound in (7) is no larger than that in (11), because it follows
from its termwise refinement `S_(p+k)<=A-8-J+k`; they agree at `J=1`.
Using `3^12>2^19` and `A=(L+41)/2`, the right side of (11) is strictly
below `2^(-(L+139)/12)`. Directly from (7), the same comparison gives
`epsilon(L,J)<2^(-(L+115)/12-J)`. This proves (9). The case `J=0`
is the declared empty sum. QED.

### Corollary 2.1. Reciprocal moments and a linear-in-`L` slack margin

For every real `u>0` and `1<=J<=H`,

\[
\sum_{k=1}^J\Gamma_{p+k}^{-u}
\le Q_J^u\frac{2^u}{3^u-2^u}
       \left(1-\left(\frac23\right)^{uJ}\right).
\tag{12}
\]

Moreover every checkpoint in the window obeys

\[
\boxed{\delta_{p+k}\ge
\left\lfloor\frac{L+108+12J+7k}{12}\right\rfloor
\qquad(1\le k\le J).}                                 \tag{13}
\]

In particular the original target guards hold there without assumption.

**Proof.** Raise (10) to the positive power and sum. For (13), combine
(5) with `kappa>19/12` in the exact definition of `U_(p+k)`:

\[
\begin{aligned}
\delta_{p+k}
&\ge\lfloor(L+18+k)\kappa\rfloor-L-7-(A-8-J+k)\\
&\ge\left\lfloor\frac{L+108+12J+7k}{12}\right\rfloor.
\end{aligned}
\]

The quantity is positive for the stated `L>=163`; positivity of the
affine correction gives `y_(p+k)>2^L Gamma_(p+k)>N`. The fixed prefix
already satisfies its guards. Every intermediate shortcut state is
above the smaller of its adjacent odd endpoints, so the original-target
interpretation is preserved. QED.

## 3. An entirely integer window certificate

The logarithmic floor in (3) is useful for the exact asymptotic theorem,
but need not be evaluated for an explicit source certificate. Let

\[
b_r=\operatorname{bit\_length}(6\cdot10^{16}(r+1)),\qquad
J_r=\left\lfloor
\frac{\lfloor84r/53\rfloor-6}{b_r}\right\rfloor.
\tag{14}
\]

### Proposition 3. Cheap integer certification

For every certified parameter, `0<=J_r<=H`, so all upper bounds above
hold with `J=J_r`. At the first nonbase parameter,

    r = 18014398509481988,
    b_r = 110,
    J_r = 259555656054285.

This certifies the window; it does not assert that shallow entry ever
occurs. The earlier, weaker integer window remains valid.

**Proof.** The inherited elementary estimates give
`D<6*10^16(r+1)<2^b_r`. The exact input `3^53>2^84` gives, for
`J<=J_r`,

\[
54D^J<2^{6+b_rJ}
\le2^{\lfloor84r/53\rfloor}
\le2^{84r/53}<3^r<A.
\]

Thus `J<=H`; the numerator in (14) is nonnegative for `r>=4`.
The stated first-nonbase values require only ordinary integer arithmetic
on `r`, not evaluation of `3^r` or the actual source. QED.

As `r` tends to infinity along the certified progression,

\[
H\sim\frac{(\ln3)r}{\ln r},\qquad
J_r\sim\frac{(84\ln2/53)r}{\ln r},\qquad H/m\to0.
\tag{15}
\]

The near equality of these two leading constants is not used as a
proof of any horizon coverage. The improved integer certificate is a
corollary of the positive carry theorem; its modest constant improvement
is not the main research result.

## 4. Upper bounds on actual reciprocal states and logarithmic error

### Corollary 4. The actual nonlinear correction is even smaller

For `0<=J<=H`,

\[
\sum_{k=1}^J\frac{N}{3y_{p+k}}
\le\sum_{k=1}^J\frac{2^L}{3y_{p+k}}
\le\Delta e_J\le\varepsilon(L,J).                    \tag{16}
\]

The exact logarithmic correction from state `p+1` to `p+J+1` satisfies

\[
\begin{aligned}
0\le\mathcal E_J
&:=\log\frac{y_{p+J+1}}{y_{p+1}}-J\log3
 +(S_{p+J+1}-S_{p+1})\log2\\
&=\sum_{k=1}^J\log\left(1+\frac1{3y_{p+k}}\right)
\le2^{-L}\varepsilon(L,J).
\end{aligned}                                                   \tag{17}
\]

For a nonempty window, its right side is strictly below
`2^(-(13L+115)/12-J)`. Neither this formula nor its proof asserts a
new guard at the final state `p+J+1`.

**Proof.** The exact source identity gives
`y_i=Gamma_i(2^L+e_i)>2^L Gamma_i`, so the reciprocal inequalities
follow from (6). Multiply the actual step ratios to obtain (17), and
use `0<log(1+x)<x` for `x>0`. The empty case is zero throughout. QED.

These are actual-state upper estimates, not statements about a formal
valuation family. They control the additive correction very strongly on
the known window, but do not force a later coefficient contraction.

## 5. A generic actual control with zero initial normalized carry

The following control isolates a limitation of a source-independent tail
argument. Its normalization and its source are deliberately different
from the fixed ones in (1).

### Proposition 5. Actualness and small initial carry alone do not suffice

For every integer `L>=12`, put `N=2^L-1` and `h=floor(L/4)`.
There is an actual positive odd source `x` and a positive coefficient
normalization `tilde Gamma_0=x/2^L` such that through `h` odd steps:

1. all coefficients lie strictly in `(1,2)`;
2. all odd states are distinct and in `[N,3N)`, with every shortcut guard
   above the same `N`;
3. `tilde e_0=0`, where `tilde e_i=y_i/tilde Gamma_i-2^L`;
4. nevertheless

\[
\boxed{\widetilde e_h-\widetilde e_0>h/6>m/60,
\qquad m=\lfloor17L/8\rfloor-16.}                      \tag{18}
\]

**Proof.** Let `S_i=floor(i kappa)` and `a_i=S_i-S_(i-1)`. The word
uses only one and two; its first three letters are `1,2,1`. Therefore
`S_h<=2h-2`. Let `R` be its unique positive odd source residue modulo
`2^(S_h+1)`, including terminal oddness, and take `x=2^L+R`.
Since `S_h+1<=L`, this is an actual source for the whole word.

Write `gamma_i=3^i/2^S_i`, with `gamma_0=1` and `1<gamma_i<2` for
`i>=1`. Put `tilde Gamma_i=(x/2^L)gamma_i`. The denominator gap gives
`2-gamma_i>=2^(-S_h)`, while

\[
\widetilde\Gamma_i-\gamma_i
<2^{S_h+2-L}<2^{-S_h},
\]

because `2S_h+2<=4h-2<=L-2`. Thus every `tilde Gamma_i` is strictly
between one and two, including index zero. The exact normalized update
is still `tilde e_(i+1)-tilde e_i=1/(3 tilde Gamma_i)`, and its initial
value is zero. This gives the first inequality in (18) and
`y_i<2(2^L+h/3)<3N` for `L>=12`. Positivity gives `y_i>N`.

For distinct `i,j`, `|gamma_i-gamma_j|>=2^(-S_h)`. In the affine
formula `y_i=gamma_i x+F_i`, the offsets satisfy `0<=F_i<2h/3`.
The leading difference has size at least
`2^(L-S_h)>=2^(2h+2)>2h/3`; hence all states are distinct. Intermediate
shortcut states stay above the smaller adjacent odd endpoint.

Finally, `h>=(L-3)/4` and `m<=17L/8-16` imply

\[
h/6-m/60\ge(3L+68)/480>0.
\]

This proves (18). QED.

The new normalization is explicit: it cannot replace the prescribed
`Gamma_0=3^(L+2)/2^(L+7)` in (1). The construction changes the source,
does not impose the certified prefix or the source progression, and
does not assert that guards continue to `q` or that a critical central
endpoint is attained. It is not a counterexample to the desired
canonical upper bound. It shows that an argument using actualness,
distinctness, strict coefficient guards, and small initial carry alone
still requires the prescribed source arithmetic.

## 6. Remaining scale and verification boundary

The theorem provides a proved exponentially small upper bound for the
entire certified initial window. Its length is `o(m)`, so this is not
yet the full-cut bound `Delta e<=m/60`. On a still-guarded tail the
existing rotation bound allows a linear reciprocal mass; the sibling
transport note states the resulting explicit full-cut upper estimates
and their remaining gap. No sublinear tail occupation or source-aware
potential is inferred here.

The targeted verifier checks the exact positive-budget optimization,
integer window certificates, exponent arithmetic, actual generic
cylinders and zero-initial-carry normalization, and the base actual
source. Finite tests of the envelope inequalities do not materialize
nonbase full trajectories or reprove the imported Yu estimate. Written
proofs, rather than those finite controls, establish the uniform actual
source statements.
