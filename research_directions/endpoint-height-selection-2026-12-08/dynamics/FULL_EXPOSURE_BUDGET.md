# A conditional carry budget after exposing every preterminal visit

Date: 8 December 2026. This is a new exposure interval for the inherited
original-scale ledger. It does not modify the old cut or its weights.

## Outcome and scope

Expose the original visits `p,...,n-1`, retaining their actual incoming
carry. The six-level terminal ledger then gives

\[
e_n-e_p\le\frac{211}{19440}m+
\frac{\mathcal W_{\rm all}^{\star}}{311040}.
\tag{1}
\]

The full critical central endpoint forces

\[
e_n-e_p>\frac{7159m-603159}{90000}.
\tag{2}
\]

Consequently `W_all*<=21000m` excludes that full survivor contract when
`m>=5704`; the sufficient count `5 B_all*<=m` already suffices for
`m>=1598`. These are conditional implications. **No actual-source
weight or count bound is proved here.** In particular, this does not
exclude other endpoint bands, other totals, other source families, or
all Collatz trajectories.

The mathematical change is to compare the inherited local ledger with
the exact full endpoint lower bound after exposing the complete
preterminal interval. The local block inequality, rotation estimate,
central band, and guard equivalence are inherited inputs. Their proofs
are identified below; no finite control substitutes for them.

## 1. Full retained contract and the separately declared cut

Keep exactly

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128.
\]

The actual odd checkpoints start at `y_0=z` and satisfy

\[
2^{a_{i+1}}y_{i+1}=3y_i+1,\qquad
S_i=\sum_{h=1}^{i}a_h.
\]

The retained actual prefix is

\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\qquad p=16,\quad S_p=51.
\]

The shortcut clock starts at `2z`; odd checkpoint `y_i` occurs at time
`1+S_i`. Put

\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
q=p+\lfloor3m/4\rfloor,\qquad Q=n-1.
\tag{3}
\]

The old `q` and every old weight defined using it retain their original
meanings. The new exposure has `Q-p+1=m` visits. Define

\[
\begin{split}
\kappa&=\log_2 3,&
U_i&=\lfloor(L+i+2)\kappa\rfloor-L-7,\\
\delta_i&=U_i-S_i,&
\theta_i&=\{(L+i+2)\kappa\},\qquad f_i=2^{-\theta_i},\\
\Gamma_i&=\frac{3^{L+i+2}}{2^{L+7+S_i}}
=\frac{2^{\delta_i}}{f_i},&
C_0&=13,\qquad C_{i+1}=3C_i+2^{S_i+7},\\
e_i&=\frac{2^LC_i}{3^{L+i+2}},&
y_i&=\Gamma_i(2^L+e_i).
\end{split}
\tag{4}
\]

Thus `e_(i+1)-e_i=1/(3 Gamma_i)`. No carry, cofactor, source, or target
is restarted at a renewal boundary.

For the contradiction, assume the **full actual survivor contract**:
all valuations through `n` are exact from this source; every checkpoint
through `n` survives above the original `N`; the total is
`S_n=U_n`; and the final odd endpoint `Y=y_n` satisfies the inherited
feasible central band. Retain its feasibility conditions, including
`Gamma_0>1`, `m>=64`, `U_n-S_p-m>=36`, and positive band width. The
endpoint is positive, at least `N`, and not divisible by three. A
terminal inequality `Y>=N` by itself is **not** the full survivor
assumption.

The inherited exact guard/barrier equivalence in
`research_directions/residual-carry-lifting/BEATTY_CARRY_PRUNING.md`,
Lemmas 1--2, applies since `r>=4`, `L>=163`, and `n<=3L-2`.
Therefore full actual survival implies `S_i<=U_i` through `n`, in
particular through `Q`. Conversely, a first barrier failure in this
range already forces an actual descent by the inherited first-crossing
theorem. The new exposure does not silently assume that a prefix
guarded only through the old `q` is guarded through `Q`.

For the upper ledger alone, positive formal words with these original
coefficients and barriers through `Q` suffice. They need not be actual
from `z`, and they need not have a critical or central-band endpoint.
That larger formal scope is never substituted for the full survivor
contract in the contradiction.

## 2. The new full-exposure partition

Run the same static-barrier renewal rule from `a=p`, now ending after
visit `Q`:

\[
b=\min\bigl(\{i:a<i\le Q,\ S_i>U_a\}\cup\{Q+1\}\bigr),\quad
c=b-1,\quad \ell=c-a,\quad t=\ell+1,
\]
\[
x=\delta_a,\qquad u=U_a-S_c\ge0,\qquad
\sigma=\delta_c=(U_c-U_a)+u.
\tag{5}
\]

The visits of this block are `a,...,c`, and its cost is `e_b-e_a`.
Replace `a` by `b` until the interval is exhausted. Only the final
block can be truncated at `b=n`. Its cost uses visits through `n-1`;
it needs no guard or valuation at `n+1`, and the local bound does not
even need a crossing or guard at its own `b`.

Let

\[
\begin{split}
\mathcal C^{\star}
&=\{B:\ell\le3,\ u+\ell\le4,\ 0\le\sigma\le5\},\\
(w_0,\ldots,w_5)&=(100304,79648,58048,44592,20652,12821),\\
\mathcal W_{\rm all}^{\star}
&=\sum_{B\in\mathcal C^{\star}}w_{\sigma(B)},\qquad
B_{\rm all}^{\star}=|\mathcal C^{\star}|.
\end{split}
\tag{6}
\]

There is **no entry-slack cutoff** in (6). These are original charged
blocks on the new interval, not all shallow visits. The final block is
charged, or not, using its actual truncated `ell,u,sigma`. In particular,
the old `q`-truncated final block may extend and change its charged
status. Equation (6) is not defined as the old weight plus an appended
tail; no monotonicity in the exposure endpoint is asserted.

### Lemma 1. Cut-local terminal ledger

For the full-exposure partition,

\[
e_n-e_p\le\lambda m+
\frac{\mathcal W_{\rm all}^{\star}}{311040},
\qquad \lambda=\frac{211}{19440}=\frac{3376}{311040}.
\tag{7}
\]

**Proof.** The proof is the cut-local argument of
`research_directions/renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md`,
Lemmas 1 and Theorem 2, applied to (5). Briefly, positivity gives

\[
e_b-e_a\le\frac{\psi_\ell}{\Gamma_c},\qquad
\psi_\ell=(3/2)^\ell-2/3.
\]

For `ell<=3`, eligible terminal levels obey
`sigma>=floor(ell kappa)`, and the exact terminal phase gives

\[
e_b-e_a\le M_{\ell,\sigma}
:=\frac{\psi_\ell}{\max(2^\sigma,3^\ell)}.
\tag{8}
\]

Maximizing the positive excess of (8) over `lambda(ell+1)` gives
precisely the six weights in (6), divided by `311040`. This does not
restrict the anchor slack `x`. For `sigma>=6`, every eligible length
at most three is already cheap because

\[
\frac{M_{\ell,\sigma}}{\ell+1}
\le\frac{65}{6144}<\lambda.
\]

The original renewal bound
`e_b-e_a<=f_a 2^(-u) phi_ell`,
`phi_ell=2^(-ell)-2/3^(ell+1)`, makes blocks with `ell>=4`
cheap at rate `lambda` per visit. If `u+ell>=5`, then

\[
\frac{2^{-u}\phi_\ell}{\ell+1}
=2^{-(u+\ell)}\frac{1-(2/3)^{\ell+1}}{\ell+1}
\le\frac1{96}<\lambda.
\]

Thus all blocks outside (6) are cheap too. These are exactly the
inherited local inequalities, with no use of the old cut. The costs
telescope to `e_n-e_p`; the numbers of visits sum to `m`. The initial
visit at `p` is included once, and the final visit at `n-1` is included
once. Summation proves (7). QED.

## 3. Exact full-band normalization

Write

\[
\Gamma=\Gamma_n\in(1,2),\quad
\Lambda=3^m/2^{U_n-S_p},\quad
\Lambda/\Gamma=1/\Gamma_p,\quad
H=\sum_{i=p+1}^{n-1}f_i.
\]

The original no-suffix central band uses

\[
A=\Lambda/3+\Gamma H/3,\quad
a_{\rm band}=1+\Lambda,\quad
c_{\rm band}=62\Gamma/3,\quad
W_{\rm band}=A-c_{\rm band}-a_{\rm band}>0,
\]
\[
a_{\rm band}+W_{\rm band}/3
\le Y-\Lambda y_p
\le a_{\rm band}+2W_{\rm band}/3.
\tag{9}
\]

The parameter `k=9` defines this inherited band; no suffix is fixed.
These are the band and normalization of
`research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md`.

### Lemma 2. Necessary terminal carry

Every endpoint satisfying (9) with the retained critical total satisfies

\[
e_n-e_p\ge
\frac{H-62}{9}+\frac{2}{3\Gamma}
+\frac{7}{9\Gamma_p}
>\frac{7159m-603159}{90000}.
\tag{10}
\]

**Proof.** Equation (4) gives the exact identity
`Y-Lambda y_p=Gamma(e_n-e_p)`. Divide the lower endpoint of (9) by
`Gamma` and collect the `Lambda/Gamma=1/Gamma_p` terms. This proves
the first inequality in (10).

The inherited uniform rotation estimate in the calibration note gives

\[
H\ge\alpha(m-1)-3/5,\qquad \alpha=7159/10000.
\]

Use `2/(3 Gamma)>1/3` and `7/(9 Gamma_p)>0` without discarding or
resetting the incoming carry. Then

\[
e_n-e_p>
\frac{\alpha(m-1)}9-\frac1{15}-\frac{62}9+\frac13
=\frac{\alpha(m-1)}9-\frac{298}{45}
=\frac{7159m-603159}{90000}.
\]

The strictness comes from the retained positive terms and `Gamma<2`.
QED.

### Theorem 3. Full-exposure sufficient charge budgets

No full actual survivor satisfying the contract of Section 1 can satisfy
either of the following conditions in the indicated range:

\[
\boxed{\mathcal W_{\rm all}^{\star}\le21000m\quad(m\ge5704),}
\tag{11}
\]
\[
\boxed{5B_{\rm all}^{\star}\le m\quad(m\ge1598).}
\tag{12}
\]

**Proof.** Under (11), subtract the upper bound (7) from the strict
lower expression in (10). The difference is

\[
\left(\frac{7159}{90000}-\frac{211}{19440}
-\frac{21000}{311040}\right)m-\frac{603159}{90000}
=\frac{5711m}{4860000}-\frac{201053}{30000}.
\tag{13}
\]

Its first positive integer argument is `m=5704`, where its value is
`2479/2430000`; its value at `5703` is negative. It increases with
`m`, giving the contradiction in (11).

Under (12), `W_all*<=100304 B_all*<=100304m/5`. The corresponding
difference is

\[
\frac{10193m}{2430000}-\frac{201053}{30000}.
\tag{14}
\]

Its first positive integer argument is `1598`, with value
`3121/2430000`. This proves (12). These are thresholds for the
displayed rational envelopes, not claims of optimal exclusion
thresholds. QED.

The asymptotic allowance of this ledger and this rotation lower bound is

\[
311040\left(\frac{\alpha}{9}-\lambda\right)
=\frac{2670688}{125}=21365.504.
\tag{15}
\]

The round value `21000` leaves an explicit positive linear gap. Every
nonbase parameter in the specified progression exceeds both thresholds:
`j>=1` implies `r>=8`, and already at `r=8` one has `L=13123`,
`m=27870`. This comparison does not claim that `r=8` belongs to the
progression. The actual base `r=4` has `m=330`; its previously known
descent is independent of this theorem. The focused replay records its
first odd checkpoint descent at `i=216`, where `S_216=435` and
`U_216=433`, at shortcut time `436`. Its first shortcut descent is
already at time `435`, at `2y_216`; the two clocks are not conflated.

## 4. Optional distinct cutoff-nine budget on the same new interval

Define `W_(<=9)*` and `B_(<=9)*` by restricting (6) to blocks whose
anchor satisfies `x<=9`. These are not the old `q`-interval quantities.
This smaller charged class uses the inherited deep-entry variation
price instead of discarding every omitted deep block.

Put

\[
\rho_9=\frac{111637}{11197440},\qquad
\mu=\lambda+\rho_9\frac{24}{41}
=\frac{319261}{19128960},\qquad
\beta_9=\frac19+\rho_9-\lambda
=\frac{1234261}{11197440}.
\]

The proof of the phase-compensated first-block ledger in
`research_directions/entry-cutoff-envelope-2026-12-08/CUTOFF_ENVELOPE.md`
is cut-local. Its inherited initial stop is complete before the old
`q`, hence before `Q`; `delta_p>=65>9` is unchanged. With
`Q-p=m-1`, its proof gives

\[
e_n-e_{p+1}\le\mu(m-1)+
\frac{\mathcal W_{\le9}^{\star}}{311040}+\beta_9,
\tag{16}
\]

using `kappa<65/41`. This keeps the original incoming carry and the
exactly once cancelled visit at `p`. In (10), subtracting that visit
changes `7/(9 Gamma_p)` to `4/(9 Gamma_p)>0`; therefore the same strict
coarse lower expression (2) holds for `e_n-e_(p+1)`.

It follows that either of these separate sufficient conditions excludes
the same full survivor contract:

\[
\mathcal W_{\le9}^{\star}\le19500m\quad(m\ge42047),\qquad
6B_{\le9}^{\star}\le m\quad(m\ge747).
\tag{17}
\]

The first comparison has gap

\[
\frac{386437m}{2391120000}
-\frac{389961284113}{57386880000},
\]

positive first at `42047`, with margin `3112823/57386880000`. The
second, using `W_(<=9)*<=100304m/6`, has the same constant and slope
`21778187/2391120000`, positive first at `747`, with margin
`478052423/57386880000`. The asymptotic weight allowance is
`300585374/15375`. Every nonbase parameter exceeds these thresholds
(already `r=9` gives `m=83638`).

Equations (11)--(12) and (17) impose different conditions on different
charged classes. No implication between their round-number weight
premises is asserted. Neither condition is known for the prescribed
source; retaining more permitted deep blocks is not a proof of their
absence or of a source upper bound.

## 5. What must be proved next

The new interface is the actual-source statement (11), or its stronger
count alternative (12), on the **full survivor and central endpoint
case**, with the exact new terminal block included. Alternatively one
could prove (17) for its separately defined cutoff-nine class. A
successful source argument may use the full future cofactor and endpoint
conditions; it must not replace actualness by real feasibility, erase
the incoming cofactor, or assume a source count from a finite vocabulary.

The companion exact checker verifies the rational constants, all six
inherited terminal prices, boundary indexing, an actual base trajectory,
and selected full formal profiles with the original source and cofactor.
Its formal profiles explicitly do not satisfy the complete source
actualness contract. Those finite controls test the displayed formulas
and scope; the ordinary arguments above establish the uniform
conditional implications. No historical-suite or Lean replay, nonbase
full trajectory, or external peer review is claimed.
