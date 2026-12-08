# A terminal-depth budget for the original carry

Date: 8 December 2026. Baseline: merged PR #33, main
`47174a6d1089bac15c7f910cd7122cc40e57f62e`.

## Result and status

The original-scale renewal upper bound can charge its excess above a
cheap per-visit rate only to six terminal slack levels, with explicit
different prices. This gives a sharper sufficient upper certificate.
Moreover, comparing directly with the existing strict-loss lower bound
relaxes the sufficient unweighted source count from `B_*<=m/40` to
`B_*<=m/29` for every nonbase parameter in the prescribed progression.

Neither source count is proved here. This is a stronger quantitative
interface for the missing actual-source theorem, not a contradiction
for all actual survivors or a proof of Collatz. The work implements the
user's ultimate proof goal and autonomous stacked-checkpoint instruction
in [GOAL_AND_WORKFLOW.md](GOAL_AND_WORKFLOW.md).

## 1. Retained contract and frozen inputs

Retain the source, target, and notation from
[the post-stopping synthesis](../post-stopping-carry-2026-12-08/POST_STOPPING_SYNTHESIS.md):

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,
\]
\[
p=16,\quad S_p=51,\quad n=\lfloor17L/8\rfloor,\quad
m=n-p,\quad d=\lfloor3m/4\rfloor,\quad q=p+d.
\]

The actual sixteen-valuation prefix, shortcut clock from `2z`, original
target guards, and complete terminal-odd source congruence are unchanged.
Write

\[
\kappa=\log_2 3,\quad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad \theta_i=\{(L+i+2)\kappa\},\quad f_i=2^{-\theta_i},
\]
\[
\delta_i=U_i-S_i,\quad \Gamma_i=2^{\delta_i}/f_i,
\quad e_{i+1}-e_i=\frac1{3\Gamma_i},\quad
\Delta e=e_{q+1}-e_{p+1}.
\]

Assume actual guards through `q`; the upper ledger itself also holds
for the corresponding positive formal words with these coefficients.
Actualness and all retained feasibility hypotheses remain necessary
when the inherited strict-loss lower bound is invoked. No future
critical total or endpoint is inferred from a guarded prefix.

Partition visits `p,...,q` into the static-barrier blocks of the
[frozen renewal theorem](../post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md).
For a block anchored at `a`, set

\[
b=\min(\min\{i>a:S_i>U_a\},q+1),\quad c=b-1,\quad
\ell=c-a,\quad t=\ell+1,\quad u=U_a-S_c\ge0.
\tag{1}
\]

The block contains visits `a,...,c`, and its carry is `e_b-e_a`.
The last block may be truncated. Set

\[
\lambda=\frac{211}{19440}=\frac{3376}{311040},\qquad
\mathcal E=\{\text{blocks}:\ell\le3,\ u+\ell\le4\},\qquad
B_*=|\mathcal E|.
\tag{2}
\]

The frozen bound makes every block outside `mathcal E` cost at most
`lambda*t`. Its proof uses
`f_a*2^(-u)*phi_ell`, where `phi_ell=2^(-ell)-2/3^(ell+1)`;
`phi_ell/(ell+1)<=lambda` for `ell>=4`, and the four remaining
large-undershoot cases are cheap as well. These are original coefficients,
not coefficients restarted at a block boundary.

## 2. The price at the last visit

### Lemma 1. Backward terminal bound

Every block in (1) satisfies

\[
e_b-e_a\le \frac{\psi_\ell}{\Gamma_c},\qquad
\psi_\ell=\left(\frac32\right)^\ell-\frac23.
\tag{3}
\]

For `ell<=3`, let `sigma=delta_c`. An eligible terminal level must satisfy
`sigma>=floor(ell*kappa)`. At such a level the following phase-independent
rational bound holds:

\[
\boxed{e_b-e_a\le M_{\ell,\sigma}
 :=\frac{\psi_\ell}{\max(2^\sigma,3^\ell)}.}
\tag{4}
\]

**Proof.** Positive valuations imply `S_c-S_(c-j)>=j`. Therefore

\[
\frac1{\Gamma_{c-j}}
=\frac1{\Gamma_c}\frac{3^j}{2^{S_c-S_{c-j}}}
\le\frac1{\Gamma_c}\left(\frac32\right)^j.
\]

Sum for `0<=j<=ell` and divide by three to get (3). Next set
`theta=theta_c`. The barrier difference is

\[
D_\ell=U_c-U_a=\lceil\ell\kappa-\theta\rceil,
\qquad \sigma=D_\ell+u\ge D_\ell.
\tag{5}
\]

For positive `ell`, this gives `sigma>=floor(ell*kappa)`. If
`sigma=floor(ell*kappa)`, it also gives
`theta>=ell*kappa-sigma`, hence
`f_c<=2^sigma/3^ell`. If `sigma>=ceil(ell*kappa)`, use `f_c<1`.
Inserting these bounds in `psi_ell*f_c*2^(-sigma)` proves (4).
For `ell=0` the same formula follows directly. The argument uses no
guard or valuation at `b`, so it covers the truncated last block. QED.

The bound is a supremum over allowed phases and positive formal block
data. It does not assert attainment by the prescribed source.

## 3. Six explicit excess weights

For `sigma=0,...,5`, let `R_sigma` count blocks in `mathcal E` whose
terminal visit `c` has `delta_c=sigma`. Define

\[
(w_0,w_1,w_2,w_3,w_4,w_5)
=(100304,79648,58048,44592,20652,12821),
\qquad \mathcal W=\sum_{\sigma=0}^{5}w_\sigma R_\sigma.
\tag{6}
\]

### Theorem 2. Weighted terminal-depth ledger

Under the retained guarded-prefix hypotheses,

\[
\boxed{\Delta e\le
\frac{3376(d+1)+\mathcal W}{311040}
-\frac1{3\Gamma_p}.}
\tag{7}
\]

In particular, blocks ending at level six or higher need no excess
charge, even when they belong to the earlier set `mathcal E`.

**Proof.** For `ell=0,1,2,3`, the minimum terminal levels from (5) are
`0,1,3,4`. Maximize the positive excess of (4) above `lambda*(ell+1)`
over the eligible lengths. The exact maxima are as follows.

| Terminal level | Maximizing ell | Excess bound | Numerator over 311040 |
|---|---:|---|---:|
| 0 | 0 | `1/3-lambda` | 100304 |
| 1 | 1 | `5/18-2lambda` | 79648 |
| 2 | 1 | `5/24-2lambda` | 58048 |
| 3 | 2 | `19/108-3lambda` | 44592 |
| 4 | 2 | `19/192-3lambda` | 20652 |
| 5 | 3 | `65/768-4lambda` | 12821 |

At level four the two-transition block has the larger *excess*; merely
maximizing total block cost would select the wrong row. For every
`sigma>=6` and `ell<=3`,

\[
\frac{M_{\ell,\sigma}}{\ell+1}
\le\frac1{64}\max_{0\le h\le3}\frac{\psi_h}{h+1}
=\frac{65}{6144}<\lambda,
\qquad \lambda-\frac{65}{6144}=\frac{683}{2488320}.
\tag{8}
\]

Charge every block its baseline `lambda*t`, and only the indicated
excess for blocks in `mathcal E` with terminal level at most five.
All other blocks are cheap by (2) or (8). The lengths sum to `d+1`.
Their carries telescope to `e_(q+1)-e_p`; subtract the original
initial visit `1/(3Gamma_p)` to recover `Delta e`. QED.

### Corollary 2.1. A sufficient weighted m/60 certificate

Either of the following conditions implies `Delta e<m/60`:

\[
\mathcal W\le5184m-3376(d+1),
\quad\text{or, more conservatively,}\quad
\boxed{\mathcal W\le2652m-3376.}
\tag{9}
\]

**Proof.** Use `d<=3m/4` in (7); the subtracted initial visit is
strictly positive. QED.

Since `mathcal W<=100304*B_*`, the old condition `40B_*<=m` implies
the conservative condition in (9) for `m>=24`. The new certificate
permits more short blocks at the cheaper levels and imposes no count
restriction on the discarded level-six terminal blocks. The required
source bound on `mathcal W` remains open.

## 4. Comparing directly with strict-loss failure

The sufficient target `m/60` was chosen below the known lower bound;
reaching it is not logically necessary for the contradiction. Every
retained feasible strict-loss failure requires

\[
\Delta e>\frac{34703m-12194703}{1800000}.
\tag{10}
\]

### Corollary 3. A more permissive sufficient count

For `m>=356538`, no retained actual feasible strict-loss failure can
also satisfy

\[
\boxed{29B_*\le m.}
\tag{11}
\]

Every nonbase parameter of the prescribed progression meets this
size threshold. Thus proving (11) for those candidates would suffice
for the retained strict-loss/central-band exclusion, even though it
need not establish `Delta e<=m/60`.

**Proof.** From (7), `mathcal W<=100304 B_*`, and `d<=3m/4`, discard
the negative initial term to obtain the upper bound

\[
\Delta e<\lambda\left(\frac{3m}{4}+1\right)
 +\left(\frac13-\lambda\right)\frac{m}{29}.
\tag{12}
\]

Subtract the right side of (12) from the right side of (10). The
result is exactly

\[
\frac{3353}{176175000}m-\frac{329784481}{48600000}.
\tag{13}
\]

It is positive once
`m>9563749949/26824`, and in particular for `m>=356538`.
At that integer threshold its value is `25363/1409400000>0`.
The necessary strict lower bound and the upper bound are incompatible.

For a nonbase member, `r=4+2^54*j`, `j>=1`, implies `r>=12`.
At `r=12`, `L=1062883` and `m=2258610`; both increase with `r`.
This establishes the size threshold without materializing any nonbase
source. The base `r=4` is outside this corollary's threshold and retains
its separately recorded descent. QED.

The threshold is a conservative sufficient threshold, not a claim of
minimality. The same comparison works with (7) directly and its actual
weighted count. In particular `mathcal W<=3400m` would already contradict
(10) for `m>=32633`, another sufficient but unproved source budget.

## 5. What remains to prove

The terminal visits are distinct positions, and the cheap/excess split
now depends on six explicit shallow levels. Arithmetic counting can
therefore target those terminal visits, with their unequal weights,
instead of bounding every renewal equally. This reduction does not
bound the number of visits at any level. The residence theorem for
constant slack does not control arbitrary switching among these levels.

A source theorem establishing (9), (11), or a suitable direct weighted
comparison with (10) is still missing. Even the ensuing complete
central-band exclusion would leave other bands, lower totals, residual
parameters, coefficient crossing, and universal certificate coverage.
The ultimate proof goal does not change those quantifiers.

## 6. Review and finite verification

The lead derived the terminal phase prices, depth-five cutoff, integer
weights, and direct `m/29` comparison. An independent internal renewal
review checked the exact phase domains, the level-four maximizer, the
level-six gap, and all threshold constants before publication.

The exact checker tests the rational extrema, positive formal renewal
blocks with exact mechanical phases, actual guarded prefixes of the
accessible base source, and the conservative threshold arithmetic.
Its formal blocks are not asserted to be actual source trajectories.
The base controls stop at the known first odd checkpoint below the
original target. No nonbase full source, historical suite, new Lean
proof, or new deep external estimate is used.
