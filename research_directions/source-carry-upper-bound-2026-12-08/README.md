# Actual source carry: proved upper bounds and a full-window certificate

Date: 8 December 2026. Parent main:
`d0f5c28f4d1c4d38492347faa4603fc5eb983255`, after merged PR #31.
Branch: `research/source-carry-upper-bound-2026-12-08`.

## Outcome

The actual prescribed source now has a proved **exponentially small
cumulative carry upper bound** on its growing initial window, and a
separate upper bound through an adaptive valuation-budget stopping time.
These are actual-source statements with no later-guard assumption.

The required full-cut upper bound

\[
e_{q+1}-e_{p+1}\le m/60
\]

**remains unproved**. Propagating the initial bound through the remaining
guarded interval gives a leading coefficient `0.181705m`. Using the full
central-band endpoint reduces it to `0.16151555...m`, still above the
necessary loss-failure lower coefficient `0.01927944...m`. A new
adjacent-cofactor unit equation supplies a conditional full-cut upper
certificate; its required source coverage is not established.

The work responds to the request to pursue an upper bound. It does not
replace that missing estimate with another necessary lower bound or
describe an initial-window estimate as a full-horizon result.

## Retained contract

The complete contract is restated in the component notes and preserved
from [the preceding source-carry component](../source-occupation-2026-12-08/README.md):

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,\\
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\quad p=16,\ S_p=51,\\
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d,\\
U_i=\lfloor(L+i+2)\log_2 3\rfloor-L-7,\quad
\delta_i=U_i-S_i,\quad \Gamma_i=3^{L+i+2}/2^{L+7+S_i}.
\end{gathered}
\]

The original target is `N`, not the residual source `z`. The shortcut
clock begins at `2z`; odd checkpoint `i` occurs at time `1+S_i`.
Actualness retains the complete terminal-odd congruence
`v2(3^(L+i+2)+C_i)=S_i+7`, where

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
e_i=2^LC_i/3^{L+i+2},\quad e_{i+1}-e_i=1/(3\Gamma_i).
\]

The retained `k=9` no-suffix band, feasibility, critical total `S_n=U_n`,
and endpoint arithmetic are assumed only where stated. An actual
loss-failure prefix does not assert its actual future total or endpoint.

## Proved results

### 1. The whole initial window has exponentially small carry

Set

\[
A=3^r+21,\quad D=2\cdot10^{16}(r+1+\ln A),\quad
H=\left\lfloor\frac{\ln(A/54)}{\ln D}\right\rfloor.
\]

For every `0<=J<=H`, the actual source satisfies

\[
0\le e_{p+J+1}-e_{p+1}\le
\frac{2^{L+A-J}}{3^{L+19}}\bigl(1-(2/3)^J\bigr)
=:\varepsilon(L,J).
\]

For `J>=1`, this is less than both `2^(-(L+139)/12)` and
`2^(-(L+115)/12-J)`. The estimate bounds the **sum**, not just its
individual terms. It uses the inherited actual-source Yu envelope and
positive increments to obtain a terminal valuation budget, then sums
the resulting geometric majorant. The last carry index does not assert
an additional target guard.

An integer certificate avoids constructing `3^r`:

\[
J_r=\left\lfloor
\frac{\lfloor84r/53\rfloor-6}
{\operatorname{bitlength}(6\cdot10^{16}(r+1))}
\right\rfloor\le H.
\]

At the first nonbase parameter it certifies **259,555,656,054,285**
further odd steps. The crucial limit remains
`H=Theta(r/log r)=o(m)`. Reciprocal moments, actual reciprocal-state
sums, and the nonlinear logarithmic correction have corresponding bounds.

Proofs: [actual early carry](dynamics/ACTUAL_EARLY_CARRY_UPPER_BOUND.md).

### 2. A longer, adaptive actual prefix also has a small budget

Let `tau` be the first index after `p` with `S_tau>U_p`, and put
`ell=tau-p-1`. Without assuming any later guards,

\[
e_\tau-e_{p+1}
\le\frac{f_p2^{1-\ell}}3\bigl(1-(2/3)^\ell\bigr)<1/9,
\qquad f_p=2^{-\{(L+p+2)\log_2 3\}}.
\]

Every earlier original-target guard holds, and `ell>=H`, so this
entire adaptive-prefix carry is smaller than `2^(-J_r)`. The
stopping prefix can extend beyond the fixed initial window. It is
decoded exactly from `z mod 2^(U_p+1)`; the next valuation need not
be known to determine its carry contribution.

The decoder retains the extra terminal-oddness bit, a complete fixed-depth
parameter bijection, and an exact source-residue evaluation formula.
Finite modular controls are distinguished from construction of the full
nonbase source. A finite-prefix-plus-tail certificate is supplied. Its
elementary tail price requires approximately `0.681207m` certified visits
before it can reach `m/60`; the present theorem does not prove that
coverage. Fixed-period counts are not used as moving-horizon pointwise
estimates.

Proofs: [stopped carry and source precision](precision/PRECISION_STOPPED_CARRY.md).

### 3. The current full-window bounds and their gap are explicit

Under actual guards through `q`,

\[
e_{q+1}-e_{p+1}\le
\varepsilon(L,H)+\frac{36341}{150000}(d-H)+\frac15.
\]

For an actual **full** critical central-band survivor, the endpoint also
gives

\[
e_{q+1}-e_{p+1}<
\frac{36341}{225000}(m-1)-\frac{7183}{540}.
\]

Neither upper bound contradicts the inherited necessary carry-growth
inequality. The latter uses the complete endpoint hypothesis; it is
not a restriction on an arbitrary loss-failure prefix.

Proofs and coefficient comparison: [transfer and remaining gap](TRANSFER_AND_GAP.md).

### 4. Adjacent cofactor coverage would give a sufficient upper bound

For each selected shallow edge `i`, the exact cofactor recurrence gives

\[
\frac{3C_i}{C_{i+1}}+
\frac{2^{S_i+7}}{C_{i+1}}=1.
\]

The second coordinate has valuation `S_i+7`, so these pairs are injective
in time. If both cofactors belong to a union of `K` cosets of a rank-`rho`
positive rational group, the inherited Beukers--Schlickewei theorem
allows at most

\[
M=K^2 2^{16\rho+24}
\]

such edges. Both extra generators, including the variable power of two,
are charged. If `U` selected edges are not covered, then

\[
e_{q+1}-e_{p+1}\le
\frac{36341}{2400000}d+\frac1{80}+\frac5{16}(U+M).
\]

Consequently the explicit condition

\[
U+M\le\frac{50977}{3000000}m-\frac1{25}
\]

proves the target `m/60`. More generally any fixed positive fraction
of covered shallow cofactor pairs would suffice eventually if
`K_m^2 2^(16rho_m)=o(m)`. This is coverage of **two adjacent cofactors**,
which is a different premise from the earlier shifted-state coverage.
No such prescribed-source coverage is supplied or inferred from the
short source formula.

Proofs: [adjacent-cofactor upper certificate](arithmetic/ADJACENT_COFACTOR_UPPER_CERTIFICATE.md).

## What remains open

The actual late interval must still be bounded using the prescribed
source. Neither the exponentially small initial carry, a positive
cofactor recurrence, a fixed residue count, nor the conditional unit
certificate proves the uniform full-cut estimate.

A precise next question is whether the exact source congruence can
control carry between successive later valuation-budget crossings,
with a total error small enough to beat the necessary linear lower
bound. The first budget has now been treated. Repeating it at a new
checkpoint without controlling that checkpoint's coefficient would
silently reset the target and is not justified. The cofactor coverage
certificate is another explicit condition to investigate; its truth
for the late actual source remains unsupported.

Even a completed central-band contradiction would leave the other
bands, lower totals, residual parameters, and the broader coefficient
crossing and universal coverage problem.

## Provenance and validation

See [provenance](PROVENANCE.md), [internal review](REVIEW.md), and
[the aggregate receipt](validation.json). Run

```sh
python research_directions/source-carry-upper-bound-2026-12-08/validate.py
```

The suites contain exact modular, rational, and finite combinatorial
controls. The written proofs establish the uniform conclusions; the
controls do not reprove Yu, the rotation estimate, or the unit theorem.
All **796** parent source hashes and **188** historical formal-artifact
hashes are preserved. No historical research suite or Lean proof is
replayed. No nonbase full trajectory is constructed. The prior report,
cleanup, and historical receipts remain preserved.
