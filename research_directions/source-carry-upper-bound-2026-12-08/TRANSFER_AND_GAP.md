# Carry upper bounds at the exposed cut and the remaining gap

Date: 8 December 2026. Parent main:
`d0f5c28f4d1c4d38492347faa4603fc5eb983255`, after merged PR #31.

## Status and fixed contract

This note converts the new actual initial carry bound into a bound over
the exposed cut, and records a separate upper bound obtained from the
full central-band endpoint. Both are proved upper bounds. Neither has
the slope required by the existing contradiction criterion. The latter
bound uses the full endpoint hypothesis and must not be attributed to
an arbitrary prefix that merely fails the loss test.

Retain the complete source, target, clock, prefix, horizon, and endpoint
contract of
[the preceding checkpoint](../source-occupation-2026-12-08/README.md):

\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
z=(3^{L+2}+13)/128,\quad p=16,\quad S_p=51,\\
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d,\\
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\kappa=\log_2 3,\quad \delta_i=U_i-S_i,\\
\Gamma_i=3^{L+i+2}/2^{L+7+S_i},\quad
f_i=2^{-\{(L+i+2)\kappa\}}.
\end{gathered}
\tag{1}
\]

The actual prefix is
`(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1)`.
The shortcut clock starts at `H_r=2z`; the checkpoint `y_i` is at
time `1+S_i`. The original target remains `N`, not `z`.

For the exact positive cofactor and normalized carry,

\[
C_0=13,\qquad C_{i+1}=3C_i+2^{S_i+7},\qquad
e_i=\frac{2^L C_i}{3^{L+i+2}},\qquad
e_{i+1}-e_i=\frac1{3\Gamma_i}.
\tag{2}
\]

The complete terminal source condition is still
`v2(3^(L+i+2)+C_i)=S_i+7`. An integral positive cofactor alone does
not supply this condition.

Use the inherited rotation bounds on every consecutive interval of
length `v`, with

\[
\alpha v-3/5\le\sum f_i\le\beta v+3/5,
\qquad \alpha=7159/10000,\quad \beta=36341/50000.
\tag{3}
\]

Write

\[
\mathcal E=e_{q+1}-e_{p+1},\quad
F=\sum_{p<i<n}f_i,\quad
R_{\rm rem}=\sum_{q<i<n}\Gamma_i^{-1}.
\tag{4}
\]

The shift in (4) matters: visit `i` contributes to `e_(i+1)-e_i`.

## 1. Extending a proved initial budget

### Proposition 1. Prefix budget plus the remaining guarded interval

Suppose the actual prescribed source is guarded through `q`. If
`0<=h<d` and a proved bound gives

\[
e_{p+h+1}-e_{p+1}\le Q,
\]

then

\[
\boxed{\quad
\mathcal E\le Q+\frac\beta3(d-h)+\frac15.
\quad}
\tag{5}
\]

If `h=d`, the conclusion is simply `mathcal E<=Q` without a remainder
or a rotation error.

**Proof.** Sum (2) over the known prefix and over
`p+h<i<=q`. On the latter interval the guard gives
`Gamma_i^(-1)=f_i 2^(-delta_i)<=f_i`. Its length is `d-h`, so (3)
gives exactly (5). Only guards through `q` are used. In particular,
neither a future critical total nor a future central-band endpoint has
been assumed. QED.

The source-window theorem in
[the dynamics note](dynamics/ACTUAL_EARLY_CARRY_UPPER_BOUND.md)
sets

\[
A_r=3^r+21,\qquad
D_r=2\cdot10^{16}(r+1+\ln A_r),\qquad
H=\left\lfloor\frac{\ln(A_r/54)}{\ln D_r}\right\rfloor.
\tag{6}
\]

It proves, without later guard assumptions,

\[
e_{p+H+1}-e_{p+1}\le\varepsilon(L,H),
\quad
\varepsilon(L,H)=
\frac{2^{L+A_r-H}}{3^{L+19}}
\bigl(1-(2/3)^H\bigr),
\tag{7}
\]

with `epsilon(L,0)=0`. For `H>=1`,

\[
\varepsilon(L,H)<
\min\{2^{-(L+139)/12},\ 2^{-(L+115)/12-H}\}.
\tag{8}
\]

Since `H<r<d` in the retained progression, (5) gives the new
source-sensitive full-cut upper bound

\[
\boxed{\quad
\mathcal E\le
\varepsilon(L,H)+\frac{36341}{150000}(d-H)+\frac15.
\quad}
\tag{9}
\]

Here `r<d` follows already from `L=2*3^r+1`, `r>=4`, and the
definitions in (1). The early term is exponentially small in `L`.
Nevertheless `H=Theta(r/log r)=o(m)` and `d/m` tends to `3/4`, so
the leading coefficient of this upper estimate is

\[
\frac\beta4=\frac{36341}{200000}=0.181705.
\tag{10}
\]

This is a coefficient of the proved majorant, not a claim that an actual
survivor attains it. A small carry at entry does not restrict the total
contribution of a later guarded interval by itself.

## 2. A stronger upper bound when the full endpoint is in the band

Now additionally assume all the original full endpoint hypotheses:
positive exact valuations through `n`, all guards, critical total
`S_n=U_n`, original feasibility, and the `k=9` no-suffix central band.
In particular, put

\[
\Gamma=\Gamma_n\in(1,2),\quad
\Lambda=3^m/2^{U_n-51}=\Gamma/\Gamma_p,\quad
x=y_p,\quad Y=y_n.
\]

Retain `Gamma_p>24`, `Gamma_0>1`, `m>=64`, `U_n-51-m>=36`,
`Y>=N`, `Y` odd, and `3` not dividing `Y`. As before,

\[
A=\Lambda/3+(\Gamma/3)F,\quad a=1+\Lambda,
\quad c=62\Gamma/3,\quad W=A-c-a>0,
\]

and

\[
a+W/3\le Y-\Lambda x\le a+2W/3=:B_+.
\tag{11}
\]

### Proposition 2. Exact upper-band carry restriction

Every such full actual survivor satisfies

\[
\boxed{\quad
\mathcal E\le
\frac{2F}{9}-\frac{124}{9}
+\frac1{3\Gamma}+\frac2{9\Gamma_p}
-\frac{R_{\rm rem}}3.
\quad}
\tag{12}
\]

Consequently,

\[
\boxed{\quad
\mathcal E<
\frac{36341}{225000}(m-1)-\frac{7183}{540}.
\quad}
\tag{13}
\]

The exact inequality (12) also holds for a formal guarded completion
whose real endpoint is in the same band. Thus its derivation itself
does not extract new source arithmetic.

**Proof.** The normalized-state identity gives

\[
Y-\Lambda x=\Gamma(e_n-e_p).
\]

Expanding the upper band edge yields

\[
\frac{B_+}{\Gamma}
=\frac{2F}{9}-\frac{124}{9}
+\frac1{3\Gamma}+\frac5{9\Gamma_p}.
\]

On the other hand, telescoping with the correct exposed endpoints gives

\[
e_n-e_p=\frac1{3\Gamma_p}+\mathcal E+\frac{R_{\rm rem}}3.
\]

Subtracting proves (12). Use `R_rem>0`, `Gamma>1`, and
`Gamma_p>24` to obtain

\[
\mathcal E<\frac{2F}{9}-\frac{1451}{108}.
\]

There are `m-1` terms in `F`. Applying (3) gives
`2F/9<=2 beta(m-1)/9+2/15`. Since
`2/15-1451/108=-7183/540`, this proves (13). QED.

For a full actual survivor, the minimum of (9) and (13) is valid.
The leading coefficient in (13) is

\[
\frac{2\beta}{9}=\frac{36341}{225000}
=0.16151555\ldots.
\tag{14}
\]

This is stronger than the barrier-only leading coefficient (10), but
still too large. It must not be applied to a mere loss-failure prefix:
that prefix need not have the actual future total and endpoint in (11).

## 3. Numerical margin required for a contradiction

The previously proved necessary condition for a feasible loss failure is

\[
\mathcal E>
\frac{34703m-12194703}{1800000}.
\tag{15}
\]

The proposed source upper bound `mathcal E<=m/60` contradicts (15)
for every `m>=2593`, since

\[
4703\cdot2593-12194703=176>0.
\tag{16}
\]

The leading coefficients make the current gap explicit:

| Quantity | Leading coefficient of `m` | Status |
|---|---:|---|
| Source-window bound propagated using later guards, (9) | `0.181705` | Proved, under guards through the cut. |
| Full central-band upper estimate, (13) | `0.16151555...` | Proved, with the additional full endpoint hypotheses. |
| Necessary loss-failure lower bound, (15) | `0.01927944...` | Proved in the preceding component. |
| Sufficient upper target | `0.01666666...` | Still unproved uniformly for the prescribed source. |

The bounds (9) and (13) do not produce the desired contradiction. In
particular, exponential smallness on `o(m)` initial positions must not
be described as exponential smallness over the entire exposed interval.

The new
[precision certificate](precision/PRECISION_STOPPED_CARRY.md)
permits exact initial source residues to replace the theoretical initial
window by a longer actual certified prefix. Its prefix-plus-tail bound
also states how much of the interval must be controlled before this
particular certificate reaches `m/60`. The new
[adjacent-cofactor arithmetic certificate](arithmetic/ADJACENT_COFACTOR_UPPER_CERTIFICATE.md)
instead gives a full-cut upper estimate under explicit multiplicative
coverage hypotheses. Neither the needed long prefix nor that coverage
is currently proved uniformly for the prescribed source.

## Verification scope

`verify_transfer.py` tests the exact band algebra, index shifts,
threshold arithmetic, and finite formal controls with rational powers
and exact integer barriers. These checks do not make the formal controls
actual. The ordinary arguments above establish the uniform inequalities;
the imported rotation bounds and earlier loss theorem are not reproved
by the finite checks. No earlier frozen source or receipt is modified.
