# Actual drift and the ordered Syracuse offset

This note records exact deterministic interfaces. No independence assumption
is made about the valuations of a specified integer trajectory.

## A robust descent criterion

Let `C` be the shortcut Collatz map, `x_0=N>0`, and suppose the first `T`
actual steps contain `s` odd inputs. If

\[
\frac{3^s}{2^T}\left(1+\frac1{3N}\right)^s<1,
\]

then some `x_i`, `i<=T`, is below `N`.

Indeed, under the contrary assumption all odd inputs are at least `N`, and
multiplication of the exact step ratios gives

\[
\frac{x_T}{N}
=\frac{3^s}{2^T}\prod_{i<T:\,x_i\ {m odd}}
  \left(1+\frac1{3x_i}\right)
\le\frac{3^s}{2^T}\left(1+\frac1{3N}\right)^s<1.
\]

For the report's residual family, `L=2*3^r+1`, `N=2^L-1`, the known
prefix to `H` has `L+6` steps and `L+2` odd steps. If the next `4L` steps
have at most `floor(17L/8)` odd inputs, put `T=5L+6`. The total odd count
obeys `s<=25L/8+2<=4L<=3N` for every `r>=1`. Therefore

\[
\frac{3^s}{2^T}\le\frac9{64}
 \left(\frac{3^{25}}{2^{40}}\right)^{L/8}<\frac9{64},
\qquad
\left(1+\frac1{3N}\right)^s<3.
\]

The product is below `27/64`. This proves the existing conditional
balance-to-descent implication uniformly, replacing its earlier use of
the general near-one multiplier estimate and separate small cases. It
does not prove the balance premise or replace that general estimate.

## Exact renewal count

Let `b=v_2(H)`, `y_0=H/2^b`, and

\[
a_j=v_2(3y_{j-1}+1),\qquad
y_j=(3y_{j-1}+1)/2^{a_j},\qquad
S_j=\sum_{i=1}^j a_i,\quad S_0=0.
\]

One odd-to-odd step takes exactly `a_j` shortcut steps. The `(m+1)`-st
odd input after `H` occurs at time `b+S_m`. Hence, for every nonnegative
integer `Q`,

\[
A_r(Q)=\min\{m\ge0:b+S_m\ge Q\}.
\]

This includes an initial even run, equality at an odd checkpoint, and a
clipped final block. In particular, with `M=floor(17L/8)`,

\[
A_r(4L)\le M\quad\Longleftrightarrow\quad b+S_M\ge4L.
\]

The right side is an assertion about actual cumulative valuations. The
geometric model with mean two is not a premise of this identity.

## Forward and inverse normalizations

Define the ordered integer numerator

\[
B_m=\sum_{j=1}^m3^{m-j}2^{S_{j-1}}.
\]

Induction in the recurrence proves

\[
2^{S_m}y_m=3^my_0+B_m.
\]

The forward Syracuse offset is `F_m=B_m/2^{S_m}`. The inverse offset
starting at the odd input `y_0` is `g_m=-B_m/3^m`. Thus

\[
F_m=-\frac{3^m}{2^{S_m}}g_m.
\]

For the whole tail including its `b` leading zeros, the report's inverse
offset is `g_w=2^b g_m`; consequently
`F_m=-(3^m/2^{b+S_m})g_w`.

Substitution of the exact source `64H=3^{L+2}+c_r` yields

\[
2^{b+6+S_m}y_m=3^{L+2+m}+c_r3^m+2^{b+6}B_m.
\]

In particular,

\[
y_m\equiv F_m+c_r3^m2^{-(b+6+S_m)}
       \pmod{3^{L+2+m}}.
\]

All denominators here are powers of two, so reduction modulo a power of
three is well defined. Reducing only modulo `3^m` erases the source term.
An estimate for that marginal alone does not identify the residual source.

## The exact dyadic source filter

Fix a positive composition `(a_1,...,a_m)` with total `s`. It is the exact
first `m` Syracuse valuations of an odd positive integer `y_0` if and
only if

\[
B_m\equiv 2^s-3^m y_0\pmod{2^{s+1}}.
\]

Necessity follows because the terminal `y_m` is odd. For sufficiency,
the congruence makes the terminal quotient odd. For `j<m`, reduction
modulo `2^{S_j+1}` gives

\[
B_m\equiv3^{m-j}B_j+3^{m-j-1}2^{S_j}
                    \pmod{2^{S_j+1}}.
\]

All subsequent terms vanish at that modulus. Hence `3^j y_0+B_j`
has valuation exactly `S_j`. The quotients
`y_j=(3^j y_0+B_j)/2^{S_j}` are positive odd integers, and the affine
recurrence proves `v_2(3y_{j-1}+1)=a_j` at every step.

Consequently, for fixed `y_0,m,s`, at most one of the
`binom(s-1,m-1)` positive compositions passes this filter: an actual
trajectory has a unique valuation sequence. When a composition does
pass, its probability under the uniform fixed-sum law is exactly the
reciprocal of that binomial coefficient. This is exponentially small
as `m` grows with `s/m` in a fixed compact subset of `(1,infinity)`.
It is not a polynomial-cost conditioning event. The condition also
fixes the internal pair splits, so the cancellation available after
conditioning only on pair totals cannot simply be reused.

## The retained growth allowance

At the odd checkpoint `y_m`, the full multiplier from the original `N`
is

\[
\gamma_m=3^{L+2+m}/2^{L+6+b+S_m}.
\]

Writing `kappa=log_2(3)`, coefficient crossing is exactly

\[
S_m-\kappa m>(L+2)\kappa-(L+6+b).
\]

The positive leading allowance is `L*log_2(3/2)`. It cannot be dropped
when changing from the original input to its canonical tail.

## Scope and attribution

The affine Syracuse recurrence and its forward offset are standard; see
Tao, *Almost all orbits of the Collatz map attain almost bounded values*,
Section 1.2, https://arxiv.org/html/1909.03562v7. The source formula,
canonical parity prefix, and sufficient balance target are established
in the repository before this continuation. The normalization comparison,
renewal formulation, and simplified robust implication above are proved
directly here. None asserts that all residual inputs descend.
