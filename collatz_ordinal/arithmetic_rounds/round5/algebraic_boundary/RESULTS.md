# The boundary deficit is excluded for every residual index

**Theorem.** Let `N_r=2^(2*3^r+1)-1`, and let `W_r` be its second
complete-phase checkpoint. No positive source smaller than `N_r`
can reach `W_r` in two complete phases with long-run deficit `K=r`.
This holds for every integer `r>=1`.

The proof uses Yu's verified bound on products of algebraic powers.
The algebraic number is a root of a quartic depending on `r`; its
height is included explicitly. All `r>=64` are excluded uniformly,
and 63 exact modular calculations complete the theorem.

This eliminates one whole boundary of the two-phase classification.
It does not eliminate the deficits `1<=K<r`, arbitrary phase counts,
or the possibility of a non-descending orbit.

## 1. Why the full source inequality changes the comparison

The inverse classification from
`../../round1/variable_phases/NOTE.md` gives, at `K=r`,

\[
x=3^{r-1},\qquad b=2x,\qquad a=r+h,
\qquad 3^h>2^{h+b+1}.                              \tag{1}
\]

Here `a,b` are the first phase's odd and even lengths. To recall the
forced value of `b`, it is even with `v_3(b)=r-1`, while
`a<=2*3^r` and `3^a>2^{a+b}`. The inequality `27<32` implies
`3b<2a<=4*3^r`. Thus the only allowed positive multiple of
`2*3^(r-1)` is `b=2x`.

Since `(3/2)^h<2^h`, the last inequality in (1) implies

\[
\boxed{a>2x=2\cdot3^{r-1}.}                       \tag{2}
\]

This is exponentially stronger than the weaker necessary depth
`a>=r+h_0(r)` used in the preceding rational-truncation audit.
Retaining (2) is what makes the present application decisive.

Set

\[
A=\frac{12x}{2^r}=4(3/2)^r,\qquad u=4^x.
\]

The exact first inverse numerator is

\[
E_r=A u^4-u+1.                                    \tag{3}
\]

An actual source requires `v_3(E_r)>=a`, so (2) gives

\[
\boxed{v_3(E_r)>2\cdot3^{r-1}.}                   \tag{4}
\]

## 2. An algebraic root with controlled degree and height

Because `v_3(A)=r>=1`, the map `z -> 1+A z^4` is a strict
contraction on `1+3 Z_3`. Its unique fixed point `eta_r` satisfies

\[
\eta_r\in1+3\mathbb Z_3,\qquad
P_r(\eta_r)=0,
\quad P_r(X)=12xX^4-2^rX+2^r.                      \tag{5}
\]

In particular, `eta_r` is a nonzero algebraic number with degree
`d=[Q(eta_r):Q]<=4`. At the prime specified by this embedding into
`Q_3`, the completion is `Q_3`: it is a subfield of `Q_3` containing
the dense subfield `Q`. Thus its local ramification index and residue
degree are both one, and the ideal valuation in Yu's theorem is our
ordinary `v_3`.

Here is an elementary height bound, including the complex-log
condition needed later. Write `c=12x=4*3^r` and `B=2^r`; then
`c>2B`. Every complex root `z` of `P_r` has `|z|<1`. Otherwise

\[
c|z|^4=B|z-1|\le2B|z|
\]

would contradict `c>2B` and `|z|>=1`.

Let `f` be the primitive integral minimal polynomial of `eta_r`,
with positive leading coefficient `c_f`. Gauss's lemma implies
`f | P_r` in `Z[X]`, hence `c_f<=c`. All its roots have modulus
less than one. The standard minimal-polynomial definition of
logarithmic absolute height therefore gives

\[
\mathrm h(\eta_r)=\frac{\log c_f}{d}
\le\log c=\log4+r\log3<2(r+1).                    \tag{6}
\]

Its nonzero integer constant coefficient also implies that the
product of the moduli of all its roots is at least `1/c_f`.
Since every other modulus is below one, each individual root has
modulus at least `1/c_f>=1/c`. For the principal complex logarithm,
this proves

\[
|\log\eta_r|\le \log c+\pi<2(r+1)+4.              \tag{7}
\]

These bounds hold for every complex conjugate, so there is no
uncontrolled choice of complex embedding.

## 3. Exact conversion into Yu's product expression

The factorization

\[
A u^4-u+1=(u-\eta_r)
\bigl(A(u^3+u^2\eta_r+u\eta_r^2+\eta_r^3)-1\bigr)
\]

has a ternary unit as its second factor, since `v_3(A)>=1` and
`u,eta_r` are units. Therefore

\[
\boxed{v_3(E_r)=v_3(4^x/\eta_r-1).}               \tag{8}
\]

The expression is nonzero. Indeed, `A>1` and the positive rational
number `u=4^x` exceeds one, so `A u^4-u+1>0`. If `eta_r=4^x`,
equation (5) would force this positive rational number to vanish.

## 4. A verified specialization with explicit constants

Use the introductory theorem on printed pp.241--242 of Kunrui Yu,
*Linear forms in p-adic logarithms III*, Compositio Mathematica
91 (1994), 241--276:

<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>

Set

\[
(\alpha_1,\alpha_2)=(4,\eta_r),\quad
(b_1,b_2)=(x,-1),\quad p=3,\quad n=2,\quad
1\le d\le4,\quad e=f=1,
\quad h_1=2,\quad h_2=4(r+1).                      \tag{9}
\]

The heights are ordered. Equations (6)--(7) and `pi<4` verify
`h_j>=max(h(alpha_j),|log alpha_j|/(10d),log3)` for both bases.
The fixed exponent `b_2=-1` has minimal ternary valuation zero,
so the paper's stated refinement permits `h'=max(h_1,1)=2`.
Nonvanishing was proved above; multiplicative independence is not
a hypothesis of this introductory bound.

With `B_Y=max(x,3)`, the bound is

\[
v_3(4^x/\eta_r-1)<\Phi\log(dB_Y),
\]

where

\[
\Phi=22000\left(\frac{28.5d}{\sqrt{\log3}}\right)^6
       \cdot16(r+1)\log(40d).                      \tag{10}
\]

We have `log3>1`, `d<=4`, and `log160<6`, so

\[
\Phi<22000\cdot114^6\cdot96(r+1).
\]

Also `log(dB_Y)<2(r+1)` for every `r>=1`: use
`log4<2`, `log3<2`, and
`B_Y=3^max(r-1,1)`. Consequently

\[
\begin{aligned}
v_3(E_r)
&<22000\cdot114^6\cdot192(r+1)^2\\
&=9271564363505664000\,(r+1)^2\\
&<10^{25}(r+1)^2.                                 \tag{11}
\end{aligned}
\]

The deliberately loose last constant keeps the cutoff simple.
The displayed integer majorant makes the calculation reproducible
without rounding logarithms.

## 5. Uniform large-index exclusion and the finite completion

At `r=64` the exact integer comparison is

\[
2\cdot3^{63}
=2289122546861674989771899392854
>10^{25}\cdot65^2
=42250000000000000000000000000.
\]

The ratio `2*3^(r-1)/(r+1)^2` increases for `r>=1`, since

\[
3(r+1)^2-(r+2)^2=2r^2+2r-1>0.
\]

Hence (4) and (11) contradict one another for every `r>=64`.

For the remaining 63 values, let `h_0(r)` be the least integer with
`3^h_0>2^(h_0-1)*3^(r+1)`. The previously established necessary
source depth is `a>=r+h_0(r)`. The independent checker evaluates

\[
12x\,4^{4x}-2^r4^x+2^r
\pmod{3^{r+h_0(r)}}                               \tag{12}
\]

and verifies it is nonzero for each `1<=r<=63`. Multiplication by
`2^r` does not change a ternary valuation, so each calculation
contradicts the necessary divisibility of `E_r`. It also compares
(12) with a second computation using the original intermediate
checkpoint and inverse numerator.

`verify_boundary.py` and `receipt.json` contain the complete finite
certificate. Combining it with the uniform bound proves the theorem
for every `r>=1`.

## 6. What this changes in the approximation assessment

The preceding rational-truncation audit remains correct about the
weak depth `h_0` and the heights of its rational approximants. The
present theorem uses an algebraic approximant directly and retains
the much stronger source inequality `a>2*3^(r-1)`. This produces a
successful, quantitative application of transcendence theory:

\[
\text{required valuation grows exponentially in }r,
\qquad
\text{Yu's permitted valuation grows quadratically in }r.
\]

The root varies with `r`, but its degree is bounded by four and its
height grows only linearly. Both dependencies have been accounted
for. The conclusion is a complete exclusion of `K=r`, rather than
an extrapolation of a finite search or an assumption about typical
ternary digits.
