# Quadratic 3-adic precision and incompatible deficits

This round depends on the constant-center and tail theorems in
`../../round3/three_adic/NOTE.md`. It adds two uniform results: a quadratic
polynomial captures every necessary-depth exponent congruence, and the
deficits K=1 and K=3 cannot both admit smaller two-phase sources for the
same residual parameter r.

Use the established notation

\[
M=3^r,\quad A=A_K=4(3/2)^K,\quad \lambda=\log_3 4,
\qquad
Y_{r,K}=-\frac{\log_3(1-A4^M)}{\lambda},\quad
Y_{0,K}=-\frac{\log_3(1-A)}{\lambda}.
\]

All logarithms in this note are 3-adic. The centers are elements of
Z_3; Y_{0,K} denotes the constant center at q=1, not r=0.

## 1. A quadratic polynomial gives the exact required precision

**Theorem 1.** For all r,K>=1,

\[
v_3\!\left(Y_{r,K}-Y_{0,K}-\frac{A}{1-A}3^r\right)
=K+2r+1,
\tag{1}
\]

and

\[
v_3\!\left(Y_{r,K}-Y_{0,K}
-\frac{A}{1-A}3^r
-\frac{\lambda A}{2(1-A)^2}3^{2r}\right)
=K+3r+1.
\tag{2}
\]

The leading cubic term of the remainder in (2) is

\[
\frac{\lambda^2 A(1+A)}{6(1-A)^3}\,3^{3r}.
\tag{3}
\]

**Proof.** Expand in a variable x with v_3(x)>=1. The convergent
logarithmic and exponential series give

\[
-\frac{\log_3(1-A4^x)-\log_3(1-A)}{\lambda}
=\sum_{n\ge1}\frac{\lambda^{n-1}}{n!}
 \left(\sum_{j\ge1}j^{n-1}A^j\right)x^n.
\tag{4}
\]

The inner sum has valuation exactly K: its j=1 term has valuation K,
whereas all later terms have valuation at least 2K. Thus the nth
coefficient has valuation exactly

\[
K+n-1-v_3(n!).
\tag{5}
\]

For n=1,2,3 the inner sums are respectively A/(1-A), A/(1-A)^2,
and A(1+A)/(1-A)^3. After setting x=3^r, the first three term
valuations are K+r, K+2r+1, and K+3r+1.

Every term with n>=4 has strictly larger valuation than the cubic
term. Indeed, v_3(n!)<=(n-1)/2 gives

\[
[K+n(r+1)-1-v_3(n!)]-[K+3r+1]
\ge(n-3)r+(n-3)/2>0.
\]

The cubic term is also strictly later than the quadratic term when
r>=1. Therefore neither leading remainder can cancel, proving the
exact valuations (1)--(2).

**Necessary-depth corollary.** Let h_0(r) be the least integer satisfying

\[
3^{h_0}>2^{h_0-1}3^{r+1}.
\]

The stronger Round 1 source bound requires a>=a_0=K+h_0(r). Since

\[
\frac{3^{3r+1}}{2^{3r}3^{r+1}}=(9/8)^r>1,
\]

we have h_0(r)<=3r+1. Hence the modulus exponent a_0-1 is at most
K+3r, strictly below the remainder valuation in (2). It follows that
the complete necessary-depth congruence is exactly

\[
y\equiv
Y_{0,K}+\frac{A}{1-A}3^r
+\frac{\lambda A}{2(1-A)^2}3^{2r}
\pmod{3^{K+h_0(r)-1}}.
\tag{6}
\]

The right side is a quadratic polynomial in M=3^r, with fixed 3-adic
coefficients for each K. This is an exact finite-precision reduction,
not a numerical approximation with an unspecified error.

For r>=2 the linear term alone is insufficient in general: h_0(r)>=2r+3,
so the nonzero quadratic term lies within the required precision. The
quadratic reduction only tests the necessary depth a_0. A candidate
surviving it must still have its full valuation checked and must satisfy
the exact real source inequality. It does not establish existence.

## 2. Deficits one and three are incompatible at the same r

**Theorem 2.** For any r>=3, at most one of K=1 and K=3 can admit a
smaller two-complete-phase source at W_r.

**Proof.** The constant centers satisfy the exact relation

\[
Y_{0,3}=2Y_{0,1}+1/2.
\tag{7}
\]

Indeed 1-A_1=-5, 1-A_3=-25/2=(-5)^2/(-2), and
log_3(-2)=lambda/2. All these logarithm arguments are in 1+3 Z_3.

Set E_r=Y_{r,3}-2Y_{r,1}-1/2. The first-order expansion (1),
together with (7), gives

\[
E_r=\left(-\frac{27}{25}+\frac{12}{5}\right)M
+O_3(3^{2r+2})
=\frac{33}{25}M+O_3(3^{2r+2}).
\tag{8}
\]

Here O_3(3^e) means an element of 3^e Z_3. In particular

\[
\frac{E_r}{M}\equiv\frac{33}{25}\equiv6\pmod9.
\tag{9}
\]

Suppose both deficits admitted sources. Their first even exponents
would be 2y_1 and 2y_3 with 0<y_i<M. Round 1 and the center equation
give y_i congruent to Y_{r,i} with precision at least 3^(r+2).
Consequently

\[
y_3-2y_1-1/2\equiv E_r\pmod{3^{r+2}}.
\tag{10}
\]

Because E_r is divisible by M, the number

\[
m=\frac{4y_1+1-2y_3}{M}
\]

is an odd integer. The bounds 0<y_i<M imply -2<m<4, hence
m is one of -1,1,3. Dividing (10) by M and using (9) requires

\[
-m/2\equiv6\pmod9,
\qquad\hbox{equivalently }m\equiv6\pmod9.
\]

None of -1,1,3 has that residue. This contradiction proves the theorem.

Together with Round 3's K=2 exclusion, at most r-2 distinct deficit
values could support smaller sources at any fixed r>=3. This counts
possible successful deficits; it does not identify which of K=1 or K=3
must fail without evaluating their congruences.

## 3. What remains and how the formulas are checked

The quadratic reduction separates a constant-center ternary tail from
an explicit moving correction. The obstruction is still arithmetic:
we have no uniform bound preventing the required tail from agreeing
with the correction to the necessary precision as r and K vary.
The irrationality of the nonexceptional centers, and a real power-gap
bound, do not supply that missing 3-adic approximation estimate.

`verify_precision.py` compares two independent computations: finite
exponent lifting for the exact centers, and the convergent logarithm
series for lambda in the quadratic polynomial. It verifies the exact
linear and quadratic remainder valuations, the necessary-depth
congruence, the constant-center identity, and the signed residue in
(9). It also checks that the two weak bounded exponent filters never
both pass on the stated control range. These are finite controls of
the uniform proofs, not an extrapolation from a larger residual scan.
