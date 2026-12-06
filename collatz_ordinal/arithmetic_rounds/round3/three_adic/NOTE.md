# Constant 3-adic centers and a uniform excluded deficit

This round depends on the complete two-phase classification in
`../../round1/variable_phases/NOTE.md`. It obtains a fixed-center digit
criterion for the remaining inverse exponent and excludes the entire
deficit K=2 uniformly in the residual parameter. It does not extend a
finite scan to a universal absence claim.

## 1. The exact remaining exponent equation

Write

\[
M=3^r,\quad L=2M+1,\quad
1\le K\le r,\quad c=L+1-K,\quad a=K+h,\quad b=2y.
\]

Round 1 proves that every smaller two-phase source at W_r has this form,
with

\[
1\le y<M,\qquad a\ge K+r+2.
\tag{1}
\]

Set

\[
A_K=4(3/2)^K,\quad q_r=4^{3^r},\quad \lambda=\log_3 4.
\]

Here and below the logarithms are 3-adic, defined on 1+3 Z_3. In
particular v_3(lambda)=1. The negative real values of some logarithm
arguments create no branch ambiguity: all arguments used below lie in
1+3 Z_3.

The resonant endpoint is Z=A_K q_r-1. Its inverse divisibility condition
is exactly

\[
4^y(1-A_Kq_r)\equiv1\pmod{3^a}.
\tag{2}
\]

Define the perturbed and constant exponent centers

\[
Y_{r,K}=-\frac{\log_3(1-A_Kq_r)}{\lambda},\qquad
Y_{0,K}=-\frac{\log_3(1-A_K)}{\lambda}.
\tag{3}
\]

Both belong to Z_3 and have valuation K-1. The symbol Y_{0,K} means
the constant center at q=1; it does not substitute r=0 into q_r.
As the 3-adic logarithm preserves valuation on 1+3 Z_3, (2) is equivalent to

\[
y\equiv Y_{r,K}\pmod{3^{a-1}}.
\tag{4}
\]

This equivalence retains the inverse integrality guard. The strict real
condition remains the separate exact inequality

\[
3^h>2^{h+2y+1}.
\tag{5}
\]

## 2. A uniform truncation and tail theorem

**Theorem 1.** For all r,K>=1,

\[
v_3(Y_{r,K}-Y_{0,K})=K+r,
\tag{6}
\]

and

\[
\frac{Y_{r,K}-Y_{0,K}}{3^{K+r}}
\equiv(-1)^K\pmod3.
\tag{7}
\]

Consequently every smaller source satisfying (1) has

\[
y=[Y_{0,K}]_{3^r},\qquad
v_3(Y_{0,K}-y)=K+r,
\qquad
\frac{Y_{0,K}-y}{3^{K+r}}\equiv(-1)^{K+1}\pmod3.
\tag{8}
\]

The bracket denotes the least nonnegative residue. In the ternary
expansion of the fixed center Y_{0,K}, the digits at positions
r,...,r+K-1 must therefore be zero; the digit at position r+K must
be 1 when K is odd and 2 when K is even. Positions are counted from zero.

**Proof.** Put w=q_r-1 and C=A_K/(1-A_K). Then

\[
Y_{r,K}-Y_{0,K}
=-\frac{\log_3(1-Cw)}{\lambda}.
\]

LTE gives v_3(w)=r+1, while v_3(C)=K. The logarithm numerator has
valuation K+r+1, proving (6). Moreover

\[
\frac{w}{\lambda}\equiv3^r\pmod{3^{2r+1}},
\]

by the exponential series for q_r=exp(lambda 3^r). The higher terms
in -log(1-Cw)/lambda have larger valuation than its first term. Thus

\[
Y_{r,K}-Y_{0,K}
\equiv C3^r\pmod{3^{K+r+1}}.
\]

Since C/3^K is congruent to 2^(2-K), and hence to (-1)^K modulo 3,
(7) follows.

For a source satisfying (1), the modulus exponent in (4) obeys
a-1>=K+r+1. Reducing modulo 3^r, and using 0<y<3^r, identifies y
with the unique truncation in (8). The error y-Y_{r,K} has valuation
at least K+r+1, so it cannot cancel the leading term of
Y_{r,K}-Y_{0,K}, which has valuation exactly K+r. This proves the
remaining assertions, including the sign in (8).

The precision a-1>=K+r+1 is essential. Precision only K+r would not
determine the nonzero digit at position K+r.

**Exact finite filter.** Conversely, let y be the r-digit truncation
of Y_{0,K}. The digit pattern just stated is equivalent to

\[
y\equiv Y_{r,K}\pmod{3^{K+r+1}}.
\tag{9}
\]

Thus it is necessary and sufficient for the inverse divisibility at
the particular depth a=K+r+2. It does not by itself imply the larger
surplus bound, the full required valuation, or the real contraction (5).

## 3. The entire K=2 branch is impossible

**Theorem 2.** No smaller two-complete-phase source at W_r has K=2,
for any r>=2.

**Proof by the center.** Here A_2=9 and 1-A_2=-8. Both -2 and -8
belong to 1+3 Z_3, and (-2)^2=4, (-2)^3=-8. Therefore

\[
Y_{0,2}=-3/2=3+3^2+3^3+\cdots\quad\hbox{in }Z_3.
\]

For r>=1 its r-digit truncation is (3^r-3)/2, and the omitted tail
is -3^r/2, with valuation r. Theorem 1 would require valuation r+2.
This is a contradiction.

**Independent elementary proof.** In this branch

\[
Z=9\,4^{3^r}-1.
\]

For every permitted even b with 1<=b<=2*3^r-2,

\[
2^bZ+1=(2^{b+3}+1)+9\,2^b(4^{3^r}-1).
\tag{10}
\]

The second summand has valuation r+3. Since b+3 is odd, LTE gives

\[
v_3(2^{b+3}+1)=1+v_3(b+3)\le r+1;
\]

the final inequality uses 0<b+3<3^(r+1). Consequently

\[
v_3(2^bZ+1)=1+v_3(b+3)\le r+1.
\tag{11}
\]

But the necessary odd depth is a>=r+4 when K=2. This proves the
exclusion without evaluating any 3-adic logarithm.

## 4. Why this does not settle the other deficits

The excluded constant center is rational. It is the only rational one
among the Y_{0,K}, K>=1. Indeed, a rational value of
-log(1-A_K)/log4 would imply a rational multiplicative dependence
between 1-A_K and 4, because the logarithm is injective on 1+3 Z_3.
The rational number 1-A_K would then have absolute value an integer
power of two. For K=1 its absolute value is 5. For K>=3 it is

\[
\frac{3^K-2^{K-2}}{2^{K-2}},
\]

whose numerator is an odd integer greater than one. Only K=2 gives
the power of two 8.

This elementary irrationality observation gives no effective restriction
on the positions of zero digits in the other centers. In particular it
does not exclude the required blocks 0^K followed by the specified digit.
Even passing that block only establishes the shallow filter (9); the
remaining higher digits must still match the moving perturbation, and
the actual inverse source must satisfy (5). A real logarithmic lower
bound for powers of two and three does not automatically bound those
3-adic tails.

The improvement over a parameter scan is uniform: the full K=2 family
is removed, and every other case is tied to a precise truncation of a
fixed 3-adic number, with an exact signed tail condition.

## 5. Exact controls

`verify_centers.py` computes the centers by finite modular exponent
lifting, without evaluating a numerical logarithm. It independently
checks the exact perturbation valuation, its leading sign, and both
directions of the shallow digit filter on stated finite ranges. It also
checks (11) by direct modular valuation for every permitted even b in
the stated K=2 ranges. The receipt distinguishes these controls from the
uniform proof and makes no universal two-phase absence claim.
