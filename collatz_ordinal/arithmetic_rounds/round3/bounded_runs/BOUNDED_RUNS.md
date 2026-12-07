# Variable even runs: polynomial parameterizations and a genuine logarithm bound

## Results and the remaining boundary

Write \(t_r=3^r\), \(L_r=2t_r+1\), \(N_r=2^{L_r}-1\), and
\(A_{r,k}=3^k2^{L_r}-1\). This round establishes three extensions of
the fixed-pump obstruction.

| Parameter family | Established conclusion |
|---|---|
| A fixed number of phases, with every odd and even run length a fixed integer polynomial in \(3^r\) | Only finitely many smaller-source anchor hits, for every fixed \(k\ge1\) |
| One phase at \(A_{r,1}\), with even length \(b(r)=P(3^r)\) | Explicit exclusion for \(r\ge v_3(25\cdot4^{P(0)}-1)\) |
| One phase at \(A_{r,1}\), with \(\log b(r)=o(r)\), including every polynomially bounded \(b(r)\) in \(r\) | Eventual exclusion using a verified effective theorem on \(3\)-adic logarithms |

The first result permits the even runs to vary; the earlier bounded
expression theorem did not permit pure-even variable pumps. Its general
proof establishes an eventual cutoff, but does not supply a numerical
cutoff without calculating the order and coefficient of an associated
analytic function. The second result and the worked example below do
supply explicit cutoffs. The logarithm theorem in the third result is
effective but has a very large specialized constant.

None of these statements excludes arbitrary phase-length functions.
In particular, a freely chosen even run on the scale of \(3^r\) is
not covered merely by the growth condition in the third row.

## 1. The exact one-phase obstruction

Suppose a complete phase

\[
m\xrightarrow{1^a0^b}A_{r,1},\qquad 0<m<N_r,
\qquad a,b\ge1
\]

exists. Its inverse is

\[
m+1=\frac{2^a}{3^a}\bigl(2^b A_{r,1}+1\bigr).
                                                               \tag{1}
\]

The Round 1 anchor depth theorem gives \(a\ge r+3\). Divisibility
in (1) first implies that \(b\) is even. The difference between the
actual and fixed-shadow numerators is

\[
(2^bA_{r,1}+1)-(5\cdot2^b+1)=3\cdot2^b(N_r-1),
\]

of exact ternary valuation \(r+2\). Since the actual numerator has
valuation at least \(a>r+2\), subtraction forces

\[
\boxed{v_3(5\cdot2^b+1)=r+2.}                     \tag{2}
\]

Because \(b\) is even, \(5\cdot2^b-1\) is a ternary unit, so an
equivalent necessary condition is

\[
\boxed{v_3(25\cdot4^b-1)=r+2.}                    \tag{3}
\]

These are necessary conditions, not sufficiency statements. They retain
the true smaller-source assumption through the depth theorem. A
one-phase source of this anchor is exactly a resonant \(K=1\) source
of the earlier two-phase checkpoint after appending the shared long
phase; that correspondence is not counted as a new exclusion here.

## 2. An explicit cutoff for polynomial even lengths in \(3^r\)

**Theorem 1.** Fix \(P\in\mathbb Z[t]\), and suppose the proposed
even length is \(b_r=P(3^r)\). Put

\[
b_0=P(0),\qquad c=v_3(25\cdot4^{b_0}-1).
\]

The fixed rational number inside this valuation is nonzero, even when
\(b_0<0\). No smaller one-phase source at \(A_{r,1}\) exists for
any \(r\ge c\) using that even length.

**Proof.** The polynomial identity gives
\(b_r\equiv b_0\pmod{3^r}\). The elementary valuation identity
\(v_3(4^u-1)=1+v_3(u)\), also valid for negative nonzero integer
\(u\), yields

\[
v_3(25\cdot4^{b_r}-25\cdot4^{b_0})\ge r+1,
\]

with infinite valuation if \(b_r=b_0\). For \(r\ge c\), this
difference has valuation strictly greater than \(c\), so

\[
v_3(25\cdot4^{b_r}-1)=c\ne r+2.
\]

This contradicts (3). \(\square\)

The conclusion in fact requires only
\(b_r\equiv b_0\pmod{3^r}\), not a polynomial formula. If the
weaker fixed-precision condition
\(b_r\equiv b_0\pmod{3^{r-J}}\) holds, with fixed \(J\ge0\),
the same proof excludes every \(r\ge c+J\).

For rational limiting residues the same idea applies after clearing the
fixed denominator: if \(d>0\), \(3\nmid d\), and
\(db_r-a\equiv0\pmod{3^{r-J}}\), replace the fixed constant by
\(25^d4^a-1\). Its nonzero valuation gives the same cutoff form.
This is a precise restriction on rational approximation to the required
\(3\)-adic exponent; merely choosing a polynomial in \(3^r\)
cannot supply the missing approximation.

## 3. Every fixed polynomial phase parameterization eventually fails

**Theorem 2.** Fix \(k\ge1\) and finitely many polynomials
\(a_i,b_i\in\mathbb Z[t]\), \(1\le i\le h\), whose values at
\(t=3^r\) are nonnegative for all sufficiently large \(r\). Consider

\[
Q_r=1^{a_1(3^r)}0^{b_1(3^r)}\cdots
    1^{a_h(3^r)}0^{b_h(3^r)}.
\]

Only finitely many \(r\) admit a positive \(m<N_r\) following
\(Q_r\) to \(A_{r,k}\). Allowing zero run lengths makes this
statement include nonmaximal presentations as well as complete phases.

**Proof.** If every odd-run polynomial is constant, the word has bounded
total odd count, contradicting the growing depth bound
\(s(Q_r)\ge k+r+2\) for large \(r\).

Otherwise let \(j\) be the rightmost nonconstant odd-run polynomial.
It has positive leading coefficient and
\(a_j(3^r)/r\to\infty\). Every later odd-run length is a fixed
constant; let their total be \(S\). Write the part after the \(j\)-th
odd run as \(0^{b_j(t)}V_t\). Invert this suffix from the target and
clear its fixed ternary denominator:

\[
G(3^r)=3^S\left(2^{b_j(3^r)}I_{V_{3^r}}(A_{r,k})+1\right).
                                                               \tag{4}
\]

In any actual candidate path, the inverse of the \(j\)-th odd run
requires

\[
v_3(G(3^r))\ge a_j(3^r)+S.                        \tag{5}
\]

Each later inverse odd run is a fixed rational affine map; each inverse
even run multiplies by \(2^{b_i(t)}\). Consequently (4), viewed at
positive integer \(t\), is a finite sum

\[
\sum_\nu c_\nu 2^{P_\nu(t)},\qquad
c_\nu\in\mathbb Z,\quad P_\nu\in\mathbb Z[t].       \tag{6}
\]

This numerator has a restricted analytic interpolation on \(\mathbb Z_3\).
Let

\[
\lambda=\log_3(-2)=\log_3(1-3),\qquad v_3(\lambda)=1.
\]

Define

\[
\mathcal G(t)=\sum_\nu c_\nu(-1)^{P_\nu(1)}
       \exp\bigl(\lambda P_\nu(t)\bigr).            \tag{7}
\]

For odd integers \(t\), this equals (6), since
\(P_\nu(t)\equiv P_\nu(1)\pmod2\). The exponential series defines
an integral restricted power series: the coefficients of
\(\lambda^nP(t)^n/n!\) have valuation at least
\(n-v_3(n!)\to\infty\). Thus all coefficients of \(\mathcal G\)
are in \(\mathbb Z_3\), and they tend to zero.

The series is not identically zero. To see this, evaluate (4) at a
sufficiently large positive odd integer \(t\). Every even length is
then nonnegative; the target tends to positive infinity; and the finitely
many fixed odd inverse maps have positive slopes. Their composition,
interspersed with multiplications by powers of two at least one, is
positive for all sufficiently large \(t\). Hence (4) is positive.

Let \(\nu\) be the least index of a nonzero power-series coefficient,
and let that coefficient have valuation \(c\ge0\). For \(r>c\),
its term has strictly smaller valuation than all later terms, because
those coefficients are integral. Therefore

\[
\boxed{v_3(\mathcal G(3^r))=\nu r+c\quad(r>c).}     \tag{8}
\]

This grows only linearly in \(r\), whereas \(a_j(3^r)\) grows
exponentially. Equations (5) and (8) are incompatible for all
sufficiently large \(r\). \(\square\)

The positivity step rules out an analytic identity, not merely a zero
at \(t=0\). The latter can occur and must not be ignored. The proof
establishes finiteness for each supplied parameterization. A numerical
cutoff for a general parameterization requires identifying a suitable
nonzero coefficient and its valuation; this note does not claim to
have implemented a complete cutoff algorithm for all such polynomials.

## 4. A worked cancellation: the valuation grows exactly linearly

Consider the two-phase proposal, with \(t=3^r\),

\[
1^t0^{2t-1}\,1\,0^{t-1}
\]

at the anchor \(A_{r,1}\). Inverting its final phase gives

\[
Z=2^{3t+1}-\frac{2^t+1}{3}.
\]

Twice the numerator obtained by clearing this fixed denominator in
\(2^{2t-1}Z+1\) is

\[
H(t)=6\cdot2^{5t}-2^{3t}-2^{2t}+6.
\]

For odd \(t\), its analytic interpolation is

\[
-6e^{5\lambda t}+e^{3\lambda t}-e^{2\lambda t}+6.
\]

Its constant coefficient vanishes. The linear coefficient is
\(-29\lambda\), of valuation one. Every coefficient of degree
\(n\ge2\) has valuation at least \(n-v_3(n!)\ge2\). Therefore

\[
v_3(H(3^r))=r+1\qquad(r\ge1).
\]

After removing the fixed denominator three, the first odd inverse would
require \(t\le r\). Since \(t=3^r>r\), this entire two-phase
parameterization is excluded for every \(r\ge1\). This calculation
demonstrates the nonzero analytic order mechanism in Theorem 2 without
an unknown cutoff.

## 5. A verified application of \(3\)-adic logarithm theory

Kunrui Yu's original paper, *Linear forms in p-adic logarithms III*,
Compositio Mathematica **91** (1994), 241–276, states an explicit
upper bound in its introduction, pp. 241–242, for the valuation of a
nonzero product of fixed algebraic powers minus one. We use that
displayed bound with

\[
(\alpha_1,\alpha_2)=(2,-5),\qquad
(b_1,b_2)=(b,1),\qquad p=3,
\quad n=2,\quad d=e_{\mathfrak p}=f_{\mathfrak p}=1,
\quad h_1=h_2=2.
\]

The product is negative, hence differs from one. The chosen heights
exceed the two logarithmic heights, the required normalized principal
complex logarithms, and \(\log3\). Specialization yields

\[
v_3(5\cdot2^b+1)
< C_0\log\max\{3,b\},\qquad C_0=10^{15}.           \tag{9}
\]

To check the constant without numerical rounding, the stated theorem's
coefficient, including the factor \(h_1h_2\), is bounded above by

\[
22000\cdot29^6\cdot32
=418755617984000<C_0.
\]

Here \(28.5/\sqrt{\log3}<29\) and \(\log40<4\) bound the
actual coefficient \(22000(28.5/\sqrt{\log3})^6\cdot8\log40\).
The source and exact
specialization are recorded in `SOURCES.md`.

A source satisfying (2) must have even \(b\ge4\): \(b=2\) gives
valuation one. Combining (2) and (9) therefore proves

\[
\boxed{b>\exp\left(\frac{r+2}{10^{15}}\right).}       \tag{10}
\]

This is a fixed-coefficient use of a deep effective theorem, rather
than an assumption about typical ternary digits. In particular, every
prescribed bound \(b\le Ar^d\), with fixed \(A,d>0\), eventually
contradicts (10). More generally \(\log b=o(r)\) is impossible along
an infinite sequence of such sources. The constant is too large to
eliminate the still-permitted scale \(b\asymp3^r\); no claim of a
complete one-phase exclusion follows.

## 6. Executable controls

`bounded_runs.py` verifies the integer majorant for Yu's constant,
checks the elementary polynomial-residue cutoff by modular arithmetic,
and verifies the exact worked-example valuation for \(r=1,\ldots,10\).
Its receipt separates these finite controls from the general analytic
proof. No numerical \(3\)-adic logarithms are used in the checks.
