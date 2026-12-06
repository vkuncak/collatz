# Boundary deficits: uniform residue exclusions and spacing

This round depends on the complete two-phase classification and its exact
source inequality. It studies deficits K near their upper bound r. In
each fixed band K=r-j, it reduces all possible first even lengths to a
fixed finite list, obtains uniform congruence exclusions on r, and proves
a rapidly growing spacing bound within each listed branch.

The statements are necessary conditions for smaller two-complete-phase
sources at W_r. They do not assert that a surviving residue produces a
source, or that all residual parameters have been excluded.

## 1. Only finitely many unit cofactors in each boundary band

Put M=3^r, L=2M+1, K=r-j>=1, with fixed j>=0. Round 1 gives

\[
a=K+h,\quad c=L+1-K,\quad
b=2u3^{K-1},\qquad u\ge1,\quad3\nmid u.
\tag{1}
\]

**Theorem 1.** Every smaller source in this band has

\[
\boxed{1\le u<\frac95\,3^j,\qquad3\nmid u.}
\tag{2}
\]

**Proof.** The exact slope criterion is 3^h>2^(h+b+1), and
a<=L-1=2M implies h<=2M-K. Raising the slope inequality to the
fifth power and using the strict integer inequality 3^5<2^8 gives

\[
2^{5h+5b+5}<3^{5h}<2^{8h},\qquad
5(b+1)<3h\le6M-3K.
\]

Substituting (1) yields 10u3^(K-1)<6M, which is (2). No decimal
logarithm or rounded real bound is used.

The first band j=0 has only u=1. The next band j=1 has
u in {1,2,4,5}. At j=2 the possibilities are
{1,2,4,5,7,8,10,11,13,14,16}.

## 2. A uniform limiting congruence

Let

\[
\eta=\frac{\log_3 4}{3}\in1+3\mathbb Z_3.
\]

**Theorem 2.** Every smaller source in the band (1) satisfies

\[
\boxed{2^{j+2-r}\equiv u\eta\pmod{3^{r-j}}.}
\tag{3}
\]

Negative powers of two are interpreted as units in Z_3.

**Proof.** Divide the first inverse numerator by 3^K and write

\[
G=2^{b+c}-\frac{2^b-1}{3^K}.
\]

The required inverse depth gives 3^h | G. Round 1's surplus bound
implies h>K, so in particular G is zero modulo 3^K. On the other hand

\[
2^{b+c}=2^{2-K}4^{3^r+u3^{K-1}}
\equiv2^{2-K}\pmod{3^K}.
\]

Also

\[
\frac{2^b-1}{3^K}
=\frac{\exp(u\eta3^K)-1}{3^K}
\equiv u\eta\pmod{3^K}.
\]

For the last congruence, the nth exponential term for n>=2 has
valuation (n-1)K-v_3(n!)>=K, including K=1. Thus
G is congruent to 2^(2-K)-u eta modulo 3^K. Setting K=r-j proves (3).

For any fixed p>=1, (3) gives the following uniform sieve for every
r>=j+p. Two generates the units modulo 3^p. Let e_(u,p) be the unique
exponent modulo T_p=2*3^(p-1) satisfying

\[
2^{e_{u,p}}\equiv u\eta\pmod{3^p}.
\]

Then

\[
\boxed{r\equiv j+2-e_{u,p}\pmod{T_p}.}
\tag{4}
\]

Each of the finitely many u values leaves at most one residue class.
All other classes are excluded for the entire infinite range r>=j+p.
The exceptional finite range r<j+p must be handled separately.

## 3. Explicit exclusions for the outermost bands

For K=r, equation (2) forces b=2*3^(r-1). Since

\[
\eta\equiv1\pmod3,\qquad
\eta\equiv7\pmod9,\qquad
\eta\equiv16\pmod{27},\qquad
\eta\equiv16\pmod{81},
\]

the successive necessary residue classes are

| Required range | Necessary r class for K=r |
| --- | --- |
| r>=1 | r=0 modulo 2 |
| r>=2 | r=4 modulo 6 |
| r>=3 | r=16 modulo 18 |
| r>=4 | r=52 modulo 54 |

In particular r=1 fails the parity condition. Therefore every possible
maximal-deficit source, including the small parameters, must satisfy
r=4 modulo 6. The stronger listed congruences remain uniform on their
stated ranges. None is a sufficient condition.

For the next band K=r-1, the precision p=4 sieve gives

\[
\boxed{r\bmod54\in\{30,51,52,53\},\qquad r\ge5.}
\tag{5}
\]

These four classes correspond respectively to u=5,4,2,1. All other
classes are excluded uniformly. The program records analogous exact
classes for the next two boundary bands.

## 4. Spacing of possible indices

**Theorem 3.** Fix j and one allowed u. If two indices r<s both admit
smaller sources in this branch, then

\[
\boxed{2\,3^{r-j-1}\mid(s-r),\qquad
s-r\ge2\,3^{r-j-1}.}
\tag{6}
\]

**Proof.** Apply (3) at both indices, reduce the second congruence to
the first modulus 3^(r-j), and divide the two unit congruences. This
gives 2^(s-r)=1 modulo 3^(r-j). The exact multiplicative order of two
is 2*3^(r-j-1), proving (6).

There is also a useful comparison between different cofactors. Suppose
r<s occur in the same band with cofactors u and v, respectively. Then

\[
u\equiv v2^{s-r}\pmod{3^{r-j}}.
\tag{7}
\]

If u is not exactly v2^(s-r), and U is the largest allowed cofactor,

\[
\boxed{3^{r-j}<U2^{s-r}.}
\tag{8}
\]

Indeed the nonzero integer u-v2^(s-r) is divisible by 3^(r-j), while
its absolute value is less than U2^(s-r). The equality exception
explains short clusters among cofactors related by powers of two;
for example the neighboring classes 51,52,53 in (5). Within any fixed
cofactor branch the much stronger spacing (6) still applies.

## 5. The exact remaining 3-adic approximation problem

Choose epsilon_u in {0,1} such that (-1)^epsilon_u*u=1 modulo 3, and put

\[
R_{j,u}=j+2-
\frac{2\log_3\!\left((-1)^{\epsilon_u}u\eta\right)}{\log_3 4}
\in\mathbb Z_3.
\]

The logarithm argument lies in 1+3 Z_3. Condition (3) is equivalent to

\[
r\equiv j+2-\epsilon_u\pmod2,\qquad
v_3(r-R_{j,u})\ge r-j-1.
\tag{9}
\]

Thus the moving residual index itself must approximate one of finitely
many fixed 3-adic centers to an accuracy growing linearly in r, even
though the ordinary integer r has only logarithmically many base-three
digits. Formula (6) is an unconditional consequence of this demand.
It does not exclude an isolated very accurate approximation, or prove
that such approximations never recur.

The center now contains a logarithm of eta=log_3(4)/3. A theorem for
linear forms in logarithms of algebraic numbers does not automatically
apply with eta as an algebraic input. Even at j=0, the leading necessary
condition only gives

\[
\left|\eta-2^{2-r}\right|_3\le3^{-r}.
\]

The rational approximant has height 2^(r-2) for r>=2. An irrationality
lower bound with exponent strictly larger than log_2(3) is too weak by
itself to contradict this accuracy; at the boundary exponent the constants
also matter. The stronger true inverse depth
cannot simply replace r in that inequality: the omitted exponential
corrections begin at precision 3^r and must be retained.

## 6. Exact finite certificates and limits

`verify_boundary.py` compares the limiting congruence against direct
modular evaluation of the actual inverse numerator in four boundary
bands. It checks the lifted residue classes against complete small
unit-power tables. These methods use distinct formulas.

For the maximal deficit it also records a precision-64 certificate:
one residue class modulo 2*3^63 applies to every r>=64, and the 63
smaller parameters are checked directly against the necessary
congruence. The resulting lower bound on any possible maximal-deficit
index is an exact consequence of that residue certificate, not a scan
of the enormous interval below it. Its numerical value and complete
small exceptional checks are in the receipt.

The recorded certificate gives

\[
\boxed{r\equiv832570995571183634917708208158
\pmod{2289122546861674989771899392854}}
\]

for every possible maximal-deficit source. Thus the branch K=r is
excluded for every positive r below 832570995571183634917708208158.
The surviving class is a necessary condition; no source there is asserted.

The logarithm residue in this certificate has an independent finite-power
check. For every p>=1,

\[
\eta\equiv
\frac{4^{3^{p-1}}-1}{3^p}\pmod{3^p}.
\]

Only 4^(3^(p-1)) modulo 3^(2p) is required to compute the right side.
The exponential series proves the identity: after the first term, the
nth term has valuation (n-1)p-v_3(n!)>=p. The program compares this
finite-power computation against the logarithm series at all 64 precisions
used in the maximal-deficit certificate. Its 63 small exceptional indices
already fail the leading congruence (3), so no fallback source search is
needed.

All the conclusions concern two complete phases at W_r and the stated
boundary bands. They do not exclude arbitrary deficit growth, longer
inverse words, or later checkpoints, and they do not prove Collatz.
