# Algebraic roots exclude every fixed boundary band eventually

## Established uniform result

Every smaller two-complete-phase source at the designated residual second
checkpoint satisfies

\[
\boxed{3^{7K-6r}<10^{21}(r+1)^3.}
\tag{1}
\]

Here K is the long-run deficit from the complete Round 1 classification,
so 1<=K<=r. Equivalently,

\[
K<\frac67r+3\log_3 10+\frac37\log_3(r+1),
\tag{2}
\]

where the logarithms in (2) are ordinary real logarithms to base three.
Every fixed boundary band K=r-j is therefore eventually excluded. An
explicit conservative cutoff is

\[
\boxed{r\ge\max(14j,128)\quad\Longrightarrow\quad
\text{no smaller source in the band }K=r-j.}
\tag{3}
\]

This is a further application of the verified Yu theorem, using an
algebraic root of the exact ordered inverse polynomial. It does not apply
Yu to an additive logarithm expression or silently assume that a
logarithm of a logarithm is algebraic. The degree grows with j and its
sixth-power contribution is retained in the bound.

The separate component `../algebraic_boundary/RESULTS.md` treats K=r
more sharply, combining its degree-four bound with finite exceptions to
exclude that entire branch. The theorem here is uniform in all variable
deficits and extends to every fixed boundary band. It does not exclude
all remaining interior deficits or arbitrary longer inverse words.

## 1. The exact inverse polynomial and its local root

Put

\[
j=r-K,\quad x=3^{K-1},\quad v=3^{j+1},\quad
A=4(3/2)^K,\quad z=4^x.
\]

The exact slope and valuation restrictions imply

\[
b=2ux,\qquad1\le u<\frac95\,3^j,\qquad3\nmid u.
\tag{4}
\]

The finite cofactor bound is proved in `../boundary_deficits/NOTE.md`
by raising 3^h>2^(h+b+1) to the fifth power and using 3^5<2^8.
Set n=u+v. The first inverse numerator is exactly

\[
E=A z^n-z^u+1,
\qquad n<5\,3^j.
\tag{5}
\]

Indeed c=2*3^r+2-K=2vx+2-K, so
3^K 2^(b+c)-2^b+1 equals (5). Since A>1, z>1 and n>u, E is
positive and nonzero.

The polynomial P(X)=A X^n-X^u+1 has

\[
P(1)\equiv0\pmod3,\qquad P'(1)\equiv-u\not\equiv0\pmod3.
\]

Hensel's lemma gives a unique root eta in 1+3 Z_3. It is algebraic of
global degree d<=n. For z and eta in this ball,

\[
P(z)=(z-\eta)
\left(A\sum_{i=0}^{n-1}z^{n-1-i}\eta^i
-\sum_{i=0}^{u-1}z^{u-1-i}\eta^i\right).
\]

The second factor is -u modulo three and hence a unit. Therefore

\[
\boxed{v_3(E)=v_3(4^x\eta^{-1}-1).}
\tag{6}
\]

The right side is precisely a nonzero product of algebraic powers minus
one, the form to which Yu applies. The global field Q(eta) embeds in Q_3
through this root. Its completion at the chosen place is Q_3, since it
contains the dense subfield Q. Thus the local ramification index and
residue degree are both one, even when the global degree d grows.

## 2. Heights and complex logarithms with no hidden degree factor

Clear denominators in P:

\[
\widetilde P(X)=4\,3^K X^n-2^K X^u+2^K\in\mathbb Z[X].
\]

Its coefficient sum is at most 6*3^K. The primitive minimal polynomial
of eta divides it over the integers. Mahler measure is multiplicative,
every nonzero integer factor has measure at least one, and polynomial
Mahler measure is bounded by the coefficient sum. Hence the absolute
logarithmic height satisfies

\[
d\,h(\eta)\le\log(6\,3^K)<2(K+1).
\tag{7}
\]

The same height controls eta inverse. For every complex embedding sigma,

\[
|\log|\sigma\eta||\le d\,h(\eta),\qquad
|\operatorname{Log}(\sigma\eta)|
\le d\,h(\eta)+\pi<4(K+1).
\tag{8}
\]

Here Log denotes the principal complex logarithm, and the last bound
uses K>=1 and pi<4. Consequently Yu's requirement on
|Log(sigma eta)|/(10d) is dominated by h_2=4(K+1). No extra factor d
is needed in that height choice.

Use the algebraic numbers and exponents

\[
(\alpha_1,\alpha_2)=(4,\eta),\qquad(b_1,b_2)=(x,-1),
\qquad h_1=2,\quad h_2=4(K+1).
\tag{9}
\]

Both are ternary units. The selected heights are ordered and dominate
the logarithmic heights, normalized complex logarithms, and log 3.
The exponent -1 has minimal ternary valuation, so Yu's stated refinement
gives h'=max(h_1,1)=2. Nonvanishing follows from E>0 and (6).

## 3. Explicit Yu coefficient and its uniform majorant

Use the introductory theorem on printed pages 241--242 of Kunrui Yu,
*Linear forms in p-adic logarithms III*, Compositio Mathematica 91
(1994), 241--276:

<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>

The source formula and its hypotheses were independently checked in the
prior rounds; see `../../round3/bounded_runs/SOURCES.md`. With the data
above, the theorem gives

\[
v_3(E)<
22000\left(\frac{28.5d}{\sqrt{\log3}}\right)^6
16(K+1)\log(40d)\log(dB),
\tag{10}
\]

where B=max(x,3). The factor 16(K+1) includes both the height product
and 3^f-1=2. All logarithms in (7)--(10) are ordinary real logarithms.

Since d<5*3^j and log3>1,

\[
\frac{28.5d}{\sqrt{\log3}}<143\,3^j.
\]

Also log B<=K log3 and r=K+j, so elementary logarithm bounds give

\[
\log(40d)<\log200+j\log3<6(r+1),
\qquad
\log(dB)<\log5+r\log3<2(r+1).
\]

Combining these inequalities with K+1<=r+1 proves

\[
\boxed{v_3(E)<C\,3^{6j}(r+1)^3,}
\qquad
C=22000\cdot143^6\cdot192
=36119367309058176000<10^{20}.
\tag{11}
\]

The dependence on the growing algebraic degree is explicit in 3^(6j).
The proof does not treat a family of changing algebraic numbers as
having fixed degree or fixed height.

## 4. Combining the valuation with the full source inequality

Integer inversion requires a<=v_3(E). The strict original-source
comparison gives a>b, and (4) gives b>=2*3^(K-1). Therefore

\[
2\,3^{K-1}\le b<a\le v_3(E)<C\,3^{6j}(r+1)^3.
\]

It follows that

\[
3^{K-6j}<\frac{3C}{2}(r+1)^3<10^{21}(r+1)^3.
\]

Because K-6j=7K-6r, this is (1). The integer receipt verifies
3C<2*10^21 directly.

For a fixed j, (1) reads 3^(r-7j)<10^21(r+1)^3. If
r>=max(14j,128), then r-7j>=r/2. The exact integer inequality

\[
3^{64}>10^{21}\,129^3
\]

and monotonicity of 3^(r/2)/(r+1)^3 for r>=128 contradict that
necessary condition. Its logarithmic derivative is
(log3)/2-3/(r+1)>0, using log3>1. This proves the effective cutoff (3).

The uniform conclusion is that along any unbounded sequence of possible
two-phase sources, limsup K/r<=6/7. No existence or coverage conclusion
is inferred for the remaining range.

## 5. Exact controls and scope

`verify_bands.py` reconstructs the actual inverse numerator independently
from its phase exponents, solves the auxiliary polynomial by modular
Newton iteration, checks its unit factor and the exact valuation identity,
and verifies the integer coefficient and cutoff majorants. The tested
parameters are explicit in the receipt. These controls check the new
algebra and constants; they do not prove the external Yu theorem by
sampling, or classify the remaining deficits by a finite scan.

This result supersedes the earlier conclusion that fixed boundary bands
were known only to satisfy residue sieves and spacing restrictions. Those
identities remain correct, but the algebraic-root representation now
also proves eventual exclusion of each fixed band. It does not supply a
general inhomogeneous irrationality estimate for log_3(4), and it does not
apply unchanged to arbitrary longer inverse words.
