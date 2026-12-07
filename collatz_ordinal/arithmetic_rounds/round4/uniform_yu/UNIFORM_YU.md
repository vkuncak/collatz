# A uniform transcendence bound for every remaining two-phase deficit

## Established result

Every smaller two-complete-phase source of the residual second
checkpoint has first even-run length \(b\) satisfying

\[
\boxed{\log b>\sqrt{1+r/10^{15}}-1.}                \tag{1}
\]

This is uniform over the variable deficit \(K\); it is not restricted
to a fixed \(K\). Consequently **no polynomially bounded first even
run \(b\le Ar^d\), for any fixed \(A,d>0\), can supply such sources
for infinitely many residual indices**. An exact integer procedure
below supplies a finite cutoff for each prescribed polynomial bound.

This is an application of an effective theorem on \(3\)-adic
logarithms. The coefficient \(\alpha_K\) does vary with \(K\); its
height is included explicitly, and an existing divisibility condition
then bounds that height in terms of \(b\). The large constant makes
the result asymptotic. It does not contradict the remaining allowed
range \(b<2\cdot3^r\), and it does not prove that every two-phase
source is absent.

## 1. Exact arithmetic input

Use the complete classification from Round 1. Set

\[
L=2\cdot3^r+1,\qquad N=2^L-1,\qquad
W=\frac{3^{L+1}-1}{2^D},
\quad D=\begin{cases}5&r\text{ odd},\\4&r\text{ even}.\end{cases}
\]

A smaller source with two complete phases
\(1^a0^b1^c0^d\) necessarily has

\[
d=D,\quad 1\le K=L+1-c\le r,\quad a=K+h,
\quad b\ge2\text{ even},\quad v_3(b)=K-1,
\quad a\ge K+r+2.                                \tag{2}
\]

Its intermediate endpoint is

\[
Z=2^{L+1-K}3^K-1=A_Kq_r-1,
\qquad A_K=4(3/2)^K,\qquad q_r=4^{3^r}.
\]

Define the rational ternary unit

\[
\alpha_K=1-A_K=1-4(3/2)^K.
\]

The actual first inverse numerator is \(2^bZ+1\), of valuation at
least \(a\). Its fixed-shadow counterpart differs by
\(A_K2^b(q_r-1)\), whose valuation is \(K+r+1\). Since
\(a>K+r+1\), subtraction gives the exact identity

\[
\boxed{v_3(\alpha_K2^b-1)=K+r+1.}                 \tag{3}
\]

This also follows from the constant-center tail theorem, but the direct
subtraction shows that no additional logarithm approximation is assumed
in obtaining (3).

The possibility \(b=2\) is absent: (2) would force \(K=1\), while
\(v_3((-5)\cdot4-1)=1\ne r+2\). Hence every candidate has \(b\ge4\).

## 2. Applying Yu's theorem with a varying unit

We use the introductory theorem on printed pp. 241–242 of Kunrui Yu,
*Linear forms in p-adic logarithms III*, Compositio Mathematica 91
(1994), 241–276:

<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>

Its exact rational specialization and page images were checked in
Round 3; see `../../round3/bounded_runs/SOURCES.md`. Here set

\[
(\alpha_1,\alpha_2)=(2,\alpha_K),\quad
(b_1,b_2)=(b,1),\quad p=3,\quad n=2,\quad d=f=1,
\quad h_1=2,\quad h_2=2(K+1).
\]

All hypotheses can be checked explicitly:

- Both algebraic numbers are nonzero rational ternary units. The
  second is negative, so their powered product cannot equal one.
- From the unreduced fraction
  \(\alpha_K=(2^K-4\cdot3^K)/2^K\), its logarithmic height is
  less than \(\log4+K\log3<2(K+1)\).
- Its principal complex logarithm has absolute value at most
  \(\log|\alpha_K|+\pi\); dividing by \(10d=10\) is less than
  \(h_2\). The corresponding requirements for two and \(\log3\)
  are below \(h_1=2\). The heights are ordered.
- Since \(b_2=1\), its ternary valuation is minimal among the two
  exponents. Yu's stated refinement therefore gives
  \(h'=\max(h_1,1)=2\), independent of \(K\).

No multiplicative-independence assumption is needed for this theorem.
For these parameters its coefficient is

\[
\Phi_K=
22000\left(\frac{28.5}{\sqrt{\log3}}\right)^6
\cdot8(K+1)\log40
<10^{15}(K+1).                                    \tag{4}
\]

The exact integer majorant is
\(22000\cdot29^6\cdot32=418755617984000<10^{15}\),
multiplied by \(K+1\). Thus, with \(b\ge4\),

\[
K+r+1<10^{15}(K+1)\log b.                          \tag{5}
\]

The refinement of \(h'\) matters: it prevents an unnecessary extra
\(\log(K+1)\) factor. The displayed height factor \(K+1\) remains;
it has not been treated as a constant uniform in \(K\).

## 3. Eliminating the deficit from the bound

Let \(x=\log b>0\). The exact condition \(v_3(b)=K-1\) implies

\[
K+1\le2+\frac{x}{\log3}<2+x.
\]

Combining this with (5) gives

\[
\frac r{10^{15}}<(2+x)x=(x+1)^2-1,
\]

which proves (1). For a fixed \(K\), (5) retains the stronger
exponential statement

\[
b>\exp\left(\frac{K+r+1}{10^{15}(K+1)}\right).
\]

Uniformly over all deficits, the result can be expressed as

\[
b>\exp\bigl(\sqrt{1+r/10^{15}}-1\bigr).            \tag{6}
\]

The exact source comparison from Round 1 is
\(3^h>2^{h+b+1}\). Thus also

\[
h>\frac{\log2}{\log(3/2)}(b+1),
\]

and (6) gives the same stretched-exponential lower growth for the odd
surplus \(h\). This eventually exceeds the earlier linear surplus
bound, although the constant is far too large to improve the modest
finite ranges already checked.

## 4. An effective cutoff for every polynomial upper bound

It suffices to consider integer \(A\ge1\) and integer \(d\ge0\):
round any prescribed positive real constants upward. Let

\[
M=\operatorname{bitlength}(A),\qquad C_0=10^{15}.
\]

Choose any integer \(n\ge4\) such that

\[
\boxed{2^n\ge C_0(2+M+dn)^2,}                     \tag{7}
\]

and set \(R=2^n\). Such an \(n\) is found by a finite integer loop.
Then no smaller two-phase source with \(b\le Ar^d\) exists for
any \(r\ge R\).

To verify this cutoff, (5) and the elimination of \(K\) imply

\[
r<C_0(2+\log b)^2
 \le C_0(2+\log A+d\log r)^2.                      \tag{8}
\]

At \(r=2^n\), one has \(\log A<M\) and \(\log r<n\), so (7)
contradicts (8). Moreover

\[
\frac{r}{(2+\log A+d\log r)^2}
\]

is strictly increasing for \(r\ge16\): its derivative has the sign
of \(2+\log A+d\log r-2d>0\). Thus the contradiction persists
for every larger \(r\). The cutoff is deliberately conservative and
uses no floating-point logarithms.

## 5. What the result contributes, and what it does not

This rules out an infinite class of proposed constructions: the first
even run cannot remain polynomial in the residual index, even if the
deficit and the other phase lengths are chosen freely and differently
for every input. It therefore goes beyond a finite catalogue or a
single fixed parameterization.

The remaining arithmetic could still use even runs much larger than
every polynomial in \(r\), up to the exponential upper bound in (2)'s
classification. Establishing a valuation bound strong enough to defeat
that remaining range would need more than (4). Nor does this argument
apply unchanged to arbitrarily many inverse phases: there the offset
is a sum with additional variable terms, not the two-unit product used
in (3). These are the precise limits of the transfer.

`uniform_yu.py` checks the coefficient majorant, the arithmetic
specialization on explicitly generated inverse congruences, and the
integer cutoff certificates for several polynomial bounds. The receipt
does not describe those generated congruences as smaller-source mergers.
