# Complete reduction of two-phase ancestry at the residual checkpoint

This round classifies every possible smaller source using two complete
phases at the residual family's second checkpoint. The theorems exclude
all nonresonant final even lengths, restrict the long-run deficit to
1,...,r, and give an exact slope criterion and a growing odd-depth bound.

Use the shortcut Collatz map. Throughout,

\[
L=2\cdot3^r+1,\quad N=2^L-1,\quad
D=\begin{cases}5&r\text{ odd},\\4&r\text{ even},\end{cases}
\qquad W=\frac{3^{L+1}-1}{2^D},\qquad r\ge1.
\]

The checkpoint \(W\) is reached after the first two complete forward
phases of \(N\). Consider a smaller source with two complete phases

\[
m\xrightarrow{1^a0^b}Z\xrightarrow{1^c0^d}W,
\qquad 0<m<N,\qquad a,b,c,d\ge1.
\]

The exact inverse equations are

\[
Z+1=2^c\frac{2^dW+1}{3^c},\qquad
m+1=2^a\frac{2^bZ+1}{3^a}.                         \tag{1}
\]

Positive integer inversion enforces all parity bits; because each
endpoint is odd and both even lengths are positive, both phases are
maximal. Initial even steps before these two phases cannot help: they
can be removed to obtain a still smaller odd source.

## 1. Every nonresonant final even length is impossible

**Theorem 1.** Every smaller two-phase source as above has \(d=D\).

**Proof.** Since \(m+1=2^a u<2^L\) for a positive integer \(u\),
\(a\le L-1\). The first full-phase endpoint obeys

\[
Z=\frac{3^a(m+1)/2^a-1}{2^b}
 < (3/2)^a2^{L-1}\le3^{L-1}.                    \tag{2}
\]

In particular, \(2^c\le Z+1\le3^{L-1}\), so
\(c<2(L-1)\).

First suppose \(d>D\), and put \(e=d-D>0\). Equations (1)--(2)
give

\[
2^e< (3/2)^c\frac{3^{L-1}}{3^{L+1}-1}
 < (3/2)^c/8<2^c,
\]

so \(e<c<2(L-1)\). The integer
\(j=v_3(2^e-1)\) is less than \(L+1\): otherwise the exact order
of two modulo \(3^{L+1}\) would force \(e\ge2\cdot3^L\).
Consequently

\[
v_3\!\left(2^e3^{L+1}-2^e+1\right)=j.
\]

The inverse divisibility in (1) forces \(c\le j\). Again by the
order of two modulo \(3^c\), this implies
\(e\ge2\cdot3^{c-1}\ge c\), a contradiction.

Now suppose \(d<D\), and put \(e=D-d\), so \(1\le e\le4\).
The second inverse divisibility becomes

\[
3^c\mid 3^{L+1}+2^e-1.
\]

It is possible only for \(e=2\) or \(e=4\), and then \(c=1\).
For \(e=2\), direct substitution gives

\[
Z=(3^L-1)/2.
\]

There is no smaller one-odd-run source of this checkpoint. For
completeness, \(b\ge1\) makes \(2^bZ+1\ge3^L\), whereas
\(a\le L-1\), so (1) would give
\(m+1\ge3\,2^{L-1}>2^L\).
For \(e=4\), which can occur here only when \(D=5,d=1\),

\[
Z=3(3^{L-1}-1)/8
\]

is a multiple of three. An odd Collatz step, followed by any number
of divisions by two, cannot end at a multiple of three. This rules
out the first phase. All \(d\ne D\) are excluded.

The only inputs to this proof are the true original-source bound,
the exact ordered affine expression, and multiplicative orders.
No numerical search cutoff is used.

## 2. The resonant branch has only \(r\) possible long-run deficits

For \(d=D\), second-phase integrality gives \(c\le L+1\). Put

\[
K=L+1-c,\qquad Z=2^{L+1-K}3^K-1.                \tag{3}
\]

The case \(K=0\) is impossible: \(Z=2^{L+1}-1\) is a multiple
of three, since \(L\) is odd. Thus \(K\ge1\).

Write \(a=K+h\). Expanding the remaining inverse gives

\[
m+1=R2^L-H,
\quad R=2^{b+h+1}/3^h,
\quad H=(2/3)^{K+h}(2^b-1)>0.                  \tag{4}
\]

If \(a\le K\), then \(R\ge2^{b+1}\) and \(H<2^b\), which
contradicts \(m<N\). Hence \(h>0\). First-phase integrality now
forces

\[
v_3(2^b-1)=K,
\quad b\text{ even},\quad v_3(b)=K-1.          \tag{5}
\]

Also \(Z>N>m\). A positive integer one-phase ancestor smaller
than its endpoint has \(3^a>2^{a+b}\), and in particular \(b<a\).
One quick proof uses

\[
Z-m=\frac{(3^a-2^{a+b})m+3^a-2^a}{2^{a+b}}:
\]

if the coefficient of \(m\) were negative, the right side would
be less than one and hence nonpositive by integrality.
Since \(a\le L-1\), (5) gives

\[
2\cdot3^{K-1}\le b\le L-2=2\cdot3^r-1,
\qquad 1\le K\le r.                            \tag{6}
\]

Thus the long second odd run has length \(c=L+1-K\) with only
\(r\) possible deficits.

## 3. In this branch the strict slope test is exact

**Theorem 2.** Under the resonant integer inverse conditions,

\[
\boxed{m<N\quad\Longleftrightarrow\quad
       3^h>2^{h+b+1}.}                           \tag{7}
\]

Here the reverse implication assumes the positive integer inverse
source supplied by (1); it does not infer integrality from (7).

**Proof.** If the displayed inequality holds, \(R<1\) and (4)
immediately gives \(m+1<2^L\).
Conversely suppose \(m<N\). Set

\[
u=(m+1)/2^a,\qquad v=(2^b-1)/3^K.
\]

Both are positive integers. The inverse equation is

\[
3^h u=2^{b+c}-v.
\]

Since \(u<2^{L-a}=2^{c-h-1}\), integrality gives
\(u\le2^{c-h-1}-1\). Therefore

\[
2^{c-h-1}\left(2^{b+h+1}-3^h\right)
\le v-3^h.                                      \tag{8}
\]

But \(b<a\) implies \(2^b-1<3^a\), hence \(v<3^h\).
The right side of (8) is negative, so its left factor in parentheses
must be negative. This proves (7).

The offset cannot simply be discarded in a general merger. Its
elimination in (7) uses positive integer cofactors and the strict
original-source comparison.

## 4. The surplus odd depth exceeds \(2.7095r\)

The earlier fixed-template argument yields \(a>K+r+1\). The
following strengthens it.

**Theorem 3.** Every smaller two-phase source at \(W\) satisfies

\[
\boxed{(3/2)^h>3^{r+1}/2,\qquad
h>1+\frac{\log3}{\log(3/2)}r.}                  \tag{9}
\]

In particular its total odd count is

\[
a+c=L+h+1>L+2+\frac{\log3}{\log(3/2)}r.
\]

**Proof.** Define the positive integer

\[
\Xi_0=2^{b+2}3^K-2^K(2^b-1)>0.
\]

Multiplying the actual inverse numerator \(2^bZ+1\) by \(2^K\)
and subtracting \(\Xi_0\) gives exactly

\[
2^{b+2}3^K(2^{L-1}-1),
\]

whose ternary valuation is \(K+r+1\). If \(a\le K+r+1\),
integrality would imply \(3^a\mid\Xi_0\). For \(a>K\), the
identity

\[
R=2^{a-K-1}\frac{\Xi_0}{3^a}+H/2
\]

would give \(R>1\), contradicting (7). We already excluded
\(a\le K\); hence \(a>K+r+1\).

It follows that \(v_3(\Xi_0)=K+r+1\) exactly. Write
\(\Xi_0=q3^{K+r+1}\), with \(q\ge1\) an integer coprime to
three. Then

\[
R=\frac{q3^{r+1}}2(2/3)^h+H/2.
\]

Since \(R<1\), its first positive summand is less than one. This
proves (9). The coefficient \(\log3/\log(3/2)\) is approximately
2.709511291, but the implementation uses only the exact inequality
\(3^h>2^{h-1}3^{r+1}\).

## 5. Exact checks and next question

`verify_classification.py` checks the inverse identities, exact phase lengths,
and slope equivalence using integer arithmetic and `Fraction`. Its general
odd-L controls include actual contracting two-phase paths, so the slope
criterion is checked in both directions. It also checks the valuations and
integer surplus thresholds for the first 128 residual parameters.

These are uniform necessary conditions, not a proof that no two-phase source
exists. Round 2 combines them with exact 3-adic exponent lifting to turn the
remaining possibilities into a complete decision for each selected r.
Longer inverse words and later checkpoints remain outside this classification.
