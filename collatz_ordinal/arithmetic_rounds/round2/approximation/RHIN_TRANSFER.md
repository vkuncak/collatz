# Round 2: an actual approximation theorem for cofactor mergers

## Established result

Let
\[
N=2^L-1,\qquad Y=3^h2^L-1,
\]
with integers \(L\ge1\), \(h\ge0\). Let \(Q\) be any chronological binary word of length \(1\le t\le L\), containing \(q\) ones, and write
\[
F_Q(x)=\frac{3^q x+\beta_Q}{2^t},\qquad
m=\frac{2^tY-\beta_Q}{3^q}.
\]

**Theorem.** If \(m\) is an integer, then it is positive, realizes \(Q\), and
\[
m<N\quad\Longleftrightarrow\quad 3^h2^t<3^q.                 \tag{1}
\]

The sufficiency is the elementary Round 1 theorem. Necessity on the full range \(t\le L\) uses Rhin's explicit logarithmic-form bound together with 126 exact finite checks. This is a genuine use of Diophantine approximation: it rules out a possible compensation between a slightly expanding multiplier and a negative ordered offset.

It does not assert the existence of an integral word, coverage of \(L\), or a common future checkpoint. A construction must still prove those facts. The target must have the stated power-of-three cofactor; arbitrary \(K\), arbitrary endpoints, and words with \(t>L\) are outside the theorem.

## 1. External input and its provenance

We use the following universal version of a theorem of Rhin:
\[
|u_0+u_1\log2+u_2\log3|
 \ge H^{-13.3},\qquad
H=\max(|u_1|,|u_2|)\ge2,\quad u_i\in\mathbb Z.               \tag{R}
\]

The exact statement, including the threshold \(H\ge2\), is printed as Proposition 31, page 27, of Jason Siefken's original research paper *A Minimal Subsystem of the Kari-Culik Tilings*:

https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf

Its source is Georges Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, Progress in Mathematics 71 (1987), 155--164, Proposition on page 160:

https://doi.org/10.1007/978-1-4757-4267-1_11

The full original Rhin chapter was not accessible through the available reader. The statement was checked in Siefken's primary research application, independently by two agents, and corroborated in Waldschmidt's author-hosted monograph. This work invokes (R) as a published external theorem and does not claim to reproduce its proof.

The exponent 7.616 is only asserted for sufficiently large height in the inspected statement and is not used. We also do not transfer the cycle-specific coefficient normalization in Simons--de Weger Lemma 12: retaining \(H\) in (R) avoids that issue.

## 2. A concrete separation of powers of two and three

**Power-gap lemma.** If \(a,b\) are positive integers, \(b\ge2\), and \(2^a>3^b\), then
\[
2^a-3^b>(3/2)^b.                                          \tag{2}
\]
For \(b=1\), the sole positive-gap exception is \((a,b)=(2,1)\).

### Proof for \(b\ge128\)

Suppose to the contrary that \(0<2^a-3^b\le(3/2)^b\). Then
\[
2^a\le3^b+(3/2)^b<4^b,
\]
because, for \(b\ge2\),
\[
(3/4)^b+(3/8)^b\le(3/4)^2+(3/8)^2=45/64<1.
\]
Thus \(b<a<2b\). The positive logarithmic form
\[
\Lambda=a\log2-b\log3
 =\log\!\left(1+\frac{2^a-3^b}{3^b}\right)
\]
satisfies
\[
0<\Lambda<2^{-b}.                                         \tag{3}
\]
The logarithm is nonzero because the powers are distinct. In (R), take \(u_0=0,u_1=a,u_2=-b\); its height is \(H=a\ge2\). Since \(a<2b\), the convenient weaker lower bound is
\[
\Lambda\ge a^{-13.3}>(2b)^{-14}.                           \tag{4}
\]
Equations (3)--(4) require \(2^b<(2b)^{14}\).

At \(b=128\), however,
\[
2^{128}>(256)^{14}=2^{112}.
\]
Furthermore,
\[
\frac{2^{b+1}/(2b+2)^{14}}{2^b/(2b)^{14}}
 =2\left(1-\frac1{b+1}\right)^{14}
 \ge2\left(1-\frac{14}{b+1}\right)>1
\]
for every \(b\ge128\), by Bernoulli's inequality. Thus \(2^b>(2b)^{14}\) for all such \(b\), a contradiction.

### Exact finite part

For each \(2\le b\le127\), let
\[
a_b=\operatorname{bitlength}(3^b),
\]
the least integer \(a\) with \(2^a>3^b\). The adjacent certificate checks
\[
(2^{a_b}-3^b)2^b-3^b>0.                                  \tag{5}
\]
This is precisely (2), after clearing a positive denominator. Larger \(a\) only increase its left side. All 126 checks pass, and their exact positive margins are stored individually in certificate.json.

For \(b=1\), the least positive gap occurs at \(a=2\): \(4-3=1<3/2\). Every \(a\ge3\) has \(2^a-3\ge5>3/2\). This proves the lemma with its stated exception.

The finite computation does not check (R). It completes a proof whose large-exponent part uses (R).

## 3. Proof of the cofactor criterion

The elementary ordered-offset bound from Round 1 is
\[
0\le\beta_Q\le2^{t-q}(3^q-2^q).                            \tag{6}
\]
It implies
\[
m-N\ge(R-1)2^L+1-2^{t-q},\qquad
R=\frac{3^h2^t}{3^q}.                                    \tag{7}
\]

Integral candidates are positive and realize all parities by the Round 1 argument. Also, \(R<1\) implies \(m<N\) by integer rounding and the all-odd initial word of \(N\). It remains to exclude \(R>1\). The equality \(R=1\) is impossible, since \(3^h2^t\) is even and \(3^q\) is odd.

Put \(b=q-h\).

If \(b\le0\), then \(R\ge2^t\ge2\); since \(L\ge t\), (7) gives
\[
m-N\ge2^L+1-2^{t-q}\ge1.
\]

If \(b\ge2\), then \(R=2^t/3^b>1\). Applying (2) to \((a,b)=(t,b)\),
\[
(R-1)2^L
 =\frac{(2^t-3^b)2^L}{3^b}
 >2^{L-b}\ge2^{t-b}\ge2^{t-q}.
\]
The last inequality uses \(q=b+h\ge b\). Substitution into (7) gives \(m-N>1\), excluding reduction.

For \(b=1\), the same argument works unless \(t=2\). In that exception, \(q=h+1\ge1\), \(q\le t=2\), and \(L\ge2\), so (7) gives
\[
m-N\ge\frac{2^L}{3}+1-2^{2-q}
 \ge\frac43+1-2=\frac13>0.
\]
Every expanding case is excluded. This proves (1).

## 4. Why this is useful, and what remains

The elementary converse required \(3^{t-1}\le2^L\), a budget of roughly \(t\le L/\log_2 3\). The approximation argument removes that extra restriction for \(K=3^h\), giving the entire range \(t\le L\). It shows that even a very close expanding ratio of powers cannot be rescued by the largest possible ordered offset.

A search for such cofactor ancestors may therefore discard every word with \(3^h2^t>3^q\). For the retained words, integrality is the remaining source condition:
\[
3^q\mid2^t(3^h2^L-1)-\beta_Q.                             \tag{8}
\]
Once (8) holds and the coefficient contracts, positivity, every parity guard, and strict source reduction all follow. Whether the cofactor target reaches an actual checkpoint of \(N\) remains a separate dynamical identity.

For the residual family \(L=2\cdot3^r+1\), a proposed \(O(r)\)-length prefix already fits the elementary budget eventually. The new theorem is therefore not a solution to the most difficult coverage problem; it is a rigorous structural pruning rule for longer prefixes too.

The already known \(t=22,q=15,h=1\) family satisfies the coefficient condition. Its first member \(L=19\) is outside \(t\le L\) and remains covered by its original exact proof. Later members are covered by this criterion, but their established existence does not depend on the approximation input.

## 5. Reproduction and independent controls

Run check_certificates.py in this directory. It uses only the standard library, does not import the previous implementation, and performs no floating-point arithmetic.

The output certificate contains:

- Every finite margin in (5), for \(b=2,\ldots,127\).
- The exact base and monotonicity constants for the large-\(b\) argument.
- All 4,094 binary words of length 1 through 11, tested with \(L=t,t+1,t+2\) and every \(h=0,\ldots,t\).
- 135,168 cofactor instances, of which 4,990 have integral sources and are replayed with every parity checked.
- A hash of the checker itself.

The finite word controls corroborate the source criterion independently of the symbolic derivation. They do not replace the universal proof or its external input.
