# Round 1: exact short-prefix reduction at a cofactor target

## Result and scope

Let \(C(x)=(3x+1)/2\) for odd positive integers and \(C(x)=x/2\) for even ones. Put
\[
N=2^L-1,\qquad Y=K2^L-1,
\]
where \(L\ge1\) and \(K\ge1\) are integers. Let \(Q\) be any binary word of length \(1\le t\le L\), with \(q\) odd steps and chronological offset \(\beta_Q\), so
\[
F_Q(x)=\frac{3^q x+\beta_Q}{2^t}.
\]
Define
\[
m=\frac{2^tY-\beta_Q}{3^q}.
\]

**Theorem 1.** If \(m\) is an integer, it is positive and realizes exactly the word \(Q\). If
\[
K2^t<3^q,                                                   \tag{1}
\]
then \(m<N\).

**Theorem 2.** Under the same hypotheses, the converse holds whenever
\[
2^L\ge3^q(2^{t-q}-1).                                      \tag{2}
\]
In particular, the word-independent budget
\[
3^{t-1}\le2^L                                             \tag{3}
\]
suffices. Thus, under (3), an integral candidate is smaller than \(N\) if and only if (1) holds.

The result supplies an exact source test for a proposed construction that first reaches \(K2^L-1\), then follows a separately proved tail to an actual checkpoint of \(N\). It does not prove that such a word exists or that its target merges with \(N\). No continued-fraction or transcendence input is used here. The extension to every \(t\le L\) when \(K\) is a power of three is the separate Round 2 application.

## Two elementary facts

For every word of length \(t\) with \(q\) ones,
\[
0\le\beta_Q\le2^{t-q}(3^q-2^q).                             \tag{4}
\]
The maximum occurs when the \(t-q\) zeroes precede the \(q\) ones. To prove this, interchange an adjacent 10 with 01: the respective two-step maps are \((3x+1)/4\) and \((3x+2)/4\). The latter has the larger additive constant; any following affine maps have positive slope. Repeated interchange gives (4). This argument retains, rather than replaces, the chronological offset of each candidate.

If \(x\) and \(F_Q(x)\) are integers, then \(x\) realizes the word. Indeed, reducing \(3^q x+\beta_Q\equiv0\pmod{2^t}\) modulo two gives the prescribed first parity: \(\beta_Q\) is odd exactly when the first bit of \(Q\) is one. After applying that step, the same argument applies to the remaining word. Positivity of the source then makes all iterates positive.

## Proof of Theorem 1

From (4),
\[
\frac{\beta_Q}{2^t}\le(3/2)^q-1<2^L-1\le Y,
\]
because \(q\le t\le L\) and \(L\ge1\). Hence \(m>0\); the integer endpoint proves all parity guards by the preceding fact.

Under (1),
\[
3^q m=K2^{t+L}-2^t-\beta_Q<K2^{t+L}<3^q2^L,
\]
so \(m<2^L=N+1\). Integrality gives \(m\le N\).

Equality is impossible. The first \(t\le L\) steps of \(N=2^L-1\) are all odd, and
\[
C^t(N)=3^t2^{L-t}-1.
\]
If \(m=N\), the verified parity word must therefore be all ones, so \(q=t\), and equality with \(K2^L-1\) would give \(K2^t=3^t\), contradicting (1). Thus \(m<N\).

## Proof of Theorem 2

The equality \(K2^t=3^q\) is impossible because \(t\ge1\), the left side is even, and the right side is odd. In the expanding case \(K2^t>3^q\), the integer difference is at least one. Using (4),
\[
\begin{aligned}
m-N
&=\frac{(K2^t-3^q)2^L+3^q-2^t-\beta_Q}{3^q}\\
&\ge\frac{2^L}{3^q}+1-2^{t-q}.                            \tag{5}
\end{aligned}
\]
Condition (2) makes (5) nonnegative, excluding a smaller source.

For \(j=t-q\ge1\), the elementary inequality \(2^j-1\le3^{j-1}\) gives
\[
3^q(2^{t-q}-1)\le3^{t-1}.
\]
The case \(j=0\) has right side zero in (2). This proves the sufficient budget (3). The inequality in \(j\) is equality for \(j=1,2\); induction follows from \(2(3^{j-1})+1\le3^j\).

## Consequence for the current residual family

For \(L_r=2\cdot3^r+1\), any construction whose preliminary word length is \(t=O(r)\) eventually satisfies (3). Its source reduction is then decided entirely by an integer congruence and the strict coefficient inequality \(K2^t<3^q\). A lower bound for a logarithmic form would not remove either remaining obligation.

The already established six-phase family has preliminary target \(K=3\), \(t=22\), \(q=15\). The smallest parameter \(L=19\) lies outside \(t\le L\) and is covered by its separate exact margin proof. All later parameters in that family satisfy the present elementary budget.

## Exact controls

Run the adjacent check_certificates.py from any working directory. It imports no repository implementation, uses only integer and rational arithmetic, and writes certificate.json.

The controls enumerate every word of length 1 through 11, take \(L=t,t+1,t+2\), and test \(K=1,\ldots,7\). Every integral candidate is replayed with every parity checked. The certificate records 4,094 words, 85,974 candidate instances, and 1,806 integral paths. Of the integral instances, 825 satisfy the exact converse budget (2). The program also checks the offset bound, the known uniform family's coefficient interval, and representative all-odd prefixes.

These finite controls corroborate the proofs and provide implementation checks. The theorems themselves hold for all parameters in their stated ranges.
