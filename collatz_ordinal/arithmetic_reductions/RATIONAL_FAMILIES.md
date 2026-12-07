# A uniform forward delay for one-odd-run mergers

This note strengthens the previously established initial-odd-run window.
It concerns the shortcut Collatz map

\[
C(n)=\begin{cases}n/2&n\text{ even},\\(3n+1)/2&n\text{ odd}.\end{cases}
\]

All inverse words below are actual finite parity words. A word
\(1^a0^b\), with \(a\ge1\), \(b\ge0\), is allowed to stop before the
end of its final even run; \(b=0\) is also allowed. Thus the exclusion
is stronger than exclusion of complete single phases alone. It does not
exclude inverse words with two or more odd runs.

## 1. A small offset after the initial Mersenne ascent

Let \(L\ge2\), \(N=2^L-1\), and

\[
E=C^L(N)=3^L-1.
\]

For \(t\ge1\), write \(Y=C^t(E)\), and let \(s\) be the number of
odd steps in this length-\(t\) suffix. There is an odd integer \(B\)
such that

\[
Y=\frac{3^{L+s}+B}{2^t},
\qquad
-1\le B\le 3^{t-1}-2^t.                         \tag{1}
\]

**Proof.** The first suffix step is even, because \(E\) is even.
At \(t=1\), \(s=0\), \(B=-1\). Appending an even step preserves
\(B\), and appending an odd step sends

\[
(t,s,B)\longmapsto(t+1,s+1,3B+2^t).
\]

Oddness is preserved. The lower bound is preserved because
\(3(-1)+2^t\ge-1\) for \(t\ge1\). The upper bound is preserved
under the odd update by equality, and under the even update because
\(3^{t-1}-2^t\le3^t-2^{t+1}\). This proves (1).

The offset \(B\) depends on the ordered suffix word. This is the
arithmetic information absent from its multiplier alone.

## 2. The delay theorem

**Theorem (no early one-odd-run merger after a Mersenne ascent).**
Let \(L\ge2\), \(N=2^L-1\), and \(Y=C^{L+t}(N)\).
There is no positive integer \(m<N\) and no word \(1^a0^b\),
with \(a\ge1\), \(b\ge0\), taking \(m\) to \(Y\), if either

* \(t=0\); or
* \(t\ge1\) and

\[
3^L-1\ \ge\ 2^{L+1}3^{t-1}.                    \tag{2}
\]

In particular, the exclusion holds whenever \(t\ge1\) and
\(L\ge3t-1\). This covers at least the first
\(\lfloor(L+1)/3\rfloor\) shortcut steps after the initial \(L\)
odd steps.

**Proof.** Inverting the indicated word gives

\[
m+1=2^a\frac{2^bY+1}{3^a}.                     \tag{3}
\]

Its positive-integer domain is \(3^a\mid2^bY+1\). If \(m<N\),
then \(m+1<2^L\); as the right-hand side of (3) is \(2^a\) times
a positive integer, this forces \(a\le L-1\).

For \(t=0\), \(2^bY+1\ge Y+1=3^L\). Consequently

\[
m+1\ge(2/3)^a3^L\ge(2/3)^{L-1}3^L
=3\,2^{L-1}>2^L,
\]

a contradiction.

Now let \(t\ge1\) and use (1). If \(b\ge t\), then
\(2^bY+1\ge3^{L+s}+B+1\ge3^L\), giving the same contradiction.
It remains to consider \(0\le b<t\).

The inverse divisibility condition, after multiplication by the
3-adic unit \(2^{t-b}\), is

\[
3^a\mid3^{L+s}+B+2^{t-b}.
\]

Since \(a\le L-1<L+s\), it follows that

\[
3^a\mid B+2^{t-b}.
\]

The suffix-offset bound gives the crucial bounded positive cofactor:

\[
1\le B+2^{t-b}\le3^{t-1}.                       \tag{4}
\]

Thus \(a\le t-1\). For \(t=1\), this already contradicts
\(a\ge1\). Otherwise, (3), (1), and (2) yield

\[
\begin{aligned}
m+1
&=(2/3)^a(2^bY+1)\\
&>(2/3)^{t-1}Y\\
&\ge\frac{3^L-1}{2\,3^{t-1}}
\ge2^L,
\end{aligned}
\]

again a contradiction. Finally, for \(L=3t-1\), (2) reduces to
\(9^t-8^t\ge3^{1-t}\), true for every \(t\ge1\), with equality
only for \(t=1\). Increasing \(L\) preserves (2).

**Scope.** The result includes sources whose connecting path begins
with even steps: remove those steps and obtain a still smaller odd
source followed by \(1^a0^b\). All-even inverse paths are also
excluded: for \(t\ge1\), (1) and (2) imply \(Y>N\), while
\(t=0\) gives \(Y=3^L-1>N\) directly.
The theorem does not prove descent of \(N\), and it does not exclude
mergers after the stated window or through multiple odd runs.

The exact endpoint of the guaranteed window is the largest integer
\(T\ge1\) for which (2) holds. Its asymptotic growth is

\[
T=L\log_3(3/2)+O(1).
\]

This turns the previous bounded-suffix question into a quantitative
obstruction: a single-odd-run merger must wait a number of additional
shortcut steps proportional to the initial odd-run length, unless it
already merged inside the initial odd run.

## 3. The first two complete phases of the residual family

For the residual family

\[
L=2\cdot3^r+1,\qquad N_r=2^L-1,\qquad r\ge1,
\]

the odd checkpoint after its first two complete forward phases is

\[
W=\frac{3^{L+1}-1}{2^d},\qquad
d=\begin{cases}5&r\text{ odd},\\4&r\text{ even}.\end{cases}    \tag{5}
\]

**Corollary.** No positive integer \(m<N_r\) reaches \(W\) by any
word \(1^a0^b\), \(a\ge1\), \(b\ge0\).

**Proof.** Formula (5) follows from the first odd checkpoint
\((3^L-1)/2\) and
\(v_2(3^{L+1}-1)=2+v_2(L+1)=d\). If a smaller source exists,
again \(a\le L-1\). For \(b\ge d\),
\(2^bW+1\ge3^{L+1}\), so (3) is too large.
For \(b<d\), inverse integrality implies

\[
3^a\mid3^{L+1}+2^{d-b}-1.
\]

Here \(1\le d-b\le5\). The valuation is positive only when
\(d-b\in\{2,4\}\), and is then exactly one. Hence \(a=1\).
But \(d\le5\), \(L\ge7\), and (3) imply

\[
m+1\ge\frac{2(W+1)}3
\ge\frac{3^{L+1}+31}{48}>2^L.
\]

The last inequality follows from \(3^8>48\cdot2^7\) and the
increasing ratio \((3/2)^L\). This is a contradiction.

For \(r\ge2\) this corollary is already contained in the general
delay theorem; the direct proof also settles \(r=1\) and makes the
short 3-adic obstruction explicit.

## 4. Two-phase templates with one long odd run

The same arithmetic also rules out a natural first two-phase ansatz.
Fix one parity of \(r\), so \(D\in\{4,5\}\) in (5) is fixed.
Let \(a,b,d\ge1\) and \(u\in\mathbb Z\) be fixed independently
of \(r\). Only parameters with \(L+u\ge1\) are considered.

**Theorem (one long run does not suffice in a fixed two-phase template).**
For all sufficiently large \(r\) of the fixed parity, neither word

\[
1^{L+u}0^b1^a0^d,
\qquad
1^a0^b1^{L+u}0^d                              \tag{6}
\]

takes a positive source \(m<N_r\) to \(W_r\).
This theorem allows the long odd run to grow with the enormous input;
it does not exclude two-phase words whose other run lengths also vary
with \(r\).

### Long odd run first

Set

\[
C=2^{a+b}(2^D-2^d)+2^D3^a(1-2^b).
\]

The exact composed inverse formula is

\[
m+1=\frac{2^{L+u}}{2^D3^{L+u+a}}
       \left(2^{a+b+d}3^{L+1}+C\right).          \tag{7}
\]

If this is an integer, then
\(3^{L+\min(u+a,1)}\mid C\). Consequently, when \(C\ne0\),
the explicit necessary bound is

\[
L\le v_3(C)-\min(u+a,1).                       \tag{8}
\]

It remains to classify \(C=0\), the exact degenerate cancellation.
Its sign forces \(d<D\). Writing \(e=D-d\), comparison of powers
of two gives \(e=a+b\), after which the equation is

\[
2^{a+b}-1=(2^b-1)3^a.
\]

Its only solution with \(a,b\ge1\) is \(a=b=1\). Indeed, the
right side minus the left side is
\(2^b(3^a-2^a)-3^a+1\), increasing in \(b\), and at \(b=1\)
it is \(3^a-2^{a+1}+1\), zero only at \(a=1\).
Thus the sole cancellation has \(a=b=1\), \(d=D-2\). Formula (7)
then reduces to

\[
m+1=2^{L+u}/3^u.
\]

When integral it has \(u\le0\), giving \(m\ge2^L-1\). The
case \(u=0\) simply reconstructs the original forward path.

### Long odd run last

The intermediate inverse source must be

\[
V+1=2^{L+u}\frac{2^dW_r+1}{3^{L+u}}.
\]

If \(d\ne D\), its integrality gives the explicit necessary bound

\[
L\le v_3(2^D-2^d)-\min(u,1).                  \tag{9}
\]

For \(d=D\), integrality requires \(u\le1\). Put \(K=1-u\ge0\);
then

\[
V=2^{L+1-K}3^K-1.
\]

Assume \(a\le K+r+1\). The exact identity
\(v_3(2^{L-1}-1)=r+1\) gives

\[
v_3\!\left(2^{b+2}3^K(2^{L-1}-1)\right)=K+r+1.
\]

Subtracting this difference from \(2^K(2^bV+1)\) shows that outer
inverse integrality implies

\[
3^a\mid C_0,
\qquad
C_0=2^{b+2}3^K-2^K(2^b-1)>0.                  \tag{10}
\]

The complete source is

\[
m+1=R2^L-H,
\qquad
R=2^{a+b+1-K}3^{K-a},
\qquad
H=(2/3)^a(2^b-1)>0.                          \tag{11}
\]

If \(a\le K\), then \(R\ge2^{b+1}\) and \(H<2^b\), so
\((R-1)2^L>H\). If \(a\ge K+1\), (10) yields

\[
R=2^{a-K-1}\frac{C_0}{3^a}+\frac H2
\ge1+\frac H2.
\]

Again \((R-1)2^L>H\), since \(L\ge2\). Thus (11) gives
\(m+1>2^L\). This proves the theorem, with (8), (9), and
\(a\le K+r+1\) providing explicit cutoffs.

The second argument actually allows \(b,K\) to vary: whenever
the final inverse even length is exactly \(D\), its long odd length
is \(c=L+1-K\ge1\), and the first odd length satisfies
\(a\le K+r+1\), there is no smaller source. Thus a possible two-phase
construction in this resonant branch must have

\[
a\ge K+r+2,\qquad a+c\ge L+r+3.
\]

## 5. Where approximation theorems could enter next

The proof above combines an ordinary size comparison with exact
3-adic divisibility. Its key input is the bounded cofactor (4),
obtained from the ordered suffix offset. Merely making the ratio of
powers of two and three close to one would not produce (4).

For a bounded number \(h\) of full phases, put \(u=x+1\). A phase
\(1^{a_i}0^{b_i}\) obeys

\[
u' =\lambda_i u+(1-2^{-b_i}),\qquad
\lambda_i=3^{a_i}/2^{a_i+b_i}.
\]

Consequently

\[
u_h=\left(\prod_{i=1}^h\lambda_i\right)u_0
 +\sum_{i=1}^h(1-2^{-b_i})\prod_{j=i+1}^h\lambda_j.       \tag{12}
\]

When both endpoint families have specified shifted values of the
form \(c2^A3^B\), (12) is an equation with a bounded number of
\(\{2,3\}\)-unit terms and fixed coefficients. This supplies a
legitimate setting for fixed-dimensional S-unit results, with
vanishing subsums treated separately. Arbitrary smaller sources
have unrestricted prime factors; a growing number of phases also
destroys the fixed-dimensional hypothesis. Neither extension is
being claimed here.

The new theorems narrow the next constructive search: use several
inverse odd runs with genuinely varying parameters, or checkpoints
beyond the explicit post-ascent window. The two-phase analysis above
also demonstrates the need to classify exact cancellations in an
S-unit expression. These are uniform exclusion theorems, not a new
complete reduction family.

## 6. Reproducible finite checks

`python3 collatz_ordinal/arithmetic_reductions/rational_families.py`
prints a JSON receipt. It independently reconstructs actual integer
trajectories, exhausts the complete one-odd-run inverse test at every
checkpoint in the guaranteed windows for a finite range of \(L\),
checks (5) on selected residual-family members, exercises both
two-phase template orientations beyond their proved cutoffs, and
retains a nonempty control outside the delay theorem's window.

The proof above is uniform in its stated parameters. The finite
replay checks the implementation and arithmetic examples; it is not
the justification for the universal quantifiers.
