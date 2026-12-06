# A uniform six-phase merger inside an old Mersenne residual class

This note converts the concrete smaller-source merger at
\(N=2^{19}-1\) into a uniform infinite family. The proof retains the
ordered affine offset, obtains an exact ternary congruence, and certifies
the source comparison by a positive affine polynomial. It does not use
a probabilistic model or a conjectural rational approximation bound.

Use the shortcut map \(C(n)=n/2\) for even \(n\), and
\(C(n)=(3n+1)/2\) for odd \(n\). Parity words are chronological.

## 1. The fixed five-phase prefix

Let

\[
B=1^4 0\,1^3 0^2\,1 0\,1^6 0\,1 0^2
 =\mathtt{1111011100101111110100}.
\]

It has length 22 and 15 odd steps. Exact affine composition gives

\[
F_B(m)=\frac{14348907m+26438939}{4194304}
       =\frac{3^{15}m+26438939}{2^{22}}.               \tag{1}
\]

For an exponent \(L\), define

\[
N_L=2^L-1,\qquad A_L=3\cdot2^L-1.
\]

The inverse image of \(A_L\) under (1) is

\[
\begin{split}
m_L
 &=\frac{4194304\,2^L-10211081}{4782969}\\
 &=\frac{4194304\,N_L-6016777}{4782969},
\qquad 4782969=3^{14}.                              \tag{2}
\end{split}
\]

The cancellation by three in this formula is exact:
\(4194304+26438939=3\cdot10211081\), and
\(10211081\not\equiv0\pmod3\).

## 2. Exact exponent guard

The integer condition in (2) is

\[
2^L\equiv524288=2^{19}\pmod{3^{14}}.                 \tag{3}
\]

The exact order of two modulo \(3^{14}\) is \(2\cdot3^{13}\).
Indeed, an exponent giving one must be even, and
\(v_3(4^t-1)=1+v_3(t)\) then gives the claimed order. Therefore

\[
\boxed{L\equiv19\pmod{3188646},\qquad
       3188646=2\cdot3^{13}.}                       \tag{4}
\]

Every positive exponent in this class is odd and at least 19.
Equation (2) is consequently positive. Its source comparison is the
explicit positive polynomial certificate

\[
\boxed{
4782969\,(N_L-m_L)=588665\,N_L+6016777>0.
}                                                   \tag{5}
\]

There is no numerical approximation in (3)--(5).

For a positive integer endpoint, positive integer inversion of a parity
word enforces that word's parity cylinder. Thus (1)--(4) prove the actual
path \(m_L\xrightarrow{B}A_L\). Its five displayed phases are complete:
the word has the indicated internal odd/even boundaries, and its endpoint
\(A_L\) is odd. Since \(A_L>1\), the path cannot have passed through
one, whose unrestricted future stays in \(\{1,2\}\).

## 3. A common checkpoint after two forward phases

For an odd positive \(L\), put

\[
D_L=v_2(3^{L+1}-1)=2+v_2(L+1),\qquad
W_L=\frac{3^{L+1}-1}{2^{D_L}}.                      \tag{6}
\]

The original Mersenne input has two complete phases

\[
N_L\xrightarrow{1^L0}\frac{3^L-1}{2}
   \xrightarrow{1\,0^{D_L-2}}W_L.                 \tag{7}
\]

For the first phase, \(v_2(N_L+1)=L\) and
\(v_2(3^L-1)=1\). The intermediate odd value has
\(v_2((3^L-1)/2+1)=1\), because \(3^L+1\equiv4\pmod8\).
Its next odd step reaches \((3^{L+1}-1)/4\), whose even-run length
is \(D_L-2\ge1\). This proves (7), including maximality.

Meanwhile \(A_L+1=3\cdot2^L\), so \(A_L\) has a complete phase

\[
A_L\xrightarrow{1^L0^{D_L}}W_L.                   \tag{8}
\]

Combining (5), (7), and (8) proves the uniform result.

**Theorem (six-phase smaller-source merger).** For every positive integer
\(L\equiv19\pmod{3188646}\), the positive integer \(m_L\) in (2)
satisfies \(m_L<N_L\) and

\[
\boxed{
C^{L+D_L}(N_L)
=W_L
=C^{L+D_L+22}(m_L).
}                                                   \tag{9}
\]

The original path consists of the two phases in (7). The smaller-source
path consists of the five fixed phases of \(B\), followed by the single
long phase (8). Their respective odd counts are \(L+1\) and \(L+15\).
This is a reduction certificate for the entire infinite exponent class.
Its convergence implication uses the smaller obligation \(m_L\), as
in the report's strong-induction principle.

## 4. The concrete starting point and the exact scope of the extension

For \(L=19\), the certificate is

\[
N=524287,\qquad m=459759,\qquad A=1572863,
\qquad D_L=4,\qquad W=217924025.
\]

Here \(C^{22}(m)=A\), \(C^{23}(N)=W\), and \(C^{45}(m)=W\).
The source is smaller by 64,528, even though the common checkpoint is
larger than both starts.

The stored earlier coalescence catalogue has minimal exponent period
1458, and retains residue 19. Since \(3188646\) is a multiple of
1458, **every exponent in (4) lies in that old surviving residue**.
Thus the theorem supplies an infinite guarded reduction inside a class
left by that specific finite catalogue. This is not a claim that all
its members were outside every other possible reduction family.

The special residual family has

\[
L_r=2\cdot3^r+1,\qquad r\ge1.
\]

Its intersection with (4) is exactly \(r=2\): the congruence reduces
to \(3^r\equiv9\pmod{3^{13}}\), and for \(r\ne2\) the difference
\(3^r-9\) has ternary valuation at most two. The new theorem therefore
handles the member \(N_2\) and an infinite class of other Mersenne
exponents. It does **not** settle infinitely many members of
\(\{N_r:r\ge1\}\).

## 5. Why this is a useful constructive result

The useful rational comparison is the strict slope inequality
\(2^{22}<3^{14}\). Its force depends on the exact offset in (1):
that offset produces both the guard (4) and the positive margin (5).
The intermediate checkpoint \(A_L\) is chosen to share the large
numerator \(3^{L+1}-1\) with the original path. This is what makes
the variable long phase uniform.

The construction shows that passing from one or two inverse phases to
a fixed prefix with several phases can yield a new infinite family.
It supplies a concrete target for automating the search for such prefixes
and their exact guards. It supplies no universal coverage theorem, and
no global polynomial ranking function is asserted.

## 6. Exact verification

Run from the repository root:

```sh
python3 collatz_ordinal/arithmetic_reductions/uniform_merger.py
```

The script recomputes the 22-bit affine map, verifies the order and residue
guard, checks the source-margin identity, and directly replays both
complete paths for \(L=19\). It also checks the fixed 22-step prefix
for the next exponent in the class, \(L=3188665\), using exact integers
with millions of bits. That larger control does not replay millions of
odd steps; the shared long-phase identity is proved in (6)--(8).

The script emits JSON and makes no file changes. It reads the old
catalogue to verify the stated relation to its surviving residue, and
records that file's hash. The universal assertion is the proof above,
not an extrapolation from the two finite controls. No new Lean proof
or external literature-priority claim is made.
