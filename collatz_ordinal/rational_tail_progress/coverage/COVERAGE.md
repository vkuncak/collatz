# Finite defects, rational height, and the remaining parity-count gap

## Established results

Let \(W\) be the Thue–Morse word coded by \(0\mapsto110\) and
\(1\mapsto1110\). Let \(w_r\) denote the actual infinite parity tail from

\[
L_r=2\cdot3^r+1,\qquad
H_r=\frac{3^{L_r+2}+c_r}{64},\qquad
c_r=29\ (r\text{ odd}),\quad13\ (r\text{ even}),\quad r\ge1.
\]

The shortcut Collatz map continues through the \(1,2\) cycle. Word
positions are numbered from zero; a disagreement endpoint is its position
plus one.

1. After every actual prefix of length \(d\), another disagreement with
   the aligned word \(W\) occurs before position \(4(L_r+d)\). Equivalently,
   **every** template \(P\,W[d:]\), with \(|P|=d\), disagrees with \(w_r\)
   among its first \(4(L_r+d)\) bits.
2. The Hamming distance in the first \(Q\) bits satisfies
   \[
   h_r(Q)\ge
   \left\lfloor\log_4\left(1+\frac{3Q}{4L_r}\right)\right\rfloor.
   \]
   This is a uniform exclusion of whole finite sets of defective templates,
   rather than only the unedited infinite word.
3. Any infinite binary word whose disagreement endpoints with \(W\)
   satisfy \(\limsup_i d_{i+1}/d_i>4\) has an irrational 2-adic Collatz
   seed. Finitely many edits also preserve irrationality.
4. These exclusions still do not establish the required cumulative odd
   count. At the relevant horizon \(Q=4L_r\), they force one unsigned
   disagreement; the known descent criterion needs a net reduction of
   order \(L_r\) in the number of odd bits.

The proof uses the finite exact Padé catalogue in
[`../pade/pade_catalogue.json`](../pade/pade_catalogue.json), whose
height and interval theorem is proved in
[`../pade/RESULTS.md`, Sections 4–5](../pade/RESULTS.md).
The only additional finite dependence is an exact scan of 11,256 small
\((r,d)\) pairs. The checker below records these separately from the
uniform arguments.

## 1. Arbitrary prefix replacement has an exact seed formula

For a finite binary word \(T\), put \(a_T=\#1(T)\) and define
\(\beta_T\) by

\[
F_T(x)=\frac{3^{a_T}x+\beta_T}{2^{|T|}}.
\tag{1}
\]

Here \(F_T\) is the composition of the affine branch maps in the word's
chronological order. Appending a zero leaves \(\beta\) unchanged;
appending a one at position \(j\) changes it to \(3\beta+2^j\).
Consequently \(0\le\beta_T\le3^{|T|}-2^{|T|}<3^{|T|}\).

Write \(t_j=\operatorname{popcount}(j)\bmod2\), and put

\[
\mathcal P(z)=\prod_{j\ge0}(1-z^{2^j}),\qquad \lambda=128/243.
\]

The paired-block calculation gives the unique 2-adic seed of \(W\):

\[
\xi=-\frac{269}{115}-\frac2{27}\mathcal P(\lambda).
\tag{2}
\]

This identity and the parity-coding isometry are recorded in
[`../../parity_gap/approximants/RESULTS.md`](../../parity_gap/approximants/RESULTS.md)
and [`../../actual_parity/structure/STRUCTURE.md`](../../actual_parity/structure/STRUCTURE.md).

Fix \(d\ge0\), let \(Z=W[0:d]\), and choose any \(P\in\{0,1\}^d\).
Applying \(F_P^{-1}\) to the state \(F_Z(\xi)\) gives

\[
\boxed{
\xi_P=3^{a_Z-a_P}\xi+\frac{\beta_Z-\beta_P}{3^{a_P}}.
}
\tag{3}
\]

The seed \(\xi_P\) has itinerary \(P\,W[d:]\): its first \(d\) bits
lie in the parity cylinder for \(P\), and its state after those bits
equals \(F_Z(\xi)\). The multiplier in (3) is a nonzero 2-adic unit.
Thus any rational approximant \(\xi_*\) to \(\xi\), with exact error
valuation \(e\), induces an approximant \(\xi_{P,*}\) with the
**same** exact error valuation \(e\).

If \(P\) differs from \(Z\) in \(k\) positions, the multiplier in
(3) has logarithmic rational height at most \(k\log3\). The translation
has height at most \(d\log3\). The dependence on the last permitted
edit position, rather than only the edit count, will matter below.

## 2. Transfer of the exact Padé catalogue

To avoid confusion with prefix length \(d\), use \(j\) for the Padé
degree. The catalogue supplies degrees \(40\le j\le80\), and dyadic
\(N=2^m\), with a rational approximation \(U/D\) to
\(\mathcal P(\lambda)\) satisfying

\[
\begin{gathered}
D\text{ odd},\qquad
|U|,|D|\le S_j\,243^{(j+1)N-1},\qquad S_j<2^{19},\\
v_2\!\left(\mathcal P(\lambda)-U/D\right)=14jN+1.
\end{gathered}
\tag{4}
\]

Neither \(U\) nor \(D\) is assumed positive or in lowest terms.
The induced seed approximation is

\[
\xi_*=-\frac{7263D+230U}{3105D},\qquad
v_2(\xi-\xi_*)=e:=14jN+2.
\tag{5}
\]

For an integer target \(H\), clearing the odd denominator of
\(H-\xi_{P,*}\) gives the integer

\[
\boxed{
I=3105D\,3^{a_P}H
  +3^{a_Z}(7263D+230U)
  -3105D(\beta_Z-\beta_P).
}
\tag{6}
\]

Suppose the actual itinerary of \(H\) agrees with \(P\,W[d:]\)
through its first \(e+1\) bits. The parity-coding isometry then gives
\(v_2(H-\xi_P)\ge e+1\). Equation (5), transported by (3), forces
\(v_2(I)=e\). Hence the ordinary inequality \(|I|<2^e\) rules out
such agreement. This also handles \(I=0\): it cannot have valuation
exactly \(e\).

Using \(a_Z,a_P\le d\) and
\(|\beta_Z-\beta_P|<3^d\), we obtain

\[
|I|< S_j\,243^{(j+1)N-1}\,3^d
        (3105|H|+10598).
\tag{7}
\]

For \(|H|\ge1\),
\(3105|H|+10598<2^{14}|H|\). Therefore, if
\(1\le|H|<3^{L+2}/32\),

\[
\boxed{|I|<2^{28}\,3^{L+d-3+5(j+1)N}.}
\tag{8}
\]

This is precisely the catalogue height estimate with effective length
\(\ell=L+d\).

For completeness, the catalogue intervals are

\[
\frac{7jN}{2}+1\le\ell\le\frac{(15j-20)N}{4}-14,
\qquad40\le j\le80,\quad N\ge16\text{ dyadic}.
\tag{9}
\]

They cover every integer \(\ell\ge2241\). Adjacent degrees leave no
missing integer because \((j-34)N\ge56\); adjacent dyadic scales
leave no gap because \(15N\ge14\). The left endpoint ensures
\(e+1=14jN+3\le4\ell\). The right endpoint ensures

\[
8\ell\le(30j-40)N-106,
\]

which, using \(3^5<2^8\) in (8), yields \(|I|<2^e\).

**Theorem 1 (prefix replacement with integer height).** Let
\(L\) be an integer, \(d\ge0\), \(L+d\ge2241\), and
\(1\le|H|<3^{L+2}/32\). For every word \(P\) of length \(d\),
the itinerary of \(H\) and \(P\,W[d:]\) disagree among their first
\(4(L+d)\) bits.

The theorem follows from (6)–(9). It makes no assumption that the
replacement bits themselves follow the original substitution.

## 3. All residual indices and all prefix lengths

Every residual checkpoint satisfies
\(0<H_r<3^{L_r+2}/32\). Theorem 1 covers all pairs with
\(L_r+d\ge2241\), including every \(d\ge0\) when \(r\ge7\).
The remaining pairs have

\[
r\in\{1,\ldots,6\},\qquad0\le d\le2240-L_r.
\tag{10}
\]

For a fixed \((r,d)\), all replacement words except the actual first
\(d\) bits already disagree before position \(d\). Thus the finite
check only needs the next disagreement of \(w_r\) and \(W\) at or
after \(d\), not \(2^d\) separate words.

The checker constructs each \(H_r\) exactly, generates 8,960 actual
bits, and verifies every pair in (10).

| \(r\) | \(L_r\) | Prefix lengths checked | Longest agreement after a tested \(d\) | Minimum deadline slack |
|---:|---:|---:|---:|---:|
| 1 | 7 | 2234 | 4 | 27 |
| 2 | 19 | 2222 | 4 | 71 |
| 3 | 55 | 2186 | 8 | 218 |
| 4 | 163 | 2078 | 7 | 651 |
| 5 | 487 | 1754 | 9 | 1947 |
| 6 | 1459 | 782 | 10 | 5834 |

Deadline slack means \(4(L_r+d)\) minus the one-based endpoint of
the first subsequent disagreement. This is 11,256 pairs and 53,760
actual bits, with no failure.

**Theorem 2 (uniform residual prefix replacement).** For every
\(r\ge1\), every \(d\ge0\), and every \(P\in\{0,1\}^d\),
\(w_r\) and \(P\,W[d:]\) disagree among their first
\(4(L_r+d)\) bits.

In particular, after any actual prefix length \(d\), there is a
position \(j\) with

\[
d\le j<4(L_r+d),\qquad w_r[j]\ne W[j].
\tag{11}
\]

The finite dependence in (10) is explicit. All larger parameters are
covered by the height proof, not by extrapolation of this scan.

## 4. A quantitative exclusion of finite defect sets

Let \(d_i\) be the one-based endpoint of the \(i\)-th disagreement
between \(w_r\) and \(W\), and set \(d_0=0\). Choosing \(P\)
to be the actual prefix of length \(d_i\) in Theorem 2 gives

\[
d_{i+1}\le4(L_r+d_i).
\]

Induction yields

\[
\boxed{d_i\le\frac{4L_r}{3}(4^i-1).}
\tag{12}
\]

Every \(d_i\) exists. If \(h_r(Q)\) disagreements occur in the first
\(Q\) bits, then \(Q<d_{h_r(Q)+1}\), so (12) proves

\[
\boxed{
h_r(Q)\ge
\left\lfloor\log_4\left(1+\frac{3Q}{4L_r}\right)\right\rfloor.
}
\tag{13}
\]

Equivalently, if

\[
\boxed{3Q\ge4L_r(4^{K+1}-1),}
\tag{14}
\]

the actual \(Q\)-bit tail lies outside the **entire** Hamming ball of
radius \(K\) about \(W[0:Q]\). Its finitely many allowed edits may
have arbitrary positions and either sign.

At \(Q=4L_r\), (13) guarantees at least one disagreement. For fixed
\(K\), (14) excludes all \(K\)-defect templates at a horizon linear
in \(L_r\), although its constant grows exponentially in \(K\).

## 5. Infinite lacunary edits also have irrational seeds

The same argument applies to every rational dyadic integer
\(x=a/b\in\mathbb Z_2\), written in lowest terms with \(b>0\)
odd, including zero and negative values. The numerator (6) becomes

\[
I=3105D\,3^{a_P}a
 +b3^{a_Z}(7263D+230U)
 -3105bD(\beta_Z-\beta_P).
\tag{15}
\]

Choose a fixed integer \(B\ge1\) such that

\[
3105|a|+10598b<2^9\,3^{B+2}.
\tag{16}
\]

By (4) and the same prefix bound,

\[
|I|<2^{28}3^{B+d-3+5(j+1)N}.
\]

For \(B+d\ge2241\), the interval argument therefore gives a
disagreement with every template \(P\,W[d:]\) by time
\(4(B+d)\). The finitely many smaller \(d\) are irrelevant for
the following asymptotic consequence.

**Theorem 3 (lacunary-defect irrationality).** If an infinite binary
word \(w\) has a rational 2-adic Collatz seed and disagreement
endpoints \(d_1<d_2<\cdots\) relative to \(W\), then these
disagreements are infinite and

\[
\boxed{\limsup_{i\to\infty}\frac{d_{i+1}}{d_i}\le4.}
\tag{17}
\]

**Proof.** If only finitely many bits differ, (3) gives a nonzero
rational multiple of the irrational number \(\xi\), plus a rational
number. Such a seed is irrational. If infinitely many differ, choose
the actual prefix of length \(d_i\) in (15). For all sufficiently
large \(i\), the next disagreement satisfies
\(d_{i+1}\le4(B+d_i)\). Divide by \(d_i\) and let \(i\) tend
to infinity. \(\square\)

Thus finite edits, or infinitely many edits with a gap ratio whose
limsup exceeds four, cannot produce any rational seed. The condition
does **not** exclude all zero-density edit sets: polynomially spaced
edits, for example, have consecutive ratios tending to one.

There is an explicit uncountable family of expanding examples. For
each \(j\ge2\), independently choose one of the first two zero
positions of \(W\) at or after \(5^j\), and flip that zero to one.
Both options are at most \(5^j+7\), because consecutive zeros of
\(W\) are separated by three or four positions. The chosen sets
are disjoint; disagreement ratios tend to five. These words have
irrational seeds by Theorem 3. Their edits have zero density, so their
limiting odd density stays \(5/7\); every prefix remains expanding
because the edits only increase its odd count. The edits are isolated,
so even runs still have length one and odd runs have length at most
seven. Fourth-power-freeness is not asserted for the edited words.

## 6. Why the last edit position enters the height

The position dependence in (7) cannot be replaced by a bound solely
in terms of the edit count for this exact affine transport. To see
this, choose any zero position \(j\) of \(W\), put
\(U=W[0:j]\), and let \(a=a_U\), \(\beta=\beta_U\). Flip
only that zero to one. The changed seed is

\[
\boxed{\xi'=\frac{\xi}{3}-\frac{2\beta+2^j}{3^{a+1}}.}
\tag{18}
\]

The bit immediately before position \(j\) is one, so
\(\beta\equiv2^{j-1}\pmod3\). Therefore
\(2\beta+2^j\not\equiv0\pmod3\), and the denominator in
the translation in (18) does not cancel. Its logarithmic rational
height is at least

\[
(a+1)\log3\ge(2j/3+1)\log3,
\tag{19}
\]

using \(3a\ge2j\) for every prefix of \(W\).

A single late defect already gives a correction of height linear in
its position. This is an obstruction to a position-free estimate of
the particular rational correction (3), not an impossibility theorem
for every other approximation method.

## 7. The remaining signed cumulative requirement

Let \(D_{10}(Q)\) count positions among the first \(Q\) where \(W\)
has a one and \(w_r\) a zero; let \(D_{01}(Q)\) count the reverse.
Then

\[
A_r(Q)=A_W(Q)-D_{10}(Q)+D_{01}(Q).
\tag{20}
\]

The proved sufficient descent condition is
\(A_r(4L_r)\le\lfloor17L_r/8\rfloor\). By (20), it requires

\[
D_{10}(4L_r)-D_{01}(4L_r)
\ge A_W(4L_r)-\lfloor17L_r/8\rfloor.
\tag{21}
\]

Thue–Morse paired blocks have seven bits and five ones; their partial
prefixes give \(A_W(q)\ge(5q-1)/7\). Thus the right side of (21)
is at least

\[
\boxed{\frac{41L_r-8}{56}.}
\tag{22}
\]

This grows linearly in \(L_r\). In contrast, (13) is logarithmic in
\(Q/L_r\), counts both directions of disagreement together, and at
\(Q=4L_r\) guarantees only one. The rational-height exclusions do
not supply either the required number or the required direction of
the changes.

The parameter isometry gives a second precise scope statement. At a
**fixed** length \(Q\), the relative density of parameter residue
classes whose tail lies in a Hamming ball of radius \(K\) is exactly

\[
2^{-Q}\sum_{i=0}^K\binom Qi
\tag{23}
\]

on either parameter parity branch. For \(K=O(\log Q)\), this is
at most \(2^{-Q+O((\log Q)^2)}\). This fixed-length identity gives
no uniform estimate along the growing diagonal \(Q=4L_r\).

## 8. Exact verification and proof dependencies

Run

```sh
python3 collatz_ordinal/rational_tail_progress/coverage/verify_coverage.py
```

The standard-library checker independently verifies the finite
catalogue's coefficients used here; all prefix replacements through
length nine; selected exact transported error valuations and integer
height inequalities; the complete small-boundary rectangle (10);
single-defect denominator controls; and the integer form of the
Hamming consequence on the saved finite traces. It writes
`receipt.json` with counts and SHA-256 hashes of this note, the
checker, and the catalogue. It does not infer an infinite assertion
from finite samples.

The universal components are the affine identity (3), exact valuation
argument (6), catalogue interval covering, recurrence (12), and
rational-height limit (17). The finite catalogue is a reproducible
algebraic certificate; the 11,256 boundary pairs discharge only the
explicitly bounded cases in (10). Neither dependence presumes any
unproved Collatz convergence statement.
