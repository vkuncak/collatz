# A bounded-prefix discrepancy certificate for every residual index

## Results and their scope

Write

\[
L_r=2\cdot3^r+1,\quad N_r=2^{L_r}-1,\quad
H_r=\frac{3^{L_r+2}+c_r}{64},\qquad
c_r=\begin{cases}29&r\text{ odd},\\13&r\text{ even}.\end{cases}
\]

The actual trajectory reaches \(H_r\) at time \(L_r+6\), with
\(L_r+2\) odd steps already taken. These checkpoint facts were proved in
[`actual_parity/structure/STRUCTURE.md`](../../actual_parity/structure/STRUCTURE.md).
Let \(A_r(q)\) count odd steps among the first \(q\) shortcut steps
from \(H_r\), and put

\[
E_r(q)=2A_r(q)-q,\qquad E_r^+(q)=\max(E_r(q),0).
\]

This component establishes the following exact **finite-prefix** result:

\[
\boxed{(E_r^+(q))^2\le2rq
\quad\text{for every ordinary integer }r\ge1
\text{ and every }1\le q\le8192.}
\tag{1}
\]

The certificate combines a complete calculation for \(1\le r\le4095\)
with an elementary inequality for all larger indices. It does not assert
(1) for unbounded \(q\), nor at \(q=4L_r\) for unbounded \(r\).
The existing stored trajectories separately verify the same inequality
at **every** prefix \(q\le4L_r\) for \(1\le r\le12\).

Several stronger possible bounds already have actual counterexamples.
At \(r=7,q=164\), the tail has \(A_7(164)=102\) and \(E_7(164)=40\).
Consequently each of

\[
E_r^+(q)\le2\sqrt q,\qquad
(E_r^+(q))^2\le rq,\qquad
(E_r^+(q))^2\le(r+2)q
\tag{2}
\]

is false. The first 164 actual bits are recorded in the receipt and
independently checked by starting from the complete integer \(H_7\).

The useful unproved direction is an upper bound on the **total positive
odd excess**, not merely a bound on the length of any one odd run.
Section 4 states precisely how an extension of (1) to the needed endpoint
would close the existing sufficient condition.

## 1. Exact polynomial recurrences in the ordinary index

The modular search does not construct the enormous numbers \(L_r\),
\(N_r\), or \(H_r\). Define

\[
X_r=9^{3^r}.
\]

Then

\[
\boxed{X_1=729,\qquad X_{r+1}=X_r^3,\qquad
H_r=(27X_r+c_r)/64.}
\tag{3}
\]

For a desired tail precision \(Q\), retain \(X_r\) modulo
\(2^{Q+6}\). One modular cube generates the next ordinary index.
After reducing \(27X_r+c_r\) modulo \(2^{Q+6}\), division by 64
gives \(H_r\bmod2^Q\) exactly. The reduced numerator is divisible
by 64. The first \(Q\) parity bits depend only on this residue.

Eliminating \(X_r\) also gives two explicit cubic polynomial maps:

\[
H_{r+1}=
\begin{cases}
\displaystyle
\frac{4096H_r^3-2496H_r^2+507H_r+296}{729},&r\text{ even},\\[5pt]
\displaystyle
\frac{4096H_r^3-5568H_r^2+2523H_r-233}{729},&r\text{ odd}.
\end{cases}
\tag{4}
\]

For a fixed parity branch, with \(c=c_r=c_{r+2}\),

\[
\boxed{H_{r+2}=G_c(H_r),\qquad
G_c(x)=\frac{(64x-c)^9+c\,3^{24}}{64\,3^{24}}.}
\tag{5}
\]

These identities hold over the rationals at the actual checkpoints.
They also define polynomials with coefficients in \(\mathbb Z[1/3]\):
in (5), the constant numerator \(c(3^{24}-c^8)\) is divisible by 64,
and every nonconstant term contains a factor 64. Thus they can be
evaluated modulo any power of two. Equation (5) gives a fixed degree-nine
recurrence for the checkpoint values on each branch, rather than a
purported recurrence for their later odd counts.

The new code checks these formulas both modulo powers of two and, in a
separate verifier, on complete small checkpoint integers. No bound on
\(A_r(q)\) follows from (4) or (5) alone: applying the Collatz parity
coding still introduces the full sequence of actual branch choices.

## 2. Why a finite calculation covers every index for bounded q

For any binary prefix, regardless of its origin,

\[
0\le E_r^+(q)\le q.
\]

Therefore, whenever \(2r\ge q\),

\[
(E_r^+(q))^2\le q^2\le2rq.
\tag{6}
\]

In particular, every \(r\ge4096\) satisfies (1) without any
calculation of its parity word. It remains to check all 4,095 smaller
ordinary indices through all 8,192 tail steps. The exact modular scan
does that: **33,546,240 parity bits**, represented as 16,795,810 constant
runs, with no failed index.

The run compression does not skip possible violations. During an odd
run, write \(E(q)=q-2z\), where \(z\) is the number of zeros already
seen. Where this excess is positive,

\[
\frac{d}{dq}\frac{(q-2z)^2}{q}
=1-\frac{4z^2}{q^2}>0.
\]

During an even run, write \(E(q)=2o-q>0\), where \(o\) is constant.
Then the derivative of \((2o-q)^2/q\) is negative. Thus a positive
maximum of \(E(q)^2/q\), and any first failure of a constant bound on
that ratio, must be detected at an odd-run endpoint, including a run
truncated by the prescribed cap. Negative excess is replaced by zero
throughout.

The largest ratio in the calculated rectangle is

\[
\max_{1\le r\le4095,\;1\le q\le8192}
\frac{(E_r^+(q))^2}{rq}
=\frac{1600}{7\cdot164}=\frac{400}{287}<2.
\tag{7}
\]

Equation (7) describes the calculated rectangle. The extension to larger
indices uses (6) and asserts the constant 2, not that the maximum in (7)
also applies outside that rectangle.

The scanner independently checks 52 selected checkpoint residues against
a nested modular-power formula and checks their first 512 bits against
elementary step-by-step iteration. These produce 104 independent
controls. It also checks 768 evaluations of the adjacent-index and
same-parity polynomial formulas. Hashes of the entire sequence of
checkpoint residues and the entire collection of parity words appear
in `receipt.json`.

This is a reproducible finite computational certificate. Its unlimited
ordinary-index scope comes only from (6); its unlimited tail-length
scope is **not established**.

## 3. Audit of the stored full 4L prefixes

The existing compressed trajectories were read without modification,
and their stored hashes were verified. A total of 6,377,328 actual tail
bits was covered, including every prefix through \(4L_r\) for the
twelve established cases.

| r | Tail cap 4L | Maximum positive excess | q at maximum of E_+²/(rq) | Exact maximum E_+²/(rq) | Longest odd run within cap |
|---:|---:|---:|---:|---:|---:|
| 1 | 28 | 0 | 1 | 0 | 2 |
| 2 | 76 | 2 | 2 | 1 | 7 |
| 3 | 220 | 2 | 1 | 1/3 | 10 |
| 4 | 652 | 17 | 631 | 289/2524 | 8 |
| 5 | 1948 | 34 | 523 | 529/2615 | 9 |
| 6 | 5836 | 139 | 681 | 3721/4086 | 13 |
| 7 | 17500 | 121 | 164 | 400/287 | 13 |
| 8 | 52492 | 54 | 9 | 1/72 | 17 |
| 9 | 157468 | 321 | 34604 | 1156/8651 | 15 |
| 10 | 472396 | 207 | 131 | 961/1310 | 18 |
| 11 | 1417180 | 1718 | 8435 | 5887/13255 | 22 |
| 12 | 4251532 | 45 | 12 | 4/9 | 21 |

The maxima of the excess and the normalized ratio need not occur at
the same position. This is why the fourth column is not inferred from
the third. The longest run column is descriptive; it is not substituted
for a bound on the accumulated odd count.

The concrete witness in (2) has

\[
40^2=1600>4\cdot164=656,\qquad
1600>7\cdot164=1148,\qquad
1600>9\cdot164=1476.
\]

It satisfies the candidate (1), since \(1600<2\cdot7\cdot164\).
More generally, no fixed constant \(C\) can give
\(E_r^+(q)\le C\sqrt q\) for **every** pair \((r,q)\): the exact
word classifier realizes an all-odd prefix of every finite length for
some ordinary positive index. Such a prefix has \(E(q)=q\), which
exceeds \(C\sqrt q\) for \(q>C^2\). This argument does not refute
an index-dependent bound such as (1), because the realizing index
changes with the prescribed word length.

## 4. A sufficient extension, and the remaining gap

The desired sufficient endpoint condition is

\[
A_r(4L_r)\le\left\lfloor\frac{17L_r}{8}\right\rfloor,
\quad\text{equivalently}\quad E_r(4L_r)\le L_r/4.
\tag{8}
\]

A proof of

\[
\boxed{(E_r^+(4L_r))^2\le8rL_r\quad(r\ge6)}
\tag{9}
\]

would imply (8). Indeed, \(L_6=1459>128\cdot6\), and
\(L_{r+1}=3L_r-2\) preserves \(L_r\ge128r\). Hence
\(\sqrt{8rL_r}\le L_r/4\) for \(r\ge6\). The cases
\(r=1,\ldots,5\) are already verified directly.

Only the endpoint estimate (9) is needed for this deduction. Extending
(1) to **all** \(q\le4L_r\) would be a stronger sufficient statement.
Neither version is proved here.

For completeness, (8) gives total time \(t=5L_r+6\) and total odd
count \(s\le25L_r/8+2\), so it yields a coefficient crossing. The
strict inequality follows entirely from integer comparisons:

\[
2^{8t}\ge2^{40L_r+48}>3^{25L_r+16}\ge3^{8s},
\]

using \(2^{40}>3^{25}\) and \(2^{48}>3^{16}\). The existing
first-crossing results then give their stated descent consequences.

The modular audit does not bridge the length mismatch in (9). For
example, at \(r=13\) the required length is
\(4L_{13}=12,754,588\), whereas the new all-index certificate stops
at 8,192. No complete \(r=13\) trajectory was computed. A fixed
tail length, exact fixed-length residue frequencies, and a fixed-index
finite scan cannot be extrapolated to the exponentially growing
\(4L_r\) diagonal.

The new cubic recurrence offers an efficient source of exact test cases
and parameter shifts. The needed mathematical step remains control of
the **summed** parity excess over a length depending on the same ordinary
index. The failed estimates (2) and the surviving bounded-scope result
(1) constrain possible versions of that step without proving it.

## 5. Reproduction and artifacts

From the repository root:

```sh
python3 collatz_ordinal/parity_gap/search/search.py \
  --q-cap 8192 \
  --output collatz_ordinal/parity_gap/search/receipt.json
python3 collatz_ordinal/parity_gap/search/verify_controls.py
```

The first command uses Python's standard library and reads the existing
compressed traces. It records its precise finite rectangle, source
hash, digest of every modular checkpoint, digest of every parity word,
maxima, and any counterexamples. The optional `--upper-r` changes the
finite index cap; the receipt explicitly reports whether the elementary
argument (6) then covers all remaining indices for the chosen `--q-cap`.

The independent verifier imports no production audit function. It
constructs \(H_7\) as a complete integer and replays the 164-bit actual
counterexample, checks fourteen exact polynomial identities on complete
checkpoints, and verifies the numerical scope of the infinite-index
extension. Its stored output is `controls.json`.

No original source, stored trajectory, or earlier receipt was changed.
