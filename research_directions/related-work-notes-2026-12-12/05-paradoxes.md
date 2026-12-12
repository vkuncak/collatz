# 5. When the coefficient contracts but the orbit does not descend

Tong Niu, [*Parity vectors and paradoxical sequences in the accelerated Collatz map*](https://arxiv.org/abs/2605.13886),
[original v1](https://arxiv.org/pdf/2605.13886v1), 11 May 2026.
**Withdrawn by the author on 20 May 2026** because of overlap with
Rozier and Terracol. Record this link for provenance. Use the following
sources for the mathematics.

* Riho Terras, [*A stopping time problem on the positive integers*](https://www.impan.pl/shop/publication/transaction/download/product/101028?download.pdf),
  *Acta Arithmetica* **30** (1976), 241–252. Theorem 1.2 and Corollaries
  1.3–1.4 give the parity coding and density. Proposition 1.7 and the
  proof of Theorem 1.9 use the affine threshold on a parity class.
* Olivier Rozier and Claude Terracol,
  [*Paradoxical behavior in Collatz sequences*](https://doi.org/10.1016/j.disc.2026.115167),
  *Discrete Mathematics* **349** (2026), 115167. We use the numbering
  of [arXiv v5](https://arxiv.org/pdf/2502.00948v5).
  The relevant results also appear in [v4](https://arxiv.org/pdf/2502.00948v4),
  the version mentioned in the withdrawal.

**What is useful here?** The affine threshold is easy to implement,
and the published theorem about an infinite family of paradoxical
segments can be adapted to our return map. Two consequences developed
in these notes are the [complete list through 32 landings](05-returns.md)
under specified external inputs and the [equivalence with local
finiteness at every landing](05-finiteness.md). We make no claim of
priority for these deductions.

## What to count

Use $T(n)=n/2$ on even inputs and $(3n+1)/2$ on odd inputs. For $n>2$,
$j>0$ and $q$ odd inputs among the first $j$ steps, Rozier and Terracol's
Definition 1.1 calls the segment paradoxical when

$$
3^q<2^j,\qquad T^j(n)\ge n.
$$

The equality case is cyclic and strict increase is acyclic in their
terminology. Avoiding $1,2$ does not exclude a hypothetical nontrivial
cycle. Niu's Definition 1 uses different language and Appendix B keeps
equality. It pays to specify the endpoint test explicitly.

The basic example from Rozier and Terracol is

$$
7\to11\to17\to26\to13\to20\to10\to5\to8 .
$$

The coefficient is $243/256<1$, yet the offset $347/256$ makes the
last value exceed 7. The orbit has already descended to 5. This
distinguishes a late increase from a failure at the **first** time
the coefficient drops below one.

## A precise count for a fixed word

Take a word $w$ of length $j$ with $q$ ones, write $Q=2^j$ and let
$B=C(w)$ be the integer [affine offset](02-christoffel.md).
Then $QT^j(n)=3^q n+B$ for every start in its parity class.
The class is a single residue modulo $Q$. One proof lifts each prefix
from precision $2^i$ to $2^{i+1}$, since adding $2^i$ to the start
changes its $i$-th iterate by the odd integer $3^{q_i}$. The two
lifts therefore give opposite next bits. This also proves Niu's
Theorem 2 immediately. Each full interval of length $Q$ contains
one representative and an incomplete final interval contains at most
one. The deviation from the predicted count is strictly below one.

If $D=Q-3^q\le0$ there is no paradox. Otherwise the exact inequality
is $Dn\le B$, the reversal of the usual strict descent test. This
is the same threshold as in [Rozier and Terracol, Theorem 4.2,
(10)](https://arxiv.org/pdf/2502.00948v5#page=11). Let $n_w$ be
the representative in $[1,Q]$. The first eligible representative
and the count of paradoxical starts in this class are

$$
n_0=n_w+Q\max\left(0,\left\lceil\frac{3-n_w}{Q}\right\rceil\right),
\qquad
\max\left(0,1+\left\lfloor\frac{B-Dn_0}{DQ}\right\rfloor\right).
$$

For strict increase replace $B$ by $B-1$ in the count. Summing over
contracting words gives finiteness for each fixed length, hence
density zero for the union through any fixed cutoff. This leaves the
union over **all** lengths open.

For an actual list of landing words whose combined length is $j$,
[parity coding on the section](../landing-dynamics-2026-12-12/LAW.md)
selects a single progression $n=20+27i_0+27Qm$, $0\le i_0<Q$,
$m\ge0$. The same formula applies with first term $20+27i_0$
and stride $27Q$. A proposed list must first pass the return guards.
A visit to the terminal cycle could never be followed by a return
to the section.

## What needs care in Niu v1

1. Theorem 4 uses $\max(n_w,2)$, which need not be in the parity
   class. For `10101` the representative is 1, the threshold is
   $37/5$ and the next representative is 33. Using 2 inserts a
   spurious candidate before the unspecified correction. Appendix B
   does advance by whole strides. The formula above removes the need
   for an exceptional correction.
2. The largest remainder at fixed $(j,q)$ occurs at $0^{j-q}1^q$,
   as in Rozier and Terracol, Theorem 2.4. Moving a one to the right
   across a zero increases the offset. The pattern is reversed in
   Niu's proof of Corollary 5. Already `01` gives $1/2$ and `10` gives
   $1/4$. The numerical upper bound $(3/2)^q-1$ itself is valid.
   At $j=8$ the displayed sum in Corollary 5 gives 7,933. Using the
   progression stride in its proof gives 219. Remark 6 reports 218.
3. On p. 4 the exhaustive word calculation is described through 18.
   Checking the affine identity on the known longer examples verifies
   inclusion only. It cannot establish completeness through 100 as
   claimed in Remark 8. The latter count does follow from the
   **published** result of Rozier and Terracol, Theorem 5.3.
4. The withdrawal notice mentions length 60. Using $j$ for the number
   of shortcut steps, only 288 of the 593 pairs occur by 60. The last
   five examples have length 92. For the figures use [Table 1, p. 14](https://arxiv.org/pdf/2502.00948v5#page=14).

| $j$ | $q$ | Number of pairs |
|---:|---:|---:|
| 8 | 5 | 5 |
| 27 | 17 | 50 |
| 46 | 29 | 231 |
| 54 | 34 | 2 |
| 65 | 41 | 244 |
| 73 | 46 | 56 |
| 92 | 58 | 5 |

There are 550 distinct starts. Theorem 5.3 and its proof require a
further example to have both $n>2.8\cdot10^{19}$ and $j\ge301\,994$.
These much larger exclusions rely on the authors' computations and
the records they cite. Our [replay](check.py) checks the small table.

## What do the fractions suggest?

The four ratios $5/8,17/27,29/46,41/65$ are best lower
approximations to $\log_3 2$ at their respective denominator limits.
The fifth reduced ratio satisfies

$$
\frac{46}{73}=\frac{17+29}{27+46}.
$$

This is the mediant of two neighbors with determinant of absolute
value one. It is not a best lower approximation, since $41/65$
is closer on the same side with smaller denominator. The identity
is a useful description of a finite table.

Niu's Conjecture 11 adds the condition that the initial term is
the **smallest** on the segment. None of the 593 examples satisfies
that condition. Indeed [Rozier and Terracol, p. 3, C1–C3](https://arxiv.org/pdf/2502.00948v5#page=3)
show that such an example would refute Terras's coefficient stopping
time conjecture. The table therefore supplies no positive test cases
for the conjecture as worded. A search restricted to the five
ratios or their proposed extensions could miss the very case of
interest.

## A better target for the project

[Guide Theorem L1](../../guide/parts/03_literature.md) records Rozier
and Terracol's result that global finiteness implies Collatz. At
$S=20\bmod27$ the [local version](05-finiteness.md) says it is enough,
and necessary, to have finitely many paradoxical segments with both
endpoints in $S$ passing through **each fixed** $n\in S$. The
[32-return theorem](05-returns.md) handles short lists of returns.
The unsolved part is ruling out arbitrarily long lists through the
same prescribed $n\in S$. This retains the actual trajectory,
which a frequency estimate over unrelated starts can lose.
