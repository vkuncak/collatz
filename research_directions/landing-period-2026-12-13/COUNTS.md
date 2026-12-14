# Three pairs of counts for short cycles with a large minimum

[Guide](../../guide/inverse_word.md) · [Report](../../research_report/inverse_word.md) ·
[Lean proof](../../lean-mathlib/CollatzAnalysis/CyclePair.lean) ·
[Axiom checks](../../lean-mathlib/cycle_pair_verification.txt)

## Three possibilities before the next threshold

Consider a positive closed path under the shortcut $T$, based at
its minimum $x$. Write $P$ for its length and $O$ for the number
of odd inputs, excluding the repeated endpoint. Assume
$x+1\ge2^{71}$. If **either** $P<332185122221$ or
$O<209585477303$, its counts belong to this list.

| $P$ | $O$ | $P-O$ |
|---:|---:|---:|
| 114208327604 | 72057431991 | 42150895613 |
| 217976794617 | 137528045312 | 80448749305 |
| 228416655208 | 144114863982 | 84301791226 |

These are necessary conditions. There is no claim that any row
occurs. Least period is not assumed. The third row has doubled
counts, which alone would not prove that a word repeats.

For the first or third row one also has
$$
 x+1 < 3825193776921900895613 < 1.621\cdot2^{71}.
$$
The [balanced-word bound](FREQUENCY.md#consequences-at-the-first-ratio)
now gives $x<3143983945393218516874$ for either of those rows.
Above this improved cap only the middle row remains. The
[distribution theorem](FREQUENCY.md#three-bounds-for-every-short-cycle)
counts small witnesses even in that case.

## From the argument about suffixes to a small interval

Let $B=2^P,\ Q=3^O,\ f=P-O$. The shifted identity gives
$B>Q$ by positivity and parity. A suffix with multiplier
strictly greater than one would have to start below $x$.
Applying the [bound for the correction](../word-growth-2026-12-13/INVERSE.md)
with $h=0$ gives
$$
  2(x+1)(B-Q)\le fB.
$$
Thus if $P/D<\Lambda=P\ln2-O\ln3$ we get
$PQ<D(B-Q)$ and then
$$
  2(x+1)P < f(D+P).
$$
This is `CyclePair.price` with `CyclePair.scale`.
For $x>32$ the [core count lemma](../../lean/Collatz/CycleMarks.lean)
gives $5P<8O$, so $8f<3P$.

For $P>2^{69}$ the two thresholds follow immediately, so take
$P\le2^{69}$. For any $u,v>0$ with $uO\le vP$,
$$
 \Lambda/P\ \ge\ \ln 2-(v/u)\ln3.
$$
For $u=238856515799,\ v=150701682652$, the last quantity is
greater than $1/D$ for $D=11500000000000000000000$.
This would imply $16(x+1)<3(D+P)<16\cdot2^{71}$, impossible.
On the other side, the strictly positive $\Lambda$ gives a lower
bound on $P/O$. The two comparisons are
$$
 \frac{321745261630}{202998658633} <
 \frac{P}{O} <
 \frac{238856515799}{150701682652}.
$$
The [enclosure adapted from Alick and Marshall](../../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
checks both rational comparisons in the kernel. No rounded
logarithm is assumed.

## Changing coordinates

Let $(p,q)$ and $(r,s)$ be the first two rows of the table,
so $ps-rq=1$. Write
$$
 (P,O)=a(p,q)+b(r,s),\qquad
 a=sP-rO,\quad b=pO-qP.
$$
The two interval inequalities read $2a+b>0$ and $a+4b>0$.

* If $a<0$, put $k=-a$. Then $b\ge2k+1$ and the pair is at
  least $(r,s)+k(2r-p,2s-q)$ in both coordinates.
* If $b<0$, put $k=-b$. Then $a\ge4k+1$ and the pair is at
  least $(p,q)+k(4p-r,4q-s)$.
* If both are positive, the pair is at least $(p+r,q+s)$.
  This is exactly the threshold in the statement.

The first two cases exceed this same threshold. On the axes
only $(a,b)=(1,0),(0,1),(2,0)$ can come below it.
This short lattice argument is `CyclePair.split`.

## What additional information would remove a row?

Apply the earlier slope estimate again, this time at $(u,v)=(p,q)$,
with $D=p\cdot181500000000$. It applies equally to $(2p,2q)$.
For either pair
$$
 2(x+1)<(p-q)(181500000000+2).
$$
This gives the original cap with factor $1.621$. It puts the possible minimum in a
shorter interval. It does not prove convergence anywhere in it.

[Bařina’s published interval](https://doi.org/10.1007/s11227-025-07337-0)
implies the size hypothesis in a nontrivial cycle.
[Hercher, Corollary 29](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=20)
gives $O>1.375\cdot10^{11}$ if the verified threshold is at least
$3\cdot2^{69}$. See also the
[corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).
Even $O>72057431991$ suffices here to infer
$P\ge217976794617,\ O\ge137528045312$. This implication is
`CyclePair.transfer`. Neither external computation has been
replayed. This recovers a familiar numerical restriction by
isolating the arithmetic step. It does not beat Hercher’s
cycle-length result. The separate [bound on landings](PERIOD.md)
counts visits to $20\bmod27$ and uses a different calculation.

**Open question** Can a proof using small certificates alone
exclude the middle pair or force a larger least period? The
logarithm and minimum bounds used here allow the middle pair.
