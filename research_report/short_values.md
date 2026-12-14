# Lower bounds on the number of different small odd inputs

[Guide](../guide/short_values.md) · [Detailed proof](../research_directions/landing-period-2026-12-13/FREQUENCY.md)
· [Axiom report](../lean-mathlib/grid_verification.txt)

## Result

For a closed shortcut path with minimum $m\ge 2^{71}$, let
$P,O$ denote its length and number of odd inputs. Assume
$P<332185122221$ or $O<209585477303$. Then the numbers of
**different odd inputs** below $2^{75},2^{76},2^{77}$ are at
least 176,343,254, 3,370,832,650 and 4,892,018,076 respectively.
This is [`Grid.profile`](../lean-mathlib/CollatzAnalysis/ShortValues.lean).
It includes the three possibilities in [the count reduction](inverse_word.md#closed-paths)
and requires no external verification. There is no assumption
that the lap has least period.

[`Grid.sparse75`](../lean-mathlib/CollatzAnalysis/ShortValues.lean)
is an application. Convergence below $2^{71}$ and convergence
of every odd input in $[2^{71},2^{75})$ with at most 176,343,253
exceptions would give $P\ge332185122221$ and $O\ge209585477303$
for every nontrivial cycle. The second coverage premise remains
open. [Bařina](https://doi.org/10.1007/s11227-025-07337-0) supplies
the first one.

A [stronger transfer](../lean-mathlib/CollatzAnalysis/GridWeight.lean)
allows unresolved odd starts of total weight at most 2,645,148,804.
Charge 15, 7, 3 and 1 in the four successive bands starting
at $2^{71},2^{72},2^{73},2^{74}$ and ending just below the next
power of two. This allows up to 2,645,148,804 exceptions when
they all lie in the last band. The [weighted inequality](../research_directions/landing-period-2026-12-13/FREQUENCY.md#a-separate-weight-for-each-band)
counts each different value once. Under the additional coverage
assumptions the corresponding [ordinary period](../lean-mathlib/CollatzAnalysis/LocalLength.lean)
would be at least 541,770,599,524.

## Method and relation to previous estimates

Take $P=dp$, $O=dq$, $\gcd(p,q)=1$. Suppose
$\lambda=p\log 2-q\log 3>1/D>0$. Let $j_t$ be the number of odd
inputs before position $t$. [Halbeisen and Hungerbühler (1997)](https://doi.org/10.4064/aa-78-3-227-239)
give the optimal upper bound on the minimum over rational cycles
of given counts. The maximizing positions are $\lfloor pj/q\rfloor$.
[`GridCut.ceiling`](../lean/Collatz/GridCut.lean) recovers the
upper-bound direction for integer cycles. The [geometric sum](../lean-mathlib/CollatzAnalysis/GridSum.lean)
over the permutation $pj\bmod q$ gives $6m\log2\le(D+1)(q+\log2)$.

To estimate the number of small values, choose a natural weight
$b(y)$ with $2^{b(y)}y\ge H$ on the cycle. Cut at a maximum of
$qt-pj_t-qb(y_t)$. [The shifted position bound](../lean/Collatz/LiftCut.lean)
and [the closing equation](../lean-mathlib/CollatzAnalysis/LiftEstimate.lean)
give
$$
 \frac1d\sum_{y_t\ {\rm odd}}(2^{b(y_t)}-1)
 \ \ge\ \frac{3H}{D+d}-\frac{q}{2\log2}-\frac12 .
$$
For $H\le 2^k m$ choose $b=k$ below $H$ and zero above or at
$H$. Each value occurs at most $d$ times. Thus the same right
side bounds $(2^k-1)$ times the number of different odd values
below $H$ from below. See [the estimate](../lean-mathlib/CollatzAnalysis/GridScale.lean)
and [the multiplicity bound](../lean-mathlib/CollatzAnalysis/GridValues.lean).

The [first ratio](../lean-mathlib/CollatzAnalysis/GridCase.lean)
$114208327604/72057431991$ requires $m<3143983945393218516874$,
improving the earlier bound even for a multiple of the pair.
For the single pair with $m\ge 2^{71}$,
[at least 70,435,401 local minima](../lean-mathlib/CollatzAnalysis/GridHits.lean)
lie below $\lfloor4\cdot2^{71}/3\rfloor$. With convergence
below $2^{71}$ they are 7 modulo 12.
[Hercher, Corollary 29](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=20)
already excludes the single pair given his numerical hypothesis.
Read it with the [corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).

The decisive case for the three counts is $217976794617/137528045312$,
which survives that odd-count comparison. The contribution here
is the distribution estimate and the formal conditional transfer.
No new absolute cycle-length record follows without further input.

**Open question** How much can one gain by coupling the shifts
with restrictions on consecutive values?
