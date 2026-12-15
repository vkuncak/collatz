# A binary score controls the error on an entire high path

[Chapter 54](../lean/book/Chapter54.html) ·
[Guide](../guide/score_paths.md) ·
[Core Lean](../lean/score_verification.txt) ·
[Mathlib](../lean-mathlib/high_paths_verification.txt) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#31-error-on-a-simple-exact-path)

## Bounds for exact arcs

Use the exact shortcut $T$ and a positive start $x$.
Write $x_i=T^i x$ and let $h_t$ count odd inputs among
$x_0,\ldots,x_{t-1}$. Require these inputs to be distinct.
An endpoint $x_t$ that repeats an input is allowed.
There is no ceiling and no restriction on $t$.

With $R_t=2^t x_t/(3^{h_t}x)$ the following estimates
hold. In each row the floor applies to **all the inputs**.

| Floor | Correction | Application |
| --- | --- | --- |
| $2^{32}$ | $1\le R_t<e<30/11$ | Separate one lost factor of 3 from a whole exact piece |
| $2^{63}$ | $1\le R_t<4/3$ | Minimize falls at record times from every $k$-bit band with $k\ge64$ |
| $2^{96}$ | $1\le R_t<10/9$ | Identify two possible peak dates at all budgets for $k\ge96$ |

The inequalities are [formal](../lean-mathlib/CollatzAnalysis/ScoreLog.lean)
with standard Lean axioms. In particular none assumes convergence
on a finite interval. They concern the **exact** numerator.
The ratio of the endpoint to the start on a closed machine
path would be a different quantity.

## The cost of all later tests

A binary word scores $+2$ on an odd input and $-3$ on an even
input. It survives at depth $m$ if every nonempty prefix has
positive score. Let $p_m$ be the fraction of $m$-bit residues
that survive. Let $A_m$ be the sum of $F(s)=2(s+2)$ over
survivors at final score $s$, divided by $2^m$.

The two lifts of a class give opposite next parities. For
$s>0$ the sum of the weights at surviving children is at most
$2F(s)-2$. Thus
$$
            p_m+A_{m+1}\le A_m\qquad(m>0).
$$
For $n>0$, any finite sum $p_n+\cdots+p_{n+u}$ is bounded by
$A_n$. This is a deterministic count. It requires no assertion
of independent bits along a particular integer orbit.

The recursion
$$
 D(0,s)=F(s),\qquad
 D(m+1,s)=D(m,s+2)+\mathbf1_{s>3}D(m,s-3)
$$
gives $2^m A_m=D(m,0)$. [ScoreTree](../lean/Collatz/ScoreTree.lean)
evaluates the three instances by reusing equal expressions.
[ScoreMass](../lean-mathlib/CollatzAnalysis/ScoreMass.lean)
identifies the recursion with sums over residues.

| $m$ | $D(m,0)$ | Upper bound on $A_m$ |
| --- | --- | --- |
| 28 | 148356552 | 0.553 |
| 59 | 97512420865060320 | 0.170 |
| 92 | 288671279554695659971868762 | 0.059 |

For a large $y$ use $m=\lfloor\log_2 y\rfloor-4$.
Flag it if its first $m$ steps survive. This shortens
the test from [Chapter 11](../lean/Collatz/Excursion.lean)
by four steps. For fixed $m$ write $y=j2^m+r$ with
$16\le j<32$ and $0\le r<2^m$. At each $j$ there are at
most $2^m p_m$ possible lower parts. The sum of $1/y$ over
**any** distinct flagged inputs in this band is bounded by
$p_m\sum_{j=16}^{31}1/j<0.71 p_m$ for $p_m>0$.
By summing over bands, the [total on a finite set](../lean-mathlib/CollatzAnalysis/ScorePack.lean)
above or at $2^{n+4}$ is at most $0.71 A_n$.

## Turning a score into an error bound

The logarithm of $R_t$ is at most $O/3$, where $O$ sums
$1/x_i$ over odd inputs. This follows by multiplying the
exact factors $1+1/(3x_i)$ omitted by the multiplier.
We use natural logarithms.

Start a fresh block at $y$. Put $y_i=T^i y$, let $O_i$
be its odd reciprocal sum before time $i$, and define
$W_i=y_i(18/y+O_i)$. At the first positive time $i$
with $W_i\le18$ we may charge the block
$$
                      O_i\le18(1/y_i-1/y).
$$
Until then, an even step halves $W_i$ and an odd step
multiplies it by at most
$$
          (3/2+1/(2y_i))(1+1/18)\le 3.17/2 .
$$
Since $3.17^3<2^5$, any prefix with $5h_i\le3i$
guarantees a payment by this time. See
[ScorePotential](../lean-mathlib/CollatzAnalysis/ScorePotential.lean)
and [ScorePay](../lean-mathlib/CollatzAnalysis/ScorePay.lean).

At an unflagged start with sufficient remaining steps, use
a paying block. At a flagged start take one step, allowing
an additional $7.01/y$. Indeed $1199T(y)\le1800y$, which
gives $19/y\le18/T(y)+7.01/y$. The potential terms cancel
at internal boundaries.

If only $t'<m$ steps remain, then $y\ge2^{t'+5}$.
Set aside at most four last inputs, costing at most $4/2^{32}$.
The earlier part costs at most $(2^{t'-4}-1)/y$ when
$t'\ge4$, since each step at worst halves the value.
Thus the [unfinished block](../lean-mathlib/CollatzAnalysis/ScoreTail.lean)
costs at most $1/500$, or $1/400$ including $18/y$.
For a nonempty segment $x_t\ge2^{31}$. Altogether
[ScoreCharge](../lean-mathlib/CollatzAnalysis/ScoreCharge.lean)
gives, for $n\ge28$ and distinct inputs at least $2^{n+4}$,
$$
 O\le18/2^{31}+1/400+7.01\cdot0.71 A_n
    \le 5A_n+1/300 .
$$
Apply the table and compare with $3$, $3\log(4/3)$ and
$3\log(10/9)$ respectively. The integer form of the last
row discharges `BandRecord.ArcBound` at $2^{96}$.

## A record at any time

Fix $k\ge64$ and the exact starting band $[2^{k-1},2^k)$.
Let $M(k,t)$ be its greatest value at time $t$. Suppose
this beats every earlier column. The path of any winner
has distinct inputs and remains above the starting band
after its first step through the record, as in
[BandRecord.outside](../lean/Collatz/BandRecord.lean).

Thus $R_t<4/3$. A rival at time $t$ with one fewer fall
would have multiplier at least three times as large, and
start at more than half the winner. It would win because
$3/2>4/3$. Every winner minimizes the number of falls.
Consequently for every budget $b$ the running maximum
through the latest time $S_b$ achievable with at most
$b$ falls equals the maximum over the peak columns $P_j(k)$
for $j\le b$. This uses the earlier first-visit argument.
Here a fall means an even step.

If $P_b(k)$ exceeds all previous peak columns, its first
appearance is at some $t$ with $S_b-2\le t\le S_b$.
That first visit is a record with exactly $b$ falls.
A path with the same fall count and at least three
additional steps has at least $(3/2)^3>2(4/3)$ times
the multiplier, again enough to win. See
[ScoreClocks](../lean/Collatz/ScoreClocks.lean) and
[ScoreRecords](../lean-mathlib/CollatzAnalysis/ScoreRecords.lean).
This result has **no upper limit on the fall count**.

## The two-time bound

For $k\ge96$ the $10/9$ estimate after the first step
gives `BandRecord.RecordBound`, a correction below $9/8$
on each record path. The same proof now excludes even
two extra steps at fixed fall count, since
$(3/2)^2=2(9/8)$. Thus $t=S_b$ or $t=S_b-1$.
The [height estimate from the table of times](fall_clock.md)
with ratio $9/4$ also holds from $k=96$. The elementary
Lean proof starts at 500. The earlier calculation outside
Lean for $k\ge71$ is still stronger numerically for this
particular question.

## Sources at a meeting

Let an exact orbit from $z$ escape. Each input is above
$2^{32}$ by the [compiled interval check](drop_scan.md),
and there are no repeats. If $T^i(v)=T^j(z)$ and the
multiplier on the first path is at least the multiplier on
the second, nonnegative additive terms give $v<(30/11)z$.
This applies to every meeting, with no deadline.
In particular the [unique best start](../lean/Collatz/BestSource.lean)
in an escaping component satisfies this bound relative to
**every member**. The inequality bounds the locations
to check. The existence of a meeting can still be undecided.
[ScoreEscape](../lean-mathlib/CollatzAnalysis/ScoreEscape.lean)
is the only new Mathlib module relying on native evaluation.

## Literature and relation to other estimates

* [Garcia and Tal](https://doi.org/10.4064/aa-90-3-245-250)
  treat sparsity. The [earlier uniform bound](fall_clock.md)
  from sparse paths already suffices for finiteness.
* [Nadir, §6](https://doi.org/10.5281/zenodo.24989605)
  provides the inverse-potential idea. The [previous binary adaptation](../research_directions/fall-clock-2026-12-14/RESIDUE.md)
  tracks a rounded potential on each surviving word. It gives
  a sharper numerical estimate at $2^{64}$ outside Lean.
  The argument here replaces that calculation by a score with
  two possible changes and a linear bound for **all** subsequent
  depths. The cutoff for the $e$ estimate is $2^{32}$.
* The earlier [terminal residue below four thirds](../research_directions/fall-clock-2026-12-14/RESIDUE.md)
  uses an external delay record. Our $4/3$ bound is for a
  high segment only, including paths for which convergence is
  unknown. The low part can add further factors.
* For the use of ordered sources compare [Alhawarat and Schimmelpfennig, §4](https://doi.org/10.5281/zenodo.24998185).
  The finite radius comes from the high path estimate.

The prefix score already appeared in this project. The
new use is to control the entire correction, including
a computable bound on the total weight of the exceptional
inputs with no maximum imposed on their bit lengths.

See [the full bound before one](global_residue.md) for an
application of the score with a restriction modulo three.
It handles low inputs with two further compiled calculations.
