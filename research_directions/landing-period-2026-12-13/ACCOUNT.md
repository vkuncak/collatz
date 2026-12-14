# From a bound on one climb to a bound on the period

[Guide](../../guide/cycle_bound.md) · [Report](../../research_report/cycle_bound.md)
· [Sharp local estimate](SHARP.md) · [Original calculation for 96](PERIOD.md)

For [17 and 23 visits](LOCAL.md) the local interval proof suffices.

## Exact scope of the proof

Let $P>0$ be a shortcut period starting at the minimum $x>32$,
$O$ its number of odd inputs and $J$ its number of visits to
$S=20+27\mathbb N$. A period may traverse a cycle more than once.
All the following implications are proved locally in Lean.

| Given | Conclusion | Theorem in `CollatzAnalysis.Lap` |
|---|---|---|
| $x\ge 2^{71}$ | $J\ge90$ | [`ninety`](../../lean-mathlib/CollatzAnalysis/VisitPrice.lean) |
| $x\ge 2^{71}$ and `Windows.Remaining` | $J\ge96$ | [`ninety_six`](../../lean-mathlib/CollatzAnalysis/RestartCost.lean) |
| $x\ge 2^{71}$ and `Windows.Long.Remaining` | $J\ge98$ | [`ninety_eight`](../../lean-mathlib/CollatzAnalysis/LongPeriods.lean) |
| All positive starts below $2^{71}$ reach 1 | All nontrivial landing periods are at least 90 | [`periods90`](../../lean-mathlib/CollatzAnalysis/RestartCost.lean) |
| The same coverage and `Windows.Remaining` | All nontrivial landing periods are at least 96 | [`periods96`](../../lean-mathlib/CollatzAnalysis/RestartCost.lean) |
| The same coverage and `Windows.Long.Remaining` | All nontrivial landing periods are at least 98 | [`periods98`](../../lean-mathlib/CollatzAnalysis/LongPeriods.lean) |

The last three statements include [`jumps`, `landing` and the
positive index map](../../lean/Collatz/PeriodTransfer.lean)
(`LapPeriod.Periods`). The interval and tree premises are distinct.
[Bařina](https://doi.org/10.1007/s11227-025-07337-0) supplies
the published coverage. The [two independent checks](PERIOD.md#reproduction-and-limits)
agree on 282,857,881,702 tree nodes. Lean evaluates 48 of the 858
roots and `Windows.Remaining` states the other 810 checks explicitly.
For 98, two implementations agree on [all 16 rows](#reproducing-the-check-for-98-nolean).
Lean evaluates 64 of the 1,239 roots and `Windows.Long.Remaining`
requires the other 1,175. The longer calculation replaces the
shorter one. We do not assume both.
The logarithm estimate of [Lee Marshall](../../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
and the comparisons of rational numbers with logarithms are proved
in the optional Mathlib project.

## The same cut for two purposes

On each first return there is a point $w$ at or before the first
loop step, meaning a shortcut step from 26 back to 26 modulo 27.
The [sharp estimate](SHARP.md) gives the strict bound $2/(w-1)$
on the logarithmic correction. Record the value $w$ and the number
$r$ of loop steps in this return, keeping their cyclic order.
The steps counted by $r$ all occur starting at or after $w$ and
before the next visit. The [trace proof](../../lean/Collatz/ReturnTrace.lean)
also works when there is no loop step. Arrivals include the step
entering the section and exclude the initial state.

Put $k=317/200$, $a=k-1$, $M=2^{71}$, and suppose $J\le97$.
The same list of pairs satisfies

$$
    0<\Lambda=P\ln 2-O\ln 3 < \sum\frac{2}{w-1},
    \qquad (83/317)P<2J+\sum r.
$$

For the second bound, $317\ln2-200\ln3>1/200$. If $200P\ge317O$
then $\Lambda>1/40000$ since $O\ge1$, contradicting the first
bound with $w\ge M$. Now use the elementary residue count
$2O-P\le2J+\sum r$. See [`account`](../../lean-mathlib/CollatzAnalysis/LapList.lean).

## A bound based on the number of intervening visits

Assume the integer potential bound $1000G(z)\le B$ at any
point $z$, using [the height function](PERIOD.md#2-a-potential-that-can-be-read-between-landings).
After $j$ visits, count $r$ loop steps over a further stretch
with no visits. The [elementary inequality](../../lean/Collatz/RunLimit.lean) is

$$
                 1000r+2000\le(B+2000)k^j.
$$

Before the first visit the potential cannot increase until a
loop step. There $z'+1=27\cdot 2^s u$ with $u$ odd. Then $1000s\le B$.
After $s$ rises the next fall goes to 13 and forces the visit
one step later. Thus the budget after one visit is at most
$B+1170+585s$. Adding 2000 gives at most $k(B+2000)$.
Induct on the visits. There is no bound on the intervening time.

Suppose a binary window restarts after $s$ visits with budget
$B'$ and $B'+2000<1000D k^{d+s}$ for some offset $d\le i$.
For $j>s$ apply the elementary bound at the restart and use
$k^{d+s}k^{j-s}=k^{d+j}$. Strict order of the two visit counts
ensures that the restart really comes first. For $j\le23$ our
initial budgets give $r<10^7$ directly. All the calculations here
restart within 23 visits. This yields the following reusable rule.

## Counting without sorting

Choose a threshold $T$. Suppose each recorded value below $T$
controls climbs $j$ visits later by $r\le A+D'k^j$. If $c>0$
values fall below $T$, begin at one of them. Each small value
pays at most $A+D'$ for its own climb. Number the other entries
from 1 to $J-c$. The $i$th such entry is at most $i$ visits
from the most recent small value. Indeed each intervening entry
since that small value is also among the first $i$.

For example, in the order *small, large, large, small, large*
the last large value pays for a distance of one, which can be
bounded by its index three. It follows that

$$
      (83/317)P < 2J + J(A+D') + (D'/a)k^{1+J-c}.
$$

This slightly overpays large entries. The [inductive proof](../../lean-mathlib/CollatzAnalysis/CountCuts.lean)
keeps both the actual distance and the index. It works for an
arbitrary interleaving of the entries and does not need a separate
convexity argument or a choice of disjoint search windows.

## Reducing large periods

Take $m$ least among the recorded values, $T=m+1$, $A=0$ and
$D'=\lfloor\log_2(m+1)\rfloor+2$. The elementary bound applies
since the residue height is at most 3 and $(m+1)/27$ has room
to spare. The preceding estimate and the correction bound give
$$
P < 2^{68}(\log_2(m+1)+2),\qquad 0<\Lambda<333/m .
$$
By [`LandingLog.period_lt`](../../lean-mathlib/CollatzAnalysis/LandingLog.lean)
this gives $P<2\cdot10^{100}$. The first two [Farey comparisons](../../lean-mathlib/CollatzAnalysis/Farey.lean)
give successively $\Lambda>2^{-341}$, hence $m+1<2^{350}$
and $P<2^{77}$, then $M\Lambda>9/10000$, hence $m<2^{90}$.
[`Account.reduction`](../../lean-mathlib/CollatzAnalysis/BasicAccount.lean)
proves the complete implication. There is no upper bound on $P$
assumed at the start.

## A numerical test shared by the bounds

For level $i=0,\ldots,4$ take $T_i/M$ equal to
$11.25,90,2880,92160,524288$. Use $A=10^7$ and $D'=Dk^i$
as in the [rule](../../lean-mathlib/CollatzAnalysis/VisitPrice.lean).
For $J\le97$ it suffices to have
$$
                0\le D\le75,\qquad Dk^J\le499\cdot10^{17}.
$$

The elementary bound gives $D=75$ and works through $J=89$.
The [twelve-row calculation](PERIOD.md) gives $D=4.7$ and works
through $J=95$. At level four its earlier third offset suffices.
These are upper limits on the counts **to be excluded**.

Suppose a level $i$ has at least $b+1+i$ small values. Then

$$
 ((83/317)P-10^{12})\,a\,k^b<499\cdot10^{17}.
$$

Initially we only have one small value at level four. Use $b=0$
and multiply the right side by $k^4$ to allow this. This places
$P$ below $12587715785705330118969$. At the first four levels,
if each count is at most $b+i$, the [payment estimate](../../lean-mathlib/CollatzAnalysis/CutPrices.lean) gives
$$
               10^6 M\Lambda < 203068+2000978 b.
$$
To see this, charge all entries 22 units and add 678, 21600,
155700 and 1823000 for meeting levels 3, 2, 1 and 0 respectively.
These cumulative amounts bound $10^6 M\cdot2/(w-1)$ in every
range. Substitute the count limits and $J\le97$.

| $P$ below | $M\Lambda$ above | $b$ | Forced next upper limit on $P$ |
|---:|---:|---:|---:|
| 12587715785705330118969 | 0.21 | 0 | 325919355854421968365 |
| 325919355854421968365 | 8 | 3 | 123139092617126647266 |
| 123139092617126647266 | 23 | 9 | 7354673373747273033 |
| 7354673373747273033 | 358 | | impossible |

In each of the first three rows the payment limit contradicts
the second column. Some level therefore has enough small values
to force the next upper limit. At the last row even the payment
for 97 values at $M$ is insufficient. The sharp constant allows
us to skip the older comparison at $M\Lambda>63$.

## Pricing a sixteen-row calculation

The [longer table](../../lean/Collatz/LongPlan.lean) starts at
71500. We save 750 units by using $45\cdot2^{69}$ for the first
threshold directly, instead of rounding up to $19\cdot2^{71}$.
The first five starting budgets cover the five thresholds
because $2^{1755}45^{1000}\le27^{1000}2^{2500}$. The last one
uses $2^{90}<45\cdot2^{85}$.

For $k=317/200$ the 24 entries satisfy
$
       B_i+2000 \le 1970 k^i+100000\,[i<16].
$
Only rows 0 through 15 need tree checks. The last eight entries
allow for a window crossing row 16. Use the [early stop](LOCAL.md#how-the-allowance-stays-small)
with cap eight. Its additive term is at most $100k^8<10^7$.
Thus $D=1.97$ works and $1.97k^{97}<4.99\cdot 10^{19}$.
[Lean checks the implication](../../lean-mathlib/CollatzAnalysis/LongPeriods.lean)
using exact rational comparisons.

In row $i$ a root is needed for every integer $r$ from
$1+\lfloor(B_{i+1}-B_i-1170)/585\rfloor$ to
$\lfloor B_i/1000\rfloor$ inclusive. The 16 rows need 1,239
roots in all, with at most 83 bits of free cofactor. The
[kernel checks](../../lean/long_plan_verification.txt) include
the last four roots in each row. The [Mathlib proof](../../lean-mathlib/long_periods_verification.txt)
takes the other 1,175 as `Windows.Long.Remaining`.

## Reproducing the check for 98 [NoLean]

The [direct](check_windows.cpp) and [inverse](check_inverse.cpp)
programs agree byte for byte on the [16 row summaries](windows98.txt).
They share the input table. The direct algorithm follows the value
and its increment as successive low bits of the odd cofactor become
known. The inverse algorithm instead specifies parity choices and
computes what they require of the cofactor using powers of $3^{-1}$
modulo $2^{128}$. See the [two recursions](PERIOD.md#reproduction-and-limits).

| Bound on $J$ | Rows | Roots | Nodes per program | Most visits in a window | Greatest depth | Most cofactor bits |
|---:|---:|---:|---:|---:|---:|---:|
| [23](LOCAL.md) | 14 | 385 | 2,164,894 | 6 | 58 | 30 |
| [96](PERIOD.md) | 12 | 858 | 282,857,881,702 | 6 | 120 | 72 |
| **98** | **16** | **1,239** | **1,398,234,645,602** | **7** | **127** | **83** |

The deepest branch stopped with one bit to spare. No branch
exhausted the 128-bit precision or needed more than eight visits.
The first row alone accounted for 445,354,157,039 nodes. A root
represents a family of possible starts. The node count is neither
a count of starting integers nor a verified interval.

From this directory, run `python3 check_tables.py` for a quick
check of the Lean and C++ budgets, tail recurrence, inequalities,
root ranges and saved totals. It does **not** replay the trees.
For a full run on a system with GNU C++ and OpenMP, use

```sh
set -eu
out=$(mktemp -d)
for name in check_windows check_inverse; do
    g++ -std=c++17 -O3 -fopenmp -DVISITS=98 "$name.cpp" -o "$out/$name"
    OMP_NUM_THREADS=3 "$out/$name" > "$out/$name.txt"
    python3 check_tables.py --compare 98 "$out/$name.txt"
done
```

Omit `-fopenmp` for a single thread. The two runs took about
64 and 56 minutes respectively here. For a small test, change
both occurrences of 98 to 23. In the original direct run for
98 the table was inline and the depth guard counted and reported
any exhausted branches, allowing the run to finish for diagnosis.
There were none. The distributed version aborts immediately in
that case, as did the independent inverse program. No unsuccessful
branch is accepted on reaching the depth limit.

This leaves two inputs outside Lean for the result about all
cycles. The interval verifies that the minimum is large, and the
external computation supplies the unproved tree tests. The
[Lean theorem](../../lean-mathlib/CollatzAnalysis/LongPeriods.lean)
connects exactly those inputs to the bound. Agreement of the row
summaries provides an independent cross-check. A kernel proof of
all 1,239 trees remains open.

## Relation to prior work and replay

The transfer of the growth argument to visits builds on
[Monks et al.](https://arxiv.org/abs/1204.3904) for the hitting
class and the cycle method of
[Hercher](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)
([corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)).
The use of constraints across climbs is related to the work of
[Alick and Marshall](../related-work-notes-2026-12-12/10-formalizations.md#two-other-projects-that-inform-the-period-bound).
Their minima are a different count. Our new step here is a
single ordered list which pays for both the correction and the
growth, with the sharper local bound and a formal transfer to
the evaluators. No comparison of the numerical records for
different counts is intended.

See [core check instructions](../../lean/README.md#bounds-for-the-evaluators)
and [Mathlib check instructions](../../lean-mathlib/README.md#how-many-visits).
The [core](../../lean/trace_verification.txt) and [Mathlib](../../lean-mathlib/visit_price_verification.txt)
axiom reports use no native decision procedure.
