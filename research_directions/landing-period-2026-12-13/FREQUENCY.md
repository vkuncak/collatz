# Counting the small values of a cycle by shifting the cut

[Guide](../../guide/short_values.md) · [Report](../../research_report/short_values.md) ·
[Original count interval](COUNTS.md) · [Axiom list](../../lean-mathlib/grid_verification.txt)

## A distribution bound

Suppose a closed path of the shortcut map $T$ has $dp$ steps and
$dq$ odd inputs, where $\gcd(p,q)=1$ and $p,q,d>0$. Omit the repeated
endpoint. The counts need not be those of a least period. Put
$$
  L=\log 2,\qquad \lambda=pL-q\log3>1/D,\qquad D>0 .
$$
All logarithms in the proof are natural. Write $m$ for the minimum,
and let $V(H)$ be the set of **different odd values** on the path
strictly below the positive integer $H$.

For every integer $k\ge1$ with $H\le2^k m$,
$$
 \boxed{\quad (2^k-1)|V(H)| \ \ge\
          \frac{3H}{D+d} - \frac{q}{2\log2} - \frac12 .\quad}
$$
[`Grid.distribution`](../../lean-mathlib/CollatzAnalysis/GridScale.lean)
proves the bound for occurrences with an extra factor $d$ on the right.
[`Grid.card_values`](../../lean-mathlib/CollatzAnalysis/GridValues.lean)
removes the multiplicity. The version for exact rational comparisons
is `Grid.different`.

There is a more flexible statement. Choose any $b(y)\ge0$ integral
such that $2^{b(y)}y\ge H$ on the cycle. Replace the left side by
$$
         \frac1d\sum_{t:\ y_t\ \mathrm{odd}}(2^{b(y_t)}-1).
$$
The sum includes multiplicities. This is [`Grid.billed`](../../lean-mathlib/CollatzAnalysis/GridScale.lean).
The choice $b(y)=k$ below the threshold and zero elsewhere gives
the first display after controlling repetitions. Choosing the
least valid shift separately at each input gives a constraint
across several thresholds at once.

## The balanced word

[Halbeisen and Hungerbühler (1997), Lemmas 4 and 5](https://doi.org/10.4064/aa-78-3-227-239)
identify the largest possible minimum over rational cycles with
given counts. Their optimizing binary word has ones at positions
$\lfloor pj/q\rfloor$, with $j$ starting at zero.
Our [earlier note](../related-work-notes-2026-12-12/02-christoffel.md)
gives the full comparison and the attainment argument. The
[core proof here](../../lean/Collatz/GridCut.lean) gives the upper
bound directly on integer paths.

Let $j_t$ be the number of odd inputs strictly before time $t$.
Cut the cyclic word where $qt-pj_t$ is largest and renumber
from that cut. Every prefix now satisfies $qt\le pj_t$.
With $y_0$ the value at the cut, the closing equation is
$$
          3(e^{d\lambda}-1)y_0
             = \sum_{t:\ y_t\ \mathrm{odd}} 2^t/3^{j_t}.
$$
Indeed $2^t y_t/3^{j_t}$ increases by $2^t/3^{j_t+1}$ at an
odd input and stays fixed at an even input.

Set $R=e^\lambda$ and $A_j=2^{\lfloor pj/q\rfloor}/3^j$.
Each summand is bounded by $A_{j_t}$. For $0\le j<q$,
$$
       A_j = e^{j\lambda/q} 2^{-(pj\bmod q)/q}
             \le R\,2^{-(pj\bmod q)/q}.
$$
The residues are a permutation. For $z=2^{-1/q}$, the sum of
$1,z,\ldots,z^{q-1}$ is $1/(2(1-z))$ since $z^q=1/2$.
Using $1+L/q\le e^{L/q}$ gives
$$
          \sum_{j<q}A_j\le R S,\qquad
          S=\frac{q+L}{2L}.
$$
The second block costs exactly $R$ times the first since
$A_{j+q}=R A_j$. Thus the geometric sum for $d$ blocks cancels
against the same factor in $R^d-1$. It follows that
$$
       3(R-1)m\le RS,\qquad 6mL\le (D+1)(q+L).
$$
The [Lean proof](../../lean-mathlib/CollatzAnalysis/GridSum.lean)
needs no enumeration of these large words.

## Shifting the cut

For the weighted assertion, maximize the periodic quantity
$$
                   qt-pj_t-q\,b(y_t)
$$
and cut there. The inequality for a prefix becomes
$$
    t+b(y_0) \le \lfloor p j_t/q\rfloor+b(y_t).
$$
This is the key change. It allows different amounts of shift
at the two ends of a prefix. The parity sequence and the path
are unchanged. Multiply the closing equation by $2^{b(y_0)}$.
Its left side is at least $3(R^d-1)H$. Each term on the right
is at most $A_{j_t}2^{b(y_t)}$.

Each $A_j$ for $0\le j<dq$ is at most $R^d$ and their sum is
at most $dR^d S$. Calling the sum of the extra weights on the
odd inputs $W$, we have
$$
  3(R^d-1)H \le R^d(dS+W).
$$
Now $R^d>1+d/D$ implies $1-R^{-d}>d/(D+d)$, as required.
See [`LiftCut.rotate` and `position`](../../lean/Collatz/LiftCut.lean),
[`Grid.segment` and `charge`](../../lean-mathlib/CollatzAnalysis/LiftEstimate.lean)
and [`Grid.block_count`](../../lean-mathlib/CollatzAnalysis/GridScale.lean).

To count different values, suppose two occurrences are $r>0$
steps apart. Starting there, both $r$ and $dp$ are periods.
Counting odd steps over $rdp$ inputs gives $dp\,j_r=r\,dq$,
hence $p\mid r$. A value occurs at most once in each of the
$d$ blocks of length $p$. Lean injects the selected positions
into pairs consisting of a block number and a value.

## Consequences at the first ratio

For $(p,q)=(114208327604,72057431991)$ take $D=181458890200$.
The bound on the minimum gives
$$
         m<3143983945393218516874<1.332\cdot2^{71}.
$$
This applies to every multiple of the pair, improving the
earlier $1.621$ factor for the first and third rows in
[the count list](COUNTS.md). See [`Grid.First.cap`](../../lean-mathlib/CollatzAnalysis/GridCase.lean).

For $d=1$ and $m\ge M=2^{71}$ the [first three thresholds](../../lean-mathlib/CollatzAnalysis/GridHits.lean)
give the following counts.

| $H$ | At least this many different odd inputs below $H$ |
|---:|---:|
| $\lfloor4M/3\rfloor$ | 70,435,401 |
| $3M/2$ | 6,576,546,065 |
| $2M$ | 26,094,878,059 |

Every input $y<3M/2$ has even predecessor, since a rise from
$M$ or more goes above $3M/2$. Also $y$ must be odd to avoid a
drop below $M$. So the first two rows count local minima. In
the first row $3y+1<4M$ forces $y=3\bmod4$, since otherwise
two steps reach $(3y+1)/4<M$. With convergence below $M$, a
value $y=2\bmod3$ is impossible because $(2y-1)/3<M$ would
enter this cycle. Cycle values are units modulo 3. Thus the
first row consists of inputs equal to 7 modulo 12 under this
additional premise. See [`LiftCut.seven`](../../lean/Collatz/LiftCut.lean).

## Three bounds for every short cycle

Retain $m\ge M$. Suppose the length is below 332,185,122,221
**or** the odd count is below 209,585,477,303. The three pairs
in [`CyclePair.counts`](../../lean-mathlib/CollatzAnalysis/CyclePair.lean)
have the following parameters.

| $p$ | $q$ | $d$ | $D$ |
|---:|---:|---:|---:|
| 114208327604 | 72057431991 | 1 | 181458890200 |
| 114208327604 | 72057431991 | 2 | 181458890200 |
| 217976794617 | 137528045312 | 1 | 1112774251000 |

[`Grid.logGap`](../../lean-mathlib/CollatzAnalysis/GridCase.lean)
checks $1/D<\lambda$ using the [logarithm enclosure](../../lean-mathlib/CollatzAnalysis/Gelfond/README.md).
Set $H=2^k M$ and use $6931471803/10^{10}<\log2$. Rounding
up the resulting lower bound and taking the weakest of the
three cases gives [`Grid.profile`](../../lean-mathlib/CollatzAnalysis/ShortValues.lean).

| $k$ | $H$ | Minimum size of $V(H)$ |
|---:|---:|---:|
| 4 | $2^{75}$ | 176,343,254 |
| 5 | $2^{76}$ | 3,370,832,650 |
| 6 | $2^{77}$ | 4,892,018,076 |

The last count pair is decisive in all three comparisons. For
example at $k=4$ the other two cases each force more than 38
billion different values. The bare log-product bound at this
last ratio would require only $m<q/(3\lambda)$, about $21.6 M$.
It does not even put one value below $16M$.

## What verification would suffice?

Assume convergence below $M$. If all odd inputs from $M$ to
$2^{75}-1$ outside a set of at most 176,343,253 values reach 1,
both bounds $P\ge332185122221$ and $O\ge209585477303$ follow.
Each member of $V(2^{75})$ would have to be an exception. See
[`Grid.sparse75`](../../lean-mathlib/CollatzAnalysis/ShortValues.lean).
The other rows give analogous implications. The missing
verification is substantial. At the first threshold, the
allowed exceptions cover less than $10^{-14}$ of the odd
inputs in the extra interval.

[Bařina](https://doi.org/10.1007/s11227-025-07337-0) provides the
published coverage below $M$.
[Hercher, Corollary 29](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=20)
already excludes the single first pair with his own numerical
hypothesis. See also his [corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).
That comparison explains why the conclusion for the second
ratio is important. The proof of the count profile uses neither
external computation. These results make no claim of a new
unrestricted period record or an extended interval of convergence.

**Open question** Can a choice of shifts using the order of the
small values force a contradiction at the second ratio without
an enlarged verification? The estimate on $W$ keeps the cost
of each extra term but forgets its position in the permutation.

## A separate weight for each band

The proof of the multiplicity bound works with any nonnegative
integer weight on the inputs. In particular [`Grid.value_mass`](../../lean-mathlib/CollatzAnalysis/GridWeight.lean)
gives
$$
 \sum_{y\in V(H)}(2^{b(y)}-1) \ \ge\
        \frac{3H}{D+d}-\frac{q}{2\log2}-\frac12
$$
when the shifts vanish at and above $H$ and lift every smaller
value to at least $H$. Each distinct value appears only once
in this sum.

Take $H=2^{75}$ and use the least number of doublings at each
value. For each of the three pairs, the right side is larger
than 2,645,148,804. With $n_i$ counting the different odd
inputs in $[2^i,2^{i+1})$, the conclusion is
$$
             15 n_{71}+7 n_{72}+3 n_{73}+n_{74}
             \ge 2645148805 .
$$
Indeed $2^4-1=15$, $2^3-1=7$, $2^2-1=3$ and $2^1-1=1$.
Equivalently $8|V(2^{72})|+4|V(2^{73})|+2|V(2^{74})|+
|V(2^{75})|$ has this lower bound. The coefficients express
how much extra the shifted numerator could receive. These are
necessary conditions on a cycle, with no assumption about
which values occur in which band.

This proves a stronger coverage criterion. The exceptional set
can contain any mixture of the four bands with total weight
at most 2,645,148,804. For example if all exceptions are in
the highest band, each costs just one. If only the number of
exceptions is known, charging 15 to each recovers the first
criterion. See [`Grid.weighted` and `Grid.of_sparse`](../../lean-mathlib/CollatzAnalysis/GridWeight.lean)
and the [axiom report](../../lean-mathlib/weight_verification.txt).
The [ordinary period implication](LENGTH.md#why-adding-the-two-counts-is-valid)
follows by counting forced halvings.

## Reproduction

See the [core instructions](../../lean/README.md#counting-small-cycle-values)
and [Mathlib instructions](../../lean-mathlib/README.md#counting-small-cycle-values).
The two core modules and eight Mathlib modules use standard
Lean axioms. The finite comparisons use kernel reduction.
There is no additional native or external computational premise
in the distribution bound or the three numerical counts.
