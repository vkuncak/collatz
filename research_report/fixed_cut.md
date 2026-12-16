# Two orders of limits in the backwards language

[Chapter 81](../lean/book/Chapter81.html) compares the finite
[deadline graphs](backward_languages.md) with their
[union](regular_limit.md). The two parameters are the number
of available high bits and the time allowed to reach 1.

For fixed $d$ low bits consider the finite Boolean table
$$
 A_{n,d,k}(x,q)=[x+2^d q\text{ visits }1\text{ by }n],
 \qquad 0\le x<2^d,\quad 0\le q<2^k .
$$
Write $W(n,d,k)$ for its number of different rows. This counts the
states needed exactly at the cut after the low bits. When counting
rows we can increase $k$ to infinity. A finite set of pairs of
different rows needs just finitely many distinguishing columns.
There is no implied monotonicity in $n$.

## First let the deadline grow

Every entry of each fixed table stabilizes. So do its rows.
For each $d$ choose one distinguishing high part for each pair of
different limiting rows. A single $K$ places all those witnesses
in range. For every $k\ge K$ the limiting partition on the table
then equals the partition on all possible high values. The deadline
needed for this can depend on $k$ (`Basin.stable_rows`).

Write $W_\infty(d)=\lim_{k\to\infty}\lim_{n\to\infty}W(n,d,k)$.
Each infinite row for $d$ also occurs at depth $d+1$. Double
the low value, since doubling a positive start leaves eventual
membership unchanged. If consecutive depths have equal widths,
the rows are closed under both bit transitions. They include the
initial row. By [regularity](regular_limit.md) this would imply
Collatz. Starting at width one, **any counterexample forces
$W_\infty(d)\ge d+1$ at every depth** (`Basin.growth`).

Here is a criterion with just finite tables. Fix *any single*
$d\ge2$. Then
$$
 \boxed{\quad\text{Collatz}\quad\Longleftrightarrow\quad
    \forall M\ \exists n,k\ge M:\ W(n,d,k)\le d.\quad}
$$
If Collatz holds, take $k=M$ and wait until all positive cells
are accepted. There are just two rows. If it fails, fix finitely
many columns distinguishing $d+1$ limiting rows. Their distinctions
survive for all later dates and at all higher precisions
(`Basin.persistent`, `Basin.thin_tables`). The freedom to choose
$d$ large allows many more distinctions than the two forced
by a positive answer.

## First let the high bits range freely

There is an unconditional answer in this order. Write
$C(d)$ for the number of distinct pairs
$$
  (h,c)=(\#\text{ odd steps in the first }d,\ T^d(x)),\quad x<2^d.
$$
For $n=d+t$ and $t\ge5(d+4+2\cdot3^d)$, either of the two tests
(at 1 at time $n$, or a visit by $n$) distinguishes **exactly**
the different pairs. High values $q<2^t$ already suffice. Thus
$$
 \lim_{n\to\infty}\lim_{k\to\infty} W(n,d,k)=C(d).
$$
If Collatz holds the other order gives just two at every $d\ge1$.
At four low bits the two answers would be 12 and 2. This is why
the size of a graph at a late deadline need not reflect the size
of the machine for the union.

The upper bound follows from $T^d(x+2^d q)=c+3^h q$. With at
least one step left, a visit before the cut can be detected by
a visit from the cut onward thanks to the two-cycle. For the
reverse direction set $R=d+4+2\cdot3^d$. Given $(h,c)$ choose
$a\in\{1,5\}$ so that $2^t a\equiv c\bmod3$ when $h>0$.
Both choices reach 1 at all even dates from 4 on. Find
$s\in[t-R,t-R+2\cdot3^d)$ with $2^s a\equiv c\bmod3^h$
by rotating modulo $3^{d+1}$. Use target residue 1 instead
when $h=0$. Then $r=t-s$ is even, $r\ge d+4$ and $s\ge4r$.
Use the high value given by $3^h q+c=2^s a$.

For a competing column $(j,b)$ with $j\ge h$ this value gives
$$
      2^s(3^{j-h}a)+b-3^{j-h}c.
$$
The displacement has magnitude below $3^r$. The
[isolation theorem](backward_states.md) rules out even a visit
by the deadline unless $b=3^{j-h}c$. With $j>h$ that is impossible
as $b$ must be prime to three. Thus only the original column can
succeed among columns with at least its slope
(`Basin.distinguish`, `Basin.full_cut`).

One such success per column gives a fooling set. The exact minimum
rectangle cover number at this cut is also $C(d)$, applicable
to guessing machines reading either way (`Basin.profiles_bound`,
`Basin.exactCover`, `Basin.withinCover`). This statement concerns
the cut. It does not count all states of an automaton over all
word lengths.

## Two rows come together and part again

At depth four compare 9 and 15. Only 15 has reached 1 at step 12.
At deadline 13 both rows accept exactly $q=0$. At deadline 14 only
$9+16\cdot12=201$ succeeds on $q=12$. The other start is 207.
The kernel checks all three statements, including the quantifier
over arbitrary high parts at date 13 (`Basin.meet_once`).
It also checks $C(0),\ldots,C(8)=1,2,4,7,12,21,38,69,127$.

## How soon does the partition settle? [NoLean]

[Program](../research_directions/binary-transducers-2026-12-16/fixed_cut.py)
and [commands](../research_directions/binary-transducers-2026-12-16/README.md).
These are **observations through 64**. “First” is the earliest
tested $n>d$ attaining all columns. “Last miss” is the last
tested date with fewer columns. Neither determines what happens
after the experiment.

| $d$ | $C(d)$ | First exact | Last miss | First cumulative | Last miss |
|---:|---:|---:|---:|---:|---:|
| 4 | 12 | 13 | 14 | 12 | 13 |
| 8 | 127 | 35 | 36 | 33 | 32 |
| 10 | 438 | 46 | 45 | 46 | 45 |
| 12 | 1535 | 56 | 55 | 54 | 53 |
| 13 | 2883 | 62 | 61 | 59 | 58 |
| 14 | 5425 | — | 64 | 64 | 63 |

The cumulative widths at four low bits are as follows.

| $n$ | 1 high bit | 2 high bits | 4 high bits | All high bits |
|---:|---:|---:|---:|---:|
| 12 | 4 | 7 | 12 | 12 |
| 13 | 3 | 6 | 11 | 11 |
| 14 | 3 | 6 | 12 | 12 |
| 16 | 3 | 5 | 12 | 12 |
| 64 | 3 | 6 | 12 | 12 |

The program independently computes the first visit for each of
the 4095 positive starts below $2^{12}$. At $k=1,2,4,8$ all
positive cells are accepted from dates 70, 71, 81, 150 respectively.

**Open question.** How long does the full partition take as a
function of $d$? In particular, how quickly do the unit ancestors
of 1 cover all the unit classes modulo $3^d$? The proof above
uses only two small ancestors and many possible rotations.
