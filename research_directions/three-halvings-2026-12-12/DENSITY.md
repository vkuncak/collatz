# Counting binary classes after three halvings

Put $T(v)=v/2$ on even inputs and $(3v+1)/2$ on odd inputs. Suppose $x$
is the least nonconverging member of $S=20+27\mathbb N$ and $v_2(x)=3$.
Thus $x=344+432h$ for an integer $h\ge0$. The
[three-halving split](../adjacent-runs-2026-12-12/THREE.md)
leaves a fraction $9/512$ of these starts. We refine the split by
testing **every step** from the first landing onward for a possible
smaller source in $S$.

**Theorem.** Let $n\ge14$ and $M=\max(2^{20},64n)$. For $x\ge M$
the first $n$ parities of $x$ must belong to a computable list of
$C_n+4$ words, each giving one class of $h$ modulo $2^{n-4}$.
There are four unfinished words. Imposing the complete split on
their lifts gives relative natural density exactly
$(C_n+2)/2^{n-4}$ for the combined necessary conditions.
These are counts for this particular test. We have no lower bound
on the number of actual failures.

| Total steps $n$ from $x$ | Completed words $C_n$ | Fraction including the split on unfinished words |
|---:|---:|---:|
| 14 | 16 | $9/512$ |
| 20 | 693 | $0.010605$ |
| 32 | 896677 | $0.0033404$ |
| 64 | 489586780616273 | $0.00042465$ |
| 128 | 379597656512431423861869836841021 | $1.78486\cdot10^{-5}$ |
| 256 | 575476892274754460813406247171078025411725306932713853241088995840095 | $7.95186\cdot10^{-8}$ |

Fractions after the first row are rounded. Even keeping all four
unfinished words at $n=256$ leaves less than $1/221000$ times
the original fraction. The [checker](check_density.py) verifies
convergence directly for all the starts below $2^{20}$. This
removes the size qualification through $n=16384$.

For $\kappa=\log_2 3$ let $\theta=H_2(1/\kappa)=0.949955527\ldots$,
where $H_2$ is binary entropy. Then

$$
 C_n=\Theta\left(\frac{2^{\theta n}}{n^{3/2}}\right).
$$

The same order holds with $n$ replaced by the number of **extra**
bits after landing when we fix either row and any admissible run
length $r$. Constants in that version can depend on $r$.

## Lower bounds on every future value

Each future value $v$ of $x$ is positive, prime to 3 and nonconverging.
By the [merger bound](../adjacent-runs-2026-12-12/BOUND.md) it
shares a future with some $y\in S$ with $3y\le128v+28$. Thus
$3x\le128v+28$, giving $v\ge28$ for $x\ge1204$ and then $x\le43v$.

Improve this according to $a=v\bmod 3^7$. Consider inverse words
in $E(v)=2v$ and $O(v)=(2v-1)/3$, requiring every step to be integral,
and the last value to lie in $S$. Use at most four letters $O$.
Each such word of length $d$ with $q$ letters $O$ has slope
$2^d/3^q$ and nonpositive offset. Put

$$
 D(a)=\min\big(\{43\}\cup\{2^d/3^q:\text{such a word exists}\}\big).
$$

Include the empty word. We can stop at $d=11$, since $2^{12}/3^4>43$.
All divisibilities and the final residue are determined by $a$,
as each $O$ uses one ternary digit. Every legal inverse from a
positive start stays positive. Every terminal value in $S$ is at
least $x$ by minimality. Hence

$$
 (2/3)^4\le D(a)\le43,\qquad x\le D(a)v.
$$

The checker groups words by their initial run of doublings, followed
either by a stop or by one $O$ and a shorter search at one lower
ternary precision. It can skip multiples of 3 because every forward
image of a unit is a unit. Testing 0 through 17 doublings covers all
possible improvements to the cap. The computed entries are $81D(a)$,
all integers.

Write $v_i=T^i x$ and let $j_i$ count odd inputs before step $i$
with steps indexed from zero. At an odd input $v$ the multiplicative
correction to $3/2$ is $1+1/(3v)\le1+15/M$. For $i\le n$ the product
of all corrections is at most $(1-15i/M)^{-1}$ by the binomial
expansion and a geometric series. This applies even if values repeat.
Our necessary test at $i$ is therefore

$$
 \boxed{\quad M3^{j_i}D(v_i\bmod 3^7)\ \ge\ 2^i(M-15i).\quad} \tag{1}
$$

A failed inequality certifies a smaller source under the preceding
bounds. Equivalently, one can apply the test without assuming a
counterexample. If every value up to time $i$ has had no common
future with any member of $S$ below $x$, the same bounds hold.
Consequently failure implies existence of such a merger.

## Exact recurrence

In the two rows of the split the word up to the first landing $z$ is

| Row | Parities from $x$ | $r$ | Landing time $i$ | Odd count $j_i$ |
|---|---|---:|---:|---:|
| A | $000\,1^r01$ | $\ge6$ | $r+5$ | $i-4$ |
| B | $00010\,1^r01$ | $\ge7$ | $r+7$ | $i-5$ |

The last bit 1 enforces the exit condition of the split. In both
rows $z=(3^{r+1}w-1)/4$ for an odd $w$. Thus $z$ always has the
same residue $a_*=-1/4\bmod 3^7=1640$. This common precision lets
us aggregate **all** run lengths.

Keep multiplicities indexed by $(j,a)$ at time $i$. Start empty.
At each new time first extend the previous table by both bits
$b\in\{0,1\}$, sending each count to

$$
 (j+b,\ (3^b a+b)/2\bmod 3^7).
$$

Then add one word at $(i-4,a_*)$ for $i\ge11$, and one at
$(i-5,a_*)$ for $i\ge14$. Discard entries failing (1).
Use the final horizon's $M$ throughout. The sum of the counts at
time $n$ is $C_n$. To count just one row and exact $r$, insert only
its one initial word. For example at the two shortest runs the
only excluded four-bit continuations from $z$ are $0000$ and $1100$.
Some exact counts out of $2^t$ continuations are

| Row | $r$ | $t=4$ | $t=32$ | $t=64$ |
|---|---:|---:|---:|---:|
| A | 6 | 14 | 190364814 | 115700285794128666 |
| B | 7 | 14 | 219805536 | 137147562714669654 |

To see why the multiplicities count classes, each length-$n$ word
fixes one residue modulo $2^n$. Inductively, changing a lift by
$2^i$ preserves its first $i$ bits and changes its value at time $i$
by $3^{j_i}$, flipping the next parity. Here $0001$ is fixed and
$432/16=27$ is odd, proving the assertion for $h$. In particular
every continuation occurs in one residue class of the parameter
along its row.

For an unfinished split in either row, the long run continues to
the end of the word or ends just before one final 0. Both possibilities
can be completed. In the second case exactly half the lifts give
the required next bit 1. In the first case sum over the position
of the next 0. Again exactly half have the subsequent bit 1,
and the density of the unexamined tail tends to zero geometrically.
The two rows are disjoint, giving four unfinished classes and two
class units of density. Equivalently the exact-$r$ rows have weights
$2^{-r-1}$ in A and $2^{-r-3}$ in B among all $h$. The test checks
no steps beyond time $n$.

## Sharp order of the word count

On each completed word the score $\kappa j_i-i$ at all tested times
is at least $\log_2((1-15/64)/43)>-6$. Before landing the displayed
row words also have score above $-6$ at every prefix. By the
[ballot estimate](../sparse-formalization-2026-12-12/BALLOT.md#counting-every-prefix)
this bounds the count above by $O(2^{\theta n}/n^{3/2})$. Fixing a
row and $r$ only shifts $n$ by a constant relative to the extra
bit count.

For the reverse bound take any such fixed row. Its multiplier
$3^{j_i}/2^i$ at the landing exceeds one, by checking the smallest
$r$ in each row. Append four ones. Along these steps the table
$81D(a)$ takes the successive values $81,54,36,24,16$, starting at
$a_*$. Thus (1) holds through all four. From then on any word with
nonnegative score on each of its own prefixes passes, since
$D\ge(2/3)^4$ everywhere.

For a remaining length $s\ge1$ take all words with
$\lceil s/\kappa\rceil$ ones. Each has positive total score. A cyclic
rotation after a minimum of its partial sums has nonnegative prefix
scores. Each rotated word has at most $s$ preimages. Stirling's
formula gives at least
$\binom{s}{\lceil s/\kappa\rceil}/s=\Omega(2^{\theta s}/s^{3/2})$
admissible words. This proves the stated lower bounds for the test.

One may take $n=\lfloor\log_2 x\rfloor$ for $x\ge2^{20}$.
The resulting candidates in any $H$ consecutive $h$ have count
$O(H^\theta/\log^{3/2}(2H))$. Indeed longer tests imply all shorter
ones down to 14, since their $M$ is no smaller. Use depth
$\lfloor\log_2 H\rfloor$ on points of at least this depth, with
bounded multiplicity per residue class. Smaller depths each cost
at most a bounded multiple of their own count by the size restriction
on $x$. Sum geometrically and absorb bounded $H$ in the constant.
This estimates the size of a necessary set for the **least** failure.
It does not exclude a single exceptional trajectory surviving the tests.

Run the following from this directory to check the finite counts,
the four-bit exclusions and the small starts. The script also
independently traverses every binary class at $n=20$.

```sh
python3 -B check_density.py
```
