# The smallest source of every first landing

Let $S=27\mathbb N_0+20$, let $L$ stop at 1 or the first positive
return to $S$ under the shortcut $T$, and write $F(k)=\lfloor
L(27k+20)/27\rfloor$. Define
$$
 M(y)=\min\{x\in S:L(x)=y\},\qquad y=27f+20.
$$
The minimum is over **all** first-return paths, of unrestricted
duration. For $f>0$, $\min F^{-1}(f)=(M(y)-20)/27$. At index
zero the terminal state matters. The least index mapping to zero
is zero, whereas $M(20)=74$.

## A 48-rule inverse

Write $4f+3=3^d w$ with $3\nmid w$, and put $P=2^d w$.
Use the **first** matching row $(U,b,j,r)$ of [the table](rules.tsv),
testing $P\equiv r\bmod 3^j$. Write
$T_U(x)=(a x+c)/q$ for the affine expression prescribed by $U$,
where $a=3^{\#1(U)}$, $q=2^{|U|}$. Starting at $(1,0,1)$,
append 0 by doubling $q$, or append 1 by replacing the triple
by $(3a,3c+q,2q)$. Then
$$
 \boxed{\displaystyle M(y)=\frac{q(3^{3-b}P-1)-c}{a}},
 \qquad
 \boxed{\text{parity word }U\,1^d\,0\,b}.
$$

Consequently the path from the least predecessor has **at most
11 even inputs**, and length **at most $d+22$**. Both are sharp.
Only the single run $1^d$ has unbounded length in these formulas.
The rule can be selected from $P\bmod 3^{11}$. Ten ternary
digits do not suffice even with $d=1$ known.

| Target index $f$ | $P$ | Smallest index | First-return word |
|---:|---:|---:|---|
| 6 | 8 | 1 | `111101` |
| 87 | 104 | 30 | `01111101` |
| 48438 | 129170 | 764586 | `01010101010101011001101` |
| 225585 | 601562 | 3802464 | `001001001101` |

The third row attains both bounds, and the last two $P$ values
differ by $8\cdot3^{10}$. The second row settles the minimum in
the earlier example $F(30)=F(4435)=87$. Run
`python3 -B least.py 0 6 87 48438 225585`. The [implementation](least.py)
uses the same table for every $d$, including zero.

## Why the formula gives a first return

On each matching class $P=r+3^j n$, substitution gives a
positive section source $x=x_0+s n$ with $27\mid s$. Its prefix
$U$ reaches $u=3^{3-b}P-1$ with no intermediate stop. This is
a finite affine check on the two coefficients at each step.
For example the first row has $P\equiv8\bmod9$, $x=6P-1$,
$U=1$ and $u=9P-1$. After $d$ more odd steps the value plus one
is $3^{3-b+d}w=(4y+1)/3^b$. The next two inputs have parities
$0,b$ and reach $y$. Throughout the run the values are 8 modulo
9, then 4 modulo 9 after the halving. No earlier stop is possible.
This part works for **any** matching row. In fact rows with
$|U|\le9$ already cover every unit modulo 81, so some predecessor
always takes at most $d+11$ steps. The least one can take longer.

## Why there is no smaller first predecessor

The [exact checker](check_minimum.py) uses two finite arguments.
The first bounds the part before residue 26 even on an arbitrarily
long return. The second removes the remaining odd run symbolically.
There is no maximum search time assumed for actual returns.

### 1. A finite tree of comparisons

Follow binary input words from $S$. At each node the word alone
fixes the current residue modulo 27. Stop at a return to 20.
Before that, try to replace the prefix by a strictly smaller
section source which reaches its endpoint without an intervening
section visit. If that succeeds, append the same suffix to reach
the same first landing. Otherwise stop at the first 26 and branch
on both parities everywhere else. The start 20 itself lands at 1,
so every source under consideration is at least 47.

Here is how a comparison is found and verified. For a prefix of
length $t$ with $h$ odds, its endpoint $z$ is known modulo
$27\cdot3^h$. Search backwards by $v\mapsto2v$ or, at $2\bmod3$,
$v\mapsto(2v-1)/3$. Skip multiples of 3, which cannot lead back
to $S$. Stop at the first section hit on the reverse path.
At most 17 successive doublings are needed to reach $S$ from a
unit. Each odd inversion consumes one ternary digit. The search
uses at most $h$ odd inversions and prefers smaller affine slopes.
Only the resulting witnesses matter for the proof.

A prefix with affine triple $(a,c,q)$ occurs at one progression
of sources $x=x_0+27q n$ in $S$, taking $x_0\ge47$ least.
Indeed $a x+c\equiv0\bmod q$ is necessary and sufficient for
the prefix. A failed parity produces an odd numerator at the
first failed division, which subsequent steps cannot repair.
The checker replays the competing reverse word at $x_0$,
including every guard and the absence of intermediate section
visits. With $a'=3^{h'}$, $q'=2^{t'}$ for the rival, each
increment of $n$ increases its start by $27a q'/a'$. Every
intermediate increment is likewise an integer multiple of 27
because $h'\le h$. Thus all reverse guards persist. The checks
$x'_0<x_0$ and $a q'\le a' q$ give strict improvement throughout.
An early 1 would prevent reaching the target section point.

The resulting binary tree has 206 cut leaves, 65 direct returns
and 68 entries to 26. These exhaust both branches at every split,
with maximum leaf depth 25. The depth is checked during traversal.
A cut at a section endpoint using the empty reverse word would
be invalid for a minimum over positive return times. The procedure
stops **before** trying that comparison.

### 2. Comparing the remaining affine functions

For each direct leaf the residue calculation modulo 81 gives
$v_3(4y+1)=3$, so $d=0$. Its source is obtained by inverting
the prefix at $(27P-1)/4$.

At a 26 leaf let the value be $v$ and $v+1=2^\ell m$ with $m$
odd. The next $\ell$ odd steps stay at 26, then the parities
$0,b$ go through 13 back to 20. Therefore
$$
 4y+1=3^{\ell+b}m,\qquad
 v+1=27(P/2^b)(3/2)^{v_3(v+1)-3}.
$$
In 66 of the 68 cases $v_3(v+1)=3$ identically, checked modulo
81. Here $\ell=d-b$, so compare the inverse of the leaf at
$27P/2^b-1$ for $b=0$ and also $b=1$ if $d>0$.

Only `00010000` and $0^{16}$ remain. Respectively
$x=(256v-8)/3$ and $x=65536v$. Both exceed $(512/3)P$
since $v+1\ge27P/2$ and $P\ge2$. Every selected rule gives a
source below that bound.

All comparisons now have the form $x=(A P-D)/H$. The only
possible parameters satisfy $A P\equiv D+20H\bmod 27H$.
For the regular leaves and the rules this reduces to one class
modulo a divisor of $N=3^{11}$. For each of the 118,098 unit
residues the checker takes the first matching rule and compares
it against every compatible line, separately for $d=0$ and
$d>0$. On each progression the selected slope is at most the
other slope and the value is at most the other value at the
least representative $P\ge7$ or $P\ge2$, respectively.
This also covers parameters that do not occur in that case.
Every row wins somewhere. Every unit class occurs, since one
can already prescribe $w\equiv3\bmod4$ at $d=0$ by CRT.
This proves the two boxes and leaves the maximum counts to the
48 short words.

The same table gives $6P-1\le M(y)<171P$. For the lower bound
check slope at least 6 and value at $P=2$ at least 11 on every
line. These estimates give the budget for the
[two-return algorithm](RECONSTRUCT.md).

## Consequences and comparison

A least failing section member $x$, if it exists, must satisfy
$M(L(x))=x\le L(x)$, hence has at most 11 even inputs before
its next visit. The same applies to a minimum over the whole
basin of a nontrivial cycle. A smaller predecessor can be outside
a cycle. The statement does not constrain each edge of that cycle.

Here are the ordinary densities among section indices.

| Condition | Density |
|---|---:|
| Source is the least in its fibre | $3064398595/4586471424$ |
| Also has a strictly increasing first return | $43738909355/130459631616$ |
| Target has a strictly smaller section predecessor | $9334988/43046721$ |

Indeed for a winning line $x=\alpha P-\delta$ with $m$ winning
unit residues modulo $N$, fixing $d$ gives $m$ progressions for
$w$ modulo $4N$ because $3^d w\equiv3\bmod4$. The source-index
density is $27m/(4N\alpha 2^d)$ and the target-index density
is $m/(N3^d)$. The sets are disjoint. Summation is valid since
the omitted source tails have $2^d\mid P$ in finitely many affine
rules and the target tails have $3^d\mid4f+3$. For a rise, compare
$\alpha$ with $27(3/2)^d/4$. Equality of slopes counts as a rise
since $\delta>1/4$ in every row. For smaller target slopes the
checker rules out the finite range where constants could matter.
This gives exactly the previous [134-class count](../index-restrictions-2026-12-12/MINIMUM.md)
from a different computation.

The older [universal formula](../odd-landing-2026-12-12/UNIVERSAL.md)
selects one convenient binary class. The [111 progressions](../odd-landing-2026-12-12/TIGHTER.md)
give a much sparser sufficient set when larger representatives
are allowed. Here we optimize numerical size over the whole
first-return fibre. This also differs from minimizing the
number of divisions at a fixed odd count in
[Frosio Roncalli's comparison](../optimal-prefixes-2026-12-13/RELATED.md).
We use the section of [Monks et al., Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22)
and the inverse search of the [earlier merger table](../sparse-descent-2026-12-12/inverse/README.md).
No literature priority claim is made.

For the Lean coverage and first-return results see
[the inventory](../../lean/README.md#least-first-predecessors).
Minimality, sharpness and densities use the written proof and
`python3 -B check_minimum.py`. The samples at the end are
independent checks of the implementation.
