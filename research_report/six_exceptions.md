# Six missing values after deleting all even starts

[Guide](../guide/six_exceptions.md) · [Chapter 17](../lean/book/Chapter17.html) ·
[Integer theorem](../lean/Collatz/MissingValues.lean) ·
[Cardinality proof](../lean-mathlib/CollatzAnalysis/SixExceptions.lean)

## The six values

**Theorem.** Take $j,t\ge1$. Write down $T^t(x)$ for
$j2^t\le x<(j+1)2^t$. Delete the rows with $x$ even.
**Exactly $\min(t,6)$ distinct heights disappear.**

At $d$ falls put $h=t-d$. There is one missing height for
each $d$ satisfying $1\le d\le t$ and either $d\le4$ or
$h\le1$. There are no others. The height is
$$
 3^h j+
 \begin{cases}
  3^h-1 & d\text{ odd},\\
  (3^h-1)/2 & d\text{ even}.
 \end{cases}
$$
The formula includes $h=0$, giving $j$. The missing
heights have no odd witness anywhere **within the block**
at the same time. An odd start outside the block or
a witness at a different time is a separate question.

**Corollary.** In block $j=1$, keep only heights at least
$3^{t-d}$ with $d+2\le t$. Among these, restricting to
odd starts loses exactly $\min(d,4)$ distinct heights.
The [cutoff](high_losses.md) selects precisely the first
$d+1$ layers, numbered zero through $d$.

## The replacement rule

**Theorem.** In any aligned block, **including** $j=0$, a
path with at least five falls and two rises has an odd-start
representative in the same block, with the same height at
time $t$ and the same fall count. This is
[`Fibers.odd_representative`](../lean/Collatz/BlockSources.lean).
All subsequent iterates agree. The replacement need not be
smaller. At $t=7$ the even start $136$ reaches $10$ with five
falls and two rises. Its only odd partner in block one
is $141$.

For a fixed word of length $t$ with $h$ rises and $d$ falls,
the [parity and affine formulas](../lean/Collatz/RootPath.lean)
give one start in each block. Its height is $3^h j+r$ for
the same residue $0\le r<3^h$ in every block. For $j\ge1$
the intervals $[3^h j,3^h(j+1))$ are disjoint as $h$ varies.
Equality of heights forces equality of rise counts in these
blocks. It suffices to compare words with fixed counts.

## An induction on digit lists

Use the [digits](fixed_falls.md) counting preceding falls at
each rise in reverse order. A word starting with a rise is
exactly a list containing zero. We need to know whether a
given list has a legal equivalent containing zero. Here
equivalent means equal length and passing the carry test
from carry zero. Prepending a common digit preserves
equivalence.

Assume at least one rise. The claim is that when a zero
is impossible, the whole list must be equivalent to a
constant one. The constant is $1$ for budget $d=1,2$ and
$3$ for $d\ge3$. For one digit, only parity matters and
the claim follows. For a longer list write $a$ for the head
and apply induction to the tail with budget $a$.
If the tail can be replaced by one containing zero, restore
$a$ at the front. Otherwise replace the tail by $b^k$,
where $k\ge1$, $b\in\{1,3\}$ and superscripts denote repeats.

1. If $a=b+1$, the [two final steps](last_step_counts.md)
   comparison sends $(b+1)b^k$ to $(b-1)^{k+1}$. The last
   even digit can be changed to zero.
2. If $a=b$ and $d\ge b+2$, the list $b^{k+1}$ is
   equivalent to $(b+2)(b+1)^{k-1}0$. The first comparison
   makes carry $2^b$, the next $k-1$ repeat it, and
   $1+2^b$ is divisible by three at the final step.
3. The only other case besides a surviving constant has
   $k=1$ and $a\ge5$. Replace $b$ by $1$. Then the pair
   $[a,1]$ is equivalent to $[c,0]$, with $c=a-2$ for
   even $a$ or $c=a-4$ for odd $a$. Check modulo nine.

This leaves just $d=b$ or $b+1$ at lengths at least two.
For one rise every odd digit is equivalent to the same
nonzero parity class, which is missing for every $d\ge1$.
At zero rises there is only the all-fall path.

**Necessity.** In a comparison with repeated ones at
budget one or two the opposing digit must always be one.
Against repeated threes at budget three or four the
opposing digit must be one or three while the carry is
zero. A one makes carry two and leaves opposing digits
$a\le1$, so $12-2^a$ cannot be divisible by three at the
next step. Thus no zero can ever occur.
See [ZeroDigit](../lean/Collatz/ZeroDigit.lean) and
[HiddenDigits](../lean/Collatz/HiddenDigits.lean).

**Read the actual value.** For a constant list of $h$
copies of $b$ the affine correction satisfies
$C+2^{h+b}=3^h2^b$. The height residue $r$ solves
$2^{h+d}r\equiv C\pmod{3^h}$, so it is $-1$ or
$-1/2$ modulo $3^h$ when $d=b$ or $b+1$ respectively.
For one rise this parity rule works for every $d$.
The result is `Fibers.missing_iff`. Counting the distinct
layers gives `CollatzAnalysis.Collisions.six_exceptions`.

## Comparison with earlier work

The parity correspondence of [Terras](https://doi.org/10.4064/aa-30-3-241-252)
and [Everett](https://doi.org/10.1016/0001-8708(77)90087-1)
counts the paths. It gives exactly $2^{t-1}$ rows starting
with a rise. We count the **heights** lost on deleting all
the other paths. The sufficient-set results of
[Monks et al.](https://arxiv.org/abs/1204.3904) concern
visits to arithmetic progressions along orbits. Here the
replacement must start in the very same block and meet the
original trajectory at the **same** fixed time. We make no
priority claim or deduction of convergence.

The [bound from the last step](last_step_counts.md) now
has a direct interpretation. At $h,d\ge1$ there are
$\binom{t-1}d$ words starting with a rise, and at most one
extra height. With $h\ge2,d\ge5$ the extra height always
vanishes. Any further loss is due to collisions *among
the odd starts*. The estimate is therefore a question
about these collisions.

[Direct iteration](../research_directions/isolated-peaks-2026-12-14/odd_only.py) checks
[96 blocks](../research_directions/isolated-peaks-2026-12-14/odd_only.txt) through $t=16$,
including block zero for the replacement rule.
