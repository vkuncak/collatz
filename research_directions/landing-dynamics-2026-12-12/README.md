# Collatz by the index of a return

Write $x=27k+20$, with $k=0,1,\ldots$. Let $L(x)$ be the first
**positive** shortcut iterate in $S=20+27\mathbb Z_{\ge0}$ or at 1.
A shortcut step divides an even input by 2 or sends an odd input to
$(3x+1)/2$. One jump is one application of $L$. The entire problem
can be expressed using a single self-map on indices

$$
 F(k)=\left\lfloor\frac{L(27k+20)}{27}\right\rfloor.
$$

**Every positive integer reaches 1 under the ordinary Collatz map
if and only if every natural index reaches 0 under $F$.** This
equivalence and the correspondence of positive periodic indices
with nontrivial shortcut cycles are proved in
[Index.lean](../../lean/Collatz/Index.lean).

## What happens at zero?

Exactly two inputs, $k=0,4$, land at the number 1. They represent
20 and 128. The exact map `indexStep?` returns `none` on these inputs
and `some j` for a landing at $27j+20$. In particular `some 0` means
a visit to 20. The total map `indexStep` uses 0 for both 20 and 1.
They have the same next landing, so the projection commutes with
every iterate. Even the time convention is explicit. Reaching 0
from a positive index means reaching either 20 or 1, hence at most
one further landing is needed for 1.

| $k$ | Original $x$ | Shortcut steps | $L(x)$ | Exact index | $F(k)$ |
|---:|---:|---:|---:|---|---:|
| 0 | 20 | 6 | 1 | done | 0 |
| 1 | 47 | 6 | 182 | 6 | 6 |
| 2 | 74 | 10 | 20 | 0 | 0 |
| 3 | 101 | 12 | 20 | 0 | 0 |
| 4 | 128 | 7 | 1 | done | 0 |
| 5 | 155 | 4 | 263 | 9 | 9 |
| 6 | 182 | 5 | 155 | 5 | 5 |
| 7 | 209 | 3 | 236 | 8 | 8 |
| 8 | 236 | 6 | 101 | 3 | 3 |
| 9 | 263 | 5 | 668 | 24 | 24 |

For instance $7\to8\to3\to0$ encodes
$209\to236\to101\to20$, followed by 1. Starting outside $S$ causes
no restriction. The [first-hit theorem](../../lean/Collatz/Hit.lean)
guarantees that we can enter these coordinates or finish at 1.

To compute entirely with a quotient and a small residue, start at
$(k,r)=(k,20)$. Write $k=2m+a$ with $a\in\{0,1\}$ and set
$u=27a+r$, $b=u\bmod2$. Divide $T(u)=27c+s$ with $0\le s<27$.
Update the pair to $(3^b m+c,s)$. This follows by substituting
$27k+r=54m+u$ into the shortcut rule. Stop after the first update
that gives residue 20 or the pair $(0,1)$.

## An exact arithmetic rule for whole branches

For every input except the two exits, let $g$ be the number of
shortcut steps and $o$ the number with odd inputs on that jump.
There are unique $0\le a<2^g$ and $b\ge0$ for its branch, with

$$
 \boxed{F(2^g m+a)=3^o m+b\qquad(m\ge0).}
$$

The parity word is the same on the entire progression. After $i$
steps a displacement of $27\cdot2^g$ has become
$27\cdot2^{g-i}3^{o_i}$, with $o_i$ odds so far. Thus residues
are unchanged and each next parity before the end agrees. Earlier
arrival at 1 is impossible because the last point still belongs
to $S$. This works in both directions, down to the least
representative $a$. See [Lift.lean](../../lean/Collatz/Lift.lean),
[Dynamics.lean](../../lean/Collatz/Dynamics.lean) and the
[full word proof](LAW.md). The first seven branches are

| Word | Input | Output | Comparison |
|---|---:|---:|---|
| 101 | $8m+7$ | $9m+8$ | increases |
| 1101 | $16m+5$ | $27m+9$ | increases |
| 1100 | $16m+13$ | $9m+7$ | decreases |
| 01101 | $32m+6$ | $27m+5$ | decreases |
| 11101 | $32m+9$ | $81m+24$ | increases |
| 00101 | $32m+16$ | $9m+4$ | decreases |
| 11100 | $32m+25$ | $27m+21$ | decreases |

A 1 denotes an odd input. These seven disjoint branches alone have
density $3/8$. The [branch generator](index_map.py) splits the input
progression into its two lifts at every step and emits a rule as soon
as the residue returns. A representative at 1 still has larger lifts
that can return. The generator therefore keeps that prefix. This
explains why a finite table cannot settle the dynamics.

### Repeating a branch

The same affine rule holds for a whole fixed list of returns, using
the total $g,o$ and the corresponding iterate $G$ of $F$. Put

$$
 D(k)=(2^g-3^o)k-(2^g b-3^o a).
$$

The list can repeat $h$ times from $k$ **if and only if**
$2^{gh}\mid D(k)$. Indeed, divisibility by $2^g$ is equivalent to
$k\equiv a\bmod 2^g$. On the branch
$2^g D(G(k))=3^o D(k)$. Since $3^o$ is odd, induction gives the
claim. Thus the only possible point repeating that list forever is
the rational candidate $(2^g b-3^o a)/(2^g-3^o)$. For a cycle it
must be a positive integer. Conversely such a positive integer lies
in the branch by divisibility, and is fixed by $G$. The original
shortcut affine rule has positive offset on a cycle, so $2^g>3^o$
is necessary.

* The shortest branch sends $k+1$ to $9(k+1)/8$. Its first $h$
  uses are possible exactly when $8^h\mid k+1$.
* The [repeated ascent test](../survivor-constraints-2026-12-12/README.md)
  with word `111100` becomes $F(64m+33)=81m+42$. Its first $h$
  uses are possible exactly when $64^h\mid17k+15$.

Both runs can be arbitrarily long and each ends on every fixed
nonnegative index. For example $k=15\lfloor64^{4h}/17\rfloor+64^h$
gives exactly $h$ consecutive uses of `111100`. Indeed
$17k+15=64^h(15\cdot64^{3h}+17)$, with the factor in parentheses
indivisible by 64. The [Lean proof](../../lean/Collatz/Repetitions.lean)
covers the single-branch test, its change in value and this construction.
Moving from one branch to another is the outstanding issue.

### Two exceptional points for binary approximation

At every index except 0 and 4, knowing the input modulo $2^{g+d}$
determines the output modulo $2^d$. Moreover on any returning branch
the output attains **every** residue modulo $2^d$, because $3^o$ is
odd. In contrast, fix $k=0$ or $4$ and any number of prescribed low
bits of $k$. The resulting progression contains some nonexit index
$k'$. Its gap is greater than the number of prescribed bits,
since otherwise $k$ would lie on the same returning branch as $k'$.
The whole branch of $k'$ therefore lies in the progression. Hence the
outputs in every such neighborhood cover every residue modulo every
power of two. Exactly 0 and 4 are discontinuities of $F$ for the
2-adic metric on the natural numbers.

## Other results

| Question | Answer and proof |
|---|---|
| What does a jump preserve? | [Lean](../../lean/Collatz/Landing.lean) proves exact sampling times, convergence, periodicity, escape to infinity and orbit intersection. The inputs $20(2^{18})^h$ first reach 1 in exactly $h+1$ jumps. |
| How many predecessors? | [Inverse paths](INVERSE.md) give infinitely many for every index, including zero. For example $F(262144k+194180)=k$. A counting procedure, the exact mean by odd count and a sparsity bound are proved there. |
| How much can one jump grow? | [Worst case](GROWTH.md) gives a sharp power bound with exponent $\log_2 3$, all equality cases, and logarithmic step cost. The ratio is unbounded. |
| What happens on average? | [Exact return law](LAW.md) gives mean gap $262143/34528$, one-jump descent density $0.661332742116731\ldots$, geometric mean ratio $0.33552\ldots$, arithmetic mean ratio 1 and the power-law tail. These ratios use $L(x)/x$. |
| How long does the typical trend last? | [Growing horizons](TYPICAL.md) gives first landing below or at $\sqrt{x}$ near $0.31736\log_2 x$ jumps, outside an exponentially small fraction in the bit length. This uses the Subspace Theorem estimate from the earlier study. |
| How many jumps in a nontrivial cycle? | [Cycle bounds](CYCLES.md) give **at least 90** using Barina's verification and Rhin's logarithm bound. For $P$ shortcut steps and $J$ visits, $28J<9P$ follows from the [formal return costs](../../lean/Collatz/Compression.lean) and the cycle product. No absolute upper bound follows. |

The comparisons $F(k)<k$ and $L(x)<x$ agree except at $k=0$, so
the two descent densities are identical. None of these average or
cycle results establishes universal convergence.

## Reproduce and continue

From this directory use Python 3 with assertions enabled. No external
packages are needed.

```sh
python3 -B index_map.py 7
python3 -B index_map.py --branches 6
python3 -B index_map.py --check
python3 -B check_law.py
python3 -B check_inverse.py
python3 -B check_cycles.py
```

[Lean instructions and theorem map](../../lean/DYNAMICS.md) ·
[Verification record](CHECKS.txt) · [Continuation](../../CONTINUATION.md)

A next pointwise test is to retain the current $k$ and original
comparison index through a switch of branches. Seek a landing
below the original index, or a meeting with the orbit from a
smaller index, allowing unequal jump counts. A failure at any fixed
depth still admits further jumps. Keep the first unmet source
progressions from the [earlier work](../survivor-constraints-2026-12-12/SHORTEST.md)
as explicit tests. Image restrictions alone cannot remove indices,
since every target has infinitely many predecessors.
