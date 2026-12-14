# Delete half the starts. Lose six heights.

[Proof and comparison](../research_report/six_exceptions.md) ·
[Lean lesson](../lean/book/Chapter17.html) ·
[Direct counts](../research_directions/isolated-peaks-2026-12-14/odd_only.txt)

Take all the numbers with 17 bits. Apply the shortcut map
16 times. Of the 65,536 starts, 32,768 are odd. How many
**different** final numbers would we lose if we ran only
those odd starts?

| Starts used | Different heights |
|---|---:|
| All | 19,275 |
| Odd only | 19,269 |

The difference is **six**. It stays six if we repeat the
experiment with any bit length $k\ge7$ and take $k-1$ steps.

## A pair of paths

At seven steps start with the following two eight-bit numbers.
$$
\begin{aligned}
136&\to68\to34\to17\\
   &\to26\to13\to20\to10,\\
141&\to212\to106\to53\\
   &\to80\to40\to20\to10.
\end{aligned}
$$
The first path starts at an even number. Each path has five
falls and two rises. They are together by the sixth step.
After step seven it suffices to continue one of them.

**Replacement theorem.** In any block of $2^t$ consecutive
starts beginning at a nonnegative multiple of $2^t$, each
path with at least five falls and two rises has an odd
partner at the same height at time $t$, within that block,
with the same rise count. An odd start can represent itself.

The trick is to write down how many falls preceded each rise,
in reverse order. For these two paths the lists are $[4,3]$
and $[2,0]$. The zero tells us the second path began
with a rise. A [comparison using small integers](fixed_falls.md)
checks equality of heights. We can always introduce a zero
once we have enough rises and falls.

## Counting what remains uncovered

Use $t\ge1$ and a block starting at $j2^t$, $j\ge1$.
Paths with different numbers of rises end in disjoint
intervals. In each layer where the replacement theorem does
not apply, we lose exactly one height, except for the all-rise
path which already starts odd.

That leaves the layers with one through four falls and
the layers with one or zero rises. Count a layer just
once if it appears in both groups. This gives
$\min(t,6)$ missing values. For instance at seven steps
from eight-bit starts we lose
$1,4,40,161,364,1457$.

[Near the fixed-time maximum](high_losses.md) there are
even fewer losses. For a budget of $d\le t-2$ falls we
lose exactly $\min(d,4)$ different heights in block one.
Once $d\ge5$ and the layer has at least two rises, we can
study **all** its heights using just the odd witnesses.
