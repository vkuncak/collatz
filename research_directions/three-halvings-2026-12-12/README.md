# Three initial halvings after guide S37

Let $S=20+27\mathbb N_0$ and $L$ be the first positive shortcut visit to
$S$ or 1. Put $x=27k+20$ and $F(k)=\lfloor L(x)/27\rfloor$.

**Two questions have different answers.** Can we drop every index
$k\equiv4\bmod8$ in an induction? Yes. Must the numerically least
failure in $S$ avoid three initial halvings? This remains open.

## A reduction with a sharp bound

If $x\equiv8\bmod16$, then $L(x)=L(y)$ for some $y\in S$ with
$8\nmid y$ and $y\le4x+21$. Together with [S36](../adjacent-runs-2026-12-12/README.md)
this gives

$$
 k\equiv4\bmod8\quad\Longrightarrow\quad F(k)<k\quad\text{or}\quad
 \exists j\le4k+3,\quad j\not\equiv4\bmod8,\quad F(j)=F(k).
$$

Use rank $4k+4$ on the deleted indices and rank $k$ elsewhere.
Either alternative takes the convergence question to smaller rank.
This says nothing about excluding visits on a hypothetical cycle.

* [Replacement proof and finite verification](RANK.md) ·
  [Lean formalization](../../lean/Collatz/DeleteEight.lean).
  The statement is `DeleteEight.replace_index`.
* [Exact first-landing fibers](FIBERS.md). For each candidate in
  the two [S37 rows](../adjacent-runs-2026-12-12/THREE.md), enumerate
  **all** same-landing sources through $4x+21$. None is smaller.
  The full bound is needed on $23/81$ of A. In B the least retained
  replacement is $9x/8+11$.

## Eliminations in the original numerical order

[Lean proves the split](../../lean/Collatz/ThreeHalves.lean) using a
[small inverse table](../../lean/Collatz/ThreeSmall.lean). Assume
$x=8u$ with $u$ odd is the least nonconverging member of $S$. In A
put $a=u$, in B put $a=(3u+1)/4$. Write $a+1=2^r w$ with $w$ odd.
The rows require $r\ge6,7$ respectively, $3^r w\equiv3\bmod4$,
and $L(x)=(3^{r+1}w-1)/4$.

| Test | What it establishes |
|---|---|
| [Arbitrary incoming paths to the first landing](THREE_COVER.md) | For each exact run length, more than 31.78% of A and 35.96% of B have a smaller source reaching this point. Even unlimited incoming time covers less than 36.1% and 42.5% respectively. |
| [Companion comparisons](COMPANIONS.md) | Six explicit families, extensions of every prescribed prefix to a successful comparison, and lower bounds on the waiting time after a second long odd run. |
| [Counting at each shortcut step](DENSITY.md) | Through 256 steps the binary test leaves less than one candidate in 221,000 of the original split, in relative natural density. The formula counts residue classes, without asserting that any failures exist. |

These extensions and the sharpness argument have ordinary proofs.
The long-delay result for unequal clocks uses an external logarithm
estimate. Run the finite checks from this directory with Python 3.

```sh
python3 -B check_rank.py
python3 -B check_fibers.py
python3 -B check_three_cover.py
python3 -B check_companions.py
python3 -B check_density.py
```
