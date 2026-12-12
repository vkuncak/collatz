# Removing a quarter of the landing indices after guide S37

Let $S=20+27\mathbb N_0$ and $L$ be the first positive shortcut visit to
$S$ or 1. Put $x=27k+20$ and $F(k)=\lfloor L(x)/27\rfloor$.

## The stronger reduction

**Every positive multiple of four can be omitted.** In particular
this handles both three-halving families of guide S37. The change
is to the induction order. Whether the numerically least failure
in $S$ can have exactly three initial halvings remains open.

For every positive $k$ divisible by four,

$$
 F(k)<k\quad\text{or}\quad
 \exists j\le24k+19,\qquad 4\nmid j,\qquad F(j)=F(k).
$$

* [Proof and executable map](TWO.md) · [Lean replacement theorem](../../lean/Collatz/DeleteFour.lean)
  · [Lean dynamics](../../lean/Collatz/Retained.lean).
  While an omitted index descends, follow $F$. At a remaining
  omitted index switch to the least retained source of its image.
  This defines $N$. Use $R(k)=N(F(k))$. For example,
  $29\to16\to4\to0$ becomes $29\to0$.
* `Collatz.DeleteFour.retainedStep` always outputs zero or one of
  the three nonzero classes modulo four. It reaches zero exactly
  when $F$ does from the same input, in at most as many iterations.
  Positive cycles exist for one map exactly when they exist for the
  other. A replacement may leave the original orbit, but its $F$
  successor is on that orbit. There is no bound on cycle lengths
  here and the search may be costly.
* [Sharpness](TWO_SHARP.md). On every $k=2872+27648m$, $m\ge0$,
  the image increases and the least retained source of that image
  is $24k+19$. For example $F(2872)=F(68947)=6135$. This is an
  ordinary proof with an exhaustive finite calculation.
* [Finite verification](JOINT.md). To verify convergence through
  $K$, it suffices to check the retained indices through $K$ and a
  computable sublinear list of additional retained indices through
  $24K+19$. Among the first million indices the additional list
  is empty after 155 shortcut steps of testing. The retained
  indices still need separate verification.

## A smaller bound for exactly three halvings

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
| [Combining both filters](JOINT.md) | At 256 steps less than one in 326,800 of the S37 candidates survives, in relative natural density. The exact product uses the Chinese remainder theorem separately on each row. |

## Verification

The estimates, classification of fibers and sharpness arguments have ordinary proofs.
The long-delay result for unequal clocks uses an external logarithm
estimate. Run the finite checks from this directory with Python 3.

```sh
python3 -B check_rank.py
python3 -B check_fibers.py
python3 -B check_three_cover.py
python3 -B check_companions.py
python3 -B check_density.py
python3 -B check_two_sharp.py
python3 -B check_joint.py
```

See the [recorded output](CHECKS.txt). From the repository's
`lean/` directory run

```sh
lean --version
lake build Collatz Collatz.Sparse Collatz.BinaryCount Collatz.PeriodicBounds Collatz.FourHalves Collatz.ThreeHalves Collatz.Retained
lake env lean CheckThree.lean
lake env leanchecker -v Collatz
```

With Lean 4.37.0-rc1 the [checks](../../lean/CheckThree.lean)
include a kernel example, thirteen executable tests and 33 axiom
reports. The [log](../../lean/three_verification.txt) records only
`propext`, `Classical.choice` and `Quot.sound` and a successful
kernel replay of 46 modules.
