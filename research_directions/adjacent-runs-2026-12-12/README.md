# How two neighboring odd runs remove a whole class of landing indices

Let $T$ halve an even input and send an odd input to $(3n+1)/2$.
Put $S=\{27k+20:k\ge0\}$. The first positive-time visit to $S$ or
1 is $L(x)$. Write $F(k)=\lfloor L(27k+20)/27\rfloor$. Thus 1 and
20 both give index zero, and $F(0)=0$.

## One application of the landing map

**Theorem.** If $x\in S$ and $16\mid x$, there is a $y\in S$ with
$0<y<x$ such that $L(x)=y$ or $L(x)=L(y)$. Consequently

$$
 k\equiv4\pmod{16}\quad\Longrightarrow\quad
 F(k)<k\quad\text{or}\quad
 \exists j<k,\quad j\not\equiv4\pmod{16},\quad F(j)=F(k).
$$

Indeed $16\mid27k+20$ exactly on this class. If $F(k)\ge k$, take
the least index with that same image. It is at most $k$ and cannot
belong to the class, since the theorem would give a still earlier
representative. This last refinement is [`earlier_image`](../../lean/Collatz/FourHalves.lean).

For example $F(25940)=31164$ increases. Yet $F(2161)=31164$.
The values $700400$ and $58367$ first land at $841448$ after 14
and 12 shortcut steps respectively. This is enough for induction.
A least index that fails to reach zero would have to lie outside
the class. Equivalently, Collatz holds if and only if all indices
in the remaining 15 classes reach zero. A nontrivial cycle could
still visit the deleted class. There is no upper bound on its
length here.

**Why allow a variable number of shortcut steps?** The
[earlier bound, guide S35](../sparse-descent-2026-12-12/inverse/README.md)
left eleven ternary classes for $x=16u$ with $u$ odd. Fix any
$H\ge1$ and take $u\equiv224\bmod3^{39}$ and $u\equiv-1\bmod2^H$.
Less than $3.34\%$ in relative natural density admit a smaller
meeting by shortcut time $4+H$ on the original arm, even with
unlimited time on the other. We use exactly $4+r+2$ steps here,
where $r=v_2(u+1)$ can be arbitrarily large.

## The adjacent runs

Write $u+1=2^r w$ with $w$ odd, $r\ge1$, and put $A=3^r w$.
Compare $u$ with $u_-=(u-1)/2$ and $u_+=2u+1$. Their initial
odd runs have lengths $r-1$ and $r+1$. Since each odd step
multiplies the input plus one by $3/2$, the three runs end at
$A/3-1,A-1,3A-1$ respectively, in increasing order of run length.
The two steps following each run give

$$
\begin{aligned}
 A\equiv1\pmod4 &\implies T^{r+2}u=T^{r+1}u_-=(A-1)/4,\\
 A\equiv3\pmod4 &\implies T^{r+2}u=T^{r+3}u_+=(3A-1)/4 .
\end{aligned}
$$

In each line the longer run ends with two halvings and the shorter
with one halving followed by an odd step. These are instances of
[Hercher's Lemma 9](../related-work-notes-2026-12-12/03-hercher.md)
applied to $u$ and $u_+$ respectively. The extra work here is to
reach the correct neighbor from a smaller member of $S$ **and**
show that neither path skipped a landing.

For $x=16u\in S$, the four halvings visit residues $10,5,16,8$
modulo 27. Both neighbors of $u$ are $17\bmod27$. All three
starts are $8\bmod9$, a residue preserved during odd steps. The
first halving following each run gives $4\bmod9$. Neither residue
is a stop. On the $u$ arm the first odd step reaches $26\bmod27$.
Further odd steps stay there. The next two steps go through 13 to
20 modulo 27, with either final parity. Thus the common point in
the selected line is the first landing. This also works for $r=1$,
when the lower neighbor has no initial odd steps.

## Smaller sources, with all guards

Use $E(v)=2v$ and $O(v)=(2v-1)/3$ as inverse letters. Read each
word from left to right, starting at the indicated target. The
result is a smaller element $y$ of $S$. A direct word reaches $u$
from $y$ going forward. Where there are two words, choose the
neighbor prescribed by $A\bmod4$.

| $u$ congruence | Direct from $u$ | From $u_-$ | From $u_+$ |
|---|---|---|---|
| $8\bmod81$ | `OEE` | | |
| $116\bmod243$ | `OEEOEEE` | | |
| $197\bmod243$ | `OEEEEO` | | |
| $143\bmod243$ | `OEEOE` | | |
| $521\bmod729$ | `OEEEEOOE` | | |
| $35\bmod729$ | | `OOEEEOE` | `O` |
| $278\bmod729$ | | `OEEOEEOEE` | `O` |
| $62\bmod243$ | | `O` | `OEEOEE` |
| $224\bmod243$ | | `O` | `OOE` |

In the increasing example $u=43775\equiv35\bmod729$, $r=8$,
$w=171$, $A=1121931\equiv3\bmod4$. So use $O(87551)=58367$.

For exactly five halvings, $x=32v$ with $v$ odd, $v\equiv4\bmod27$.
The next odd step gives $L(x)=T(v)\in S$ below $x$. In indices
$F(64i+36)=3i+1$. For at least six halvings write $x=64v$,
$v\equiv2\bmod27$. Neither additional halving stops, and the
following words all work directly from $v$.

| $v$ congruence | Inverse word |
|---|---|
| $2\bmod81$ | `EEOEE` |
| $56\bmod81$ | `OE` |
| $29\bmod243$ | `OEEEO` |
| $110\bmod243$ | `OEOEEE` |
| $191\bmod729$ | `OEOEEEOE` |
| $434\bmod729$ | `OEEEOEEOEE` |
| $677\bmod729$ | `OEEEOOE` |

**Why these are uniform proofs.** For $0\le i<27$, take
$u=35+54i+1458n$ or $v=2+27i+729n$, $n\ge0$. This exhausts the
two cases. Write the original start as $a+bn$ and the current
inverse argument as $c+dn$. Before each letter check $c>1$,
$c\not\equiv20\bmod27$ and $27\mid d$. For $O$ also check
$c\equiv2\bmod3$ and $3\mid d$. Apply the inverse to the affine
expression. At the end check $0<c<a$, $d\le b$, $c\equiv20\bmod27$
and $27\mid d$. The guards establish the same first landing for
every lift and a strictly smaller positive source. Lean proves this
implication by induction on the word, then checks both lists of 27
cells by kernel reduction. This proves the theorem.

## Next problem and parallel results

* [Three halvings](THREE.md) leave two possible families for a least
  failure. Together their necessary conditions have relative density
  $9/512$ **within** the exact three-halving case. In both, the first
  landing $z_0$ has positive companions $z_k$ below it known to
  converge under minimality, with $z_{k-1}=9z_k+2$. The key problem
  is to connect $z_0$ to one of them or to a new smaller source.
  Every fixed deadline misses infinitely many inputs satisfying
  the conditions, even using all the displayed companions.
* [Sharp comparison bound](BOUND.md) gives $3y\le128u+28$ for any
  positive $u$ coprime to three, using at most $\max(5,v_2(u+1)+2)$
  steps from $u$. See the separate hypotheses for sharpness, including
  the use of external computational verification for unrestricted
  incoming paths.
* [Adaptive partners](PARTNERS.md) exhibit an alternative adaptive
  start $(9x+517)/128$ on the $227\bmod4096$ part of the family
  $B_d$ of S34. Clocks 12 and 5 suffice there even when the old
  comparison takes arbitrarily long.
* [Passage times](RECORDS.md) extend the estimates to thin
  progressions and simultaneous comparisons of the companions.
  Typical paths can require unequal clocks. Individual exceptional
  inputs remain outside the reach of these estimates.

## Verification

The adjacent-run identities, first-landing proof and induction are
in [Adjacent](../../lean/Collatz/Adjacent.lean),
[AdjacentLanding](../../lean/Collatz/AdjacentLanding.lean) and
[FourHalves](../../lean/Collatz/FourHalves.lean). The
[checks](../../lean/CheckAdjacent.lean) include the increasing example
and 14 axiom reports. See the [Lean 4.37.0-rc1 replay](../../lean/adjacent_verification.txt)
for all 41 modules. Run from `lean/` with the pinned toolchain.

```sh
lean --version
lake build Collatz Collatz.Sparse Collatz.BinaryCount Collatz.PeriodicBounds Collatz.FourHalves
lake env lean CheckAdjacent.lean
lake env leanchecker -v Collatz
```

The four linked extensions have ordinary proofs. From this directory
run the following checks of finite certificates, constants and
examples. They do not verify the asymptotic arguments.

```sh
python3 -B check_three.py
python3 -B check_bound.py
python3 -B check_partners.py
python3 -B check_records.py
```
