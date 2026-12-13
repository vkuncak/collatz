# The first three sources, with arbitrary arrival times

A comparison involves two pieces of information. A start $z$ in
$u$ steps must reach $T^i(x)$ **and** have the same balance (number
of rises minus falls) as the path from $x$ in $i$ steps. There is no
first-hit condition. We call this a meeting. Every meeting persists
under extension by a common suffix.

**Theorem.** Suppose $x>26$ and $3\mid x+1$. Suppose the first $t$
steps have $d\ge1$ falls and start with $A\ge3d+1$ rises, a fall
and at least $\max(1,2d-2)$ rises. Set
$$
 y=\frac{4x-2}{3}.
$$
At **each** $0\le i\le t$, the following is the complete list of
meetings satisfying **either** $u\le i+2$ **or**
$3(z+1)\le4(x+1)$.

| Source $z$ | Time $u$ | When available |
|---|---:|---|
| $x$ | $i$ | always |
| $y$ | $i+2$ | always |
| $y+1$ | $i+2$ | exactly when $i\ge A+2$ |

In particular, over **all** times the second-smallest source is
the same at every prefix. The third joins as soon as the first
fall and subsequent rise are complete. For $x\equiv20\bmod27$,
$y\equiv8\bmod9$ and $y+1\equiv0\bmod9$. Neither is in the section.
Every other section source needs at least four extra steps and exceeds
the factor $4/3$ in shifted coordinates.

For instance, $47$ takes six steps to $182$ with balance four.
Only the first two sources below can reach 121 at the
preceding balance of three within the stated bounds.

| Source | Path to 182 | Word |
|---|---|---|
| 47 | 47, 71, 107, 161, 242, 121, 182 | 111101 |
| 62 | 62, 31, 47, 71, 107, 161, 242, 121, 182 | 01111101 |
| 63 | 63, 95, 143, 215, 323, 485, 728, 364, 182 | 11111100 |

## The general comparison

Let $X=x+1$, and let $W$ be the $\ell$ steps following the $A$
initial rises, so $t=A+\ell$. Its $d$ falls contribute to the
[shifted numerator](WORD_COST.md) $C(W)$. Say $W$ is minimal if
no word of this length with fewer falls gives the same $C$. Lean
quantifies over actual words by quantifying over their natural
starts. All finite words can be realized.

For a minimal tail, $A>0$, $A\ge3d+b$ and $3^b\mid X$, no faster
meeting is possible. At exactly $2e$ additional steps, $0\le e\le b$,
the **least** source is
$$
 z_e=4^e X/3^e-2^e .
$$
This holds at every prefix. Start with $e$ halvings followed by
$e$ rises. These lead directly to $x$ with zero net balance. The
case $b=0$ needs no divisibility assumption. For $x>26$ it gives
both the unique shortest path and the unique minimum source over
all durations, even if the rival starts outside the section.

To see that the displayed initial pattern suffices for minimality,
write $W=01^r V$ with $h$ rises. The first term in $C(W)$ is $3^h$.
The remainder is less than $3^h\cdot 2(2/3)^r2^{d-1}$, at most
$2\cdot 3^h$ as a bound when $r\ge 2(d-1)$. Thus $C(W)<3^{h+1}$.
Any alternative with the same odd numerator must begin with a fall,
and with fewer falls that first contribution alone would be too large.

## Why the prefix matters

Cut the competing walk $\ell$ steps before the meeting and call
its shifted value there $B$. Write $p$ for the prefix duration
and $i',j$ for its rise and fall counts. Write $q,s$ for the counts
in its remaining $\ell$ steps. When $u\le t+2b$, the counts force
$p\ge0$ and $i'\ge2(s+j)$, $i'>0$. The original leading term,
divided by $3^q$, has the form $D=3^{i'}U$ with $U$ an integer,
using the divisibility of $X$ and the time bound.

The endpoint equation gives $D-B\le 2^s$. If $s\le d$ it gives
$B-D\le2^s$ too, because $3^h2^d\le3^q2^s$. Undo the $p$ steps
on $B-D$ using the [signed integer lemma](../inverse-competition-2026-12-13/PADDING.md).
An inverse rise doubles and divides by three. An inverse fall
doubles and subtracts one. Divisibility of $D$ guarantees integer
values. A nonzero difference of magnitude at most $2^s$ would force
$i'<2(s+j)$. Hence $B\ge D$, and when $s\le d$ we have equality
and identical corrections on the tails. Minimality forces $s\ge d$.
There can be no saving in falls. With $e$ extra falls, $j\le e$.
The upper envelope on just the rival prefix gives
$4^eX\le3^e(z+2^e)$, as required.

For $e=b=1$ there are now just two cases. With one prefix fall the
difference at the cut is zero and the inverse operations send it
to $-1$, since $-1$ does not allow a subsequent inverse rise.
This gives $z=y$. With zero prefix falls, $z+1$ is divisible by
$2^{A+2}$. Its quotient must be $X/(3\cdot2^A)$, since the next
larger integer would already contribute more than the entire tail
correction. Thus $z=y+1$. This path begins with $A+2$ rises, so it
cannot meet before $i=A+2$. After these rises its shifted value
is three times the original shifted value at $A$. Two halvings
from there agree with the original fall and rise, both in endpoint
and in accumulated balance.

## Arbitrary durations

Suppose the rival has $e\ge2$ extra falls, hence $e$ extra rises.
We need $4X<3(z+1)$. For $e<d$, compare the original lower
envelope with the rival upper envelope. We get
$$
 16X\le 9(z+2^{d+e}),\qquad 4\cdot2^{d+e}\le 2^{3d}\le X.
$$
For $e\ge d$, every shifted rival value is at least 16. Indeed
the endpoint exceeds $x>26$ and $\{0,\ldots,14,16,17,20,26\}$ is
closed. Each fall therefore costs at most $17/16$ in the correction
to the shifted multiplier. Hence
$$
 X\le(3/4)^e(17/16)^{d+e}(z+1)
 \le (867/1024)^e(z+1)<(3/4)(z+1).
$$
For the unrestricted least-source assertion with $b=0$ use
$4X\le3(z+2^{d+1})$ when $e=1$. Here $3\cdot2^{d+1}\le X$ follows
from $X\ge\max(28,2^{3d})$. Rivals to earlier prefixes extend to
the final endpoint, so these arguments cover all prefixes.

## Where it applies

* All four [large excursions](DENSITY.md) consist of witnesses
  satisfying the unique least and shortest comparisons, with the
  same multiplicities and power savings. This includes the row
  allowing arbitrary spacing after the shared prefix.
* The two [landing constructions](INDEX.md) have all three sources.
  They simultaneously give **local** least predecessors at each
  section step and **global** minimality from the original start
  at every shortcut prefix at matching balance. These are different
  optimization problems. In particular a path competing solely on
  its number of landings need not have matching balance.

[Rewind](../../lean/Collatz/Rewind.lean), [FixedBalance](../../lean/Collatz/FixedBalance.lean),
[BalanceGap](../../lean/Collatz/BalanceGap.lean) and
[TwoRivals](../../lean/Collatz/TwoRivals.lean) prove the comparison
in the fast project. The transferred assertions are part of
`Excursions` and `Returning` in the [Mathlib checks](../../lean-mathlib/verification.txt).
These proofs need neither an external verification range nor a
number theoretic hypothesis.

Compare the fixed odd-count cost of [Frosio Roncalli](https://doi.org/10.5281/zenodo.25063798)
and the charge order of [Alhawarat and Schimmelpfennig](https://doi.org/10.5281/zenodo.24998185).
See the [earlier comparison](../optimal-prefixes-2026-12-13/RELATED.md)
for differences in admissible paths, and [the padding argument](../inverse-competition-2026-12-13/PADDING.md)
for the earlier least-source test. Here we obtain the exact price
of extra time and a complete small-source list on a specified
finite family, without assuming the initial point is a component
minimum. There is no claim of publication priority.

The common long prefix explains why these paths can evade many
inverse tests. We still have no proof that a *fixed* positive
start can keep the property indefinitely, or that a fixed power
gain is possible at arbitrarily large starts.
