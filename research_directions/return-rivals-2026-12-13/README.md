# Equal visit counts force a ten-step gap

Fix the shortcut $T$ (one division by two also in the odd case).
Let $S=20+27\mathbb N$. A rise is a step from an odd input and a fall
one from an even input. The **balance** of a finite path is its number
of rises minus its number of falls. Count visits to $S$ at times 1
through the last time, excluding the starting point.

## Theorem

Follow the path of length $t$ from $x\in S$. Require at least two rises
before the first fall and between any two falls. Let a path of length
$u$ from $y\in S$ have the same endpoint, balance and number of visits.
There is **no restriction** on the rival's word. Either $y=x$ and $u=t$,
or
$$
                 u\ge t+10,\qquad 243y\ge1024x+877 .
$$
Equality in one bound is equivalent to equality in both. With equality,
and only then, the reference begins with $110$, contains $01$ in the
remaining suffix, and for some $k\ge0$
$$
             x=1343+6561k,\qquad y=5663+27648k .
$$
Here $1$ denotes a rise. Conversely, each such pair with that reference
word and the stipulated spacing matches in $t+10$ steps.

The endpoint need not be in $S$. If it is, these are paths with exactly
the same number of actual returns. In index coordinates, let $F$ be
`indexStep` and suppose $F^j(a)=F^j(b)>0$ for distinct $a,b$. Require
the same balance up to this return, and the same spacing on the path
from $27a+20$. The path from $27b+20$ takes at least ten extra shortcut
steps and $243b\ge1024a+611$. Positivity of the output avoids the
identification of 1 and 20 at index zero.

## Proof

**Cut at the excess time.** When $t=0$, a positive-time path ending
at $x$ would add a visit. For $t>0$, the reference starts odd, so
$x\ge47$. The [list through four extra steps](../spaced-inverses-2026-12-13/SECTION.md)
leaves only the original path once arrival counts agree. By balance,
any further candidate has $u=t+2e$ for some $e\ge3$.

Cut the first $2e$ steps off the rival. Let them contain $h$ rises,
ending at $z$. The suffix has $r=h-e$ fewer rises than the reference.
[Dominance](../spaced-inverses-2026-12-13/README.md) gives $r\ge0$.
At $r=0$ the suffix would start at $x$, adding a visit at the cut.
Thus $r>0$. The [state comparison](../spaced-inverses-2026-12-13/STATES.md)
gives
$$
 z+2^r=3^r(x+1)+d,\qquad 0\le d,\qquad d+1<4\cdot3^r+2^r .
$$

**A finite test independent of the length of the suffix.**
Write $y=27(v+2^{2e}k)+20$ with $0\le v<2^{2e}$. Reducing to $k=0$
preserves the prefix word and visit count. It decreases $z$ by
$27\cdot3^h k$. As $x+1\equiv21\bmod27$ and $d<27\cdot3^r$, we
recover $d$ exactly from the representative by reducing
$z+2^r+6\cdot3^r$ modulo $27\cdot3^r$. Discard $h\le e$, any state
outside the size bound, and the 57 previously excluded states.
Kernel reduction tests all $64+256+1024$ representatives for
$e=3,4,5$. Exactly two cases survive, both at $e=5$.

| $v$ | $r$ | $d$ | $z$ | $x$ | $y$ | Prefix visits |
|---|---|---|---|---|---|---|
|841|1|1|$3x+2$|$5393+6561k$|$22727+27648k$|1|
|209|2|5|$9x+10$|$1343+6561k$|$5663+27648k$|1|

**Account for the visits.** While $x$ rises, $3x+2$ also rises and
the new inputs have the same relation. The possible reference residues
before the first fall are 20, 17 and 26. Neither trajectory makes a visit
during these rises or on its first fall. If there is another step,
the reference rises from $T(x)$ and the rival falls from $3T(x)+1$,
so they coincide. Thus the first row cannot compensate for the extra visit.

The two-deficit test says that $9x+10$ has the required endpoint and
deficit precisely when the word begins with $110$ and the remaining
suffix has a fall before its end. Under the spacing rule this means
a later $01$. In particular the word begins $1101$. The first four
steps on the two sides have residues
$$
 (20,17,26,13,20),\qquad (1,2,1,14,8).
$$
If the reference now stands at $w$, the rival stands at $3w+2$.
The preceding comparison applies from here on. The rival lost one
visit at the fourth step and this cancels the visit before the cut.
This proves necessity and sufficiency.

**Exclude a smaller start at a later time.** At $e=6$ the
[sharp price of time](../spaced-inverses-2026-12-13/DEPTH.md) implies
$4096(x+1)\le729(y+64)$. For $e\ge7$ use
$64^7 x\le51^7(y+1)$ from the [uniform bound](../spaced-inverses-2026-12-13/SECTION.md).
Both imply $243y>1024x+877$ for $x\ge47$. The second row of the table
has exact equality.

## Two actual returns

Take $k=60+128m$. The reference word is $1101\mid101$ and the rival
word is $1111101\mid0101001100$. The bars mark their first returns.
They meet after 7 and 17 steps at $749891+1594323m$, with balance
three. This follows from the two words at $m=0$ by lifting the
starts by multiples of $27\cdot2^7$ and $27\cdot2^{17}$ respectively.
Thus for every $m\ge0$,
$$
 F^2(14629+31104m)=F^2(61649+131072m)=27773+59049m .
$$

## Relation to previous work and verification

[Lee, Theorems 7.1–7.2](https://zenodo.org/records/24912676/files/CSFS_P1_v1.0.pdf)
compares inverse paths for repeated $110$ at prescribed odd counts or
surplus. [Leen, Lemma 2.3](https://zenodo.org/records/23268751/files/collatz-synchronization-rates.pdf)
gives a related synchronization state. See the
[earlier comparison](../spaced-inverses-2026-12-13/STATES.md#connection-to-earlier-work).
The additional ingredient here is to combine the same-time state with
a congruence on the starting section and count the visits cancelled
by the suffix. The comparison concerns a varying word and two
simultaneous counts. We have not established priority beyond the
works compared here.

* [ArrivalScreen](../../lean/Collatz/ArrivalScreen.lean) proves the
  finite reduction and both rows, including their lift to all indices.
* [TenSteps](../../lean/Collatz/TenSteps.lean) proves `Spread.ten_iff`
  and `Spread.arrival_gap`.
* [EqualReturns](../../lean/Collatz/EqualReturns.lean) proves the
  change of clocks, `Spread.index_gap` and `Spread.index_family`.

From `lean/` run `lake build Collatz.EqualReturns`, then
`lake env lean CheckTenSteps.lean`. The [26 axiom checks](../../lean/ten_steps_verification.txt)
use only the standard axioms. All three modules were replayed with
`lake env leanchecker -v Collatz.ModuleName`, one at a time. The finite
tables use `decide +kernel`.

**Open question** What can replace the balance condition? Requiring
only an equal number of returns is a different optimization problem.
The [greedy counterexamples](../word-growth-2026-12-13/GREEDY.md)
warn against iterating a single optimum. The bound by itself gives
no new exponent for forward growth.
