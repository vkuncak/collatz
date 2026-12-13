# The exact price of a head start at a shared landing

Use the shortcut $T$, with $(3x+1)/2$ on odd inputs. Write $S=20+27\mathbb N$,
$L$ for the next visit to $S$ or 1, and $\tau_j(x)$ for the number of
shortcut steps used by $L^j(x)$. Our word records 1 at an odd input
(a rise) and 0 at an even input (a fall). A **spaced** word has at
least two rises before the first fall and between successive falls.
Only the reference word, starting at $x$, has to be spaced.

## Theorem 1. The exact threshold at a prescribed return

Fix integers $j\ge0$, $d\ge0$, a rational $R\ge1$ and an arbitrary
lower cutoff $N$. The following statements are equivalent.

1. There exist $x,y\in S$ with $y>N$ and $(x+1)/(y+1)>R$ such that
   $L^j(x)=L^j(y)\in S$, $\tau_j(y)=\tau_j(x)+d$ and the word from
   $x$ to that landing is spaced.
2. $j\ge2$ and $(3/2)^d>243R$.

In particular, a smaller start needs at least **fourteen** extra
steps. A factor of 100 needs 25 extra steps. Both are sharp at
every specified return after the first. For $j\ge2$ and $d\ge14$, the supremum
of the shifted ratio is $(3/2)^d/243$ and is never attained.

On the index map $F$, set $x=27i+20$, $y=27k+20$. Replace the ratio
by $(9i+7)/(9k+7)$ and require $F^j(i)=F^j(k)$. The same test
works with $k>N$. The common index is automatically positive. The spaced reference stays
strictly above $x$ at every positive time.
[Lean](../../lean/Collatz/SpacedReturns.lean) proves both equivalences,
using $R=a/b$ and cross multiplication.

## Theorem 2. Time and size at a fixed rise difference

Compare starts $x,y\in S$ with a common endpoint after $t,u$ steps
and an equal number of visits to $S$ at positive times through the
endpoint. The endpoint can now lie outside $S$. The reference is
still spaced. If the rival has $r\ge3$ extra rises, then
$$
             u\ge t+r+5,\qquad 3^r(y+1)\ge2^r(32x+35).
$$
The two equalities are equivalent. For given $x,y,t,r$ as above,
the pair works at $u=t+r+5$ with $r$ extra rises exactly when the
size equation holds and the word from $x$ starts with $110$ and
contains $01$ in the remaining suffix. If $y<x$, at least nine
extra rises and five extra falls are necessary. The example
$x=43598459$, $y=36291071$ reaches 82768952 after 7 and 21
steps with two returns on both sides.

At $r=5$ equality recovers the size equation and ten extra steps
of the [equal-balance theorem](../return-rivals-2026-12-13/README.md).
That theorem also rules out shorter equal-balance rivals outside
the present range of $r$.

## Proof of Theorem 2

**Compare equal lengths.** At the same endpoint, a smaller start needs
both more time and more rises by [dominance](../spaced-inverses-2026-12-13/README.md).
Extra rises alone force more time. Write $d=u-t>0$ and cut $d$ steps
off the front of the path from $y$. Write $z=T^d(y)$ and let $s$
be the deficit in rises of the remaining $t$ steps relative to the
reference. Dominance gives $s\ge0$ and $z\ge3^s x$. If $s=0$ then
$z=x$ and the cut inserts an extra visit. Thus $s>0$. The prefix
has $r+s$ rises and $f-s$ falls, with $f=d-r\ge s$.

**Charge for falls.** We have $x\ge47$. A nonempty spaced word
starts odd, and a positive-time arrival at $x$ cannot match the
zero visits of an empty reference word. Thus $z\ge141$. No value
up to 26 can reach more than 80, as adjoining
$29,32,35,38,40,44,53,80$ gives a forward invariant set. Each
shifted input on the cut prefix is at least 28. Its factor on a
fall is at most $29/56$ and on a rise exactly $3/2$. Consequently
$$
 3^sx\le z+1\le(3/2)^{r+s}(29/56)^{f-s}(y+1),\qquad
 (56/29)^f x\le(3/2)^r(y+1).
$$
For $f\ge6$ the second inequality already gives the strict size
bound. If $y<x$ and $r\le2$, it leaves only $r=2$, $f=s=1$.
All three prefix steps must be rises, ending at 26 modulo 27.
With one missing rise the only possibilities are $3x+1,3x+2$,
of residues 7 and 8. Thus a smaller rival has $r\ge3$.

**One finite table for all $r$.** Assume $r\ge3$ and $f\le5$.
Keep the last eight steps of the prefix. If it is shorter, prepend
halvings by temporarily multiplying the start by $2^{8-d}$. In
either case the eight steps have at least $s+3$ rises. For a
long prefix there are at most $5-s$ falls, and for a short one
there are $r+s$ rises. Write the input to these steps as
$v=w+256k$ with $0\le w<256$. The lift from $w$ adds a multiple of
$3^{s+3}$ to the endpoint. In the
[comparison state](../spaced-inverses-2026-12-13/STATES.md)
$$
   z+2^s=3^s(x+1)+a,\qquad 0\le a<27\cdot3^s,
$$
we therefore recover $a$ as the remainder of
$T^8(w)+2^s+6\cdot3^s$ modulo $27\cdot3^s$.
Filter by the state bound and the 57 exclusions from the earlier
finite closure. Kernel reduction of all $256\cdot5$ cases gives

| $w$ | $s$ | $a$ | Rises | $z$ |
|---|---|---|---|---|
| 193 | 1 | 1 | 4 | $3x+2$ |
| 199 | 2 | 5 | 5 | $9x+10$ |

Both inputs are odd, so no padding was possible. Exactly $s+3$
rises occur here. The preceding part contains $r-3$ rises and
has length at most $r-3$, so $d=r+5$ and all its steps are rises.

**Check the visits.** In the first row $v\equiv2\bmod3$ from the
initial run, so $T^3(v)\in S$. The suffix from $3x+2$ makes as
many visits as the reference by `Spread.three_visits`. This rules
out the first row. In the second row $27(v+1)=8(32x+35)$, giving
the size equation. The two-deficit classification forces the
stated word condition. Conversely, the equation implies $2^r\mid y+1$.
The first $r$ rises end at $32x+34$. The next five steps $01010$
end at $9x+10$ and add one visit. The suffix from there loses
one visit by `Spread.nine_visits` and reaches the same endpoint.
Finally $3^r\le32\cdot2^r$ for $r\le8$, contradicting the size
bound if $y<x$. This proves Theorem 2.

## Proof of Theorem 1

### Why there must be at least two jumps

At zero jumps the two inputs would coincide. On a spaced word from $S$,
an initial rise gives residue 17 and further rises give 26. A fall
takes these to 22 and 13, respectively. Since neither is in $S$, a
path ending in $S$ has room for the next rise, which gives 20. If
another step follows, spacing makes it a rise too. Thus each visit
uses exactly one fall. More precisely, the cumulative fall count
equals the visit count at every landing. Subtract at consecutive
landings. Each source is therefore the least first predecessor by
[the one-fall theorem](../../lean/Collatz/CleanReturn.lean). For one
jump a different source $y$ must satisfy $49(x+1)<48(y+1)$. A smaller
one is impossible.

For $j\ge2$, Theorem 2 implies $32(x+1)<(3/2)^r(y+1)$ and $r\le d-5$.
Multiplying by $(3/2)^5$ gives the strict threshold.

Conversely write $R=a/b$ and suppose $243a2^d<b3^d$. Then
$d\ge14$. Set $r=d-5$ and $t=3j+1$.

### A construction with arbitrarily many visits

Choose any sufficiently large $w$ satisfying
$$
 2^rw\equiv21\pmod{27},\qquad 3^rw\equiv-125\pmod{2^{t+5}}.
$$
Take $y=2^rw-1$ and $x=(3^rw-35)/32$. These are positive members
of $S$, since $r\ge3$ and $32\cdot20+35$ is divisible by 27.
The moduli are coprime. The function `Spread.returnFactor` takes
$w_0=21\cdot14^r\bmod27$, then solves for the low $t+5$ bits of
$k$ in $w=w_0+27k$ using `WordGrowth.binaryRoot`. It enumerates
the solutions spaced by $27\cdot2^{t+5}$.

Here $2^t\mid x+5$. Each block $110$ takes $x+5$ to $9(x+5)/8$.
We get the word $(110)^j1$. The first block visits residues
$17,26,13$ modulo 27. Each later one visits $20,17,22$, and
the last rise reaches 20. Thus we have exactly $j$ visits, ending
in $S$. For $j\ge2$ the suffix after the first block contains $01$.
Theorem 2 realizes the desired meeting with $d$ extra steps.
Since
$$
 32\bigl(b(x+1)-a(y+1)\bigr)=(b3^r-32a2^r)w-3b,
$$
any $w>\max(3b,N+1)$ suffices. This also shows why no search up
to a large specified return count is needed.

## Scope and earlier work

The shift by $5$ is classical. For the rational cycle correspondence
see [Lagarias, Theorem 2.1](https://doi.org/10.4064/aa-56-1-33-53).
[Stérin and Woods, arXiv Example 47](https://arxiv.org/abs/2007.06979v4)
use exactly the word $110$ and the cycle through $-5$. Here the
positive representative must also meet the congruences on $w$ to
match a second path with a prescribed visit count.

[Lee, Theorems 7.1 and 7.2](https://zenodo.org/records/24912676/files/CSFS_P1_v1.0.pdf)
studies prefixes of $(110)^\infty$ with a prescribed odd count or
surplus. [Leen, Lemma 2.3](https://zenodo.org/records/23268751/files/collatz-synchronization-rates.pdf)
gives a related synchronization state. See the
[comparison](../spaced-inverses-2026-12-13/STATES.md#connection-to-earlier-work).
The exact price for a fixed number of section visits, with independently
varying shortcut times and rise counts, is the additional result here.
We have not established priority beyond the works compared.

The classical shifted ceiling compares one start with its own later
value. The factor $1/243$ here compares **two starts** at a meeting.
It does not strengthen that one-orbit bound. In the witness, the
two paths can already have merged by their second return. Requiring
the first common landing to be number $j$ would be a stronger problem.

[Theorem 3](LATER.md) settles the next case. Requiring different
second landings changes the sharp test to $j\ge3$ and
$(3/2)^d>2187R$. Its examples first meet at jump three.

The family above pays $3j+6$
binary digits in the factor search. To improve the forward growth
exponent one needs effective savings in such a search, or another
way to align the climbs.

## Formalization and replay

The core project uses Lean 4.37.0-rc1. No new external assumption
or native evaluation is needed.

* [Surplus](../../lean/Collatz/Surplus.lean) gives the cut and fall cost.
* [LastEight](../../lean/Collatz/LastEight.lean) proves the uniform
  reduction and evaluates the table by `decide +kernel`.
* [RiseLaw](../../lean/Collatz/RiseLaw.lean) and [FiveFalls](../../lean/Collatz/FiveFalls.lean)
  prove Theorem 2 and the converse.
* [ReturnFactor](../../lean/Collatz/ReturnFactor.lean) gives the two-return
  example and the unbounded ratio. [ReturnChain](../../lean/Collatz/ReturnChain.lean)
  gives the construction for all $j\ge2$.
* [ReturnRatio](../../lean/Collatz/ReturnRatio.lean) proves Theorem 1 for $j\ge2$,
  including `Spread.index_ratio_iff` and the hundredfold threshold.

From `lean/` run `lake build Collatz.ReturnRatio` and
`lake env lean CheckReturnRatio.lean`.
[All 50 axiom checks](../../lean/return_ratio_verification.txt) used
at most the standard axioms. Each of the seven modules was replayed
with `lake env leanchecker -v Collatz.ModuleName`.

For the complete statement including the first return use
[SpacedReturns](../../lean/Collatz/SpacedReturns.lean),
`Spread.all_returns_iff` and `Spread.all_indices_iff`.
The [eight checks](../../lean/spaced_returns_verification.txt)
use at most the standard axioms.
