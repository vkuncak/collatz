# Which slightly more expensive sources really occur?

Let $1$ denote a rise, $0$ a fall. Suppose a word from $x$ begins
with two rises if it has a fall, and has at least two rises between
falls. Compare unrestricted starts $y$ at the same time and endpoint.
There are [no rivals with more rises](README.md), and a tie means $x=y$.
The next two levels have the following **complete list**. Each row
is an equivalence. The condition on the right is both necessary
and sufficient for that source and that deficit.

| Missing rises | Source | Condition on the reference word |
| --- | --- | --- |
| 1 | $3x+1$ | nonempty |
| 1 | $3x+2$ | contains $01$ |
| 2 | $9x+5$ | at least two steps |
| 2 | $9x+6$ | begins $111$ |
| 2 | $9x+7$ | contains $01$ |
| 2 | $9x+9$ | begins $110$ and the rest contains $01$ |
| 2 | $9x+10$ | begins $110$ and the rest contains $01$ |

In particular $9x+8$ never occurs at deficit two. For example
$T^{10}(27)=182$ by $1101111101$. The deficit-one sources are
82 and 83, and the deficit-two sources are 248, 250, 252 and 253.
The gap at 251 persists for every possible continuation satisfying
the spacing rule, when asking for this deficit.

## How a finite certificate rules out all lengths

Write $y+2^r=3^r(x+1)+a$. The [price](DEPTH.md) and the bound
$C/3^h<4$ on the normalized correction give
$$
              0\le a,\qquad a+1<4\cdot3^r+2^r .
$$
At $r=0$ we also require $a=0$. Read a $110$ block when possible,
and a single $1$ otherwise. The remaining reference word still
satisfies the spacing rule. For a block of length $j$ the starting
value is $x=j+2^j k$. Our rival has starting value
$y_0+2^j 3^r k$, where $y_0=3^r(j+1)+a-2^r$. If $h,g$ are the
rise counts in these two blocks, the next state is
$$
 r'=r+g-h,\qquad
 a'=T^j(y_0)+2^{r'}-3^{r'}(T^j(j)+1).
$$
The unknown terms $3^{r+g}k$ and $3^{r'+h}k$ cancel. Reject a
negative or out-of-range result. At the end accept just $(0,0)$.

A fixed $r$ gives a bounded initial list. It does **not** follow
that the subsequent deficits are bounded. We prove a specific
list of 57 states closed under both transitions, allowing immediate
rejection. All 57 have positive deficit. The list contains all
11 and 34 unwanted initial states at deficits one and two, plus
11 states at deficit three and one at four. Induction on the number
of unread letters therefore rules them all out. For the seven
remaining states, induction gives the conditions in the table.
This proof never truncates the word or assumes a bound on its length.

## Connection to earlier work

The pair of a count and a discrepancy is related by a change of
normalization to [Leen's synchronization state, Lemma 2.3](https://zenodo.org/records/23268751/files/collatz-synchronization-rates.pdf).
See the [earlier comparison](../optimal-prefixes-2026-12-13/RELATED.md).
Here the reference supplies whole blocks and we check both choices
deterministically. [Lee, Theorem 7.2](https://zenodo.org/records/24912676/files/CSFS_P1_v1.0.pdf)
uses a finite library at fixed **surplus** to test smaller sources
for prefixes of $(110)^\infty$, with a synchronization condition
on negative orbits. Here we enumerate **deficits** at equal time,
for varying block lengths. The listed conditions use no hypothesis
on negative orbits or on the distribution of bits.

[RivalStates.lean](../../lean/Collatz/RivalStates.lean) proves the
transition equivalence and the closed-set test.
[TwoDeficits.lean](../../lean/Collatz/TwoDeficits.lean) verifies
the concrete closure by kernel reduction and proves the table and
the example. Run `lake build Collatz.TwoDeficits` from `lean/`,
then `lake env lean CheckRivalStates.lean` and
`lake env lean CheckTwoDeficits.lean`. See the [general](../../lean/rival_states_verification.txt)
and [concrete](../../lean/two_deficits_verification.txt) axiom checks.

The next use is to strip off four extra steps in an equal-balance
comparison. Then the remaining deficit can only be 0, 1 or 2.
The absent $9x+8$ matters because it is the only nearby $9x+c$
for which four preceding rises might be possible modulo 9.
