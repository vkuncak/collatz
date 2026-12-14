# Delaying a trajectory by adding binary digits

[Guide](../guide/binary_delays.md) · [Chapter 18](../lean/book/Chapter18.html) ·
[Checks](../research_directions/isolated-peaks-2026-12-14/README.md#19-preserving-the-leading-bits)

Use the shortcut map $T$ on positive integers. A rise is
a step with odd input and a fall a step with even input.
Appending $d$ binary digits to $x$ means choosing a start
$z$ with $2^d x\le z<2^d(x+1)$. Zeros at the beginning
of the suffix count. We study those extensions for which
$T^{t+d}(z)=T^t(x)$ with the same number of rises.
Delaying a path in this sense preserves its destination.
It need not preserve its earlier heights.

## A neighbor at the next time

Fix $h\ge2$ rises and $3\nmid y$. Let $m$ be the earliest
arrival time at $y$ from any odd source. Take any minimizer
$x$. Outside the [two special classes](inverse_lengths.md),
$2x+1$ is a witness at $m+1$.

Indeed write $x+1=2^r w$ with $w$ odd. If the path consists
of just the initial rises, possibly followed by one fall,
then $3^h$ divides $y+1$ or $2y+1$. Otherwise the path is
long enough to inspect the step after the first fall.
At time $r+2$ it merges with one of two neighboring starts.
The two cases are instances of
[Hercher's Lemma 9](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html),
as explained in [the original comparison](../research_directions/adjacent-runs-2026-12-12/README.md#the-adjacent-runs).
Here we also need the rise counts.

| $3^r w\bmod4$ | Neighbor | Its time at the meeting | Rises on each side |
|---:|---|---:|---:|
| 1 | $(x-1)/2$ | $r+1$ | $r$ |
| 3 | $2x+1$ | $r+3$ | $r+1$ |

The first case would reach $y$ sooner after appending
the same suffix. If the neighbor is even, remove leading
falls first. This proves the claim. See
[FirstCompanion](../lean/Collatz/FirstCompanion.lean).

### At most one pair of failures

Keep $m$ as above and now require an odd source prime to
three. From $x$ and $2x+1$ apply $L(v)=4v+1$ once and
twice. This operation adds two steps while preserving
the number of rises. The first six delays $0,\ldots,5$
therefore have respective witnesses
$$
 x,\quad 2x+1,\quad 4x+1,\quad 8x+5,\quad 16x+5,\quad 32x+21.
$$
Modulo three the matching positions from opposite ends sum
to zero. According as $x$ has residue $0,1,2$, the only
possible failures are within $\{0,5\}$, $\{1,4\}$ or
$\{2,3\}$. The construction below covers all later delays
even for $h=2$ outside the two special classes. Consequently
**any two distinct missing delays sum to five**.
At depth three $y=17,31,5$ respectively realize the
three pairs. These delays are measured from the first
odd arrival, which itself may lack a coprime source.

## Two binary extensions at every later time

**Theorem.** For every minimizer $x$ above, every $d\ge6$
and every $h\ge3$, there are two extensions by $d$ bits
which are odd, have different residues modulo three and
reach $y$ at time $m+d$ with $h$ rises. At $h=2$ the
same holds for $d\ge10$ and for $d\ge6$ outside the two
special classes. This strengthens the
[coprime existence result](inverse_lengths.md#exact-costs-with-a-coprime-odd-source).
Different minimizers give disjoint intervals of extensions.

A word below describes the **steps**, in chronological
order. Replace a prefix as follows, then keep its suffix.

| Old steps | New steps | New start |
| --- | --- | --- |
| 11 | 1010000 | $32x+17$ |
| 11 | 11000000 | $64x+35$ |
| 111 | 1011000000 | $128x+89$ |

The first two lines meet at $(9x+5)/4$, the last at
$(27x+19)/8$. Substitute the neighbor $2x+1$ when available,
or use the fact that in the special classes the minimizing
path starts with all $h$ rises. Together with $L$ the
identities give the following suffixes, in decimal.

| Condition | Six bits | Seven bits |
| --- | --- | --- |
| $2x+1$ is a witness at $m+1$ | 21, 49 | 85, 99 |
| $x$ has three initial rises | 21, 35 | 69, 89 |

The two entries in each cell differ modulo three.
Repeating $L$ preserves this difference and gives every
larger delay of the same parity. If only two initial rises
are available use 21 and 35 for six bits. For eleven bits
use 1109 and 1137, obtained from the first two identities
and $L$. See [BinaryDelays](../lean/Collatz/BinaryDelays.lean),
including `binary_delays`, `binary_two` and `paired_gaps`.

## Replay of a strict record

Write $M(k,t)$ for the maximum of $T^t$ over $k$-bit
starts. At a strict record, $M(k,t)>M(k,i)$ for every
$i<t$. Every winning start stays at least $2^k$ from
step one through $t$ by [the band argument](fall_clock.md#the-two-tests).

**Theorem.** If $t\ge4$, the same two-extension conclusion
holds for every winner and every $d\ge6$. Both extensions
are $(k+d)$-bit starts and meet the original path at its
fourth state after $4+d$ steps. This replays the old
height and its suffix. It makes no maximality assertion
in the larger band.

Indeed a start above one that has not fallen below its
initial value at times one, two and four is $7\bmod8$ or
$11\bmod16$. The former begins with three rises. The latter
begins 1101, so the meeting with $2x+1$ is already available
at time four. See [DelayedRecords](../lean/Collatz/DelayedRecords.lean).
The numerical example $M(5,14)=350$ has a kernel proof.

## A new filter after the initial climb

**Theorem.** For $k\ge2$ and $t>k$ a strict record winner
$x$ always takes a rise after its first fall. In particular
$3^r w\equiv3\bmod4$ for $x+1=2^r w$ with $w$ odd.
For even $k$ this excludes $2^k-1$ from winning any
strict record after time $k$.

The initial climb lasts at most $k$ steps. The last step
cannot be a fall at a strict record. If two falls followed
the climb, the first line of the neighbor table would apply.
Then $x-1$ would also win, after spending one step falling
to $(x-1)/2$. It is in the same band since $k\ge2$ and
$x$ is odd. An even start cannot win since it goes below
$2^k$ immediately.

So $2x+1$ also reaches the old record one step later.
Moreover every winner begins with two rises. Both six-bit
constructions are available, giving the three suffixes
21, 35, 49. They realize **every** residue modulo three
after six extra steps. The same holds for every larger
even delay. See [RecordCompanion](../lean/Collatz/RecordCompanion.lean),
in particular `first_fall_rule`, `even_band` and `all_trits`.

[Direct iteration](../research_directions/isolated-peaks-2026-12-14/record_digits.py) checks all
winning starts at strict records through time 128 in bands
from two to thirteen bits, including ties. The
[table](../research_directions/isolated-peaks-2026-12-14/record_digits.txt) has 85 winners at
times at least four and 30 winners after the initial climb.
The earlier [active-word tests](fall_clock.md#a-list-for-all-later-records)
and their comparison with Terras concern which rows to
keep. Here exclusion uses a specific tied competitor.
We make no claim of priority for the individual path identities.
