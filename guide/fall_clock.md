# How high, and after how many steps?

[Guide](README.md) · [Proofs and scope](../research_report/fall_clock.md) ·
[Chapter 3](../lean/book/Chapter03.html#decl-Collatz.FallClock.step) ·
[Chapter 13](../lean/book/Chapter13.html) ·
[Tables](../research_directions/fall-clock-2026-12-14/peaks.txt)

Start with all $k$-bit integers. The largest entry in column $t$
is $M(k,t)$. Each column uses exactly $t$ shortcut steps. Now
ask how a high value is achieved. A rise uses an odd input.
A fall uses an even one. Instead of stopping after a prescribed
time we could stop immediately after the fourth fall. Which
start wins then? Would it be one that took the longest?

For a concrete application, [skip to the 64-bit maximum](#a-calculation-with-64-bit-starts).
It combines the upper bound in time with a search in the starting band.

## How to skip a thousand rises

Factor $x+1=2^a d$ with $d$ odd. The shortcut $T$ takes the
shifted number $x+1$ to $3^a d$ in $a$ rises, so the unshifted
value is now even. Halve once. Our [fall clock](../lean/Collatz/FallClock.lean)
uses one tick for this calculation,
$$
           D(x)=(3^a d-1)/2,\qquad c(x)=a+1.
$$
In particular $D(2^{1000}-1)=(3^{1000}-1)/2$. It advances the
actual trajectory by 1001 steps. An even input costs just one
step. Big-integer arithmetic still takes time.

At 239 the tick costs five steps, taking us through 1214 to
607. The next tick costs six steps. Suppose we wanted the value
after ten shortcut steps. After the first tick we can take just
the five rises of the second one, reaching **4616**. That is
$M(8,10)$ by [the earlier single-fall search](coordinated_climbs.md#looking-for-the-next-winner).
A compressed clock works for the old question because we can
stop inside a tick.

## Which maximum?

| Quantity | What stays fixed | What we maximize |
|---|---|---|
| $M(k,t)$ | Shortcut time $t$ | Value $T^t(x)$ |
| $M_D(k,n)$ | Number $n$ of falls just completed | Value $D^n(x)$ |
| $P_b(k)$ | Exactly $b$ falls already completed | Highest value before fall $b+1$ |
| $S_b(k)$ | At most $b$ falls already completed | Elapsed shortcut time |

For $P_b$, stop immediately **before** fall $b+1$. Everything
since the preceding fall was a rise. This includes zero rises.
The value is twice the output of tick $b+1$, so
$P_b(k)=2M_D(k,b+1)$. That recovers the peaks a fast evaluator
could otherwise miss. Over unlimited time, the supremum of the
$P_b$ equals that of the $M(k,t)$, even for an unbounded orbit.

## Is the highest peak the latest one?

Sometimes the answer is **no**. Here are the actual columns for
nine bits and three falls. These values have a
[Lean check](../lean/Collatz/TwoTimes.lean).

| Start | Time just before the fourth fall | Value |
|---:|---:|---:|
| 511 | 14 | **5536** |
| 283 | 15 | 4616 |

No nine-bit start can delay that fall beyond step 15 as an input.
This is the last time before the fall, so the fourth halving is
completed at step 16. The highest peak came one step earlier.

**The two-time rule.** When $b+3\le k$, every highest peak
occurs at $S_b(k)$ or $S_b(k)-1$. With the fall count fixed,
two extra rises would multiply the main term by $9/4$. The
starts differ by a factor less than two, and the extra $1/4$
covers what the added ones might contribute. One extra rise
buys only $3/2$. The nine-bit example shows the difference.

At 17 bits and four falls the same phenomenon happens at a new
record. From 131071 we reach **310,286,366** at step 30. The
latest time is 31, when the best height is 275,810,102 from
77671. This row is an [independently replayed computation](../research_directions/fall-clock-2026-12-14/README.md#cross-checks-nolean)
outside Lean.

## What if we ask for a particular height?

Choose a target, and let $b$ be the fewest falls needed to
reach or exceed it from the band. Consider the **earliest**
successful column $t$. When $3b<2^{k+1}$, every winner in
that column uses exactly $b$ falls. So one trajectory can
achieve both minima. This is compatible with the previous
example. Minimizing time to a target and maximizing time
before a fall are different questions.

Here is the useful idea. Once a winner has started, any return
to the starting band would let us reach the same value sooner.
A step can at most double a positive input, so going below the
band would also force a return on the way up. Thus a record
winner stays at or above $2^k$ after step zero. At that height
the added ones have little effect. [The proof](../lean/Collatz/BandRecord.lean)
also locates the winner to within $\lceil b/2\rceil$ possible
integers when we know the largest start with the minimum count.

## Can we forget the heights?

Suppose we are given just the latest times $S_j$. For large
starting bands there is a useful answer. For a deadline $u$,
compute the following estimate for each $0\le j\le u$.

1. Stop at $s=\min(u,S_j)$.
2. Multiply $2^k$ by $3^{s-j}/2^s$. This prices $s-j$ rises
   and $j$ falls, ignoring the added ones.
3. Take the largest of these estimates. Call it $E$.

**The largest value reached by the deadline lies between
$E/2$ and $9E/8$.** The [integer proof](../lean/Collatz/TimeEnvelope.lean)
works for every $k\ge500$ and every deadline. A
[written estimate](../research_report/fall_clock.md#removing-the-budget-restriction)
extends the same conclusion to $k\ge71$. In this range the
first successful time and the least possible number of falls
can be attained together at **every** target in reach. The
two-time rule also holds at any budget that sets a new peak record.

Why can we ignore the added ones for so long? Count them only on
the first walk to the record. It stays high and visits each input
at most once. The [small inputs](../lean/Collatz/ArcCount.lean)
on this one walk become sparse, so their total relative contribution
stays small regardless of how long the walk takes. The estimate can
fail for the height **at** the deadline. A path that reached one
long ago still contributes to the running record.

## Which clock should we use for landings?

For $F$, start at the **index** $i$ of $27i+20$. Compare
$M_F(k,j)=\max_i F^j(i)$ with $i$ restricted to $k$ bits.
At five bits and two landings, 30 wins with 98. On the original
numbers this is $830\to2369\to2666$ using eleven shortcut steps
and three falls. The original starting number can have $k+4$
or $k+5$ bits. [Lean tracks both possibilities](../lean/Collatz/TwoLandings.lean).

Why keep a size restriction? From the indices $83\bmod128$,
one landing misses precisely $1\bmod3$. Two landings can
reach **every** index. That permits prepending two jumps to
any trajectory. The prepended source may be very large. A
bound on the original source still carries information, even
when the restriction to one congruence has disappeared.

## What does this tell us about exceptionally high growth?

For $b+2\le k$ our [earlier test](coordinated_climbs.md#a-test-without-blocks)
now reads
$$
   M(k,k+3b)\ge \tfrac12\,3^k(9/8)^b
   \quad\Longleftrightarrow\quad S_b(k)\ge k+3b .
$$
The previous construction with $b=\lfloor(\log_2 k)/20\rfloor$
and $k+5b$ steps shows $S_b(k)\ge k+5b$ for almost all bit
lengths. It supplies many starts. The largest time might be
larger still.

**Open question** For arbitrarily large $k$, can we achieve
$S_b(k)\ge k+3b$ with $k/4500\le b\le k-2$? This would give
the fixed power gain in [the report](coordinated_climbs.md#why-three-saved-bits-matter).
The relation between attainable time and peak height also matters
at smaller budgets, where that exponent is out of reach.

## A converse without prescribing the number of falls

Set $\rho=\log_{3/2}3\approx2.70951$. Give $j$ falls a score
$S_j(k)-k-\rho j$. A fall in place of a rise costs a factor
of three in our estimate. An extra step at fixed fall count
buys a factor of $3/2$. Hence we need $\rho$ extra steps
per fall to break even. At $u=S_b$ the largest estimate is
$$
       3^k(3/2)^{\max_{0\le j\le b}(S_j(k)-k-\rho j)} .
$$
The [proof](../research_report/fall_clock.md#the-exponent-question-in-terms-of-time-nolean)
shows that beating $x^{\log_2 3}$ by a fixed power infinitely
often is **equivalent** to gaining a positive multiple of $k$
in this score for arbitrarily large $k$. To beat the rounded
$1.585$ by a fixed amount the limsup of the best score divided
by $k$ must exceed $(1.585-\log_2 3)/(\log_2 3-1)$.
This is a test for any proposed construction. It also lets us
study smaller gains without guessing the right time in advance.

## What happens if we keep ticking?

Keep the same band of starts and let the budget grow. Once a
row reaches 1, it goes to 2 and back, so each new fall costs
two steps. If the first arrival time was $t$ and there were
$e$ falls, that row now reads $s_b=2b+1+t-2e$ for $b\ge e$.
Its offset remembers how many more rises than falls it took
to get to 1.

The converse has a finite test. If $3S_b(k)+5k\le8b$ just
once, **every** start in the band reaches 1 by time $S_b(k)+100$.
A trajectory still above 32 needs too many rises to fit into
that short a time with $b$ falls. The final 100 steps suffice
for the small numbers. Thus the band converges iff the table
eventually advances by two each time. The [proof](../lean/Collatz/TerminalClock.lean)
does not tell us how soon a successful entry will appear.

## How long did the slowest start need?

Suppose $n\ge2$ is the first tick where $M_D(k,n)=1$.
Look at $S_{n-2}$ and $S_{n-1}$. By tick $n-1$ every row
is at either 1 or 2. The final tick costs two steps from 1
and one step from 2. Only the latter gives a first arrival.

* If the two times differ by one, the longest time to 1 is
  exactly $S_{n-1}+1$. One start maximizes both $e$ and the
  offset $t-2e$.
* If they differ by two, $S_{n-1}+1$ counts at least one
  extra step. No start maximizes both. In $[325,650)$ the
  two maxima would predict 93, while the actual longest time
  is 92. Lean checks [the whole example](../lean/Collatz/ClockExamples.lean).

A further [theorem](../lean/Collatz/TerminalOrder.lean)
gives the same formula in both cases,
$$
             \text{longest shortcut stopping time}=S_{n-2}+2.
$$
Its explicit hypothesis is that the product of the extra
factors $1+1/(3x)$ at odd inputs up to the first hit of one
is at most $4/3$ on each row. The [numerical proof](../research_directions/fall-clock-2026-12-14/RESIDUE.md)
uses an external record of ordinary stopping times. It explains
how a count of binary words controls the product even during
a very long excursion.

At five bits the first compressed column of ones is 29 and the
two times are 68 and 69. Start 27 takes **70 steps**, with 41
rises and 29 falls. This example and the test using the gap
of one have independent Lean proofs with no numerical premise.

**Open question** Does a gap of one occur for every convergent
band of $k$-bit starts with $k\ge2$? It does [through 28 bits](../research_directions/fall-clock-2026-12-14/terminal.txt).
The shifted interval shows why the actual endpoints matter.

## If some rows never reach one

Can the times alone tell a cycle from escape? For one fixed band
keep the multiplier of a row running to the latest time,
$$
                   Q_b=3^{S_b-b}/2^{S_b}.
$$
Each rise contributes $3/2$ and each fall $1/2$. This leaves
out the extra amount added on a rise. On a bounded path that
extra amount matters forever. On a path escaping to infinity
the total relative correction stays bounded by sparsity.
[Lean proves](../lean/Collatz/ClockLimits.lean) that $Q_b$ has
only two possible limits.

* If every row eventually repeats, $Q_b$ tends to **zero**.
  At least one entry must satisfy $2^{1000+k}Q_b\le1$.
  Conversely just one such entry certifies that every row has
  already repeated an input. This [Mathlib theorem](../lean-mathlib/CollatzAnalysis/SimpleResidue.lean)
  uses no external table.
* If even one row escapes, $Q_b$ tends to **infinity**.
  This is a statement about the whole infinite table.

In the first case the table eventually obeys $S_{b+q}=S_b+p$.
Think of one actual lap with $p$ steps and $q$ falls, possibly
covering a cycle several times. Its rate $p/q$ is the **largest**
number of steps per fall of any reachable cycle. It is two when
everyone reaches one. Otherwise it lies strictly between $8/3$
and $\log_{3/2}3$. Even if the winning start changes repeatedly,
the [rule for maxima](../lean/Collatz/EventualShift.lean)
still applies. The [report](../research_report/fall_clock.md#reading-cycles-and-escape-from-times-alone)
proves these distinctions without imposing a period bound.

## Why some words reach a higher peak sooner

For a moment follow a **single** start $x$. Stop after $n$
shortcut steps at $z$, and write $Y$ for the largest state
seen, including both endpoints. Let $H$ be the number of rises
and $E$ the number of falls.

A path with all rises before all falls is easy to read. At the
peak the state plus one is $(3/2)^H(x+1)$, and tracing the
halvings back from the end gives the peak $2^E z$. The two
calculations have to agree. How far off are they for other paths?

At each cut, count the falls on its left and the rises on its
right. Let $d$ be the smallest total. This counts the fewest
parities to change to get a word of the form $11\ldots100\ldots0$.
The lengths of the two parts may change. The altered word
need not arise at the same start. [Both estimates](../lean/Collatz/WordShape.lean)
overpredict the height by a factor between $(3/2)^d$ and $2^d$,
using $Y+1$ for the estimate from the left and $Y$ from the right.

There is a useful consequence for the **elapsed time**. Write
$\alpha=\log_2(3/2)$ and $\kappa=\log_2 3$. Multiply the
estimate from the left by the estimate from the right raised to
$\alpha$. The counts combine to give $H+E=n$. Thus
$$
 (3/2)^{\kappa d}
 \ \le\ \frac{(x+1)(3/2)^n z^\alpha}{(Y+1)Y^\alpha}
 \ \le\ 2^{\kappa d}.
$$
The [Mathlib proof](../lean-mathlib/CollatzAnalysis/PeakLoss.lean)
uses logarithms. If $z=1$, this bounds the peak in terms of
the starting value and how long the walk took to finish.
Even with $d$ unknown, the middle expression is at least one.

**When is it exactly one?** Precisely for a climb followed by
a descent, allowing either part to be empty. For a nonempty
climb to $2^E$ and then a descent to 1, the allowed $E$ are
the odd multiples of $3^{H-1}$. The unique start is
$2^H(2^E+1)/3^H-1$. For instance $151$ rises three times to
$512$ and falls nine times to one. The [classification](../lean/Collatz/OneClimb.lean)
explains why longer perfect climbs cost so much time to finish.

## Can we read the time of the peak from the word?

Use $h_i$ for the number of rises in the first $i$ steps.

* The time $C$ maximizes the multiplier $U_i=3^{h_i}/2^i$.
  It treats each rise as multiplication by $3/2$.
* The first time $A$ maximizing $2h_i-i$ treats each rise
  as a doubling. This is also the first cut with $d$ mistakes.
* The first actual peak time $P$ lies between them. Indeed,
  before $C$ the multiplier alone guarantees a higher state at
  $C$. After $A$ even doubling at every rise cannot do better
  than the state at $A$.

| $x$ | $n$ | $C$ | $P$ | $A$ | $Y$ | $d$ |
|---:|---:|---:|---:|---:|---:|---:|
| 151 | 12 | 3 | 3 | 3 | 512 | 0 |
| 27 | 70 | 45 | 45 | 45 | 4616 | 20 |
| 387 | 36 | 2 | 29 | 36 | 890 | 13 |

The last row gives 872, 890 and 566 at the three times.
[Lean checks](../lean/Collatz/PeakPosition.lean) both strict
inequalities in the bracket. It also proves $H-2d\le P\le H+d$.

A better score charges each early fall one bit, each late rise
$\alpha$ bits. Its minimum $\delta$ occurs at $C$, since
$\log_2 U_C=\alpha H-\delta$. For 27 there are 12 early falls
and eight late rises there. The crude cost is 20, the weighted
cost about 16.68. The two endpoints now give
$$
            xU_C \le Y \le z U_C/U_n.
$$
For 27 this predicts an interval from about 4266 to 5114.
Its width as a factor is the residue $z/(xU_n)$, about 1.199.
Unlike the unweighted estimate, this need not deteriorate as
the number of misplaced steps grows.

**How to compute it on compressed blocks.** Store the counts
and best cut of each block. A cut in the left block must pay
for every rise in the right one. A cut in the right block must
pay for every fall in the left one. Take the cheaper option,
keeping the earlier cut on a tie. The [report](../research_report/fall_clock.md#the-cost-of-the-order-of-a-word)
explains how this works for both scores and which conclusions
are independent of the delay record.

## Can an integer counter select the peak?

There is a practical consequence of reusing the power comparisons
from the cycle proofs. Consider one interval of $n$ shortcut steps
during which every halving **lands** at or above $N$. Rises may
start lower. For $n\le L$ in either row of the table below, we can
compare **any two states** by keeping a counter that starts at zero.

| Floor $N$ | Allowed length $L$ | Add on a rise | Subtract on a fall |
|---:|---:|---:|---:|
| $2^{64}$ | $2^{33}$ | 232,565,518 | 397,573,379 |
| $2^{71}$ | 114,208,327,603 | 3,853,041,921 | 6,586,818,670 |

The larger counter value wins. **On a tie the earlier time wins.**
The first counter fits in signed 64 bits. The second has magnitude
below $2^{70}$. These sizes refer to the counter only. Reading
the parities still requires the trajectory or another way to
find its word. The [proof](../lean/Collatz/IntegerScore.lean)
uses an upper fraction $p/q$ for $\log_2 3$, so the changes
are $p-q$ and $-q$. Over a run of $a$ rises, add $a(p-q)$
at once. Only the top of the run can improve the score.

**Why do small corrections never change the order here?**
Suppose a segment with multiplier below one ends no lower than
it began. Then the added ones must recover the loss. Each
halving from $v$ retains slightly more than half the shifted
height $v+1$. Since $v\ge2N$, the possible saving is too small
even for the [closest powers](../lean-mathlib/CollatzAnalysis/ScoreRanges.lean)
in the stated range. A similar argument gives exact comparisons
with $2^a3^g$ times the initial **shifted** value when $n+a\le L$.

### Keeping just one candidate per block

Let $R(k,u)=\max_{t\le u}M(k,t)$. To extend the deadline
from $a$ to $a+n$, start the counter at zero on each row at
time $a$. Retain the actual state at the first highest score.
Take the larger of the best retained value and $R(k,a)$.
This is **exact**, for every deadline built from such blocks,
if $k\ge64$ in the first row of the table or $k\ge71$ in the
second.

A losing row might reach small values quickly. That is harmless.
To see why, consider the earliest time at which anyone sets the
new overall record. On its winning row every step after the
start is above the band, right through the record. The counter
agrees up to that point. Any higher score replacing it later
already guarantees a higher actual value. This is the
[block theorem](../lean/Collatz/PeakRecords.lean). It selects
a candidate on every row. It does not remove the exponential
number of possible starts or recover a single column that is
below a previous record.

## What about the first time a number decreases?

[Terras](https://doi.org/10.4064/aa-30-3-241-252) asked if the
first prefix with multiplier below one is exactly the first drop
below the start. The key is **first**. From 7, both tests first
succeed at step 7. At step 8 the multiplier is still below one
and the actual value is 8.

Through either allowed length, the [two searches](../lean/Collatz/CoefficientSearch.lean)
agree for every start at least the corresponding floor. Before
the first drop every state is at least the starting value.
If a drop occurs, the multiplier must contract. The searches
can also both report no drop. For all starts $x\ge2$ through
10,439,860,590 steps, we recover the time bound of
[Gurwell](https://doi.org/10.5281/zenodo.22022716) under
[Rozier and Terracol's published small-start result](https://arxiv.org/pdf/2502.00948v5#page=17).
The [report](../research_report/fall_clock.md#when-the-word-orders-every-pair)
compares these claims and explains how to get arbitrarily large
square-root ranges without a table.

**Open question** Do the two first times agree for every start
and every search budget? A positive answer would still leave
open the existence of a drop for an arbitrary start.

## Can we use the same counter at every bit length?

Yes. The following rule works without assuming the Collatz
conjecture or a published table of delay records. It uses
[one small native check](../lean/Collatz/ScoreNative.lean).

1. Split time at the deadlines you care about. Subdivide until
   every block has at most 2,500 shortcut steps.
2. On each row reset the counter to zero at each block boundary.
   Add 232,565,518 per rise and subtract 397,573,379 per fall.
   Retain the value of the orbit at the **first** largest
   score in the block, allowing time zero of the block.
3. Keep the greatest retained value over all starts and all blocks
   up to each deadline, including the initial maximum $2^k-1$.
   This gives $R(k,u)$ at that deadline.

The [example program](../research_directions/fall-clock-2026-12-14/counter.py)
takes whole runs at once. From 387 in 36 steps it selects 872
at step 2. This row reaches 890 at step 29. That miss cannot
affect the answer for the nine-bit band, where 511 reaches
19,682 at step 9.

With the [reported delay input](../research_report/fall_clock.md#one-counter-for-all-bands)
one may use blocks of $2^{33}$ steps everywhere. Without that
input the longer blocks are still proved below 19 bits and from
64 bits on. The 64-bit storage guarantee applies to the signed
score. We still need exact orbit arithmetic and a way to choose
which starting rows to follow.

## Can we discard almost all starts before following the long part?

Yes, for the **running maximum**. We even know which familiar
list to use. Take all starts in $[2^{k-1},2^k)$ that have not
dropped below their own starting value by step $k-1$. These are
exactly the places where the [modified map](../lean/Collatz/Modification.lean)
in Chapter 7 changes the rule, for $k\ge2$. Keep $3^k-1$ as
the initial record. At **every** later deadline it suffices to
look at the original, unchanged trajectories of this list.

Here is how to construct a smaller list when we are given $r$
more steps after time $k$. Imagine the $k$-bit starts arranged
in rows, with one shortcut step per column. A new winner must
beat the entire rectangle of earlier entries.

### Use both signs

Start $x$ at 27 in the five-bit band. Put the distance
$32-x=5$ on a second row. In the second row subtract one
at odd inputs in place of adding one. The sum is even
until we use all five bits.

| Step | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| $T$ from 27 | 27 | 41 | 62 | 31 | 47 | 71 |
| Minus rule from 5 | 5 | 7 | 10 | 5 | 7 | 10 |
| Sum | 32 | 48 | 72 | 36 | 54 | 81 |

If both inputs are odd the added and subtracted ones cancel.
Thus at step $i\le k$ the sum is exactly $2^{k-i}3^{h_i}$ where
$h_i$ is the number of rises. The second row stays positive.
That gives an [integer ceiling](../lean/Collatz/DyadicPair.lean)
on the first row.

### Two reasons to discard a start

* A later record winner cannot go back below $2^k$ on the way.
  Combining this with the ceiling forces $3^{h_i}>2^i$ on
  **every** nonempty prefix through step $k$.
* At step $k$ the shifted value $T^k x+1$ is at most $3^{k-e}$
  if $e$ falls have occurred. The best possible $r$ steps multiply
  that value by $(3/2)^r$. We must beat the shifted record $3^k$.
  This forces $3^e<(3/2)^r$.

We can safely use both tests on just the first $k-1$ bits.
Each surviving word identifies one start. At length $d=k-1$
there are at most $2^{19d/20}$ of them, by a [Lean count](../lean/Collatz/RecordTree.lean).
With $r$ fixed, there are only polynomially many in $k$ because
only a bounded number of positions can be falls. For unrestricted
deadlines the number can still be enormous.

### A calculation with 64-bit starts

Suppose we want the greatest value reached through step 73.
After step 64 there are nine steps left. Three early falls
could still be recovered. Four would cost $3^4=81$ while
$(3/2)^9$ is less than 39. The [counting table](../lean/Collatz/RecordCount.lean)
leaves **37,694** starts out of $2^{63}$. The [tree](../lean/Collatz/RecordNodes.lean)
carries along the state at the cut, so there is no need to
replay each start from time zero.

[Lean verifies](../lean/Collatz/SixtyFour.lean) that the first
maximum is at step 73. One witness gives
$$
 T^{73}(18045084708591108095)
   =14347569155284272339461489915042.
$$
In this proof the witness uses kernel reduction and the upper
bound uses a short native computation. [A second proof](peak_interval.md)
uses kernel reduction for both. It identifies the whole interval
of table sizes with the same peak. This is an exact statement about
iteration height, independent of how long the orbits take
to reach one. [Reproduce the other examples](../research_directions/fall-clock-2026-12-14/README.md#search-by-deadline).

**Open question** How much further can one reduce the list
for all deadlines by comparing the actual states on different
rows, including arrivals at different times?

## Who got there first?

Two rows can reach the same state at different times. From that
point on both follow the same path. For the running maximum we
can discard the later arrival. For a tie keep the smaller start.
If we have already seen a state on the **same** row we can also
discard the new arrival. Try this with every start below 32,
including zero.

| Clock | Last step adding a new state | Number of different values at least 32 | Highest value |
|---|---:|---:|---:|
| Shortcut | 55 | 64 | 4616 |
| One fall | 20 | 21 | 2308 |
| Landing | 9 | 9 | 1154 |

[Reproduce the table](../research_directions/fall-clock-2026-12-14/frontier.txt).
The maximum and the last new state measure different things.
On the shortcut clock, 31 reaches 4616 at time 42. There are
still new states to discover on the way down. A single step
with no new state would end the search. A whole stretch with
no new **record** does not suffice.

### Can we use all starts below the edge?

Yes, for the shortcut and the running maximum. Anything below
half the edge can at most double at the first step. Its next
state is already present at time zero. Thus the [first arrivals](../lean/Collatz/FirstBand.lean)
outside the initial interval all come from the top bit-length
band. A surviving row at time $t$ has survived every earlier
comparison. If a rival could beat it at any such comparison,
that rival could follow the remaining steps too.

At 20 bits, 14,990 starts pass the multiplier test for late
records. Just 6,570 stay above the band through step 20,
and only 3,786 contribute a new state then. The second test
alone cannot improve the order of magnitude of the first.
[Five initial rises](../lean/Collatz/AboveBand.lean) suffice to
embed every active word of length $d$ in an example that passes
the height test at $d+7$ bits.

### One count, three clocks

Let $V(t)$ count all distinct states seen through step $t$.
The number added at each step never increases. It eventually
becomes a constant $a$, so for some $s$ we have
$$
                    V(s+n)=V(s)+an .
$$
The [general proof](../lean/Collatz/NewStates.lean) works
for every map on the natural numbers. Group escaping rows
together if they ever meet, even at different times. There
is exactly one permanent winner per group. These groups are
what $a$ counts. In particular, $a=0$ means every row
eventually repeats. This allows cycles other than the usual one.

The [three clocks](../lean/Collatz/SameRate.lean) have **the
same slope** for a common starting interval. The first fall
after a meeting synchronizes the two fall-clock paths. Taking
the next landing works the same way. The times of this meeting
on the two rows may still be very different. Changing to
indices $F$ also changes the starting set. See [how far we
need to enlarge it](../lean/Collatz/IndexRate.lean).

### How much height is needed for escape?

If even one $k$-bit start escapes, then for **every** $m$ the
band must reach at least $32^m$ by shortcut step
$29^m+2\cdot27^m+1$. Missing just one of these deadlines proves
the whole band bounded. The [proof](../lean/Collatz/VolumeHeight.lean)
counts the possible images after $5m$ steps of **all** values
below $32^m$. A small set of images cannot supply many new states.

**Open question** As we let the starting interval grow, what
fraction of its size do the additional states represent?
For example, the shortcut searches through 20 bits suggest
roughly 59 extra states per 100 starts. The infinite-horizon
question is sensitive even to a single escaping start.

## A limit we can prove without assuming convergence

Count **destinations**, once each. Start the shortcut from
all integers $0\le x<N$. Include time zero and keep every
column up to time $h$. The number of different states you
see, divided by $N$, tends to a common finite constant $C$
as $N,h\to\infty$ with $h^{20}/N\to0$.

For instance, try $N=2^k$ and either $k$ or $k^2$ steps.
The actual sets at those two deadlines can be different.
Their difference in size, divided by $2^k$, tends to zero.
The [proof](../research_report/fall_clock.md#a-limit-law-for-the-union-of-growing-columns)
and [Mathlib theorem](../lean-mathlib/CollatzAnalysis/VolumeLimit.lean)
allow individual trajectories to escape.

How do you count distinct values when so many paths meet?
Start at a possible **destination** $y$. Keep the largest
multiplier of any path of at most $t$ steps leading to $y$.
Write this as $U_t(y)$. The empty path gives one. For a
last step from $2y$ we multiply by $1/2$. An odd predecessor
is possible exactly for $y\equiv2\bmod3$, and then we
multiply by $3/2$. Look back one step less from each of
these predecessors and take the maximum.

If $2^t$ divides $N$, the destination appears exactly when
$y<NU_t(y)$. For example, take $N=8,t=1$. Only the targets
congruent to 2 modulo 3 can use a multiplier above one.
In the range $8\le y<12$ this gives 8 and 11. The table
contains ten values in all.

The [integer profile](../lean/Collatz/InverseProfile.lean)
stores $2^t U_t$. It repeats modulo $3^t$. For $N$ a multiple
of $6^t$, the exact count per start is the **average** of
$U_t$ over that period. Taking the supremum over all $t$
gives $C$. The [finite table](../research_directions/fall-clock-2026-12-14/profiles.txt)
already gives $C>1.5$ at step 12. A [compressed tree](../lean/Collatz/TernaryProfile.lean)
checks the integer count in the kernel. The earlier estimate
near 1.589 comes from a different experiment, following small
bands until no new values appear.

To see why the growing deadline works, return to the forward
paths. Each late discovery required earlier discoveries at
every step from that start. The binary prefix estimate limits
these sources. It lets us use a fixed number of early columns
to approximate all the allowed deadlines, with an error that
can be made arbitrarily small.

For a question between counting and taking a maximum, we can
ask how many different states reach at least twice the initial
cutoff. Just clip each multiplier at two before averaging.
This gives the limiting count **below** twice the cutoff.
Subtract from $C$ to count the rest. The
[height theorem](../lean-mathlib/CollatzAnalysis/HeightSample.lean)
works at any positive rational multiple of the cutoff.

## How rare are very high states?

Suppose we ask for different states at least a hundred
times the starting cutoff. In the growing-window limit,
there is at most **one per hundred starts**. More generally
the number above $s$ times the cutoff, divided by the cutoff,
has limiting value $E(s)\le 1/s$ for rational $s>0$.
All distinct states together give $3/2<C\le2$.

Look back one step from a destination. The even predecessor
is always possible. The odd one is possible a third of
the time. We count a destination only once, so adding
both contributions can only overestimate the count.
The resulting inequality for $s\ge1$ is
$$
 E(s)\le \tfrac12 E(2s)+\tfrac12 E(2s/3).
$$
Try substituting $1/s$ on both sides. You get equality.
The [proof](../research_report/fall_clock.md#how-many-states-reach-very-high-levels)
uses induction on the inverse depth before taking limits.
The ceiling leaves room for a few enormous records.

## Two ways of seeing the same far tail

For each threshold $s$ we can now ask two questions.

* How many distinct values per start lie above that height
  in the growing-window experiment? This is $E(s)$.
* How often does a ternary residue admit **some** path of
  multiplier above $s$? Use roots modulo $3^t$ for paths of
  at most $t$ steps. The limiting fraction is $P(s)$.

There is one $K\in[0,1]$ with
$$
                 sE(s)\longrightarrow K,\qquad
                 s^2P(s)\longrightarrow K.
$$
The order is important. First take the limits defining
$E$ and $P$ at fixed $s$, then let $s$ grow.

Here is the idea of the [proof](../research_report/fall_clock.md#two-tails-with-one-coefficient).
Plot $sE(s)$ against $\log s$. The inverse branches now move
by fixed distances to the right and left. Their weighted
comparison controls the average on intervals of each of these
lengths. Integer combinations give arbitrarily **short**
intervals because the two distances have irrational ratio.
That pins down the limiting value. To see why the second
limit follows, increase $s$ by a little. Only roots above
the original threshold can lose excess, and each one that
remains above the new threshold loses the full increase.

## Why there really is a tail

The answer is stronger. **$K\ge1/4000$**, so $E(s)\sim K/s$
and $P(s)\sim K/s^2$. The point of the bound is to rule out
zero. It gives no accurate numerical estimate of $K$.

Think of a word as a string of rises and falls. Give each
rise weight $3/4$ and each fall weight $1/4$, and multiply
the weights. A word of multiplier $\lambda$ with $h$ rises
then has weight $\lambda^2/3^h$. Its possible destinations
fill one residue class of proportion $1/3^h$. When we add
weights of words with $\lambda$ between 16 and 32, for
example, we have to check how many times we have counted
the **same** destinations.

Use a simple rule. Start with zero points, earn one on a
rise and spend two on a fall. Never go into debt. Stop at
a specified number of rises. At least a fifth of the total
weight survives this test for every choice of that number.
At common rise count and length the surviving words have
different classes. To compare *different* rise counts,
keep every hundredth count. A much longer path can share a
class with a shorter one, but winning enough points at the
beginning sharply limits how many endings it can have.
We can afford to discard every overlap and still keep
at least a tenth of the weight at each selected count.

The [proof](../research_report/fall_clock.md#why-the-common-coefficient-is-positive)
sums over all factor-of-two ranges. It uses the existence
of the [joint limit](../lean-mathlib/CollatzAnalysis/MultiplierTail.lean).
Knowing only that a limit exists would allow it to be zero.
Knowing only the lower bound on the sum would leave room for
oscillations in the two tails. The Lean proof starts with the
[score](../lean/Collatz/WordCredit.lean) and ends with the
[two positive limits](../lean-mathlib/CollatzAnalysis/PositiveTail.lean).

## A time scale for seeing high values

How long does it take to see the tail at height $s$ times
our starting cutoff? At a fixed time budget $t$, let the
starting interval grow. Write $E_t(s)$ for the resulting
number of distinct states per start on or above that scale.
One way to see the time scale is to plot $sE_t(s)$ against
$\log s$ for successively larger $t$.

There is a dividing line
$$
     \log s=\gamma t,\qquad
     \gamma=\tfrac34\log 3-\log 2\approx0.1308.
$$
Far enough below it the normalized count approaches $K$
as $s$ grows. Far enough above it the normalized count
approaches zero. Here **far enough** means the distance
in the plot divided by $\sqrt{t+1}$ tends to infinity.
The same holds for the normalized fraction of inverse roots
$s^2P_t^>(s)$. The [Lean proof](../lean-mathlib/CollatzAnalysis/DepthRate.lean)
gives explicit bounds for every finite $t$.

The idea is to compare what becomes possible when we give a
path more time. If either predecessor improves, the maximum
over them can increase by at most the sum of the two
improvements. In the scaled plot this compares gains one
step apart using weights $1/4$ and $3/4$. A quadratic has
an [exact average](../research_report/fall_clock.md#why-a-quadratic-suffices)
under this comparison. Its center moves by $\gamma$ each step.

## Zooming in on the transition [NoLean]

Zoom in by putting $\log s=\gamma t+z\sqrt{vt}$, with
$v=3(\log 3)^2/16$. The [transition curve](../research_report/fall_clock.md#the-normal-transition-between-the-two-regimes-nolean)
has the shape of a normal upper tail. At $z=0$ the
normalized counts tend to **half** their value well below
the dividing line. To get the shape we can expand the step
comparison over many steps. It is the expansion that has
binomial weights. The Collatz trajectories remain deterministic.

## The precise binomial input

Here is a way to read the [Lean theorem](../lean-mathlib/CollatzAnalysis/Transition.lean).
Toss a coin $n$ times with a $3/4$ chance of heads.
For $h$ heads the score is $h\log 3-n\log 2$.
Suppose the chance of scoring at least
$\gamma n+u\sqrt{n+1}+o(\sqrt n)$ tends to $q$.
Lean proves that at this same scale of **log height**, each
normalized statistic tends to $Kq$. We can even use a
different small error in the requested height.

The [classical binomial limit](../research_report/fall_clock.md#what-lean-needs-from-the-binomial-law)
is the explicit premise `Visits.BinomialLimit`. At the
center a [direct pairing proof](../research_report/fall_clock.md#a-direct-proof-at-the-center)
gives $q=1/2$ without any input. The [finite comparison](../lean-mathlib/CollatzAnalysis/BinomialBounds.lean)
uses no limit theorem. It accounts for the fact that different
inverse paths can reach the same root.

## A high count with no rounding of the question

Start every row below $16^n$. Give it $4n$ steps. Count
each **different** value at least $27^n$ in the entire table
once. Call that count $H_n$ (`Table.central`).

For $n=1$, only the last row contributes. On it we see
$15,23,35,53,80$. Circle 35, 53 and 80. The [first five
examples](../research_directions/height-front-2026-12-14/central.txt) are

| $n$ | Starts | Steps | Threshold | $H_n$ | $H_n(27/256)^n$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 16 | 4 | 27 | 3 | 0.31641 |
| 2 | 256 | 8 | 729 | 26 | 0.28922 |
| 3 | 4,096 | 12 | 19,683 | 229 | 0.26866 |
| 4 | 65,536 | 16 | 531,441 | 2,151 | 0.26616 |
| 5 | 1,048,576 | 20 | 14,348,907 | 20,360 | 0.26570 |

**Theorem.** $H_n(27/256)^n\to K/2$. The
[Lean proof](../lean-mathlib/CollatzAnalysis/BinomialMidpoint.lean)
includes the midpoint limit for the biased coin.
The small table illustrates the normalization. It gives no
error bar for $K$.

Why 27? On the log scale, the threshold at the center
is $N\exp(\gamma t)$. Put $N=2^t$ and $t=4n$.
The powers of two cancel, giving exactly $27^n$.
This grows like $N^{1.18872\ldots}$. The exponent concerns
a distribution of many distinct values. A single long
climb already gives a larger exponent for the maximum.

## Why the profile works for an actual table

Compare all $2^t$ starts and all $3^t$ destination residues.
Trying to round one count in each of the $3^t$ classes
would give an error larger than the starting set.

Instead add parity words one by one, starting with words
having the fewest rises. A word with $h$ rises allows one
class modulo $3^h$ (`ResidueProduct.Root`). Earlier classes
either cover the entire class or miss it. The word can
therefore add just one interval of a progression, extending
the old cutoff if it helps.

At each length, far fewer words can reach a very high level.
Under the weights $\lambda/2^i$ for a word of length $i$
and multiplier $\lambda$, the number of rises has a binomial
distribution. The [largest mass](../lean-mathlib/CollatzAnalysis/BinomialPeak.lean)
is at most $2/\sqrt{i+1}$. This saves the factor we need.

In fact, for any $N>0$ and $s\ge0$, let $H$ be the number
of distinct values at least $sN$ through step $t$. Then
$$
 \left|sH/N-sE_t(s)\right|
 \le \frac{120\cdot2^t}{N\sqrt{t+1}}+\frac{5t\,2^t}{N^2}.
$$
[The proof](../research_report/fall_clock.md#high-values-in-an-actual-table)
works at all heights at once. All the profile limits for
the scaled count carry over if $2^t/(N\sqrt{t+1})\to0$.
For $N=2^k$ we can even take $t=k+\lfloor c\log_2 k\rfloor$
for any fixed $0<c<1/2$.

The same comparison can charge $y$ for each value $y$.
The resulting [sum of heights](../research_report/fall_clock.md#one-estimate-for-counts-and-sums)
is governed by $Q_t$, the profile average of $U_t^2$.

**Open question** How far can this estimate of the central
count be extended past the binary precision of the starts?

## Almost all the values carry half the sum

Imagine sorting the different entries in the table and
throwing the largest ones away. Could we lose half the sum
while keeping nearly all the entries?

**Theorem.** Take $256^n$ starts beginning at zero, give
each $8n$ shortcut steps, and keep the starting column.
Count every different value once. Keeping only values
**strictly below** $432^n$ leaves a proportion tending to
one by count and one half by sum. [Lean checks both](../lean-mathlib/CollatzAnalysis/HalfHeight.lean).
Here are the [first two splits](../research_directions/height-front-2026-12-14/central.txt).

| Starts | Steps | Cut | Values kept | Sum kept |
|---:|---:|---:|---:|---:|
| 256 | 8 | 432 | 318 of 376 | 53,225 of 112,993 |
| 65,536 | 16 | 186,624 | 90,515 of 100,002 | 4,776,454,074 of 9,661,510,581 |

We can explain this by charging each value $y$ a fee equal
to its height, with a cap of $Ne^x$. Raising $x$ slightly
increases the fee only for values above the cap. This is
exactly where the earlier **count** of high values helps.

In the inverse profile the capped sum, scaled by $N^2$, is
$$
 J_t(x)=\tfrac12\operatorname{avg}\big[U_t^2-(U_t-e^x)_+^2\big].
$$
The derivative is the familiar $e^xE_t(e^x)$. On the long
interval from $0$ to $\gamma t$ it is close to $K$ away
from the ends. Farther to the right it becomes small. In
the actual table we must subtract the capped fees of the
discarded values. That correction and the rounding error are
both small compared with $tN^2$ when $2^t=o(N\sqrt{t+1})$.

As a result, the share of the sum below $Ne^{bt}$ tends to
$b/\gamma$ for $0\le b\le\gamma$. Taking $b=\gamma/2$
explains the unusual cutoff above. Even the discarded
count grows as $K(4096/27)^n$.

### Which mean are we taking?

The sum of the distinct values is asymptotic to
$\gamma KtN^2$. There are about $CN$ of them, so the
mean is about $(\gamma K/C)tN$. If we keep only values at
least $R=Ne^{bt}$ with $0<b<\gamma$, their mean is about
$(\gamma-b)tR$. Both unknown constants have canceled.
See the [proofs](../research_report/fall_clock.md#two-different-means).

## Write the time on each entry

In the sorted list put the **first** column number $j$ next
to each $y$. Here is a test that uses both numbers. With
$N=2^t$ starts and $t$ steps keep $y$ precisely when
$$
                      16^j y^4<27^j N^4 .
$$
The sum kept is asymptotically **half** the total sum of
the different values. Even if we stop keeping entries
halfway through the time allowed, we get a quarter of the
full sum. The [Lean theorem](../lean-mathlib/CollatzAnalysis/OwnHeight.lean)
works for any fixed fraction of the deadline.

At $N=16$ the entries new in column one are 17, 20 and
23. Only 17 passes. The next columns add 26 and 35,
then 53, then 80. None of those pass. Together with the
initial 120 we kept 137 of 374 units of height. See
[the example](../lean/Collatz/DiscoveryHeight.lean).

### Follow the sloping line

The test just says $y<Ne^{\gamma j}$. Draw time horizontally
and $\log(y/N)$ vertically. The line of slope $\gamma$
runs through the middle of the height **weight** at late
discovery times. Earlier we put a horizontal line halfway
up the plot. Now the line rises with time.

Take $256^n$ starts. The rising line reaches $432^n$ at
column $4n$. In the limit, cutting at $432^n$ gives half
the sum in two separate experiments.

1. Keep only values **first seen** at step $4n$.
2. Use all different values through step $8n$.

Both [limit statements](../lean-mathlib/CollatzAnalysis/MidColumn.lean)
are checked. Here are the [small cases](../research_directions/height-front-2026-12-14/discoveries.txt).
In the first experiment the first two proportions even move
away from the limit.

| $n$ | New at $4n$, sum below / total | Through $8n$, sum below / total |
|---:|---:|---:|
| 1 | 2,643 / 9,198 | 53,225 / 112,993 |
| 2 | 90,427,546 / 425,013,182 | 4,776,454,074 / 9,661,510,581 |

### One column or many?

The best inverse multiplier at depth $i$ is $U_i$. Its
mean square divided by two predicts the sum of all heights
through time $i$ in units of $N^2$. The increase from $i$
to $i+1$ predicts just the sum first discovered at $i+1$.

These predicted increases can only go down. The two
predecessor branches contribute weights $1/4$ and $3/4$
after squaring. They add to one. A competition at the
same root can only lose weight. Since the average increase
tends to $\gamma K$, so does each increase. Apply the same
reasoning to the gains below and above the cut separately.
This gives a [binomial comparison](../research_report/fall_clock.md#a-distribution-for-one-column)
with an error tending to zero at all heights at once.

| Statistic | A sufficient condition as time grows |
|---|---|
| Sum first discovered at step $i+1$ and its height distribution | $2^i=o(N)$ |
| Scaled number of different high values through step $t$ | $2^t=o(N\sqrt{t+1})$ |
| Sum through step $t$, with a different cut at every discovery time | $2^t=o(tN)$ |

The last line is possible because the rounding errors form
a geometric sum. For $N=2^k$ we may take
$t=k+\lfloor c\log_2 k\rfloor$ with any fixed $0<c<1$
for this last comparison. The [joint law](../research_report/fall_clock.md#a-different-cut-at-each-step)
says how the weight is shared across time and height.
For the full normal distribution of fluctuations we use
the classical binomial central limit theorem
outside Lean. The integer half-sum test uses a direct proof.

**Open question** Does the first line still hold with just
one period of starts, $N=2^{i+1}$?

## Two tests give four equal shares

Use the same $256^n$ starts and $8n$ shortcut steps as
before. Every distinct $y$ has a first discovery time $j$.
For $N=256^n$ put two yes/no questions to each entry.

1. Is it below $432^n$?
2. Does it satisfy $16^j y^4<27^jN^4$?

**Theorem.** Each of the four possible answer pairs
accounts for one quarter of the total sum in the limit.
Here are the [first exact sums](../research_directions/height-front-2026-12-14/discoveries.txt).

| $n$ | Both | Fixed only | Moving only | Neither |
|---:|---:|---:|---:|---:|
| 1 | 40,296 | 12,929 | 2,304 | 57,464 |
| 2 | 2,957,673,520 | 1,818,780,554 | 264,729,346 | 4,620,327,161 |

Try to predict the answers using just $j$. Give the same
answer to the entire group of entries discovered at the same
time. Each incorrect answer costs the value $y$.

For the fixed test, answering yes through step $4n$ and no
afterward works well in the limit. The weight of errors is
a vanishing fraction of the total. This is the [finite estimate](../research_report/fall_clock.md#a-finite-bound-for-the-fixed-test).
It works at **any** time cut if we move the corresponding
height cut along with it.

For the moving test **every** rule based on the discovery
column gets half the weight wrong in the limit. Even allow
the best yes/no choice after adding up both sides in each
column. Near the center of the binomial distribution each
side contributes about half the weight on average, and
[the errors are controlled in absolute value](../research_report/fall_clock.md#any-forecast-for-the-moving-test).
The optimal error fractions for the two small examples above
are only 8.8% and 11.1%.

It follows that the two tests disagree on half the weight in
the limit. Each also accepts half. This proves the equal
quarters. See [all four Lean limits](../lean-mathlib/CollatzAnalysis/TwoTests.lean)
and [the worked example](../lean/Collatz/FourGroups.lean).

### The size of the prediction error

In the first test there is a more precise answer. For $t=8n$
even the best time rule has error fraction asymptotic to
$\sqrt{v/\pi}/(\gamma\sqrt t)$. The simple halfway rule has
the same leading term. Only times within order $\sqrt t$ of
the cut contribute significantly.

A [small checked example](../lean/Collatz/BestCut.lean) shows
why this is surprising. For $N=16,t=4,k=2$ the halfway
rule costs 84. Optimizing each column costs 23. In an
interior column with $k/t\to a\in(0,1)$, both error
fractions multiplied by $\sqrt{t+1}$ tend to
$\sqrt{2av/\pi}/\gamma$ when $2^t=o(N\sqrt{t+1})$.

Why the same constant? Near the crossing, changing the
answer helps very little. Away from it, the simple rule
already has a small cost. An [estimate for adding those
errors](../research_report/fall_clock.md#summing-small-errors-near-a-moving-center)
makes this precise. [The proof](../research_report/fall_clock.md#two-endpoints-price-a-prediction)
computes the answer by looking at just two times of the
comparison walk. It uses [Stirling's formula in Lean](../lean-mathlib/CollatzAnalysis/StirlingCenter.lean).
The [alternative argument](../research_report/fall_clock.md#the-best-time-rule-for-a-fixed-cut)
uses the classical normal limit outside Lean.

## The four largest entries

Take the table with starts $0,\ldots,2^t-1$ and columns
$0,\ldots,t$ of the shortcut. We know its maximum $3^t-1$.
Delete just the last row. How far does the maximum drop?

For $t=4$ the row we removed is $15,23,35,53,80$. It
takes **all three** values at or above 27 with it. The
remaining maximum is 26, reached in two steps from 11.

[The same thing happens for every $t\ge2$](../research_report/fall_clock.md#the-last-three-entries-of-one-row).
The last row supplies the three largest values and every
occurrence of them. The new maximum after deletion is
$3^{t-1}-1$. See the [Lean proof](../lean/Collatz/ThreeHigh.lean)
and [Chapter 14](../lean/book/Chapter14.html).

The key is that the starts contain whole repetitions of
every parity word up to length $t$. If the word has $s$
rises and there are $j$ steps left, its destinations are
strictly below $2^j3^s$. To see $3^{t-d}$ with $f$ falls
we need $j+3f<3d$. For the highest cutoff $d=1$, we can
afford no falls and at most two unused steps.

## How many entries come close?

Here are [exact counts](../research_directions/height-front-2026-12-14/near.txt).
Each column in the display counts the different values at
least as high as its heading, including all earlier steps.

| $t$ | $3^{t-1}$ | $3^{t-2}$ | $3^{t-3}$ |
|---:|---:|---:|---:|
| 4 | 3 | 14 | 20 |
| 8 | 3 | 26 | 133 |
| 12 | 3 | 37 | 229 |
| 15 | 3 | 45 | 336 |
| 16 | 3 | 40 | 370 |

Why is the second count broadly linear and the third quadratic?
Write $m=t-1$. In column $m$, any word with $h$ rises
has two sources. Its second destination lies between $3^h$
and $2\cdot 3^h$. For $h=m-1$, the only decision is
where to put one fall. For $h=m-2$, choose two positions.

There are two obstacles. Different words may give the same
destination. Also, the other columns may add many values.
To handle the first, [earn one point per rise and spend two
per fall](../lean/Collatz/WordCredit.lean). Keeping a
nonnegative balance separates the endpoints at fixed counts.
[The classical ballot count](https://doi.org/10.1215/s0012-7094-47-01423-3)
shows that at least a third of the words survive this test
when $4h\ge3m$. To handle the second, [complete earlier
words in all possible ways](../lean-mathlib/CollatzAnalysis/ModeCover.lean)
and compare their weighted counts with the largest term
of a binomial expansion.

[The resulting theorem](../research_report/fall_clock.md#a-binomial-bound-uniform-up-to-the-maximum)
is uniform. Fix $3/4<p<1$. For $pm\le h\le m$, the count
above or at $3^h$ lies between $\tfrac13\binom mh$
and $C_p\binom mh$. Even the time needed has a simple
description. To capture 99% of these values at their
**first** appearance, it suffices to keep a fixed number
of final columns, depending only on $p$. The same holds
with any prescribed fraction below one. Both results have
[Lean proofs](../lean-mathlib/CollatzAnalysis/NearMaximum.lean).

### What happens at three quarters?

[The central example](#a-high-count-with-no-rounding-of-the-question)
answers this. At $t=4n,h=3n$ there are more entries than
the binomial comparison predicts by a factor of order
$\sqrt n$. A [recurrence](../research_report/fall_clock.md#how-the-two-regions-meet)
and the [Lean proof](../lean-mathlib/CollatzAnalysis/CenterCount.lean)
give a positive limit after dividing by the extra square root.
The constant above cannot stay bounded as $p$ decreases to
three quarters.

## How late is half the high list?

Return to $16^n$ starts, $4n$ steps and the cutoff $27^n$.
Mark the column where half the high list has appeared. This
mark is about a square root of the deadline from the end, up
to constant factors. So is the mark for **any** fixed percentage
between 0 and 100. The [percentile proof](../lean-mathlib/CollatzAnalysis/DiscoveryPercentile.lean)
uses just two comparisons.

* Remove far fewer than $\sqrt n$ final columns. Almost the
  entire high list was already there.
* Remove far more than $\sqrt n$ final columns. A vanishing
  fraction was already there.

Keep the initial population and the cutoff unchanged as you
remove columns. A [version with integer exponents](../lean-mathlib/CollatzAnalysis/CenterExample.lean)
uses $16^{k^4}$ starts, cutoff $27^{k^4}$ and deadline $4k^4$.
Try removing $k$ and $k^3$ columns. In both cases the fraction
of **time** removed tends to zero.

[The clock transfer](../research_report/fall_clock.md#stopping-earlier-without-changing-the-starting-set)
also works for observation times that repeat or temporarily
decrease. A [reusable sequence lemma](../lean-mathlib/CollatzAnalysis/Reindex.lean)
lets the time and the threshold vary together.

### Distribution of the time left [NoLean]

At the central cutoff $Ne^{\gamma t}$ the fraction of high
entries that have already appeared $a\sqrt t$ steps before
the end tends to $2(1-\Phi(\gamma a/\sqrt v))$ for $a\ge0$.
See [the argument](../research_report/fall_clock.md#identification-of-the-distribution-nolean).
It uses the ordinary binomial central limit theorem. The
two comparisons and the percentile result above are unconditional.

## Same proportions, very different sums

Take $256^n$ starts and stop at step $8n$. First remove
everything below $X=432^n$. As [we saw earlier](#almost-all-the-values-carry-half-the-sum),
the remaining high list carries half of the entire sum in
the limit. Split this list again according to **when** each
value appears for the first time.

| Group | Time of first appearance | Share by count | Share of the high sum |
|---|---|---:|---:|
| Early | By $4n$ | $1/2$ | $0$ |
| Late | After $4n$ | $1/2$ | $1$ |

These are limits. In the [smaller examples](../research_directions/height-front-2026-12-14/discoveries.txt)
the early group has more members and its share of the high
sum is far from zero.

The groups agree on more than just their size. Choose any
fixed $b\ge1$. **In either group**, the fraction at least
$bX$ tends to $1/b$. Thus each group has about half its members
above twice the height, and about a quarter above four times.
How can their sums be so different?

The conclusion only holds for each fixed factor. No fixed
factor suffices to capture the contributions at larger and
larger heights. To see why the sums split as shown, recall
the rule that predicts the height test from time. Every
early high value is charged as an error. The sum of those
errors is negligible. See the [proof](../research_report/fall_clock.md#equal-counts-with-unequal-sums)
and [the Lean statements](../lean-mathlib/CollatzAnalysis/EarlySum.lean).

## When the two averages part company

In the same table of $256^n$ starts and $8n$ steps raise
the cutoff from $X=432^n$ to $bX$. We still divide each
list at the original time $4n$. A first appearance keeps
its date when we filter by height.

For $b\ge1$ with $\log b=o(n)$ the combined count is
asymptotic to the original count divided by $b$. But who
supplies those survivors?

* If $b=n^{100}$, the early and late groups still supply
  half each in the limit. It suffices that $\log b=o(\sqrt n)$.
* If $b=\exp(n^{2/3})$, almost every survivor is late. It
  suffices here that $\log b/\sqrt n\to\infty$ with the
  same sublinear condition on $\log b$.

Measure each mean in units of $X$. The early mean has
order **square root of $n$**, but the late mean divided
by $n$ tends to **$8\gamma$** with
$\gamma=\frac34\log3-\log2$. See the [proof](../research_report/fall_clock.md#raising-the-cutoff-in-both-groups)
and [Lean modules](../lean-mathlib/README.md#comparing-the-high-means).

Here is a useful trick for the early lower bound. Charge
a value of $5X$ the three amounts $X,2X,4X$. A value of
$9X$ also pays $8X$. The total charge never exceeds twice
the value. Each doubling roughly halves the number of
payers while doubling the price. The proof needs this
comparison uniformly across order $\sqrt n$ doublings.

A second trick works in the auxiliary binomial walk.
To estimate how long it spends above a horizontal line,
look at the final excess and subtract the initial excess,
both counted as zero below the line. The result differs
from the drift times the expected number of steps starting
at or above the line by [at most two](../research_report/fall_clock.md#occupation-times-from-one-endpoint).
That bound holds however long the walk runs.

## The high mean from the cost of saying yes

Suppose our rule always says yes because $k=t$. It pays
exactly the sum of the entries at least $X=Ne^{\gamma t}$.
There are no late columns. Only one of the two contributions
to the interior prediction cost survives. The same unknown
$K$ occurs in the count and the sum. Divide to get the mean
$\mu$ of the distinct high entries. Under $2^t=o(N\sqrt{t+1})$,

$$
 \frac{\mu}{X\sqrt{t+1}} \longrightarrow \sqrt{2v/\pi},
 \qquad v=3(\log3)^2/16.
$$

Apply this with $N=256^n,t=4n$. It [evaluates the earlier
mean](../research_report/fall_clock.md#the-interior-constant-and-the-boundary-mean)
in our two-list example. Even without evaluating the constant
in Stirling's formula we can divide that early mean by
$432^n n\binom{4n}{3n}(27/256)^n$. The limit is
$\tfrac32\log3$ ([Lean](../lean-mathlib/CollatzAnalysis/CenterValues.lean)).

## How many steps are left?

Keep the same high list. For each entry $y$ record its
**first** column $j(y)$ anywhere in the table. At deadline
$t$ there were $t-j(y)$ steps left when we first saw it.
This measures how early we found the entry. It says nothing
about its own stopping time.

With 16 starts, through four steps, take $X=21$.
The entries $23,26,35,53,80$ first appear in columns
$1,2,2,3,4$. They contribute a total of $3+2+2+1+0=8$
unused steps. You can recover this total $A$ by adding
the high counts through columns $0,1,2,3$, giving $0+1+3+4$.
Each entry appears in just as many of those lists as it
has steps left. Compare this with the sum $Y=217$ of the
five entries. The ratio is $Y/(XA)=217/(21\cdot 8)$.

**Theorem.** Take $N=2^t$ starts, or more generally
$2^t=o(N\sqrt{t+1})$. For any $X$ with $X/N\to\infty$
and $X\le Ne^{\gamma t}$ we have

$$
  \frac{Y}{XA}\longrightarrow \gamma=\tfrac34\log 3-\log 2 .
$$

In words, the average height in units of $X$ is asymptotic
to $\gamma$ times the average number of steps left.
The theorem even allows $X\le Ne^{\gamma t+z\sqrt{t+1}}$
for any fixed real $z$. Both totals are approximated by
[the same sum of walk probabilities](../research_report/fall_clock.md#two-sums-of-one-walk-probability)
with different factors. The [Lean proof](../lean-mathlib/CollatzAnalysis/BeyondCenter.lean)
compares these factors. At the central cutoff $X=Ne^{\gamma t}$
the average unused time divided by $\sqrt{t+1}$ tends to
$\sqrt{2v/\pi}/\gamma$.

There are two cautions when trying this out. With $2^{16}$
starts and $t=16$ the [central example](../research_directions/height-front-2026-12-14/ages.txt)
still gives about $0.428$, well above the limit near $0.131$.
And at the much higher cutoff $X=3^{t-1}$ with $N=2^t$,
only the [three largest entries](#the-four-largest-entries)
qualify for $t\ge2$. They have just three steps left between
them. In that case the ratio tends to $19/9$.

## Which columns matter?

How many of the eventual entries have we seen halfway through
a table? That depends on how we weight them. Start every row
below $N=2^t$ and keep one copy of each value $y$, assigning
it to the first column where it appeared. Take $t$ even.
The [calculation](../research_directions/power-clocks-2026-12-14/powers.txt)
gives the following percentages of the **whole** table's
weight discovered by step $t/2$.

| Columns through | By count | By sum | By sum of squares |
| ---: | ---: | ---: | ---: |
| 4 | 91.3% | 64.4% | 32.1% |
| 12 | 94.4% | 68.7% | 16.7% |
| 20 | 96.0% | 68.6% | 8.9% |
| Limit | 100% | 50% | 0% |

The middle column of percentages shows why numerical
extrapolation can be misleading. In this range it hardly
moves towards its limit.

**Theorem.** Give each entry weight $y^p$ for some fixed
real $p\ge0$, counting zero once at $p=0$. Stop at a fixed
fraction $0<a<1$ of the deadline. The share of weight
already seen tends to **one** for $p<1$, **$a$** for $p=1$,
and **zero** for $p>1$. The [Lean theorem](../lean-mathlib/CollatzAnalysis/ThreeClocks.lean)
allows any $N\ge2^t$ and even a moving time cut.

In the first and last cases we know much more. For example,
given $p>1$, some fixed number of last columns will suffice
to see 99% of the weight **for the first time**. For $p<1$
a fixed number of initial columns will do. See the [finite
bounds](../research_report/fall_clock.md#three-laws-for-the-same-discovery-time).

### Where ten comes from

For $2^t$ starts, add the squares of all the distinct values
seen by step $t$. The sum lies between $10^t/50$ and
$5\cdot10^t$ for $t\ge1$. Why ten? With $h$ rises in a
word, the squared multiplier has a factor $9^h$. Choose
a fall or a rise at each step and the total factor for all
words is $(1+9)^t$.

To keep a lower bound, take the preceding column. Retain
words which never spend more points than they have earned,
earning one per rise and spending two per fall. At this
weight at least **one fifth** of the words' total weight
survives. Each retained word supplies a different integer
between $3^h$ inclusive and $2\cdot3^h$ exclusive. This
[separation](../research_report/fall_clock.md#why-the-final-columns-matter-for-large-powers)
is the part an argument counting with repetitions would miss.

Even the largest entry $3^t-1$ contributes less than
$50(9/10)^t$ of the sum of squares. The concentration in the
last columns needs many different large values.

## One fifth in the last column

Now we can say exactly how much of the square weight comes
at the very end. For $2^t$ starts keep only the values first
seen at step $t$. Their limiting share of the sum of squares
is **one fifth**. The last two columns together have share
$1-(4/5)^2=9/25$ in the limit. The last ten have about
89 percent. A single row has vanishing share even if we
choose it after looking at the whole table.

The [written proof](../research_report/power_limit.md) first
proves that for any fixed $c>0$ and $N\ge c2^t$,
$$
 W_2(N,t)\sim L_2 N^3(5/4)^t,\qquad L_2>0.
$$
Use this twice, at $t$ and $t-1$ with the **same** $N$.
The ratio of the earlier total to the later tends to $4/5$.
The constant cancels. In particular we must keep the starting
interval fixed when we move the deadline back.

### Why the least start matters

We already knew how to average over all sources of a word
when there were many. At $N=2^t$ there is just **one** in
the last column. Give an odd letter weight nine and an
even letter weight one. The resulting list of all words
makes the odd probability $9/10$. It is very far from
uniform by word. Yet its least sources, divided by $2^t$,
become uniform across the real interval from zero to one.
The [high-bit formula](../lean/Collatz/SourceDigits.lean)
connects this observation to the powers of three used
earlier to coordinate two climbs.

**A stronger question.** Prescribe a prefix. Toss $n$ biased
coins and show the result. Leave a further $\ell$ tosses
hidden. The reader can now choose **any** cutoff $a$ between
zero and one using the visible letters. For those letters,
compute the conditional probability that the normalized start
is below $a$. How far can that probability be from $a$?

Take the absolute difference before averaging over the $n$
visible tosses. For a long enough hidden block, followed by
choosing $n$ sufficiently large for that block, this average
error is arbitrarily small. The [finite estimate](../research_report/biased_sources.md#choosing-the-cutoff-after-seeing-the-first-letters)
holds uniformly in the prescribed prefix. In particular the
ordinary uniform law also holds for prefixes growing with
the total length. For the endpoint use $Y/3^h$ in place of
$X/2^i$. The expected difference is at most $(1-q/2)^n$
after $n$ fresh letters, where $q$ is the rise probability.

The proof revisits [shared prefixes](coordinated_climbs.md)
and [multiply-shift hashing](https://arxiv.org/abs/1504.06804v9).
An auxiliary translation lets us count pairs of hits. In
this application sliding a short interval across the residues
removes that translation, even if the visible letters choose
the actual one. See [the comparison with Dietzfelbinger](../research_report/biased_sources.md#what-we-reuse).

Another difficulty is counting each value once. Compare
competing words by fewer rises first. If a preferred word's
endpoint residue test works on one eligible value, it works
on the whole class. [The comparison lasts](../lean/Collatz/PrefixOrder.lean)
when both words are extended by the same suffix. The longer
we read, the larger the list of such constraints can get.
For a limiting argument we may still approximate the strongest
constraint by reading a fixed long prefix. That leaves enough
letters for the first argument about uniformity.

### How high are the entries that matter?

Among all distinct entries, choose one with probability
proportional to its square. Its log height relative to the
start bound $N$, divided by $t$, concentrates near
$(9/10)\log 3-\log 2$. The [full law](../research_report/power_limit.md#the-clock-and-the-height-together)
gives normal fluctuations on the square-root scale, independent
in the limit of the number of columns left at discovery. It
covers all fixed powers above one. At one itself the geometric
argument stops working and the [earlier uniform law](#write-the-time-on-each-entry)
applies instead.

The [distinct power limit](discovery_sums.md#why-do-cubes-answer-a-question-about-squares)
and the limiting distribution of time left now have Lean
proofs. The joint law involving normal fluctuations remains
**[NoLean]**. Lean also checks the finite power estimates, the
comparison of words, the shift bound and [both uniform laws
with the prediction estimate](../lean-mathlib/README.md#biased-parity-words).
