# Height as a function of iteration depth

[Report](README.md) · [Guide](../guide/fall_clock.md) ·
[Experiments](../research_directions/fall-clock-2026-12-14/README.md) ·
[Lean](../lean/README.md#height-and-time-on-three-clocks)

The basic question is how much height can be bought with a given
number of steps. We compare two costs on **one trajectory**. No
termination, cycle, randomness or interval verification hypothesis
is used in the following finite comparisons.

## Clock identities

Let $k>0$, $N=2^k$, $I=[N/2,N)\cap\mathbb Z$, and take the shortcut
$T$. For $x+1=2^a d$ with $d$ odd set $D(x)=(3^a d-1)/2$ and
$c(x)=a+1$. Define
$$
 \tau_n(x)=\sum_{i=0}^{n-1}c(D^i x),\qquad s_b(x)=\tau_{b+1}(x)-1.
$$
Then $T^{\tau_n(x)}x=D^nx$. With $e(t,x)$ counting even inputs
among the first $t$ steps, $e(t,x)\le b$ iff $t\le s_b(x)$.
At time $s_b(x)$ the count is exactly $b$. With all maxima below
taken over $I$, put
$$
 M(k,t)=\max_x T^t x,\quad M_D(k,n)=\max_x D^n x,\quad
 S_b(k)=\max_x s_b(x),\quad P_b(k)=2M_D(k,b+1).
$$
Since $T^{s_b(x)}x=2D^{b+1}x$, this last maximum includes the
highest endpoint with exactly $b$ falls. This remains true if
there are no rises between successive falls.

Taking suprema gives $\sup_t M(k,t)=\sup_b P_b(k)$. At every
finite time we have the generalized inverse relation
$$
               \min_{x\in I}e(t,x)\le b \iff t\le S_b(k).
$$
See [FallClock](../lean/Collatz/FallClock.lean) and
[ClockMaximum](../lean/Collatz/ClockMaximum.lean).

## The two-time rule

If $b+3\le k$ and $T^{s_b(x)}x=P_b(k)$, then
$s_b(x)\in\{S_b(k)-1,S_b(k)\}$. To prove this let
$t=s_b(x)$, $u=s_b(z)=S_b(k)$. The
[count-sensitive bounds](coordinated_climbs.md#the-unrestricted-maximum-at-a-fixed-time)
give
$$
   \frac{3^{u-b}}{2^u}z\le T^u z\le T^t x
          <\frac{3^{t-b}}{2^t}(x+2^b).
$$
If $u-t\ge2$, then $9N/8\le9z/4<x+2^b<9N/8$.
The [nine-bit example](../lean/Collatz/TwoTimes.lean) requires
both possibilities. For $b\ge1$ and $S_b-S_{b-1}\ge2$, every
walk at either of the final two times has spent at least $b$
falls. At each time a walk with exactly $b$ falls exists, and by
`WordGrowth.budget_iff` all winners have that count. Thus
$P_b(k)=\max\{M(k,S_b-1),M(k,S_b)\}$ in this case.

## A record remembers the starting band

Let $M(k,t)$ beat every earlier column. For any winner $x$,
every state from time 1 through $t$ is at least $N$. Otherwise
the path would visit $I$ again before reaching its endpoint
since a single step can at most double. Starting from that
visit contradicts the record. This also prevents repeated
states through time $t$, since one could delete the loop.

For any walk whose outputs at falls are at least $N$, take
$A=2(N+1)$. Provided $e(t,x)\ge b$,
$$
             (A-b)2^t(T^t x+1)\le A\,3^{t-b}(x+1).
$$
At a fall with output $w$, the multiplier on shifted coordinates
explains a fraction $1-1/(2w+2)$ of $w+1$. Bound the product of
the first $b$ such fractions below by $1-b/A$. For all remaining
steps use the factor $3/2$. The
[Lean proof](../lean/Collatz/BandRecord.lean) clears denominators.
If $3b<2N$, applying the result with $b+1$ shows that any such
walk with at least $b+1$ falls satisfies
$$
        2^t T^t x < 3^{t-b} N/2\qquad(x\in I).
$$
Here $3(A-b-1)\ge2A$. The ordinary product gives the reverse
weak inequality for **every** walk with at most $b$ falls.

Consequently, for $3b<2N$ and a strict record column, each winner
uses at most $b$ falls iff $t\le S_b(k)$. If $b>0$ is the minimum
fall count, take the largest start $z$ with that count. A winning
start $x$ satisfies $(A-b)(z+1)\le A(x+1)$, by comparing the last
upper estimate with the shifted lower bound at $z$ with $b$ falls.
Hence $A(z-x)\le bN$ and $0\le 2(z-x)<b$. The former
[general bound](../research_directions/word-growth-2026-12-13/FIRST.md)
allowed $2^b-1$ integers and did not require a record.

## Simultaneous minima

For $3b<2N$ we have
$$
              \max_{t\le S_b(k)}M(k,t)=\max_{j\le b}P_j(k).
$$
The inequality from right to left follows from the clock identities.
In the other direction take the earliest successful time for any
height on the left. This is a strict record, so a winner uses at
most $b$ falls. Its next peak is at least as high. In particular,
if $b$ is the **least** count with $P_b(k)\ge B$, every winner
in the earliest column reaching $B$ uses exactly $b$ falls.
See `BandRecord.running` and `BandRecord.simultaneous`.

## Sampling on the landing index

Keep the index in $I$ instead and let $M_F(k,j)=\max_i F^j(i)$.
For a maximizing index $i$, put $x=27i+20$, let $K$ be its bit
length, let $t$ be the elapsed time for $j$ actual landings and
let $b=e(t,x)$. Then
$$
 K\in\{k+4,k+5\},\quad t\le S_b(K),\quad
 M_F(k,j)=\lfloor T^t x/27\rfloor,\quad T^t x\le P_b(K).
$$
The sizes and count depend on the chosen index. In particular
there is no fixed conversion of landing depth into shortcut time.

For $C=83+128\mathbb N_0$ we previously found
$F(C)=\{y:y\not\equiv1\bmod3\}$. For any target $v$ outside
$2\bmod3$, $y=262144v+194180$ lies in that image and maps to $v$.
For $v=3m+2$ both $128m+116$ and $4096m+3716$ map to $v$.
Their residues $2m+2$ and $m+2$ cannot both be one. Thus
$F^2(C)=\mathbb N_0$, and surjectivity gives the same image at
every later depth. [TwoLandings](../lean/Collatz/TwoLandings.lean)
proves both assertions. There is no claim of a visit to $C$ by
each orbit, or of a smaller source. [Replay](../lean/Collatz/Replay.lean)
also permits arbitrarily long increasing finite paths inside $C$.

## Relation to earlier results

The run identity used in [Bařina's computation](https://doi.org/10.1007/s11227-025-07337-0)
supplies a convenient exact clock. [Kontorovich and Lagarias](https://arxiv.org/abs/0910.1944)
take the supremum on a row. We retain the time and fall count and
ask which maxima and witnesses on those two clocks agree. The
[fixed-time gain](coordinated_climbs.md#large-winners-with-prescribed-time-and-multiplicity)
gives $S_b\ge k+5b$ at $b=\lfloor(\log_2 k)/20\rfloor$ for a set
of bit lengths of density one. The question of a positive linear
surplus in $k$ remains open. The [word cost](../research_directions/word-growth-2026-12-13/WORD_COST.md)
and [bounded landing results](coordinated_climbs.md#a-uniform-bound-for-finitely-many-visits)
constrain which starts and schedules could realize such a surplus.
They do not follow from a large count of abstract words alone.