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

## Removing the budget restriction

**All fall counts.** For $k\ge500$ every strict record winner
uses the minimum number of falls in that column. Consequently
both conclusions of [simultaneous minima](#simultaneous-minima)
hold for every $b$. If $P_b$ strictly beats every earlier peak
column, then the first time $t$ reaching $P_b$ has
$M(k,t)=P_b$ and $t\in\{S_b-1,S_b\}$. In particular **all**
starts realizing this peak do so at one of those two times.
There is no record requirement for the original two-time rule
in its stated range.

Here is the proof. On a simple path (no repeated inputs) above
a floor $X$, let $h$ count rises. Assume that
$$
               9\cdot2^t T^t x\le10\cdot3^h x .
$$
The path to a record is simple. Its inputs after the first are
at least $2^k$, so take $X\le2^k$. For $k\ge6$ the first
input is at least 32 and, if $t>0$, must be odd. Its extra
factor is $1+1/(3x)\le97/96<81/80$. Thus
$$
               8\cdot2^t T^t x<9\cdot3^h x
$$
on a record winner, including $t=0$. A rival with one fewer
fall would have at least one more rise and would therefore
win, since $3>2\cdot9/8$. This proves the claimed minimum.
Use the first-hit argument as before. At the new peak record
the winner has $b$ falls and hence cannot exceed $P_b$.
A path realizing $S_b\ge t+2$ would have a multiplier at
least $9/4$ times as great at the same fall count, also
impossible since $x<2z$ for any two starts in the band.
See [HighArc](../lean/Collatz/HighArc.lean), including the
explicit hypothesis `BandRecord.ArcBound`.

**Two ways to discharge the hypothesis.**

* For $X=2^{500}$ the integer proof below is
  [checked in Lean](../lean/Collatz/ArcBudget.lean). It needs
  neither a verification interval nor a table of constants.
* For $X=2^{71}$ the [previous written bound](../research_directions/inverse-competition-2026-12-13/CORRECTION.md)
  gives $\exp S<10/9$, including the possible first odd multiple
  of three. Here $\exp S=2^t T^t x/(3^h x)$ exactly. Thus the
  same results hold from $k=71$. The rational summation is
  [checked separately](../research_directions/inverse-competition-2026-12-13/check_correction.py),
  outside Lean. The height condition follows from the record
  property itself. It needs no appeal to interval verification.

### A short integer proof for long walks

The [earlier orbit estimate](sections/orbit_sparsity_proof.tex)
counts distinct states in an interval. Here we only need a
simple segment and the interval $[0,32^m)$. The
[Lean count](../lean/Collatz/ArcCount.lean) gives $4\cdot29^m$.
Set aside the final $5m$ inputs. For each remaining small input,
inspect the next $5m$ steps. At most $3m$ rises give a distinct
endpoint below $2\cdot27^m$ by the word estimate. At least $3m$
rises give weight $3^h2^{5m-h}\ge108^m$. The total weight over
the $32^m$ possible inputs is $5^{5m}=3125^m$ by the binary
parity bijection. Thus at most $29^m$ inputs are in this second
case, and $5m\le29^m$ covers the discarded tail. This is a
special case of the sparsity phenomenon studied by
[Garcia and Tal](https://doi.org/10.4064/aa-90-3-245-250).
The application here concerns accumulated arithmetic error on
a single record path.

Write $x_i=T^i x$, $h_i$ for the number of remaining rises,
$A_i=2^i3^{h_i}x_i$, $B=A_t$. Then $c_i=A_{i+1}-A_i\ge0$,
$x_i c_i\le B$. The shell $[32^r,32^{r+1})$ costs at most
$116(29/32)^r B$. Summing from $r=m$ gives
$$
           3\cdot32^m(B-3^h x)\le3712\cdot29^m B
           \qquad(x_i\ge32^m,\ i<t).
$$
At $m=100$ this implies the desired $9B\le10\cdot3^h x$.
Only the finitely many occupied shells are needed.

## A time estimate for height at every deadline

For $u\ge0$ put $s_j=\min\{u,S_j(k)\}$ (here $s_j$ is a
truncated band time, distinct from the individual $s_j(x)$).
Write $R(k,u)=\max_{t\le u}M(k,t)$. Then for $k\ge500$
(and for $k\ge71$ by the written estimate)
$$
 \frac12 E\ \le\ R(k,u)\ <\ \frac98 E,\qquad
 E=\max_{0\le j\le u} 2^k\,3^{s_j-j}/2^{s_j}.
$$
At time $s_j$ some start has at most $j$ falls. It is at
least $2^{k-1}$, so its endpoint supplies the lower bound
for this term. For the upper bound take the first time
$t\le u$ attaining the running maximum. Let $j$ count the
winner's falls. By the record estimate, the height is less
than $9/8$ times $2^k3^{t-j}/2^t$. Increase $t$ to $s_j$
in this expression. Each step increases it by $3/2$.
The estimate controls a **running** maximum. Even after
convergence it remembers an earlier high value.

For $u=S_b(k)$ the maximum in $E$ can be restricted to
$j\le b$ with $s_j=S_j(k)$. Indeed $S_j$ is increasing and
the record uses at most $b$ falls by the preceding theorem.
The integer versions are `BandRecord.time_envelope` and
`BandRecord.by_budget` with `BandRecord.record_bound_500` in
[TimeEnvelope](../lean/Collatz/TimeEnvelope.lean).

## The exponent question in terms of time [NoLean]

Write $\kappa=\log_2 3$, $\rho=\log_{3/2}3=\kappa/(\kappa-1)$,
$L_k=\sup_{j\ge0}(S_j(k)-k-\rho j)$ and
$H_k=\sup_{t\ge0} M(k,t)$. We allow infinity. Since $S_b\ge b$,
the last two-sided estimate gives
$$
 \tfrac12\,3^k(3/2)^{L_k}\le H_k\le
 \tfrac98\,3^k(3/2)^{L_k}.
$$
Taking logarithms and dividing by $k$ proves
$$
 \limsup_{k\to\infty}\frac{\log_2 H_k}{k}
  =\kappa+(\kappa-1)\limsup_{k\to\infty}\frac{L_k}{k}.
$$
In particular, for a fixed $\alpha\ge\kappa$, there are
arbitrarily large starts reaching $x^{\alpha+\epsilon}$
for **some fixed** $\epsilon>0$ iff
$$
             \limsup_{k\to\infty} L_k/k
                      >(\alpha-\kappa)/(\kappa-1).
$$
In one direction use $\log_2 x\ge k-1$. In the other, leave
strict slack in the exponent and use $x<2^k$ to select a
finite witness, even when a band supremum is infinite.
For $\alpha=1.585$ the threshold is approximately $0.00006410544$.
For the much studied exponent 2 the threshold is $\rho-2$.
The latter comparison is with the
[stochastic model](https://arxiv.org/abs/0910.1944), not an
assumption about the actual map.

This equivalence permits arbitrary fall budgets. The old line
$S_b\ge k+3b$ is a sufficient route at suitable linear $b$.
An actual improvement need not lie on that line. The known
density-one construction gives a surplus of at least
$(5-\rho)\lfloor(\log_2 k)/20\rfloor$ at almost every bit
length. This lower bound divided by $k$ vanishes.
**Open question** Is the limsup strictly positive?
