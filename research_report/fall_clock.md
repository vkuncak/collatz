# Height as a function of iteration depth

[Report](README.md) · [Guide](../guide/fall_clock.md) ·
[Height distribution in Chapter 13](../lean/book/Chapter13.html) ·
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

**Three ways to discharge the hypothesis.**

* The [score proof](score_paths.md) now discharges it at
  $2^{96}$ with Mathlib. It also proves minimum falls at
  every record from $k=64$, with three possible times for
  a new peak in the intermediate range.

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

## A finite convergence certificate for a band

Fix $k>0$. The following are equivalent.

1. Every $k$-bit start reaches one.
2. $M_D(k,n)=1$ at some $n$.
3. $S_{b+1}(k)=S_b(k)+2$ for all sufficiently large $b$.
4. At **one** budget $b$, $3S_b(k)+5k\le8b$.

An arrival at time $t$ with $e$ falls occurs at tick $e$,
since a positive-time hit of one is a fall from 2. Once there,
$D(1)=1$. Finiteness of the band proves the equivalence of
1 and 2. For that start, $s_b(x)=2b+1+t-2e$ for all $b\ge e$.
The maximum is thus eventually affine of slope 2, proving 3,
which implies 4.

For the converse, if a walk through $t=s_b(x)$ has yet to use an
input at most 32, with $h=t-b$ rises, the existing bound
`Excursion.factor_bound` gives
$2^t33^h\le100^h x<100^h 2^k$. Take fifth powers and use
$100^5<2^8 33^5$ to obtain $8b<3t+5k$, contrary to 4.
Thus every walk has entered $[1,32]$. Every such value reaches
1 in at most 100 steps by a kernel check. Hence **all starts in
the band arrive by $S_b+100$**.
See [TerminalClock](../lean/Collatz/TerminalClock.lean).
Computing $S_b$ still entails an extremum over all the starts.
This gives no uniform bound on a successful $b$.

## Two terminal entries and three maxima

Suppose every start reaches one. Write $t_x$ for its first time,
$h_x$ and $e_x$ for rises and falls by then, and $a_x=h_x-e_x$.
Let $n=\max e_x$, the first compressed column of ones, and
assume $n\ge2$. Then
$$
 S_{n-1}+1=2n+\max a_x,\qquad
 \max t_x\le S_{n-2}+2\le S_{n-1}+1.
$$
The first identity holds even for $e_x=n$, since the first
arrival is exactly at tick $n$ in that case. At tick $n-1$
each row is 1 or 2. From 1 the last tick costs two steps,
and the first hit happened already. From 2 the last tick
costs one and realizes the first hit. This proves the bounds
and $S_{n-1}-S_{n-2}\in\{1,2\}$.

**Exact test without a numerical premise.** The following are
equivalent by [LastTwoTicks](../lean/Collatz/LastTwoTicks.lean).

* $S_{n-1}=S_{n-2}+1$.
* The longest stopping time is $S_{n-1}+1$.
* One start maximizes both $e_x$ and $a_x$.

If the gap is one, every winner in the earlier time column
has to be at 2 at tick $n-1$. Conversely, equality at the
later bound forces a first arrival from 2, so the earlier
column can be only one step behind. The last equivalence
follows by adding the separate maxima. All these statements
refer to the same band. An exhaustive [calculation through
28 bits](../research_directions/fall-clock-2026-12-14/README.md#terminal-maxima-through-28-bits-nolean)
finds agreement in every such band. In $[325,650)$ the
maximum of $t$ is 92, yet $2\max e+\max a=2\cdot40+13=93$.
[ClockExamples](../lean/Collatz/ClockExamples.lean) verifies
the entire shifted interval. Merely having endpoint ratio two
does not force agreement.

## Exact stopping time under the residue bound

For a first arrival define $R(x)=2^{t_x}/(3^{h_x}x)\ge1$.
Assume $R(x)\le4/3$ in the band. Then
$$
        \boxed{\max_x t_x=S_{n-2}(k)+2}\qquad(n\ge2).
$$
In particular, one always has a longest trajectory using the
largest number of falls, even if the two maxima in the previous
test are incompatible.

To see the ordering, compare any two quantities
$$
   xR(x)=2^{e_x}(2/3)^{h_x}=(4/3)^{h_x}2^{-a_x}.
$$
Their ratio in either direction is below $8/3$. More falls
cannot accompany fewer rises, since the ratio would be at
least 3. At equal rise count the fall counts differ by at most
one. A greater rise count cannot accompany a smaller $a$ since
the ratio would be at least $8/3$. Thus $t_x\le t_y$ iff
both counts at $x$ are no larger than those at $y$. Moreover
$e_x<e_y$ implies $a_x\le a_y+1$.

Choose $x$ winning $S_{n-2}$. If it is at 2 after $n-1$
ticks the upper bound is attained. Otherwise $e_x\le n-1$,
and $S_{n-2}+2=2n+a_x-1$. Choose $y$ with $e_y=n$.
Then $t_y=2n+a_y\ge2n+a_x-1$ as needed.
[TerminalOrder](../lean/Collatz/TerminalOrder.lean) formalizes
the implication, including the existence of a winner with
$n$ falls. The bound on $R$ is the explicit premise
`FallClock.ResidueLimit`.

**Numerical proof and provenance [NoLean].** The
[full derivation](../research_directions/fall-clock-2026-12-14/RESIDUE.md)
uses [Roosendaal's delay record](https://www.ericr.nl/wondrous/delrecs.html)
as in [Rozier and Terracol, Theorem 5.3](https://arxiv.org/pdf/2502.00948v5#page=17).
The precise external input is that every positive start below
$2^{64}$ reaches a value below $2^{20}$ within 2500 shortcut
steps. Above $2^{64}$ a binary version of
[Nadir's §6 potential](https://doi.org/10.5281/zenodo.24989605)
bounds the log correction on any simple segment by $0.0601$.
A finite count of parity words and the earlier sparse-path
estimate replace the stochastic tail calculation. Below $2^{20}$
the finite check gives $R<1.254$. The middle costs at most
$2500/(3\cdot2^{20})$ in log units. Together these yield $R<4/3$.
This neither verifies the delay record from scratch nor proves
the [strong residue conjecture](https://www.ericr.nl/wondrous/residues.html).
The weaker assertion that a uniform finite bound exists already
follows from orbit sparsity, with no external input.

## Reading cycles and escape from times alone

For fixed $k>0$ define
$$
             Q_b=3^{S_b-b}/2^{S_b}.
$$
This is the multiplier on a row attaining the latest time. It
excludes every additive correction. The following alternatives
exhaust the possibilities. None requires a residue table.

| Behavior of the band | Test on the times |
|---|---|
| Every start reaches 1 | $S_{b+1}=S_b+2$ eventually |
| Every row is bounded, some row enters a nontrivial cycle | $S_{b+q}=S_b+p$ eventually for some $q>0$ with $8q<3p$ and $3^{p-q}<2^p$ |
| At least one row escapes | $Q_b\to+\infty$ |

In the first two cases $Q_b\to0$. The third includes possible
mixtures with bounded rows. For a deterministic map of the
naturals an orbit with no repetition eventually leaves every
finite set. Thus an unbounded orbit escapes in this strong sense.

### The multiplier has only two possible limits

If all rows are bounded, finitely many rows give a common bound
$B$. At every odd input the correction factor is at least
$1+1/(3B)$. On a path with $h$ rises this gives
$$
                 (3B+h)3^h x\le 3B\cdot2^t T^t x.
$$
With $b$ falls the height can be at most $2^{h-b}x$, so $b<h+k$.
Choosing a row attaining $S_b$ shows that $Q_b<1/a$ for each
positive integer $a$ once $b\ge k+3B^2a$.

If a row escapes, its inputs are distinct. Beyond some fixed
time $n$ all are at least $2^{500}$. The correction on any
finite part of this tail is bounded by $10/9$. Consequently
$3^{h_t}/2^t$ grows to infinity, since the omitted prefix is
fixed and the endpoint tends to infinity. Evaluate at
$s_b(x)\ge b$, then increase the time to $S_b$ at fixed
fall count. Each extra step increases the expression by $3/2$.
See [ClockLimits](../lean/Collatz/ClockLimits.lean).

### A finite certificate for eventual repetition

The band is bounded iff some $b$ has
$$
                      2^{1000+k}Q_b\le1 .
$$
In that case every row repeats two inputs at times $i<j<s_b(x)$.
Indeed, on any positive segment with distinct inputs,
$\log R_t\le3712/9$ by the
[reciprocal sum](../research_directions/fall-clock-2026-12-14/RESIDUE.md#why-the-weak-bound-was-already-available).
This gives $R_t<2^{1000}$. At $t=s_b(x)$ simplicity would
then force $T^t x<2^{1000+k}Q_b\le1$, impossible. Conversely
a bounded band has $Q_b\to0$. The new
[Mathlib proof](../lean-mathlib/CollatzAnalysis/SimpleResidue.lean)
also formalizes the weak residue bound through first arrival
to one. This certificate can require a very long wait.
Unlike the earlier test $3S_b+5k\le8b$ it allows any cycle.

### The maximum follows an actual lap

Every bounded row repeats a compressed state after some number
$q$ of ticks. If they cost $p$ steps, this gives an eventual
shift $s_{b+q}=s_b+p$. The sampled return is a shortcut lap
with $p$ steps and $q$ falls. Multiplication of the step
inequalities around the lap gives $3^{p-q}\le2^p$, with
equality impossible by parity.

To combine two rows, repeat their laps to a common number $q$
of ticks. Suppose their eventual shifts are $p\le r$. Put
$d_b=\max(0,f_b-g_b)$ for the difference between the two
time sequences. Eventually $d_{b+q}\le d_b$, so the sum
of $q$ consecutive differences can only decrease as we slide
the window. It is a natural number, hence eventually constant.
Then $d_{b+q}=d_b$ and the maximum $g_b+d_b$ gains $r$.
This [sequence lemma](../lean/Collatz/EventualShift.lean)
allows a change of winner at every tick. Induction through
the finite band realizes the maximal shift on a real lap.
No accessible lap can have a greater average, since its row
would eventually exceed $S_b$ along a common progression.

Conversely, an eventual shift satisfying $0<q\le p$ and
$3^{p-q}\le 2^p$ keeps $Q_b$ bounded on an infinite progression,
excluding escape. If there is a row avoiding one, its cycle
lies above 32. On such a lap `Excursion.growth_score` gives
$5p<8(p-q)$, or $8q<3p$. The maximum rate therefore exceeds
$8/3$. In the usual loop the rate is exactly two.
[ClockLap](../lean/Collatz/ClockLap.lean) checks the
characterization, including the strict upper bound on the
rate $\log_{3/2}3$. There is no bound here on the period or
the start of the eventual regime.

## The cost of the order of a word

Fix $y_i=T^i x$ for $0\le i\le n$, $x>0$. Write $z=y_n$,
$Y=\max_i y_i$, $h_i$ for the number of rises in the first $i$
steps, $H=h_n$, $E=n-H$, $\kappa=\log_2 3$ and $\alpha=\kappa-1$.
At cut $i$ put $b_i=i-h_i$, $g_i=H-h_i$. Measure distance from
a word of rises followed by falls by
$$
 d=\min_i(b_i+g_i)=H-\max_i(2h_i-i),\qquad
 \delta=\min_i(b_i+\alpha g_i)=\alpha H-\max_i(\kappa h_i-i).
$$
The first distance is the Hamming distance to the binary language
$1^*0^*$. Its balance maximum is the same statistic used for
[record returns](../lean/Collatz/Record.lean). For the second
distance each mistake costs the change in the log multiplier.
In particular $\alpha d\le\delta\le d$.

For **any** cut, both ratios
$$
 \frac{2^E z}{y_i},\qquad
 \frac{(3/2)^H(x+1)}{y_i+1}
$$
lie in $[(3/2)^{b_i+g_i},2^{b_i+g_i}]$. In the first ratio
the tail halvings cancel. Each remaining rise multiplies by
$(3+1/y_j)/2$ and each earlier fall leaves a factor two. In
the second, each prefix rise cancels. Each earlier fall has
factor $2(y_j+1)/(y_j+2)$ with $y_j\ge2$ and each remaining
rise contributes $3/2$. Take the lower bound at the actual
peak and the upper bound at a cheapest cut. Both ratios with
$y_i$ replaced by $Y$ lie in $[(3/2)^d,2^d]$. Multiplying
with weights $\alpha,1$ in the displayed order gives
$$
 \kappa\alpha d\le
 \log_2\frac{(x+1)(3/2)^n z^\alpha}{(Y+1)Y^\alpha}
 \le\kappa d .
$$

[WordShape](../lean/Collatz/WordShape.lean) proves the integer
inequalities and [PeakLoss](../lean-mathlib/CollatzAnalysis/PeakLoss.lean)
the logarithmic statement (`time_loss` and `zero_iff`). The
time-only sharp envelope controls a state at time $n$. Here
the endpoints and duration control the **largest intermediate
state**, including when the endpoint is one. Equivalently the
elapsed time exceeds
$\log_{3/2}((Y+1)/(x+1))+\log_2(Y/z)$ by between $\kappa d$
and $\kappa d/\alpha$ steps.

### Sharpness of the cost per change [NoLean]

Both coefficients are best possible over finite positive walks.
For $m\ge1$ start at $x=2^m(2^h-1)$, halve $m$ times and
rise $h$ times to $z=3^h-1$. Then $d=\min(m,h)$. If $h=m$,
$Y=x$ and the two ratios divided by $(3/2)^m$ tend to one.
If $h=2m$, $Y=z$ and both ratios divided by $2^m$ tend to one.
Indeed $2^m(2^m-1)\ge3^m-1$ by the geometric sum formula
(or induction), and $3^{2m}-1>2^m(2^{2m}-1)$. Taking logs
and dividing by $m$ yields the two limits. These are sharpness
examples with variable endpoint. They do not prove optimality
under a first-arrival condition.

### Which paths attain zero loss?

Either exact prediction, or zero log loss, forces $d=0$.
There are $H$ rises followed by $E$ falls, and $P=H$ is the
first peak time. For $z=1$ this means
$3^H(x+1)=2^H(2^E+1)$. Conversely, coprimality forces a full
run of $H$ rises followed by $E$ halvings. For $H=0$ the
start is $2^E$. For $H>0$ the allowed values are exactly
$E=3^{H-1}(2m+1)$ for $m\ge0$. Square $2^E\equiv-1\bmod3^H$
and use the order $2\cdot3^{H-1}$, then exclude even multiples
of $3^{H-1}$. For sufficiency, cube the congruence inductively
and take odd powers. Each pair gives one start with $x+1\ge2^H$.
This is a first hit for $x>1$. The pair $(H,E)=(1,1)$ gives
a return from one. The elementary lifting argument reuses
[Extremal.order](../lean/Collatz/Extremal.lean). The correspondence
and first hit are in [OneClimb](../lean/Collatz/OneClimb.lean).

### Peak time and weighted distance

Write $C,P,A$ for the first maximizers of $U_i=3^{h_i}/2^i$,
$y_i$ and $2h_i-i$. The multiplier maximum is unique since
$2^u\ne3^v$ for $u>0$. From each $i<C$, the multiplier to
$C$ exceeds one. After $A$, even doubling at every rise
cannot beat $y_A$. Therefore
$$
          C\le P\le A,\qquad H-d/\alpha\le P\le H+d.
$$
For the latter use $A=H+b_A-g_A$. At an early peak $P<H$
there are at least $H-P$ mistakes, giving
$(3/2)^{H-P}\le 2^d$. [PeakPosition](../lean/Collatz/PeakPosition.lean)
proves the bracket, this power inequality, the integer version
$P\ge H-2d$, and the examples $(C,P,A)=(2,29,36)$ from 387
and $(45,45,45)$ from 27.

Dropping the positive corrections up to $C$ and after $P$ gives
$$
 xU_C\le Y\le zU_P/U_n\le z U_C/U_n .
$$
Let $r=\log_2(z/(xU_n))$. With $\ell=\log_2$, the two forms
of the weighted estimate are
$$
 0\le\ell Y-\ell x-\alpha H+\delta\le r,\qquad
 -\alpha r\le \kappa(\ell Y+\delta)-\ell x-\alpha(n+\ell z)\le r.
$$
The second expression eliminates $H$ using $\kappa H=n+\ell z-\ell x-r$.
The [Mathlib development](../lean-mathlib/CollatzAnalysis/PeakLoss.lean)
proves both, and gives $r<1000$ for a simple segment. Even
with repetition the **first** expression is always less than
1000, by applying the simple-segment bound through the first
peak. This constant is a convenient uniform bound. For first
arrival at 1, the [external delay input](../research_directions/fall-clock-2026-12-14/RESIDUE.md)
instead gives $r<\log_2(4/3)$. Neither that input nor any
convergence assumption occurs in the Lean peak theorems.

### A score computable block by block

For two words $u,v$ use $H(v)$ for the rises in the second
and $E(u)$ for the falls in the first. With cost $\lambda$
per misplaced rise and one per misplaced fall, the minimum
satisfies
$$
 d_\lambda(uv)=\min(d_\lambda(u)+\lambda H(v),E(u)+d_\lambda(v)).
$$
This follows by placing the cut in each piece in turn.
`WordShape.distance_add` proves $\lambda=1$. For $\lambda=\alpha$
the equivalent recursion is $U^*(uv)=\max(U^*(u),U(u)U^*(v))$
for largest prefix multiplier $U^*$ and final multiplier $U$.
One can compare powers of 2 and 3 exactly. In particular a
fall tick $1^a0$ has both costs zero, $H=a$, $E=1$ and
$U^*=(3/2)^a$. A terminal partial tick is just a run of rises.
These summaries compose in any parenthesization since each
formula returns the optimum for the concatenated word. This
gives a recursive measure of the **word**, with no assertion
that its optimal cut is cheap to realize in a given bit band.

## When the word orders every pair

[WordComparison](../lean/Collatz/WordComparison.lean) transfers a
power gap from the previous [inverse and cycle analysis](inverse_word.md)
to arbitrary high segments. Assume every halving in a segment of
$t>0$ steps from $x$ to $y$ has output at least $N$. With $h$
rises, $e$ falls and $A=2(N+1)$, the earlier allowance bound gives
$$
 (A-e)2^t(y+1)\le A3^h(x+1).
$$
Suppose $y+1\ge W(x+1)$ for $W=2^a3^g$ but $Q=3^h<B=2^t W$.
Then $A(B-Q)\le eB$. If $Q<c(B-Q)$, necessarily $A<e(c+1)$.
This argument does not require the path to close, or the start
to be a minimum.

Let `GapThrough L c` mean $3^b<c(2^s-3^b)$ whenever $0<s\le L$,
$b\le s$ and $3^b<2^s$. For $t+a\le L$, cancelling powers of
three gives the required scaled gap. Take
$$
 201L\le2(N+1),\qquad 3L(c+1)\le16(N+1).
$$
When $8h\le5t$, use the elementary gap with $c=200$ and the
first inequality. Otherwise $8e<3t$ and the second suffices.
The opposite sign of the multiplier strictly forces the opposite
ordering by the lower estimate on the shifted value. Equality of
the powers is impossible by parity. Thus
$$
  y+1>2^a3^g(x+1)\quad\Longleftrightarrow\quad
  3^h>2^{t+a}3^g,
$$
and similarly for $<$. In particular **all pairs of states** at
distance at most $L$ are strictly ordered by the corresponding
prefix multipliers. A disagreement at a peak requires a longer
separation from the coefficient maximum, unless the floor fails.

### Taking a maximum in blocks

Fix $k>0$ with $2^k\ge N$ and $n\le L$. For each original
$k$-bit start $x$ write $c_x$ for the time, measured from $a$,
of maximum multiplier starting afresh at $T^a x$ and continuing
through time $a+n$. Then
$$
 R(k,a+n)=\max\bigl(R(k,a),\max_{x\in I_k}T^{a+c_x}x\bigr).
$$
For $a=0$ the second maximum suffices. Indeed, if the new
maximum first occurs at time $t\ge a$, the winning row has
the required floor up to $t$. It has height no larger than the
candidate found by time $t$. Enlarging the block can only raise
the candidate height, even if the required floor fails later.
[PeakRecords](../lean/Collatz/PeakRecords.lean) proves this
without any assumption on the paths that lose. Repeating the
identity permits arbitrarily many blocks.

### Two certificates and a small counter

Take neighboring fractions $p/q>\log_2 3>r/s$ with
$ps-qr=1$. No fraction strictly between them can have numerator
less than $p+r$. At every $0<t<p+r$ we therefore have
$3^h>2^t$ exactly when $ph>qt$. The same pair bounds the
positive form $t\log 2-h\log 3$ below by $p\log 2-q\log 3$.
It suffices that this exceed $1/c$ since $\log v\le v-1$.
The [rational certificates](../lean-mathlib/CollatzAnalysis/ScoreRanges.lean)
use the existing enclosure of $\log_2 3$ and give the following.

| $p$ | $q$ | $r$ | $s$ | $c$ | $N$ | $L$ |
|---:|---:|---:|---:|---:|---:|---:|
| 630138897 | 397573379 | 9809721694 | 6189245291 | $10^{10}$ | $2^{64}$ | $2^{33}$ |
| 630138897 | 397573379 | 9809721694 | 6189245291 | $10^{10}$ | $28\cdot10^{18}$ | 10439860590 |
| 10439860591 | 6586818670 | 103768467013 | 65470613321 | $10^{11}$ | $2^{71}$ | 114208327603 |

The first two rows share the same counter. Compute $ph_i-qi$
at each time $i$. For $i<j$ the later multiplier is larger iff
the counter increased strictly. Ties go to the earlier time. The
counter starts at zero at the left boundary of the block. It
can be updated by addition on each letter, or over whole runs.
[IntegerScore](../lean/Collatz/IntegerScore.lean) bounds its
magnitude by $qL$, below $2^{62}$ for the first two rows and
$2^{70}$ for the third. These estimates govern the cost of
selecting the time, leaving word generation and the actual
size of the states as separate problems.

### Square-root lengths at infinitely many floors

For arbitrarily large $m$, the whole order theorem holds with
$N=2^{2m}$ and $L=2^m$. A one-sided best approximation is useful
even without a quantitative irrationality measure.

Put $\Lambda(t,h)=t\log 2-h\log 3$. Given a size $B$, take
$C=3^B+1$. Find the least $q$ with a positive gap
$2^q/3^b-1\le1/C$. Necessarily $q>B$. For $0<t<q$ with
$\Lambda(t,h)>0$, minimality gives
$\Lambda(t,h)>\Lambda(q,b)>0$. Thus
$$
 q\Lambda(t,h)=t\Lambda(q,b)+(tb-qh)\log 3
$$
forces $tb-qh\ge1$, whence $\Lambda(t,h)>1/q$.
This proves `GapThrough (q-1) q`. If no such $q$ exists, the
gap with constant $C$ holds at every length. In either case
there are arbitrarily large $J$ with `GapThrough J (J+1)`.
Choose $2^m\le J<2^{m+1}$, $m\ge8$. The budget inequalities
hold with $L=2^m$, $N=L^2$ and $c=J+1$.

[Accurate](../lean-mathlib/CollatzAnalysis/Accurate.lean) gives
this argument and two distinct all-scale statements.

* For every $u\ge341$ take $N=2^{2u}$ and $L=u2^{79}$, using
  the existing verified Gelfond bound.
* Under [`RhinTwo`](../lean-mathlib/CollatzAnalysis/Rhin.lean),
  take any $L\ge2$ with $L^{15}\le4(N+1)$. Here $c=L^{14}+1$
  suffices. This is a weaker exponent than the quoted 13.3,
  used as a separate explicit hypothesis.

The square-root result specifies neither all large bit lengths
nor a bound on gaps between the successful ones.

### Where this fits in the literature

The first-drop question is classical, going back to
[Terras](https://doi.org/10.4064/aa-30-3-241-252) and
[Garner](https://doi.org/10.1090/S0002-9939-1981-0603593-2).
A contraction without actual descent is a paradoxical segment
in the sense of [Rozier and Terracol, Definition 1.1](https://arxiv.org/pdf/2502.00948v5#page=2)
for starts above two. If the first drop has not yet occurred,
every earlier state is at least the start. If the next state is
also that large, the order theorem rules out contraction.
Conversely a drop implies contraction from the lower multiplier
bound. [CoefficientSearch](../lean/Collatz/CoefficientSearch.lean)
proves agreement of the two bounded searches, including no hit.
This is a time bound on a possible disagreement only.

For all $x\ge2$ through 10,439,860,590 steps use the second
row of the table above and the explicit input `SmallStartCST`
from [Rozier and Terracol, Corollary 5.4](https://arxiv.org/pdf/2502.00948v5#page=17).
The time threshold is already in [Gurwell, Corollary 4.2](https://doi.org/10.5281/zenodo.22022716).
His Theorem 6.4 uses Denjoy–Koksma and Ostrowski estimates on a
rotation sum to give a stronger numerical restriction for first
crossings than the simple floor argument gives. Compare the
ordered-offset maximum already in [the report](sections/arithmetic_approximation.tex).
[Hikawa](https://doi.org/10.5281/zenodo.24774800) studies
finite candidate sets for the corresponding layers.
[Said Duran](https://doi.org/10.5281/zenodo.25028196) transfers
cycle arguments to few runs through the first crossing, using a
linear-form bound and separate verification assumptions. We use
the floor to handle all pairs, comparisons with scaled targets and
records attained from different starts. These claims do not give
the next first crossing, and the [32-landing test](../research_directions/related-work-notes-2026-12-12/05-returns.md)
bounds a different clock.

A [second manuscript by Said Duran](https://doi.org/10.5281/zenodo.25071969)
also proves an explicit sparse count by weighting parity words
and deduces growth of the multiplier on an injective orbit.
His result includes convergence of the normalized size. Our
finite path estimate counts the inputs even on a prefix that
will later repeat, and the clock classification then ranges
over a band. These four 2026 manuscripts are cited as comparisons.
No unverified result of theirs enters the Lean proofs.

### One counter for all bands

Let $C(x,n)$ be the actual state at the earliest maximum of
$630138897h_i-397573379i$ over $0\le i\le n$. Then for every
$k>0$, $a\ge0$ and $n\le2500$,
$$
 R(k,a+n)=\max\left(R(k,a),
   \max_{2^{k-1}\le x<2^k} C(T^a x,n)\right).
$$
For $k<19$ or $k\ge64$ we can take $n\le2^{33}$.
Under the middle-band exit premise below, the latter length
works for **all** $k$. These are block lengths, with no bound
on the deadline reached by concatenating blocks. The signed
counter fits in 64 bits. This says nothing about the size of
the states that must be compared.

**What needs to hold.** At each strict band record, on a row
realizing it, the score must beat every earlier score on that
row within the block length (`RecordScores`). The candidate
might replace that record later in the block. Any strictly
larger score implies a larger multiplier and therefore a larger
state. This proves the displayed identity. In particular it
suffices to test strict **row** records until the first positive-time
exit below $2^k$. After such an exit at time $v$ the row cannot
set another strict band record by [the earlier-source argument](../lean/Collatz/BandRecord.lean).
See [RecordScores](../lean/Collatz/RecordScores.lean) for both
reductions.

**Three independent ranges.**

* Below 19 bits, [SmallScores](../lean/Collatz/SmallScores.lean)
  proves the checker sound. [ScoreNative](../lean/Collatz/ScoreNative.lean)
  uses `native_decide` on 262,143 positive starts, allowing 132
  steps per exit. The [separate axiom list](../lean-mathlib/score_native_verification.txt)
  shows the compiler dependency. An [independent exact-power check](../research_directions/fall-clock-2026-12-14/counter.txt)
  finds the latest first exit at time 127.
* For $k\ge19$ the neighboring fractions $1539/971$ and $1054/665$
  certify the gap with $c=1024$ through 2500 steps. The high-stretch
  comparison applies with $N=2^{19}$. This establishes the short
  formula without any delay assumption.
* At $k\ge64$ the existing long comparison applies without a finite
  check of any starting band.

For the longer formula in the remaining bands we assume only
that for $19\le k<64$ every row falls below $2^k$ at some
$v\in[1,2500]$ (`MiddleExits`). On these bands every record time
is then smaller than 2500, however late the deadline is.
A sufficient input is arrival at 1 within 2456 shortcut steps
for each positive start below $2^{64}$ (`DelayInput`).
[Roosendaal's ordinary delay record](../research_directions/fall-clock-2026-12-14/RESIDUE.md#status-of-the-external-input)
would imply this. The weaker cropped premise in the residue
calculation is not used as a substitute. No completeness check
of the external table or small-start coefficient theorem enters
the short formula.

[AllBands](../lean-mathlib/CollatzAnalysis/AllBands.lean) proves
the implications with all computational hypotheses explicit.
[CounterNative](../lean-mathlib/CollatzAnalysis/CounterNative.lean)
discharges the small-band hypothesis. For an executable version
with a compressed inner loop, see [counter.py](../research_directions/fall-clock-2026-12-14/counter.py).
The individual row maximum can differ from $C$, as it does for
$x=387,n=36$.

## A list for all later records

Fix $d=k-1$, $k>0$. The first $k$ columns after the start
are won by $2^k-1$, culminating in $3^k-1$. Write $e_i=i-h_i$
for the number of falls through step $i$. For an extra allowance
$r\ge0$ retain the starts
$$
 C(d,r)=\{2^d\le x<2^{d+1}:
    (\forall 1\le i\le d,\ 3^{h_i}>2^i),\
    3^{e_d}2^r<3^r\}.
$$
The exact pruning identity is
$$
 R(k,k+r)=\max\bigl(\{3^k-1\}\cup
      \{ T^t x:x\in C(d,r),\ k<t\le k+r\}\bigr).
$$
The term for $t=k$ in the implementation is harmless. A fixed
column that is below a previous record can lose its own winner
under these tests.

### Pair a positive and a negative trajectory

Let $J$ be the shortcut on the magnitudes of negative inputs,
halving an even $j$ and sending odd $j$ to $(3j-1)/2$.
If $x+j=2^k$ then
$$
 T^i x+J^i j=2^{k-i}3^{h_i},\quad 0\le i\le k.
$$
Whenever the sum is even the parities match. The updates of the
sum are halving or multiplication by $3/2$. At step $k$ the sum
is odd, so this is the exact common prefix length. This is the
usual affine lift on the integers with opposite signs, extending
the use of the negative cycle through $-5$ in [ReturnChain](../lean/Collatz/ReturnChain.lean).
For $x<2^k$ we get $T^i x+1\le2^{k-i}3^{h_i}$.
The lower bound $T^i x\ge2^{k-i-1}3^{h_i}$ for band starts
follows by dropping all added ones. Thus more rises always wins
at a common time through $k$. With equal counts the smaller
companion wins. See [DyadicPair](../lean/Collatz/DyadicPair.lean).

### The two tests

A strict record at time $k+s$, $0<s\le r$, has a winner
with every state after the start through the record at least
$2^k$. At every $1\le i\le k$ the ceiling forces $3^{h_i}>2^i$.
Further,
$$
  3^k < T^{k+s}x+1
    \le (3/2)^s(T^k x+1)\le(3/2)^r3^{k-e_k}.
$$
The two strict tests therefore hold even through length $k$.
They weaken monotonically on shortening the prefix. At $d=k-1$
each word specifies one start in the band. Use the first time
of the largest height through $k+r$ to get the pruning identity.
See [BandFilter](../lean/Collatz/BandFilter.lean). This argument
uses no numerical coefficient stopping theorem.

### A single list with two purposes

Once $r\ge d>0$ the last multiplier test implies the fall
budget. The resulting list is exactly the active words of
[Terras, Definitions 1.5 and 1.12 and Theorem 1.17](https://doi.org/10.4064/aa-30-3-241-252),
read on the original band. Moreover
$$
 C(d,d)=\{2^d\le x<2^{d+1}:\ T^i x\ge x\ (0\le i\le d)\}
       =\{x\text{ in that band}:\ \text{Modification.Change}(x)\}.
$$
For the forward implication, drop the additive correction. For
the converse, a nondecreasing comparison with the start ensures
the floor $2^d$ at each fall. At $19\le d\le2500$ use the
medium gap above. At $d>2500$ use the verified Gelfond bound
with $u=\lfloor d/2\rfloor$. At smaller $d$ a kernel reduction
only over pairs of counts $1\le t\le18$, $h\le t$ shows that
if $3^h\le2^t$ then $D=2^t-3^h>0$ and $D\ge t-h$.
A nondecrease would require
$2(2^d+1)D\le(t-h)2^t$, impossible.

[Active](../lean-mathlib/CollatzAnalysis/Active.lean) proves the
equivalence even for shorter test lengths, with no delay or
native input. By [the modification theorem](../lean/Collatz/Modification.lean)
every orbit avoiding 1 visits this union arbitrarily late. Thus
the list which suffices for all late records also suffices for
the convergence question. The change of map was originally studied
for [Vasilyev's questions](../research_directions/sparse-formalization-2026-12-12/VASILYEV.md).
The list with a shorter deadline need not have that property by
this argument.

### Counting and checking

At depth $i$ and fall count $e$ write $A(i,e)$ for the number
of active words. Begin at $A(0,0)=1$, with invalid indices zero.
For $i>0$,
$$
 A(i,e)={\bf1}_{3^e2^i<3^i}
       \big(A(i-1,e)+A(i-1,e-1)\big),\qquad
 |C(d,r)|=\sum_{\substack{0\le e\le d\\3^e2^r<3^r}} A(d,e).
$$
Each residue lifts twice with opposite new parities.
[RecordCount](../lean/Collatz/RecordCount.lean) proves the
recurrence and the correctness of an executable table.
[RecordTree](../lean/Collatz/RecordTree.lean) proves that
constructing just the surviving prefixes returns the correct
maximum, with at most $2^{19i/20}$ entries at depth $i$.
For fixed positive $r$, all starts considered have at most
$b=\lfloor r\log_3(3/2)\rfloor$ falls through the cut at $d$,
so there are at most $\sum_{j\le b}\binom dj$ possibilities.
The sharper [ballot argument](../research_directions/sparse-formalization-2026-12-12/VASILYEV.md#the-ballot-estimate)
for the unrestricted count is written mathematics.

The upper check can reuse a whole prefix. At depth $i$ keep
the low bits $z$, the state $y=T^i z$ and $p=3^{h_i}$,
$q=3^{e_i}$. Adding the new bit $2^i$ adds $p$ to $y$,
before taking the next step. Once $d$ low bits have been
chosen, add the high bit and take one step to obtain the
state at time $k$. [RecordNodes](../lean/Collatz/RecordNodes.lean)
proves correctness of this procedure and gives a certificate
that a height is not exceeded and cannot be reached earlier.

### The 64-bit example

With $k=64,r=9$ the initial three-fall budget and growing
prefixes leave 37,694 starts. The surviving nodes are checked
only from time 64 through time 73. The result is
$$
 R(64,73)=M(64,73)=14347569155284272339461489915042.
$$
Every earlier column is strictly smaller.
[SixtyFour](../lean/Collatz/SixtyFour.lean) proves attainment from
$18045084708591108095$ by kernel reduction. The upper check
uses [one separate native axiom](../lean/record64_verification.txt).
A [second proof](peak_interval.md) compares two cutoffs and
uses kernel reduction for both computations. It proves
uniqueness and identifies the exact interval of table sizes
with this value at and through the deadline.
The [two Python calculations](../research_directions/fall-clock-2026-12-14/records.py)
also agree. No part of this proof uses the published verification
of convergence on an initial interval. This is a different
finite question from verifying convergence through $2^{64}$.

**Open question** Can one systematically compare the surviving
rows to each other, at costs lower than following all their
continuations? The prefix count limits this particular list.
It is not a lower bound on the number of actual record setters.

## First arrivals above a band

Use **all** starts $0\le x<N$ for a map $f$ on the natural
numbers. Let $V_f(N,t)$ be the cardinality of the union of
columns 0 through $t$. For $t\ge1$ let $w_f(N,t)$ be the
number of new states at time $t$, and put $w_f(N,0)=N$.
When $f=T$ and $N=2^k$, any start below $N/2$ takes its
first step to a state already present at time zero. Thus the
maximum of this union is exactly $R(k,t)$, including when the
highest value occurs only at time zero.

### The exact order of the height filter

Write $U_k$ for the number of $k$-bit starts with
$T^i x\ge 2^k$ at every $1\le i\le k$. Let $W_j$ count all
active words of length $j$, including the empty word when $j=0$.
[AboveBand](../lean/Collatz/AboveBand.lean) and
[FirstBand](../lean/Collatz/FirstBand.lean) give, for $k\ge7$,
$$
 W_{k-7}\le U_k\le W_{k-1},\qquad
 w_T(2^k,t)\le U_k \quad(t\ge k).
$$
The two upper bounds use the prefix test and the fact that
every first arrival above the band stays above it after the start.

For the lower bound put $d=k-7$ and $n=2^d$. For any active
residue $y<n$ take $x=32q-1$ with $3n<q\le4n$ and
$243q-1\equiv y\bmod n$. This is possible by odd invertibility.
The first rise clears $128n=2^k$. After five rises we are at
$243q-1>4\cdot 2^k$. The next $d$ steps follow the chosen
word, staying above the value after the five rises. Even two
halvings now leave at least $2^k$. We recover $y$ from the
fifth state, so this construction is injective.

By [the positive-prefix estimate](../research_directions/sparse-formalization-2026-12-12/VASILYEV.md#the-ballot-estimate)
from [the earlier modification argument](sections/landing_modify.tex),
$W_j=\Theta(2^{\theta j}/j^{3/2})$ for
$\theta=H_2(\log_3 2)$, with $H_2$ the binary entropy.
This is the strict positivity case of [Sparre Andersen's fluctuation
identity](https://doi.org/10.7146/math.scand.a-10407), as derived in
that argument. It follows that $U_k$ has this same order. The
asymptotics are outside Lean. No matching lower bound for $w_T$
or for actual winners follows.

### One row per escaping component

At each endpoint keep its earliest arrival and break ties by
the smallest source. A row winning at time $t$ won at every
earlier time along that path. A rival could append the same
suffix. So the sets of winning **sources** decrease, and their
sizes are exactly the numbers $w_f(N,t)$.

The finite sets eventually stabilize. Each permanent winner
escapes, since any repetition loses to an earlier appearance.
Group two starts together if their orbits meet, allowing
different times. Two permanent winners in one group would
contradict uniqueness of the winner at a common state. Conversely,
an escaping row eventually goes above the maximum of all entries
up to stabilization. The first arrival to such a value must be
a permanent winner in its group. Thus there is one permanent
winner for each escaping component meeting $[0,N)$.

Consequently, for some integers $s,a\ge0$,
$$
 V_f(N,s+n)=V_f(N,s)+an,\qquad a=a_f(N)
     =\#\{\text{escaping components meeting }[0,N)\}.
$$
The slope is nondecreasing in the cutoff. Some increment
vanishes exactly when the slope is zero. A single zero
increment then certifies boundedness. This is a deterministic
graph argument, not specific to Collatz. See
[FirstRows](../lean/Collatz/FirstRows.lean) and
[NewStates](../lean/Collatz/NewStates.lean). It is important
to remove repetitions in addition to rows returning below the
edge. A row entering a hypothetical cycle high above the band
need never return below the edge.

### Height versus the number of first arrivals

Take $f=T$ and $N=2^k$, $k\ge1$, and suppress the cutoff.
Distinctness immediately gives
$$
  N+t w(t)\le V(t)\le R(k,t)+1.
$$
A stronger constraint uses the [sparse image count](../lean/Collatz/ArcCount.lean)
from the earlier work on [one orbit](sections/orbit_sparsity_proof.tex).
If $R(k,t)<32^m$ then
$$
  a_T(N)t \le t w(t+5m)
     \le V(t+5m)-V(5m)\le B_m,\qquad
  B_m=29^m+2\cdot27^m .
$$
For any new value counted in this difference, look back $5m$
steps. The old value is smaller than $32^m$. With at most $3m$
rises the image is below $2\cdot27^m$ by the word envelope.
For at least $3m$ rises the weighted binary count allows at
most $29^m$ such old values. The image bound applies across
all rows together, with no multiplicity for a shared endpoint.

In particular **the entire band is bounded if and only if**
$$
             \exists m,\quad R(k,B_m+1)<32^m .
$$
For necessity choose a power of 32 larger than all attained
values. For sufficiency the width must vanish by time
$B_m+1+5m$. On escape with $a\ge1$ this forces
$R(k,t)\ge32^m$ whenever $at>B_m$. Thus even without the
slope we get an eventual lower bound of order
$t^{\log_{29}32}$ on an escaping band's running height.
[VolumeHeight](../lean/Collatz/VolumeHeight.lean) proves the
integer statements. The last interpretation uses $B_m\le3\cdot29^m$.

### Which count survives compression?

For one common cutoff $N$ the three slopes satisfy
$$
 a_T(N)=a_D(N)=a_{\rm landing}(N).
$$
Both samplings preserve escape. They also preserve meetings
at possibly different times. Take the first fall or the first
landing after a common state. A subsampling which preserved
escape but separated histories by phase would not justify
this step. Even with equal slopes the initial increments and
the sets of states can differ substantially.

Let $A_f$ be the union over **all** times. For $y\ge N$,
$$
 y\in A_D\ \Longleftrightarrow\ 2y\in A_T,\qquad
 y\in A_{\rm landing}\ \Longleftrightarrow\
     y\in A_T\ \text{and}\ (y=1\text{ or }y\equiv20\bmod27).
$$
These are identities of sets with no boundedness assumption.
See [SameRate](../lean/Collatz/SameRate.lean). The experiments
in [frontier.py](../research_directions/fall-clock-2026-12-14/frontier.py)
verify the identities in the finite examples as well.

For the index map the starting interval changes. We have
$$
 a_F(K)\le a_T(27K),\qquad
 a_T(N)\le a_F(\lfloor 2^{18}N/27\rfloor+1).
$$
An index $j<K$ represents $27j+20<27K$. The identification
of 1 and 20 at index zero preserves meetings since both have
the same next landing. Conversely, from $x>0$ strip the
halvings and take one odd step to a unit $y\le 2x$ modulo three.
One of $y,2y,\ldots,2^{17}y$ is 20 modulo 27. Its orbit meets
that of $x$. See [IndexRate](../lean/Collatz/IndexRate.lean).
Changing the cutoff by a constant factor is enough to count
these components. It would not preserve the earlier maxima.

### What the finite tables suggest

At $N=2^{18},2^{19},2^{20}$, the [finite searches](../research_directions/fall-clock-2026-12-14/frontier.txt)
find 154,401, 308,848 and 617,095 distinct shortcut states
outside $[0,N)$. These are about $0.589N$. The last positive
width at 20 bits occurs at step 182. The record was set at
step 132. The search terminates at the first empty layer,
without requiring that every row has been observed at one.

**Open question** Is there a limiting ratio of distinct
states to starts for the union over all times? A single
escaping start would give an infinite union at every larger
cutoff. For a separate question, consider only horizons that
grow with the cutoff.

## A limit law for the union of growing columns

Use the original shortcut $T$. Unlike the dyadic record
problem, the cutoff $N$ can now be any positive integer.
Write $V(N,h)=V_T(N,h)$ and $w(N,h)=w_T(N,h)$.

**Theorem (distinct states).** There is a computable constant
$C$ such that
$$
 \frac{V(N,h)}{N}\longrightarrow C
 \quad\text{whenever}\quad
 N,h\longrightarrow\infty,\qquad h^{20}/N\longrightarrow 0 .
$$
In particular every fixed positive power of $\log N$ as
a deadline gives the same limit, and so does
$h=\lfloor N^{1/25}\rfloor$. No hypothesis about infinite
orbits enters the proof. Even if some small start escapes,
its contribution through the deadline is at most $h+1$.
We need to control all starts together.

### One destination at a time

Take all inverse paths of lengths $0\le i\le t$ to $y$.
Give the path with $a$ odd inputs the forward multiplier
$3^a/2^i$. Put $U_t(y)$ equal to the **largest** such multiplier.
In particular $U_0=1$, and $U_{t+1}(y)$ is the maximum of
$$
 1,\qquad \tfrac12 U_t(2y),\qquad
 \tfrac32 U_t((2y-1)/3)\quad\text{only if }y\equiv2\bmod3 .
$$
Writing $P_t=2^t U_t$ gives the integer recursion
[FirstRows.profile](../lean/Collatz/InverseProfile.lean).
Each $P_t$ has period $3^t$. Moving $y$ by $3^{t+1}$ preserves
the test for the odd predecessor, and moves either
predecessor by a multiple of $3^t$.

For every integer $M\ge0$, the exact test for reaching $y$
from $0\le x<M2^t$ by time $t$ is
$$
                    y<M P_t(y).
$$
For $t=0$ this is the initial column. For $t+1$ the start
cutoff for the induction hypothesis is $(2M)2^t$. Halving
from $2y$ requires $2y<2M P_t(2y)$. For an odd predecessor
$z=(2y-1)/3$ we require $2y-1<6M P_t(z)$. Both $2y$ and
$6M P_t(z)$ are even, so this is equivalent to $y<3M P_t(z)$.
This is where the additive correction becomes harmless.
Allow the initial column as a third possibility. This proves
the test, including equality at excluded upper endpoints.

For $N=q6^t$, a fixed $r<3^t$ now supplies precisely
$r+3^t i$ for $0\le i<qP_t(r)$. The union counts each integer
once, however many paths reach it. In particular
$$
 V(q6^t,t)=q A_t,\qquad A_t=\sum_{r<3^t}P_t(r),\qquad
 C_t=\frac{A_t}{6^t}=\frac1{3^t}\sum_{r<3^t}U_t(r).
$$
Rounding $N$ down and up to multiples of $6^t$ gives
$|V(N,t)/N-C_t|\le A_t/N$. See
[ProfileVolume](../lean/Collatz/ProfileVolume.lean). This
gives a fixed-time limit but the rounding error can grow
quickly with $t$.

### The late part costs little uniformly

Every source that wins at step $d>0$ starts at $x\ge N/2$
and stays at least $x$ through step $d$. For $2^{d+1}\le N$,
[the earlier comparison](../lean-mathlib/CollatzAnalysis/Active.lean)
shows strict multiplier growth on every prefix. With $W_d$
the active-word count, there are at most $\lceil N/2^d\rceil W_d$
such starts. Count them by their low bits, without assuming
any independence of events beyond this prefix.

In particular $W_{20i}\le 2^{19i}$ by the binary word bound.
Thus $2^i w(N,20i)\le 2N$ whenever $2^{20i+1}\le N$.
Let $j\le m$ and $2^{20m+1}\le N$. Widths decrease, so
the next twenty layers after step $20i$ contribute
at most $40N/2^i$ states. Summing from $i=j$ to $m-1$ and
charging the remaining steps at the last width gives
$$
 V(N,h)\le V(N,20j)+80N/2^j+2Nh/2^m.
$$
For $h>0$ choose $m=1+\lfloor\log_2(2^j h)\rfloor$.
If $2(2^{j+1}h)^{20}\le N$ and $h\ge20j$ then
$$
 0\le \frac{V(N,h)-V(N,20j)}{N}\le 82/2^j .
$$
[DiscoveryWidth](../lean/Collatz/DiscoveryWidth.lean) proves
the counting and summation lemmas. [VolumeTail](../lean-mathlib/CollatzAnalysis/VolumeTail.lean)
discharges the hypotheses.

Letting $N$ tend to infinity for fixed $h$ gives the
computable enclosure
$$
 C_{20j}\le C=\sup_t C_t\le C_{20j}+82/2^j.
$$
For the variable deadline under the same finite inequalities,
both $C$ and $V(N,h)/N$ are within intervals of length
$82/2^j$ starting respectively at $C_{20j}$ and $V(N,20j)/N$.
Consequently
$$
 \left|\frac{V(N,h)}N-C\right|
 \le \frac{82}{2^j}+\frac{A_{20j}}{N}.
$$
First fix $j$, then let $N,h$ grow under the stated
conditions. Finally take $j$ arbitrarily large. This
proves the theorem. The enclosure proves computability
and can be expensive to use for numerical approximation.
[VolumeLimit](../lean-mathlib/CollatzAnalysis/VolumeLimit.lean)
checks both the enclosure and the simultaneous limit.

### A distribution of heights

Count only the destinations below $\lfloor aN/b\rfloor$
for fixed integers $a\ge0$ and $b>0$. Denote the count by
$V_{<a/b}(N,h)$. It is increasing in both $N$ and $h$, and
the new values are a subset of the new values in the full
union. With block size $b6^t$, the same argument gives
$$
 \frac{V_{<s}(N,h)}N\longrightarrow
 C(s)=\sup_t \frac1{3^t}\sum_{r<3^t}\min(U_t(r),s),
 \qquad s=a/b.
$$
This is [HeightSample](../lean-mathlib/CollatzAnalysis/HeightSample.lean).
In particular $C(s)=s$ up to $s=1$, from the initial column.
The number of distinct states at least $\lfloor sN\rfloor$
per start tends to $C-C(s)$. Divide by $C$ for the share
among visited states. This samples destinations once.
A maximum may change greatly while the share changes very little.

### Comparison with the inverse-tree literature

[Kontorovich and Lagarias, §6](https://arxiv.org/abs/0910.1944)
discuss the classical inverse tree, the dependence of its pruned
shape on ternary digits (Theorem 6.1) and stochastic models.
Their pruned count excludes multiples of three and counts leaves
at one depth. Here we retain all predecessors, maximize the
forward multiplier across depths including zero, then count
distinct destinations reached from a whole interval. The
tree and its ternary precision are classical. The result of
this calculation is the exact finite test and the common
growing-window law for that union. No stochastic independence
or priority claim is needed.

### An exact mean from compressed ternary residues

The [integer table](../research_directions/fall-clock-2026-12-14/profiles.txt)
gives $C_{12}=3265634232/2176782336>3/2$.
[TernaryProfile](../lean/Collatz/TernaryProfile.lean) verifies
the exact count directly in the kernel. Store $P_t$ in a
ternary tree, low digit first. Fold three identical constant
branches into one leaf. Transform the tree under $y\mapsto 2y$
and $y\mapsto 2y+1$ by propagating the carry. Combine these
by the same maximum as in the profile recursion. At depth 12
we can sum 923 leaves instead of evaluating 531,441 residues
separately. The finite computation and the proof that this
representation works at every depth use no native input.
A finite mean gives a lower bound for the growing-window law,
distinct from the observed all-time ratios at small cutoffs.

**Open question** Can we control discoveries beyond all these
deadlines, including a possible very long tail of terminating
trajectories? The proof does not interchange the all-time union
with the limit in $N$.

## How many states reach very high levels?

Define $E_t(s)$ to be the mean over $y\bmod 3^t$ of
$(U_t(y)-s)_+$, the excess above height $s$ in units of
the starting interval. As $t$ increases, $U_t$ increases
pointwise and its period triples. Thus $E_t(s)$ increases
to $E(s)=\sup_t E_t(s)$. For $s\ge0$ these averages are
bounded by $C$. For rational $s>0$ the preceding result
identifies $E(s)=C-C(s)$ with the limiting number of
different states per start at least $\lfloor sN\rfloor$.

**Theorem.** For every real $s>0$,
$$
  0\le E(s)\le 1/s,\qquad \tfrac32<C=1+E(1)\le2.
$$
The lower bound on $C$ uses only the first twelve steps.
The upper bound allows paths of arbitrary length in the
inverse tree.

For $s\ge1$ the empty path makes zero contribution to the
excess. Replace the maximum of the remaining two contributions
by the sum. The even argument $2y$ visits each residue modulo
$3^t$ three times as $y$ runs modulo $3^{t+1}$. For the
odd predecessor, $y=3j+2$ gives $2j+1$, visiting each residue
once. Hence
$$
 E_{t+1}(s)\le \tfrac12 E_t(2s)+\tfrac12 E_t(2s/3).
$$
Each factor has an explanation. A halving has multiplier
$1/2$ and is always possible. The last rise has multiplier
$3/2$ and is possible on a third of the targets. This uses
marginals only. The gap between the two sides is the mean
**overlap**, namely the smaller of the two nonnegative
contributions where both are present.

Induct on $t$ to prove $E_t(s)\le 1/s$. The right side of
the recursion sends the function $1/s$ to itself, proving
the step for $s\ge1$. Once the bound is known at 1, use
$E_t(s)=E_t(1)+1-s\le 2-s\le 1/s$ for $0<s<1$.
The base case is $E_0(s)=(1-s)_+$. Now take limits.
[ProfileAverage](../lean-mathlib/CollatzAnalysis/ProfileAverage.lean)
checks both marginal identities and the strict lower bound.
[ProfileExcess](../lean-mathlib/CollatzAnalysis/ProfileExcess.lean)
checks the recursion, bound and passage to the limiting height
distribution.

## Two tails with one coefficient

Here are two ways to ask about very high states. In addition
to $E(s)$, take
$$
 P_t^>(s)=\frac{\#\{0\le y<3^t:U_t(y)>s\}}{3^t},\qquad
 P(s)=\lim_{t\to\infty}P_t^>(s).
$$
The superscript distinguishes the fraction from the integer
profile $P_t(y)$. Each test uses an inverse path of length
**at most** $t$. This is a fraction of roots. It is also the
proportion of the 3-adic integers on which some finite path
has multiplier above $s$, by continuity from below.

**Theorem.** There is a single $K\in[0,1]$ such that
$$
     \lim_{s\to\infty}s E(s)=K,\qquad
     \lim_{s\to\infty}s^2 P(s)=K .
$$
The first function measures the limiting number of distinct
destinations per start above a given relative height. The
second concerns the occurrence of large multipliers. First
take the limits defining the functions at a fixed threshold,
then send the threshold to infinity. There is no assertion
of uniformity at thresholds depending on $N$.

### A general two-shift criterion

Suppose $0\le g\le1$ is continuous on the line,
$g(x+d)\le e^d g(x)$ for $d\ge0$, and
$$
  (1+r)g(x)\le g(x+a)+r g(x-b)\quad (x\ge0),
$$
where $a,b,r>0$, $a/b$ is irrational and $a-rb\ne0$.
Then $g$ has a limit at positive infinity.

**Proof.** Write $F(x)=\int_0^xg(u)\,du$, and
$$
 A(x)=F(x+a)-F(x),\qquad B(x)=F(x-b)-F(x),\qquad
 J(x)=A(x)+r B(x).
$$
Integrating the inequality from $x$ to $y$, $0\le x<y$,
gives $J(x)\le J(y)$. The lengths of the two intervals
are fixed. Hence $J$ is bounded and tends to a limit $L$.

Subtract $J(x)$ from $J(x+a)$ to get
$$
 A(x+a)+rA(x-b)-(1+r)A(x)\longrightarrow 0 .
$$
On a sequence $x_i\to\infty$ with $A(x_i)$ tending to
$M=\limsup A$, both shifted values must tend to $M$.
Otherwise one would have to exceed $M$ by a fixed amount
along a subsequence. The same reasoning works for $\liminf$.
The corresponding limit of $B$ is $D=(L-M)/r$.

This propagates along any fixed finite number of the shifts.
Take $m$ steps of size $a$ and $n$ of size $-b$ and telescope.
The increment of $F$ tends to $mM+nD$. As $F$ is 1-Lipschitz,
$$
                  |mM+nD|\le |ma-nb| .
$$
Choose $n=\lfloor ma/b\rfloor$, divide by $m$ and let $m$
grow. Thus $bM+aD=0$, whence $M=aL/(a-rb)$ for **both**
extremes. Put $c=L/(a-rb)$. Increments over lengths $a$
and $b$ now tend to $ac$ and $bc$.

Every fixed integer combination $d$ of the two lengths
therefore gives $F(x+d)-F(x)\to dc$. There are arbitrarily
small positive such lengths, by placing the distinct remainders
of multiples of $a$ modulo $b$ into short bins.
For each one the one-sided growth hypothesis gives
$$
 e^{-d}\frac{F(x+d)-F(x)}d \le g(x)\le
 e^{d}\frac{F(x)-F(x-d)}d .
$$
Take $x\to\infty$ and then $d\downarrow0$ along these lengths.
This proves the criterion. See
[ShiftExtrema](../lean-mathlib/CollatzAnalysis/ShiftExtrema.lean),
[ShiftSizes](../lean-mathlib/CollatzAnalysis/ShiftSizes.lean)
and [ShiftIntegral](../lean-mathlib/CollatzAnalysis/ShiftIntegral.lean)
for a proof in Mathlib.

### Apply the criterion to the excess

Let $g(x)=e^x E(e^x)$. Every $E_t$ is decreasing and
1-Lipschitz in the threshold, so the limit is too.
This gives continuity and the one-sided growth hypothesis.
The reciprocal estimate gives $0\le g\le1$. The predecessor
inequality gives
$$
   4g(x)\le g(x+\log 2)+3g(x-\log(3/2))\quad (x\ge0).
$$
For $a=\log2$, $b=\log(3/2)$ and $r=3$, we have
$a-rb=\log(16/27)<0$. The ratio is irrational by unique
factorization. Hence the first limit exists. See
[HighTail](../lean-mathlib/CollatzAnalysis/HighTail.lean).

### Recover the fraction of roots by differences

For $s\ge1$ the two predecessor tests give
$P_{t+1}^>(s)\le P_t^>(2s)+P_t^>(2s/3)/3$.
Induction gives $P_t^>(s)\le1/s^2$ for $s>0$, using
the trivial bound below one. The maximum over more paths
ensures the fractions increase with depth. For $0<x<y$,
the difference of two excesses lies between two rectangle
areas, first on each root and then in the limit,
$$
 (y-x)P(y)\le E(x)-E(y)\le(y-x)P(x).
$$
Apply this at $s,qs$ for $q>1$ and $qs,s$ for $0<q<1$.
It gives $\liminf s^2P(s)\ge K/q$ for each $q>1$
and $\limsup s^2P(s)\le K/q$ for each $q<1$ with $q>0$.
Let $q$ tend to one. This avoids differentiating a
distribution with possible atoms. See
[MultiplierTail](../lean-mathlib/CollatzAnalysis/MultiplierTail.lean).

## Why the common coefficient is positive

**Theorem.** The coefficient in the preceding limits satisfies
$$
 K\ \ge\ 1/4000 .
$$
In particular $E(s)\sim K/s$ and $P(s)\sim K/s^2$. A large
number of paths need not give a large number of destinations.
Here we construct paths whose **sets of possible destinations**
are disjoint within each factor-of-two range of multipliers.
The constants are chosen just to keep a positive fraction.

### Three quantities attached to a word

Read a parity word $w$ in forward time. Write $t=|w|$ and
$h=h(w)$ for the number of rises. Put
$$
 \lambda(w)=3^h/2^t,\qquad
 \mu(w)=3^h/4^t=\lambda(w)^2/3^h,\qquad
 2^t y=3^h x+C(w).
$$
Thus $\lambda$ is the multiplier, $\mu$ multiplies by $3/4$
on a rise and $1/4$ on a fall, and the integer $C(w)$ is
the correction in [the word formula](../lean/Collatz/ResidueProduct.lean).
The convention $C(\varnothing)=0$ gives
$$
 C(1v)=3^{h(v)}+2C(v),\quad C(0v)=2C(v),\quad
 C(uv)=3^{h(v)}C(u)+2^{|u|}C(v).
$$
For fixed $h,t$, the integer $C(w)$ determines $w$. Its
parity recovers the first letter and the recursion continues.

The set of roots is one class $R(w)$ modulo $3^h$, defined
by $2^t y\equiv C(w)\pmod{3^h}$. It has proportion $3^{-h}$.
To check sufficiency on nonnegative integers, strip off the
last letter. A final fall asks for $2y$. A final rise forces
$2y\equiv1\bmod 3$ and asks for $(2y-1)/3$. The congruence
for the shorter word follows in each case, so on this whole
class $U_t(y)\ge\lambda(w)$. Also $R(uv)$ is contained in
$R(v)$. We use $\mu$ to weight words. No independence is
assumed between these sets of roots.

### A family with controlled correction

Start with a score $s\ge0$. Add one on a rise and spend two
on a fall. Require a nonnegative score at every prefix and
stop immediately at the $h$-th rise. Write $G(h,s)$ for these
words and $G(h)=G(h,0)$. Their total weight $m(h,s)$ satisfies
$$
     1-u^{s+1}\le m(h,s)\le1,\qquad u=4/5 .
$$
Indeed $G(0,s)$ contains just the empty word. At positive
depth, take the two possible first letters. The weights are
$3/4$ times the mass at $(h-1,s+1)$ and $1/4$ times the mass
at $(h,s-2)$ if $s\ge2$. Induct on $2h+s$. For $s=0,1$ the
absent term has formal lower bound $(1-u^{s-1})/4\le0$.
The induction works since $3u/4+1/(4u^2)\le1$. In particular
each $G(h)$ has weight at least $1/5$.

Let $f(2k)=5\cdot2^k$ and $f(2k+1)=7\cdot2^k$. For every
word obeying the score rule, even without the stopping rule,
$$
          3^h\le C(w)+2^t < f(s)3^h .
$$
Induct on the word. The empty word is immediate. A rise uses
$1+2 f(s+1)\le3 f(s)$ and a fall uses $2f(s-2)=f(s)$.
For score zero this confines $C(w)+2^t$ to an interval of
length $4\cdot3^h$. For $h\ge2$ the first two letters must
be rises. Hence all these corrections are congruent modulo
four at a common $h$. If two words of the same $h,t$ have
a common root, their corrections also agree modulo $3^h$.
They must be equal, so we have **injection at fixed counts**.
For $h<2$ there is at most one such word of each length.

### How much can a shallower class cover?

Give every word in $G(h)$ for $h>0$ a label $i$ by
$2^i<\lambda(w)<2^{i+1}$. The score test gives $2t\le3h$,
so $\lambda(w)^2\ge(9/8)^h>1$. Also $t\ge h$, hence $i<h$.
There is no equality at a power of two. **At fixed $h$ the
label determines $t$**.

Use just levels $h=100,200,\ldots$. Remove a word $w\in G(h)$
if a word $v\in G(j)$ at any earlier selected level has the
same label and a common root. Test even against words already
removed. Fix $j<h$ and put $q=h-j=100d$. Split $w=\alpha\beta$
immediately after the $q$-th rise. Then $\alpha\in G(q)$ and
$\beta$ has $j$ rises. Fix $\alpha,v$. The label fixes the
length of $\beta$, and its root must equal $R(v)$ modulo
$3^j$. By the concatenation formula,
$$
 2^{|\alpha|}C(\beta)\le C(w)<5\cdot3^h,\qquad
 C(\beta)<5\lambda(\alpha)3^j .
$$
The possible $C(\beta)$ lie in one class modulo $3^j$.
This allows at most $5\lambda(\alpha)+1\le6\lambda(\alpha)$
different suffixes. We did **not** assume a nonnegative
score for $\beta$ starting at zero.

Every such $w$ satisfies
$$
 \mu(w)=\mu(\alpha)\mu(v)
 \left(\frac{\lambda(w)}{\lambda(\alpha)\lambda(v)}\right)^2
 \le \frac{4\mu(\alpha)\mu(v)}{\lambda(\alpha)^2}.
$$
Since $(9/8)^{50}>256$, we have $\lambda(\alpha)\ge256^d$.
Sum over the suffixes and then over $\alpha,v$. Each of
the latter two families has mass at most one. The total
weight removed due to this $j$ is at most $24/256^d$.
Summing over earlier levels costs at most $24/255<1/10$.
**At least $1/10$ of weight survives per selected level.**

### Sum the disjoint classes

Use the first $R$ selected levels, through $H=100R$.
For any one label $i$, the surviving classes are disjoint
by injection within a level and removal across levels.
Their union lies in $\{U_{2H}>2^i\}$ since $t\le 3H/2$.
We may count everything modulo $3^{2H}$. As
$\mu(w)<4\cdot4^i/3^{h(w)}$, their total weight is at most
$4\cdot4^iP(2^i)$. Sum over labels to get
$$
 \frac R{10}\le4\sum_{i<100R}4^iP(2^i).
$$
Divide by $400R$. The average on the right tends to $K$
by the preceding limit theorem and Cesàro averaging.
This proves the claim.

### Lean proof of positivity

* [WordCredit](../lean/Collatz/WordCredit.lean) proves the
  correction bound and separation, and [WordRoot](../lean/Collatz/WordRoot.lean)
  passes from the modular condition to the profile.
* [TiltedWords](../lean-mathlib/CollatzAnalysis/TiltedWords.lean)
  defines the finite families and proves the mass bound.
  The formal tags include the upper endpoint, which makes
  no difference for these words.
* [TiltedOverlap](../lean-mathlib/CollatzAnalysis/TiltedOverlap.lean)
  bounds each loss and proves that two surviving words with
  a common tag and a common root must be equal.
* [PositiveTail](../lean-mathlib/CollatzAnalysis/PositiveTail.lean)
  takes the finite averages and the Cesàro limit. The theorem
  `CollatzAnalysis.Tilt.positive_tails` includes both limits.

### Relation to previous word counts

[The entropy argument](../research_directions/inverse-competition-2026-12-13/ENTROPY.md)
determines exponential rates at prescribed counts.
[The residue lower bound](../research_directions/inverse-competition-2026-12-13/LOWER.md)
uses positive prefixes to bound collisions. Here we need
positive **total weight** over many lengths, and a bound on
competition between different rise counts for a common
range of multipliers. A subexponential loss in the first
estimate would already be too expensive. The strict
positivity argument supplies both ingredients without a
random model for the inverse tree.

## The time needed to see a high state

The preceding order of limits left open the question of
how much time suffices at a growing threshold. We first
answer it for the profile averages. At each fixed depth
these are actual large-interval limits. Below we distinguish
estimates that also allow the interval to vary with depth.

Use natural logarithms and put
$$
 \gamma=\tfrac34\log3-\log2=\tfrac14\log(27/16),\qquad
 v=\tfrac3{16}(\log3)^2 .
$$
For $s=e^x$ use either of the two functions
$$
 F_t(x)=s E_t(s)\quad\text{or}\quad F_t(x)=s^2P_t^>(s).
$$
In this section $F_t$ denotes a normalized profile statistic,
unrelated to the landing index map $F$. Put $G(x)=\lim_t F_t(x)$,
so $G(x)\to K$ as $x\to+\infty$.

**Theorem.** For every $t\ge0$ and $d>0$,
$$
 F_t(\gamma t+d)\le \frac{vt}{d^2},\qquad
 0\le G(\gamma t-d)-F_t(\gamma t-d)\le\frac{4vt+32}{d^2}.
$$
In particular if $x\to+\infty$ and
$(\gamma t-x)/\sqrt{t+1}\to+\infty$, both normalized
statistics tend to $K$. If $(x-\gamma t)/\sqrt{t+1}\to+\infty$,
both tend to zero. This includes $x=ct$ for fixed $0<c<\gamma$
and $c>\gamma$, respectively. It says nothing about the
vanishing of an individual far record.

### Compare two deadlines on the same root

Write $L$ for the positive linear operator
$$
 Lf(x)=\tfrac14 f(x+\log 2)+\tfrac34 f(x-\log(3/2)).
$$
The predecessor bounds give $F_{t+1}\le L F_t$ on $x\ge0$.
We also have the stronger comparison, for $u\ge t$ and **all** real $x$,
$$
  F_{u+1}(x)-F_{t+1}(x)\le L(F_u-F_t)(x).
$$
For any nondecreasing observable, its value on a maximum
is the maximum of its values. At a fixed root the two
branch values $a,b$ can only increase to $A,B$. The empty
path gives the same value $c$ at both deadlines. Thus
$$
 \max(c,A,B)-\max(c,a,b)\le (A-a)+(B-b).
$$
Take the observable $(z-s)_+$ or $\mathbf1_{z>s}$.
Average at the longer period, in which the shorter one
repeats exactly. The even and odd averages scale as before.
After normalization the weights are $1/4$ and $3/4$ for
**both** observables. Sending $u$ to infinity gives
$G-F_{t+1}\le L(G-F_t)$ on the entire line.

### Why a quadratic suffices

The two shifts defining $L$ have mean $-\gamma$ and
variance $v$. For any real constants $a,b,c$, put
$$
 Q_t(x)=a\big((x-\gamma t+b)^2+vt\big)+c.
$$
Then $LQ_t=Q_{t+1}$ exactly. For the upper estimate use
$(a,b,c)=(1/d^2,-d,0)$. This bounds $F_0$ on $x\ge0$,
where $F_0=0$, and bounds every $F_t$ on $x<0$, where
$Q_t\ge1$. Induction gives the first estimate by evaluating
at $\gamma t+d$.

For the second, use $(4/d^2,d,32/d^2)$. We have
$G(x)-F_0(x)\le\min(1,2e^x)$. At $x\ge-d/2$ the quadratic
at time zero is already at least one. Otherwise
$2e^x\le 32/d^2$ since $e^{d/4}\ge d/4$. The all-real
comparison propagates the bound on the difference. Evaluate
at $\gamma t-d$.

[DepthExcess](../lean-mathlib/CollatzAnalysis/DepthExcess.lean)
proves the comparison and checks both instances.
[DepthRate](../lean-mathlib/CollatzAnalysis/DepthRate.lean)
proves the two finite inequalities and the limits outside
the transition window.

## The normal transition between the two regimes [NoLean]

**Theorem.** Let $\Phi$ denote the standard normal distribution
function. For either normalized statistic, if $t\to\infty$ and
$x=\gamma t+z\sqrt{vt}+o(\sqrt t)$ with fixed real $z$, then
$$
                 F_t(x)\longrightarrow K(1-\Phi(z)).
$$
The middle value is $K/2$. The coefficient $K$ describes
actual overlaps. The shape of the transition comes from
the two shifts alone.

**Proof.** Set $m=\lfloor t^{3/4}\rfloor$, $n=t-m$.
Iterating the all-real comparison $n$ times gives
$$
    G-L^nG+L^n F_m \ \le\ F_t\ \le\ F_n+L^n F_m .
$$
For the right side compare $t$ with $n$ and discard the
nonnegative $L^n F_0$. Now $F_n(x)\to0$ since
$x-\gamma n\sim\gamma m\gg\sqrt t$.

Expand $L^n f(x)=\mathbb E f(Y)$, where $Y=x-S_n$ and
$S_n=B_n\log3-n\log2$ with $B_n$ binomial with parameters
$n,3/4$. This is just the binomial theorem for the commuting
translations. The mean of $Y$ is $\gamma m+O(\sqrt t)$
and its variance $vn$. Hence $Y\to+\infty$ in probability.
In particular $L^nG(x)\to K$, the same limit as $G(x)$.
It remains to evaluate $\mathbb E F_m(Y)$.

Write $Z_n=(S_n-\gamma n)/\sqrt{vn}$. Fix $\epsilon>0$.
On $Z_n\le z-\epsilon$ we have
$Y\ge\gamma m+\epsilon\sqrt{vn}/2$ eventually. The upper
estimate makes $F_m(Y)$ uniformly $o(1)$ there since
$m/n\to0$. On $Z_n\ge z+\epsilon$ the lower estimate
makes $G(Y)-F_m(Y)$ uniformly $o(1)$, and $G(Y)$ tends to
$K$ in mean by boundedness. The remaining strip contributes
at most its probability. The classical de Moivre–Laplace
theorem gives limiting strip probability
$\Phi(z+\epsilon)-\Phi(z-\epsilon)$. Send $\epsilon$ to
zero. This proves the asserted limit.

### Which normal distribution is this?

[Kontorovich and Lagarias](https://arxiv.org/abs/0910.1944)
discuss a Gaussian stopping-time limit for a biased random
walk model in Theorem 3.2 and a central limit theorem for
accelerated trajectories sampled by density in Theorem 5.4.
Here we ask about **existence** of a path from a given
root, or the **count of distinct destinations** from a
starting interval, with a growing deadline. The binomial
law enters in a linear comparison that controls the error
between deadlines. We make no distributional assumption
on the branches of a Collatz tree.

## What Lean needs from the binomial law

**Theorem (conditional transfer).** Let $q$ be the limit of
$\Pr(S_n\ge y_n)$ whenever $n$ tends to infinity and
$(y_n-\gamma n)/\sqrt{n+1}\to u$. Then for every sequence with
$(x_t-\gamma t)/\sqrt{t+1}\to u$, both $F_t(x_t)$ tend to
$Kq$. This is [profile_transition](../lean-mathlib/CollatzAnalysis/Transition.lean).
The premise `Visits.BinomialLimit` is exclusively about a sum of
two-valued independent variables. The [operator identity](../lean-mathlib/CollatzAnalysis/BinomialExpansion.lean)
is a finite sum,
$$
 L^n f(x)=\sum_{h=0}^n {n\choose h} \frac{3^h}{4^n}
          f(x-h\log 3+n\log 2).
$$
This also fixes the weak inequality in the tail at lattice points.

Here is the finite comparison used by Lean. Set $p_n(y)=\Pr(S_n\ge y)$.
For any $B\ge0$ and $a$ such that $G(y)\le B$ for $y\ge a$,
and any $d>0$,
$$
\begin{aligned}
 F_{n+m}(x)-F_n(x)&\le B p_n(x-\gamma m-d)+p_n(x-a)+vm/d^2,\\
 G(x)-F_{n+m}(x)&\le B(1-p_n(x-\gamma m+d))+p_n(x-a)+(4vm+32)/d^2.
\end{aligned}
$$
Indeed, for $Y=x-S_n$ use the upper quadratic estimate on
$Y>\gamma m+d$ and the lower one on $Y\le\gamma m-d$. On the
remaining parts of each comparison use $G\le B$ whenever
$Y\ge a$, paying at most one extra unit on $Y\le a$.
The [two inequalities](../lean-mathlib/CollatzAnalysis/BinomialBounds.lean)
hold at every deadline.

[Choose](../lean-mathlib/CollatzAnalysis/SplitWindow.lean)
$m=\lfloor(t+1)^{3/4}\rfloor$, $n=t-m$ and
$d=((m+1)(t+1))^{1/4}$. Then $m/\sqrt t\to\infty$ and
$m/t\to0$. In particular $p_n(x_t-a)$ and $F_n(x_t)$ tend
to zero by the quadratic bounds. Also $m/d^2\to0$ and
$d/\sqrt t\to0$. For each $B>K$ we can choose a fixed $a$.
The upper limiting bound is $Bq$ and the lower one is
$K-B(1-q)$. Letting $B$ decrease to $K$ proves the transfer.
At $u=z\sqrt v$, de Moivre–Laplace supplies $q=1-\Phi(z)$.
The general identification is external. At the midpoint the
[pairing argument](#a-direct-proof-at-the-center) proves the input in Lean.

## High values in an actual table

Let $V_{N,t}$ contain every $T^i(x)$ for $0\le x<N$, $0\le i\le t$,
once each. Retain zero. Put
$$
 H(N,t,s)=\#\{y\in V_{N,t}: y\ge Ns\}.
$$
**Theorem.** For every positive integer $N$, every $t\ge0$ and
every real $s\ge0$,
$$
 \left|sH(N,t,s)/N-sE_t(s)\right|
 \le 120\,\frac{2^t}{N\sqrt{t+1}}+5\,\frac{t2^t}{N^2}.
$$
See [finite_count](../lean-mathlib/CollatzAnalysis/HighWords.lean).
The bound is uniform in $s$ and uses no divisibility or
probability hypothesis. In particular if $t\to\infty$ and
$2^t/(N\sqrt{t+1})\to0$, the right hand side tends to zero.
The second term is five times the square of this ratio
times $t(t+1)/2^t$.

Take $s=\exp(x_t)$ with $x_t\to\infty$. The limit of $sH/N$
is $K$ if $(\gamma t-x_t)/\sqrt{t+1}\to+\infty$, zero if
it tends to $-\infty$ and $K(1-\Phi(z))$ if
$x_t=\gamma t+z\sqrt{vt}+o(\sqrt t)$. The [transfer](../lean-mathlib/CollatzAnalysis/FiniteLimits.lean)
checks all three cases. Only the last with $z\ne0$ uses an external binomial
limit.

### One estimate for counts and sums

Fix a nonnegative nondecreasing observable $f$ on $[0,\infty)$
and $F$ with $F(0)=0$ such that
$$
 (b-a)f(a)\le F(b)-F(a)\le(b-a)f(b)\qquad(0\le a\le b).
$$
Use $f=1_{[sN,\infty)}$, $F(x)=(x-sN)_+$ for the count and
$f(x)=x$, $F(x)=x^2/2$ for the sum. Every word $w$ of length
$i\le t$ with $h$ rises has
$$
 q_w=3^h,\qquad \lambda_w=q_w/2^i,\qquad
 \delta_w=C(w)/2^i,\quad B_w=N\lambda_w+\delta_w.
$$
Then
$$
 \left|\sum_{y\in V_{N,t}} f(y)
 -\operatorname{avg}_{y\bmod 3^t} F(NU_t(y))\right|
 \le 5\sum_{|w|\le t} f(B_w).
$$

**Proof.** The endpoint equation $2^i y=q_w x+C(w)$ forces
one residue $r_w$ modulo $q_w$. Every nonnegative $y$ in that
class has a nonnegative source. Strip off last steps, using
the even predecessor $2y$ or the odd predecessor $2\lfloor y/3\rfloor+1$
when $y\equiv2\bmod3$. The divisibility test from Chapter 3
checks every prescribed parity. At $r_w$ this gives a source
less than $2^i$ and $\delta_w<q_w$. The source is below $N$
exactly for $y<B_w$. See [RootPath](../lean/Collatz/RootPath.lean).

For a single progression $r\bmod q$ the sum of $f$ below $b$
differs from $F(b)/q$ by at most $2f(b)$. Indeed at an integer
cutoff $m$ let $A$ be $q$ times the sum and $d$ the distance to
the next sample at or after $m$. Induction with the two rectangle
inequalities gives
$$
 F(m)-(q-d)f(m)\le A\le F(m)+df(m).
$$
When we advance the cutoff by one, $d$ decreases by one except
that a sample adds $q$. For a real cutoff use $m=\lfloor b\rfloor$
and allow one more sample. See [ProgressionSum](../lean-mathlib/CollatzAnalysis/ProgressionSum.lean).

Insert words by increasing $h$. Earlier classes are constant in
membership on the class being inserted. On it the old maximum
cutoff $a$ changes to $\max(a,B_w)$. A nonempty change contributes
one interval with error at most $4f(B_w)$ by subtracting two
prefix estimates. Its contribution to the model is the same
change in $F$ divided by $q_w$, since the class has that weight
in a full ternary period. Finally replace all $B_w$ by $N\lambda_w$.
At each $y$ charge the decrease in $F$ to one maximizing word.
It is at most $q_w f(B_w)$ there and the word has weight $1/q_w$.
This costs at most one more $f(B_w)$ per word. The straight
cutoff is $NU_t(y)$ by the profile witness. See
[RootEnvelope](../lean-mathlib/CollatzAnalysis/RootEnvelope.lean)
and [TableEstimate](../lean-mathlib/CollatzAnalysis/TableEstimate.lean).

At length $i$, $\sum_w\lambda_w=2^i$ and
$\sum_w\delta_w=(i/4)2^i$. To see the latter, prefix a word by
a fall or a rise. The two translations are $\delta_w$ and
$\delta_w+\lambda_w/2$. [WordBudget](../lean-mathlib/CollatzAnalysis/WordBudget.lean)
proves both identities. For $Q_t=\operatorname{avg}U_t^2$ we get
$$
 \left|\sum_{y\in V_{N,t}}y-N^2 Q_t/2\right|
 \le 5(N+t/4)2^{t+1}.
$$

### Why a square root is saved

At length $i$ put weight $\lambda_w/2^i$ on each word. Its rise
count has masses $p_i(h)=\binom ih 3^h/4^i$. We use
$p_i(h)\le2/\sqrt{i+1}$. At $i=4m$ a mode is $3m$. The ratio
of successive four-step peaks is
$$
 \frac{9(4m+1)(4m+2)(4m+3)}
 {64(3m+1)(3m+2)(m+1)}.
$$
Its square times $m+2$ is at most $m+1$ by expansion. This proves
the bound for $4m$ through $4m+3$ since each new entry is an
average of two older entries. See [BinomialPeak](../lean-mathlib/CollatzAnalysis/BinomialPeak.lean).

For $B_w\ge sN$ and $\lambda_w<s/2$ we have $s\le2\delta_w/N$.
For $\lambda_w\ge s/2$, $s/\lambda_w$ is at most two and
drops by a factor three per additional rise. The sum of these
ratios over such **rise counts** is at most three. Thus
$$
 s\sum_{|w|=i}1_{\{B_w\ge sN\}}
 \le 6\cdot2^i/\sqrt{i+1}+i2^i/(2N).
$$
Lean writes the geometric terms as consecutive differences of
$\min(3,3s2^i/(2\cdot3^h))$. Sum over $i$ and use
$\sum_{i=0}^t2^i/\sqrt{i+1}\le4\cdot2^t/\sqrt{t+1}$ by
induction. The general comparison proves the announced bound.

### Sixteen starts become a family

At $t=4n$, $N=16^n$ the central threshold is exactly
$Ne^{\gamma t}=27^n$. Put $H_n=H(16^n,4n,(27/16)^n)$.
The theorem at $z=0$ gives
$$
                  (27/256)^n H_n\longrightarrow K/2 .
$$
The [midpoint proof](../lean-mathlib/CollatzAnalysis/BinomialMidpoint.lean)
discharges the last hypothesis of [central_limit](../lean-mathlib/CollatzAnalysis/FiniteLimits.lean).
[Small tables and independent checks](../research_directions/height-front-2026-12-14/README.md)
illustrate the scale.

The fixed-length parity parametrization used here is classical.
See [Terras](../lean/book/related-work.md#lit-parity) and the
[earlier comparison with the inverse literature](#comparison-with-the-inverse-tree-literature).
The statistic is a union across **all** columns with multiplicity
one. The uniform rounding estimate lets the threshold grow along
with time in an actual table. It does not determine the greatest
record or its time.

**Open question** Can the central transition be proved when
$t/\log_2 N$ tends to a fixed number larger than one?

### A direct proof at the center

For $4m$ trials with success probability $3/4$ pair the masses
$L_j=p_{4m}(3m-j)$ and $R_j=p_{4m}(3m+1+j)$ for $0\le j\le3m$,
with masses outside the support zero. Each $L_j\ge R_j$.
At $j=0$ use the mode. To advance one step when $j+1<m$, use
$p_{4m}(k+1)/p_{4m}(k)=3(4m-k)/(k+1)$ and
$$
 9(m-j-1)(m+j+1)\le(3m-j)(3m+j+2).
$$
Beyond this the right side of the pair is zero. The masses
sum to one and have mean $3m$, hence
$$
 \sum_{j=0}^{3m} (2j+1)(L_j-R_j)=1.
$$
For any fixed positive integer $J$, by splitting at $J$ and
using the single-mass bound for the first part we have
$$
 0\le D_m=\sum_{j=0}^{3m}(L_j-R_j)\le
 2J/\sqrt{4m+1}+1/J.
$$
Thus $D_m\to0$, and the chance of at least $3m$ successes
is $(1-D_m)/2+L_0\to1/2$. See [BinomialPairs](../lean-mathlib/CollatzAnalysis/BinomialPairs.lean).

Scores lie on a lattice of spacing $\log3$. Changing the
threshold from $x$ to $y$ changes the upper-tail probability
by at most $(1+|y-x|/\log3)2/\sqrt{n+1}$. In particular the
probability at the mean changes by at most $4/\sqrt{n+1}$ over
one new toss by conditioning on that toss. This covers the
three steps after each multiple of four and all displacements
$o(\sqrt n)$. The [unconditional Lean theorem](../lean-mathlib/CollatzAnalysis/BinomialMidpoint.lean)
gives the limit $K/2$ for the scaled count under the stated
growth condition, even if the central threshold is multiplied
by any fixed positive number. The elementary binomial limit
itself is classical.

## Almost all the values carry half the sum

For $N=256^n$ take all starts $0\le x<N$ and all shortcut times
$0\le i\le8n$. In the set $V=V_{N,8n}$ keep each value just
once and let $A=\{y\in V:y<432^n\}$. Then
$$
 \frac{|A|}{|V|}\longrightarrow 1,\qquad
 \frac{\sum_{y\in A} y}{\sum_{y\in V} y}\longrightarrow\frac12,
 \qquad |V\setminus A|\sim K(4096/27)^n.
$$
All three are consequences of the following more general laws.
See [HalfHeight](../lean-mathlib/CollatzAnalysis/HalfHeight.lean) for
the specialization, [the first examples](../research_directions/height-front-2026-12-14/central.txt)
for scale, and [Chapter 13](../lean/book/Chapter13.html) for the intuition.

### The second moment of the best multiplier

Write $C_t=\operatorname{avg}U_t$, $Q_t=\operatorname{avg}U_t^2$,
where the average uses one complete ternary period. Define
$$
 J_t(x)=\tfrac12\operatorname{avg}\big[U_t^2-(U_t-e^x)_+^2\big].
$$
Its derivative at every real $x$ is $e^x E_t(e^x)$, between
zero and one. The square on the positive part is what makes
the derivative exist at the knots. Since $1\le U_t\le(3/2)^t$,
$J_t(0)=C_t-1/2$ stays bounded and $J_t(t\log(3/2))=Q_t/2$.

**Claim.** For $b\ge0$, $J_t(bt)/t\to K\min(b,\gamma)$.
For any fixed $0\le a<b\le\gamma$ remove a length
$m=\lfloor(t+1)^{3/4}\rfloor$ from both ends of $[at,bt]$.
By the mean value theorem the change over the remaining interval
is $((b-a)t-2m)J_t'(x_t)$ at an interior point. There $x_t\to\infty$
and $(\gamma t-x_t)/\sqrt{t+1}\to+\infty$, so the derivative tends
to $K$. Restoring the ends costs at most $2m=o(t)$. For
$\gamma\le a<b$ the same argument gives limiting slope zero.
Split at $\gamma$ to obtain the claim. In particular
$$
                  Q_t/t\longrightarrow 2\gamma K.
$$
See [ClippedProfile](../lean-mathlib/CollatzAnalysis/ClippedProfile.lean)
and [ProfileSlope](../lean-mathlib/CollatzAnalysis/ProfileSlope.lean).
No identification of the transition at the center enters this argument.

### A uniform law on the log scale

Assume $t\to\infty$ and $2^t=o(N\sqrt{t+1})$ with $N=N(t)>0$.
Let $V=V_{N,t}$. Applying the [sum estimate](#one-estimate-for-counts-and-sums)
and dividing by $tN^2$ gives
$$
 \frac{\sum_{y\in V}y}{tN^2}\longrightarrow\gamma K.
$$
For $R=Ne^x$ apply the same estimate with
$f(y)=\min(y,R)$ and $F(y)=(y^2-(y-R)_+^2)/2$. Its model
is $N^2 J_t(x)$ with error at most $5(N+t/4)2^{t+1}=o(tN^2)$.
Exactly
$$
 \sum_{y\in V}\min(y,R)=\sum_{y\in V,\ y<R}y+R H(N,t,e^x).
$$
The final term divided by $tN^2$ tends to zero uniformly in
$x$ since $e^xH/N$ is uniformly bounded by the count estimate.
At $x=bt$ we conclude
$$
 \frac{\sum_{y\in V,\ y<Ne^{bt}}y}{tN^2}\longrightarrow K\min(b,\gamma),
 \qquad
 \frac{\sum_{y\in V,\ y<Ne^{bt}}y}{\sum_{y\in V}y}\longrightarrow
 \frac{\min(b,\gamma)}{\gamma}
 \qquad (b\ge0).
$$
This is [HeightMass](../lean-mathlib/CollatzAnalysis/HeightMass.lean).
Thus sampling the distinct destinations with probability proportional
to their height gives the uniform limit on $[0,\gamma]$ for
$\log(y/N)/t$. Zero has weight zero. Negative arguments follow by
comparison with $b=0$. An inclusive cut has the same limit by
squeezing between nearby strict cuts.

### Two different means

At $s=1$ the count estimate gives $|V|/N\to C$ since all
$N$ smaller values occur initially. Hence the arithmetic mean
of the distinct destinations divided by $tN$ tends to $\gamma K/C$.
The fraction of entries at least $R=Ne^{bt}$ tends to zero for
every fixed $b>0$. For $0<b<\gamma$ their count is asymptotic
to $KNe^{-bt}$. This tends to infinity by the growth condition.
Their sum is asymptotic to $K(\gamma-b)tN^2$ by subtraction.
So their mean divided by $tR$ tends to $\gamma-b$. See
[MeanHeight](../lean-mathlib/CollatzAnalysis/MeanHeight.lean).
For $t=8n$, $N=2^t$, $b=\gamma/2$, the threshold is exactly
$432^n$, giving the announced split.

These are deterministic laws for the union of columns. The
[comparison with trajectory and inverse-tree statistics](#comparison-with-the-inverse-tree-literature)
applies here too. The new ingredient in the argument is to use
a capped weight with the scaled count as its derivative, after
removing repeats across rows and times. The laws give no bound
on a single exceptional trajectory beyond what the sum implies.

This raises a second question. Where does the weight lie if we
keep only the values first seen at a particular time?

## Height at the moment of discovery

Let $j(y)$ be the first column in which $y$ occurs in $V_{N,t}$.
For $N=2^t$, sum the values satisfying
$$
                       16^{j(y)}y^4<27^{j(y)}N^4 .
$$
The sum divided by the sum of **all** different values tends
to $1/2$. If we keep only the successes with $j(y)\le k(t)$,
where $k\le t$ and $k/t\to a>0$, the share tends to $a/2$.
This also holds for $2^t=o(tN)$. [OwnHeight](../lean-mathlib/CollatzAnalysis/OwnHeight.lean)
proves the result including the initial column. No external
probability limit is required.

### From the sum to the next column

Let $L_i=V_{N,i+1}\setminus V_{N,i}$ be the column of values
first seen at step $i+1$. The inverse model for its total
weight divided by $N^2$ is
$$
 d_i=(Q_{i+1}-Q_i)/2,\qquad Q_i=\operatorname{avg}U_i^2 .
$$
**Lemma.** $d_i$ decreases weakly to $\gamma K>0$.

Apply [the two-branch comparison](../lean-mathlib/CollatzAnalysis/DepthExcess.lean)
to $f(z)=(z_+)^2/2$. Its gains from one additional step are
nonnegative. Moving forward one step, the even branch contributes
at most $d_i/4$ and the odd branch at most $(9/4)d_i/3$, so
$d_{i+1}\le d_i$. For any sequence $w_i$ with nonincreasing
differences, the slopes on $[i,2i]$ and $[0,i]$ sandwich
$w_{i+1}-w_i$. Both converge to $\ell$ if $w_i/i\to\ell$.
Use $w_i=Q_i/2$ and the [second moment](#the-second-moment-of-the-best-multiplier).
See [ConcaveLaw](../lean-mathlib/CollatzAnalysis/ConcaveLaw.lean).
The monotonicity refers to the model. The actual sum added to a
fixed finite table need not decrease at each step.
[The subsequent identity](discovery_sums.md#at-one-there-is-a-common-intercept)
gives $d_i=a_1(i+1)$ and an exponentially accurate constant
term for the model. For $N\ge c2^t$ it transfers the same
constant term to actual tables with a vanishing error.

### A distribution for one column

For $x\in\mathbb R$ set
$$
 B_i(x)=\operatorname{avg}\min(U_i^2,e^{2x})/2,\qquad
 D_i(x)=B_{i+1}(x)-B_i(x).
$$
The complementary increment is $d_i-D_i(x)$. Both increments
are nonnegative. Indeed the two observables $\min(z^2,e^{2x})/2$
and $(z^2-e^{2x})_+/2$ are increasing on $z\ge0$. Both
satisfy $f_x(az)=a^2 f_{x-\log a}(z)$ for $a>0$. Thus the
increments at $i+1$ are each bounded above by applying the same
averaging operator $L$ to the increment at $i$,
$$
      Lf(x)=(f(x+\log 2)+3f(x-\log(3/2)))/4.
$$
This uses the inequality for the change of a maximum. It
already includes competition for the same destination.

Write $p_i(x)=\Pr(S_i\ge x)$ for the score
$S_i=h\log3-i\log2$ with $h$ binomial of parameters $i,3/4$.
For $i=n+m$, iterate the two inequalities $n$ times.
Since $1\le U_m,U_{m+1}\le(3/2)^{m+1}$, $D_m(x)=0$ for
$x\le0$ and $d_m-D_m(x)=0$ for $x\ge c_m=(m+1)\log(3/2)$.
Everywhere else use $d_m$ as an upper bound. Consequently
$$
 D_i(x)\le d_m(1-p_n(x)),\qquad d_i-D_i(x)\le d_m p_n(x-c_m).
$$
See [SplitGain](../lean-mathlib/CollatzAnalysis/SplitGain.lean).
Adding $m$ tosses changes a score by between $-m\log 2$ and
$m\log(3/2)$. The bounds on either side therefore use the
tail at $i$ with shifts of at most $(m+1)\log3$. By the
[lattice estimate](#a-direct-proof-at-the-center),
$$
 |D_i(x)-d_i(1-p_i(x))|
 \le d_m-d_i+2d_m(m+2)/\sqrt{i+1}.
$$
Let $i$ grow, then $m$. This gives **uniform convergence of
the difference to zero**, even though the functions vary
with $i$. See [LayerCurve](../lean-mathlib/CollatzAnalysis/LayerCurve.lean).
The proof controls the entire distribution by the loss of
total weight after a fixed earlier time.

### From the profile to first appearances

Let $W_i(x)=\sum_{y\in L_i,\ y<Ne^x} y$ and $W_i=\sum_{y\in L_i}y$.
The [finite sum and count bounds](#high-values-in-an-actual-table)
give
$$
 \left|\frac{1}{N^2}\sum_{y\in V_{N,i},\ y<Ne^x} y-B_i(x)\right|
 \le R(N,i),\qquad R(N,i)=130(2^i/N+i2^i/N^2).
$$
Indeed $B_i(x)=J_i(x)-e^x E_i(e^x)$, so subtract the scaled
count from the capped sum, treating ties on the upper side.
The same error applies to the total with model $Q_i/2$.
Subtracting adjacent estimates gives
$$
 |W_i(x)/N^2-D_i(x)|\le 2R(N,i+1),\qquad
 |W_i/N^2-d_i|\le 2R(N,i+1).
$$
[ExactSlice](../lean-mathlib/CollatzAnalysis/ExactSlice.lean)
also proves $L_i$ is exactly the set of values in `FirstRows.layer`
at time $i+1$.

**Theorem.** If $i\to\infty$ and $2^i=o(N)$ then
$$
 W_i/N^2\to\gamma K,\qquad
 \sup_x |W_i(x)/W_i-\Pr(S_i<x)|\to0.
$$
Both error terms vanish. Division is valid eventually by
positivity of $\gamma K$. See [LayerLaw](../lean-mathlib/CollatzAnalysis/LayerLaw.lean).

**Example.** With $N=256^n$ the values first seen at step
$4n$ split in half by sum at $432^n$ in the limit. Indeed
$2^{4n-1}/N\to0$ and the log cut is $\gamma(4n)$, a bounded
distance from the mean score after $4n-1$ tosses. Use the
unconditional midpoint. The [earlier uniform law](#almost-all-the-values-carry-half-the-sum)
gives the same split for the entire table through step $8n$.
See [MidColumn](../lean-mathlib/CollatzAnalysis/MidColumn.lean)
and the [exact small examples](../research_directions/height-front-2026-12-14/discoveries.txt).
The speed of convergence may differ between the two lists.

### A different cut at each step

**Theorem.** For $2^t=o(tN)$ as $t\to\infty$,
$$
 \frac1t\sum_{i=0}^{t-1}
 |W_i(x_i)/N^2-\gamma K\Pr(S_i<x_i)|\longrightarrow0
$$
uniformly over all real lists of cuts $(x_0,\ldots,x_{t-1})$.
The list may depend on $t$. The total weight of $V_{N,t}$
divided by $tN^2$ tends to $\gamma K$ in the same range.

**Proof.** The sum of the finite errors is at most $4R(N,t)$
because $2R(N,i)\le R(N,i+1)$. After division by $t$ the term
$2^t/N^2$ also vanishes, being $(2^t/(tN))^2 t^2/2^t$.
Average the uniform profile errors by Cesàro, including
$|d_i-\gamma K|$. For the total use the estimate with $Q_t/2$.
See [MovingCut](../lean-mathlib/CollatzAnalysis/MovingCut.lean).
No exchange of a pointwise limit and a growing maximum is needed.

**Corollary.** Let $k\le t$, $k\to\infty$, $k/t\to a$.
Then $\sum_{y\in V_{N,k}}y/\sum_{y\in V_{N,t}}y\to a$.
If $p_i(x_i)\to q$ for a fixed sequence of cuts, the share
obtained by imposing them on steps $1$ through $k$ tends to
$a(1-q)$. Indeed the preceding bound holds on any subset of
steps, and the average predicted share through $k$ tends to
$1-q$. The initial column weighs at most $N^2$. See
[ArrivalLaw](../lean-mathlib/CollatzAnalysis/ArrivalLaw.lean).
For $x_i=\gamma(i+1)$, the proved midpoint gives $q=1/2$.
Raising $y<Ne^{\gamma j}$ to the fourth power gives exactly
the integer test at the beginning of this section.

### Normal fluctuations around discovery time [NoLean]

Set $x_i=\gamma(i+1)+z\sqrt{v(i+1)}$ with $v=3(\log3)^2/16$.
The ordinary binomial central limit theorem gives $q=1-\Phi(z)$.
Thus if a distinct value is sampled with probability proportional
to its height, the pair
$$
 \left(\frac{j}{t},\frac{\log(y/N)-\gamma j}{\sqrt{vj}}\right),
 \qquad j=j(y),
$$
tends in distribution to independent uniform on $[0,1]$ and
standard normal variables. Assign any fixed second coordinate
at step zero, whose share tends to zero. For any $0<a\le1$
use $k=\lfloor at\rfloor$. The limit on lower rectangles is
$a\Phi(z)$ by the corollary, with the endpoint and other
inequalities by continuity. The joint transfer in Lean ends
at $a(1-q)$. The full Gaussian identification here is written.

The [comparison with earlier Gaussian laws](#which-normal-distribution-is-this)
still matters. The random choice here is a height-weighted
distinct integer and its **first** time in a deterministic
table. Repeated visits receive no extra weight. We use classical
binomial asymptotics only for the explicit score. We make no
claim to have surveyed every weighted statistic in the literature.

**Open question** Does the one-column theorem hold when $N=2^{i+1}$?
The sum over many columns tolerates the last few large errors.
At the exact last column that argument is unavailable.

## Predicting height from discovery time

A distinct value $y$ has weight $y$ and first column $j$.
Write $A_k=V_{N,k}$ for the early discoveries and put
$$
 F_k=\{y\in V_{N,t}:16^k y^4<27^kN^4\},\qquad
 G=\{y\in V_{N,t}:16^j y^4<27^jN^4\}.
$$
Here $k$ is fixed across the entire table. The moving test
uses each value's own $j$. Write $w(S)=\sum_{y\in S}y$ and
$d(S,S')=w(S\triangle S')$.

### A finite bound for the fixed test

**Theorem.** Put $c=\log(3/2)$, $v=3(\log3)^2/16$ and
$A=1+(2v+2c^2)/\gamma^2$. For $0\le k\le t$, $N\ge1$,
$$
 \frac{d(A_k,F_k)}{N^2}
 \le 8d_0 A\sqrt{t+1}+520(2^t/N+t2^t/N^2).
$$
Here $d_0=(Q_1-Q_0)/2=5/24$, using $U_1=1,1,3/2$.
It follows that the fraction of mismatched weight tends
to zero uniformly in $k$ for $2^t=o(tN)$. For $N=2^t$
the fraction is $O(1/\sqrt t)$.

**Proof.** Use the preceding [one-column bounds](#a-distribution-for-one-column)
with $m=0$, $x=\gamma k$. Before the cut ($i<k$), the model
weight of new values too high is at most $d_0 p_i(x-c)$.
After it ($i\ge k$), the corresponding weight below the cut
is at most $d_0(1-p_i(x))$. All starts themselves are below
the cut. The probabilities $u$ on the two sides satisfy
$$
 0\le u\le1,\qquad
 (\gamma r)^2u\le(2v+2c^2)(t+1),\qquad r=|i-k|.
$$
Indeed their distances from the mean on the relevant side
are $g=\gamma r-c$ and $g=\gamma r$. If $g>0$, use the
second-moment bound $g^2 u\le vi$. The inequality follows
from $\gamma r\le\max(g,0)+c$ even for $g\le0$.

Set $b=\sqrt{t+1}$, $P_r=4Ab^2/(b+r)$. We have
$u(b+r)(b+r+1)\le4u(b^2+r^2)\le4Ab^2$. Hence $u\le P_r-P_{r+1}$.
Each side of the crossing costs at most $4d_0Ab$ by telescoping.
In the actual table the distance is the total at $k$ plus
the weight below the cut at $t$ minus twice that below it at $k$.
Apply the three finite comparisons, at cost at most $4R(N,t)$.
See [CrossBound](../lean-mathlib/CollatzAnalysis/CrossBound.lean)
and [TimeCut](../lean-mathlib/CollatzAnalysis/TimeCut.lean).

### Any forecast for the moving test

**Theorem.** Under $2^t=o(tN)$ let a predictor give one
yes/no answer for each discovery time. It may know the full
table and choose a new rule for each $t$. If $B$ is the set
of values receiving yes then
$$
                 d(B,G)/w(V_{N,t})\longrightarrow1/2.
$$
In particular, choosing the heavier side in each column is
asymptotically no better than always answering yes.

**Proof.** At $x_i=\gamma(i+1)$ the binomial probability
$\Pr(S_i<x_i)$ tends to $1/2$ by the direct pairing proof.
The [absolute error estimate](#a-different-cut-at-each-step)
therefore gives
$$
 \frac1t\sum_{i<t}|W_i(x_i)/N^2-\gamma K/2|\to0 .
$$
We likewise have $\frac1t\sum_{i<t}|W_i/N^2-\gamma K|\to0$
by the finite estimate for a whole layer and $d_i\to\gamma K$.
The predictor pays either $W_i(x_i)$ or $W_i-W_i(x_i)$,
and at most $N^2$ initially. The error after division by
$tN^2$ is bounded by the sum of the two displayed mean errors
and $1/t$. Divide by the limiting total $\gamma K>0$.
The [finite decomposition](../lean-mathlib/CollatzAnalysis/TimeVote.lean)
and [uniform error](../lean-mathlib/CollatzAnalysis/HalfVote.lean)
are checked. There is no assertion of stochastic independence
of consecutive parities along a trajectory.

### Two tests give four equal shares

Take $B=A_k$. The triangle inequality gives
$|d(F_k,G)-d(A_k,G)|\le d(A_k,F_k)$. Thus
$d(F_k,G)/w(V_{N,t})\to1/2$ for every sequence $k\le t$.
When $k/t\to a>0$, $w(F_k)$ has share $a$ and $w(G)$ has
share $1/2$. Their intersection then has share $a/2$ by
inclusion and exclusion. At $N=256^n$, $k=4n$, $t=8n$
the fixed cut is exactly $y<432^n$. Both, fixed only, moving
only and neither each carry one quarter in the limit. See
[TwoTests](../lean-mathlib/CollatzAnalysis/TwoTests.lean),
[the book](../lean/Collatz/FourGroups.lean) and
[small tables](../research_directions/height-front-2026-12-14/discoveries.txt).
All four shares refer to sums. The count of entries below
$432^n$ already has limiting share one.

### The best time rule for a fixed cut

Assume $k/t\to a\in(0,1)$ and $2^t=o(N\sqrt{t+1})$. The
finite bounds above have an asymptotically sharp counterpart
for both the simple rule and the optimum over all forecasts $B$
that are constant on each discovery column. More precisely,
$$
 \frac{d(A_k,F_k)}{N^2\sqrt{k}}\longrightarrow
 K\sqrt{\frac{2v}{\pi}},\qquad
 \frac{\min_B d(B,F_k)}{N^2\sqrt{k}}\longrightarrow
 K\sqrt{\frac{2v}{\pi}} .
$$
Consequently the leading mismatch **fraction** for either rule
is $\sqrt{2av/\pi}/(\gamma\sqrt t)$, independent of $K$.

**Lean proof.** See [the endpoint formula](#two-endpoints-price-a-prediction)
below. It reduces the constant to Stirling's formula. In
particular [the exact fractional limits](../lean-mathlib/CollatzAnalysis/StirlingCenter.lean)
have no normal-limit hypothesis.

**Alternative proof by normal approximation [NoLean].**
For the optimum, replace the payment per column by the
smaller of its lower and upper weights. The payment from the
starting column is zero for both rules. Summing the bounds on
$W_i(\gamma k)$ and $W_i$ gives error $O(R(N,t))=o(\sqrt k)$
in units $N^2$, since taking a minimum is 1-Lipschitz in the
maximum norm and $t2^t/N^2=o(1)$. The smaller model weight is
at most the model payment of the simple rule.

Write $u=(i-k)/\sqrt k$. On any fixed bounded interval of $u$,
the model lower weight tends uniformly to
$\gamma K\Phi(-\gamma u/\sqrt v)$. Indeed the centered score
threshold tends to $-\gamma u/\sqrt v$ along any sequence
with a limiting $u$. Use the classical binomial limit, the
uniform [profile comparison](#a-distribution-for-one-column)
and $d_i\to\gamma K$. A subsequence in a compact interval
would contradict this if uniformity failed. The complementary
weight has the complementary normal probability. For $u<0$
the smaller side is the upper one in the limit, for $u>0$ it
is the lower one, and at zero the limiting weights agree. Thus
both payments have the same limiting integrand
$\gamma K\Phi(-\gamma |u|/\sqrt v)$.

For $|u|>L$, the telescoping estimate in the finite proof
bounds either sum by $2d_0 P_{\lfloor L\sqrt k\rfloor}$
before normalization, or $O(1/L)$ after division by $\sqrt k$,
uniformly for large $k$. Both ends of the time interval recede
on this scale. Riemann summation and then $L\to\infty$ give
$$
 2\gamma K\int_0^\infty \Phi(-\gamma u/\sqrt v)\,du
   = K\sqrt{2v/\pi},
$$
using the positive-part mean of a standard normal.
The [earlier literature comparison](#which-normal-distribution-is-this)
describes the distinction between the binomial score and an
orbit sampled by density. The forecast here concerns first
appearances with multiplicities removed.

**Open question** Which features besides time can predict
the moving test with a limiting advantage?

## Near the maximum of a finite table

Fix $N=b2^t$, with integers $b\ge1$ and $t\ge1$. The table
contains $T^i(x)$ for $0\le x<N$ and $0\le i\le t$. Use
the [shortcut](../lean/Collatz/Basic.lean). Count a value once
even if several rows or columns reach it.

### The last three entries of one row

**Theorem.** For $b=1$, $t\ge2$ every occurrence at height
at least $3^{t-1}$ has $x=2^t-1$ and $i\ge t-2$.
The four largest distinct entries, in descending order, are

$$
 3^t-1,\quad 2\cdot3^{t-1}-1,\quad 4\cdot3^{t-2}-1,\quad 3^{t-1}-1 .
$$

Deleting the last row leaves the fourth value as the maximum.
In particular the gap between third and fourth is $3^{t-2}$.

**Proof.** A parity word $w$ of length $i$ with $s$ odd
inputs gives exactly the destinations $r+3^s k$ for
$0\le k<b2^{t-i}$, where $0\le r<3^s$. Indeed the first
source is less than $2^i$, and increasing the source by
$2^i$ increases the destination by $3^s$ and preserves the word.
Every solution of the affine equation gives a valid path.
[OnePeriod](../lean/Collatz/OnePeriod.lean) proves both directions
using the [description of the first source](../lean/Collatz/RootPath.lean).

Put $j=t-i$ and let $f=i-s$ be the number of falls.
Every value is strictly below $b2^j3^{t-j-f}$. For $b=1$,
one fall already rules out the required height. So does
$j\ge3$ because $2^j\le3^{j-1}$. On an all-odd path
$x+1=2^i a$, $y+1=3^i a$, $a\le 2^j$. To exceed $3^{t-1}$
after adding one forces $a=2^j$ for $j=0,1,2$. All
three occurrences exist. The fourth entry is reached by
$3\cdot 2^{t-2}-1$ in $t-2$ steps. See
[ThreeHigh](../lean/Collatz/ThreeHigh.lean), in particular
`high_only`, `top_three` and `fourth`.

### A window for every occurrence

For $0\le d\le t$, reaching $b3^{t-d}$ forces

$$
  3^{j+f}<2^j 3^d,\qquad j+3f<3d.
$$

The first inequality follows from the strict progression
bound. Cube and use $8^j\le 9^j$ for the second.
Thus at most $d-1$ falls and fewer than $3d$ unused steps
are possible. See [`Line.window`](../lean/Collatz/HighWindow.lean).
This applies to individual paths and allows repetitions.

### The ballot lower bound

Let $m=t-1$ and $0\le h\le m$. Write $H$ for the number of
different entries at least $b3^h$. Count words of length $m$
with $h$ rises, earning one per rise and paying two per fall.
Let $G(m,h)$ be the number whose score never goes negative
from zero. Then

$$
 H\ \ge\ bG(m,h)
 = b\,\frac{(3h+1-2m)_+}{h+1}\binom mh .
$$

**Proof.** In column $m$ the slots $b$ through $2b-1$ of
each such word give entries in $[b3^h,2b3^h)$. Different
slots within a word give different entries. Different
eligible words at these common counts have different
destination residues by [the credit lemma](../lean/Collatz/WordCredit.lean).
Their destination sets are therefore disjoint.

The formula for $G$ is the classical ballot count. Prepend
a rise and ask for strict positivity. The
[cycle lemma of Dvoretzky and Motzkin](https://doi.org/10.1215/s0012-7094-47-01423-3)
gives $(3h+1-2m)/(m+1)$ times $\binom{m+1}{h+1}$ for
nonnegative final score of the original walk. In Lean
[Ballot](../lean-mathlib/CollatzAnalysis/Ballot.lean) proves
the formula directly by removing the last step. A negative
final score gives zero. Otherwise the two predecessor counts
add, with $G(0,0)=1$ and out-of-range indices contributing
zero. Substitution with Pascal's rule gives
$(h+1)G=(3h+1-2m)_+\binom mh$. For $4h\ge3m$ this is at least
$(h+1)\binom mh/3$.

### A binomial bound uniform up to the maximum

**Theorem.** Fix $3/4<p<1$. For all $b,m,h$ as above with $pm\le h$,

$$
  \tfrac13 b\binom mh \le H \le C_p b\binom mh .
$$

For example, fix an integer $d\ge1$ and take $h=t-d$.
For sufficiently large $t$ one can take $p=4/5$. The
binomial coefficient becomes $\binom{t-1}{d-1}$. For
$d=2$ the count grows linearly, even though
[the examples](../research_directions/height-front-2026-12-14/near.txt)
show decreases from one deadline to the next.

**Proof of the upper bound.** At $i=m-l$, a necessary
condition for a word with $s$ rises to contribute is
$2^{l+1}3^s>3^h$. The number of potential entries in this
column is at most

$$
  B_l=b2^{l+1}\sum_{s:\ 2^{l+1}3^s>3^h}\binom{m-l}s .
$$

Include only $0\le s\le m-l$. If the final column reaches
the threshold, its predecessor passes the test at $l=0$.
Indeed otherwise $2\cdot3^s\le 3^h$, hence $3^{s+1}\le3^h$.
The predecessor is at most $2b3^s-1$ and so its successor
is below $b3^{s+1}$. We can thus use
$H\le 2\sum_{l=0}^m B_l$. This cover, which allows
overlaps, is [HighCover](../lean-mathlib/CollatzAnalysis/HighCover.lean).

Choose $u>1$ with $3u^3(1-p)\le p$. Choose $z=3v^3$ with
$v\ge u$ so that $\binom mh z^h$ is maximal among
$\binom mk z^k$. Take $z=h/(m-h)$ if $h<m$, otherwise
take any $z\ge\max(m,3u^3)$. Complete a word of length
$i=m-l$ in every possible way. For each $0\le k\le l$,
$\binom is\binom lk\le\binom m{s+k}$. Weight by $z^{s+k}$
and sum over $k$ to obtain

$$
 \binom is z^s(1+z)^l\le(l+1)\binom mh z^h .
$$

When the eligible set is nonempty take its least element $a$.
Since $z\ge2$, summing the resulting geometric upper bounds
over $s\ge a$ costs at most twice the bound at $a$.
See [ModeCover](../lean-mathlib/CollatzAnalysis/ModeCover.lean).

Write $D=\max(h-a,0)$. Then $3^D<2^{l+1}$, so $D\le l$
and $3D\le2(l+1)$ by cubing. Therefore
$2^{l+1} z^D\le4^{l+1} v^{2(l+1)}$.
Also $1+3v^3\ge(3+u)v^2$ by
$1+2v^3-3v^2=(v-1)^2(2v+1)$. When $l\ge2$, use
$1+3v^3\ge3v^3$ on two factors and the preceding
bound on the others. Including $l=0,1$ directly gives

$$
 2^{l+1}\frac{z^D}{(1+z)^l}\le(3+u)^2 r^l,\qquad
 r=\frac4{3+u}<1 .
$$

Thus $B_l\le 2(3+u)^2 b\binom mh(l+1)r^l$ by
[ColumnBound](../lean-mathlib/CollatzAnalysis/ColumnBound.lean).
Sum over $l$ to obtain $C_p=4(3+u)^2/(1-r)^2$.
No normal approximation or assumption on the distribution
of the first sources enters the argument.

### Most large entries are new near the end

Count the high values already seen through $m-D$ for any
$0\le D\le m$. They are covered by $\sum_{l=D}^m B_l$
without the factor of two for successors. Dividing by
the ballot lower bound, their fraction is at most

$$
 6(3+u)^2\,r^D\frac{1+D(1-r)}{(1-r)^2}.
$$

Given any $\varepsilon>0$ choose $D$ using just
$p,\varepsilon$. At most $\varepsilon H$ have been seen
through column $m-D$. Equivalently the last $D+1$
columns contain at least $(1-\varepsilon)H$ **first**
appearances, uniformly in the number of starts and the
deadline. See [NearMaximum](../lean-mathlib/CollatzAnalysis/NearMaximum.lean),
`uniform_count`, `early_fraction`, `late` and `uniform_time`.
The theorem in Lean defines the earlier set as empty when
$D>m$. All estimates are unconditional.

### How the two regions meet

The restriction $p>3/4$ matters. Take $b=1$, $t=4n$,
$h=3n$. The [center theorem](#sixteen-starts-become-a-family)
gives $H\sim (K/2)(256/27)^n$. In contrast
$\binom{4n-1}{3n}=\tfrac14\binom{4n}{3n}$
is smaller than $H$ by a factor asymptotic to a positive
constant times $\sqrt{n+1}$. In particular the uniform binomial
upper bound fails at $p=3/4$.

**Proof without Stirling.** Put
$a_n=\binom{4n}{3n}(27/256)^n$. The [mass recurrence](../lean-mathlib/CollatzAnalysis/BinomialPeak.lean)
has ratio
$$
 R_n=\frac{9(4n+1)(4n+2)(4n+3)}
              {64(3n+1)(3n+2)(n+1)} .
$$
Clearing denominators and expanding verifies
$(6n+1)/(6n+7)\le R_n^2\le(n+1)/(n+2)$.
Thus $a_n^2(6n+1)\ge1$ by induction, while
$a_n\sqrt{n+1}$ is nonincreasing. Call its strictly
positive limit $L$. Consequently
$$
 \frac{H}{\sqrt{n+1}\binom{4n-1}{3n}}\longrightarrow 2K/L .
$$
[CenterCount](../lean-mathlib/CollatzAnalysis/CenterCount.lean)
proves existence of the positive limit and divergence of the
unadjusted ratio.

The [earlier entropy argument](../research_directions/inverse-competition-2026-12-13/ENTROPY.md)
and [ballot construction](../research_directions/inverse-competition-2026-12-13/LOWER.md)
also use multiplicities of words. Here the sets are actual
distinct values in a table, including all earlier columns.
[Terras](https://doi.org/10.4064/aa-30-3-241-252) counts
parity patterns for stopping questions. The maximum excursion
in [Kontorovich and Lagarias](https://arxiv.org/abs/0910.1944)
varies time on one trajectory. Those questions and this
two-parameter count have different quantifiers. We make
no priority claim for the ballot or binomial methods.

**Open question** For $b=1$, $h=\lceil pm\rceil$ and
$3/4<p<1$, does $H/\binom mh$ converge? The cover and the
disjoint subfamily do not determine a leading constant.

## The discovery time at the central height

Choose $N=N(t)$ positive with $2^t=o(N\sqrt{t+1})$. Set
$X=N\exp(\gamma t)$, $\gamma=\tfrac34\log3-\log2$.
Write $H(i;X)$ for the number of distinct entries at least
$X$ through column $i$ of this **same** population. Define

$$
 R(t,i)=H(i;X)/H(t;X),\qquad 0\le i\le t.
$$

The denominator is positive for all sufficiently large $t$
by the midpoint limit. The fraction $R(t,i)$ counts how many
of the high values have already appeared. The time of first
appearance counts equally for every distinct high value.

### A sequence lemma for changing clocks

Suppose a conclusion $f(n,x_n)\to k$ holds for **all** side
data sequences with $g(n,x_n)\to l$, and one such reference
sequence exists. Here $k,l$ can be arbitrary filters.
For any integer clock $t_j\to\infty$ and data $y_j$ with
$g(t_j,y_j)\to l$, one has $f(t_j,y_j)\to k$. The times can
repeat or decrease.

**Proof.** For a set in $k$, choose one failing witness in
each fiber of the clock containing a failure. Elsewhere use
the reference choice. For each set in $l$, all witnesses
at sufficiently large clock times have sufficiently large
indices, because the finitely many early indices have bounded
clock times. The resulting data therefore still satisfy the
premise. Its conclusion rules out failures for all sufficiently
large clock times. See
[`along_clock`](../lean-mathlib/CollatzAnalysis/Reindex.lean).

### Stopping earlier without changing the starting set

Write $w(t)=\sqrt{t+1}$. The comparison error between the
scaled count and the inverse profile at **every** $i\le t$
is bounded by the [same error at the deadline](#high-values-in-an-actual-table)
because $2^i/w(i)$ and $i2^i$ are nondecreasing.
Use the sequence lemma with
$g(i,x)=(x-\gamma i)/w(i)$ and the profile at $x$ as $f$.
The reference sequence for offset $z$ is $\gamma i+zw(i)$.

Let $(t-i)/w(t)\to a$ finite. Then $i\to\infty$,
$w(i)/w(t)\to1$ and $(\gamma t-\gamma i)/w(i)\to\gamma a$.
**Given** the classical binomial upper-tail limit $q$ at
offset $\gamma a$, the scaled count at $i$ tends to $Kq$.
At $t$ the limit is $K/2$. Cancelling the identical scale
factors gives $R(t,i)\to2q$. See
[EarlierTable](../lean-mathlib/CollatzAnalysis/EarlierTable.lean)
and [CenterTime](../lean-mathlib/CollatzAnalysis/CenterTime.lean).

### Two unconditional clock limits

* If $t-i=o(w(t))$, then $R(t,i)\to1$ by the **proved**
  binomial midpoint.
* If $(t-i)/w(t)\to\infty$, then $R(t,i)\to0$. The gap
  $\gamma(t-i)$ dominates $w(i)$, so the earlier scaled
  count tends to zero by the quadratic estimate. The earlier
  time can even stay bounded.

A version without real-valued cutoffs takes $16^{n^4}$
starts, $4n^4$ steps and threshold $27^{n^4}$. A fraction
tending to one of the high entries first appear **after**
$4n^4-n^3$ and **by** $4n^4-n$.
[CenterExample](../lean-mathlib/CollatzAnalysis/CenterExample.lean)
uses $n^2\le w(4n^4)\le3n^2$ for $n\ge1$.

### Every fixed percentile needs a square root of time

For $0<q<1$ take the first $j$ with $R(t,j)\ge q$. There are
$c,C>0$ such that for all sufficiently large $t$,
$$
 c\,w(t)\le t-j\le C\,w(t).
$$

**Proof.** If no upper constant works, for each $n$ choose
$t\ge n$, $i\le t$ with $R(t,i)\ge q$ and $(t-i)/w(t)>n+1$.
This contradicts the second limit. Similarly a sequence of
indices with $R(t,i)<q$ and $(t-i)/w(t)\le1/w(n)$
contradicts the first limit. Hence $R(t,i)\ge q$ throughout
some last interval of width $c' w(t)$ for all large $t$.
This proves existence and gives the lower bound on the
distance to the end, allowing one step of rounding.
See [DiscoveryPercentile](../lean-mathlib/CollatzAnalysis/DiscoveryPercentile.lean).
Compare the [bounded final interval](#most-large-entries-are-new-near-the-end)
strictly above three quarters.

### Identification of the distribution [NoLean]

Under uniform sampling of the different high values let $J$
be the first appearance time. The [conditional calculation](#stopping-earlier-without-changing-the-starting-set)
and the ordinary central limit theorem give
$$
 \Pr\{(t-J)/w(t)\ge a\}\longrightarrow
 2(1-\Phi(\gamma a/\sqrt v))\quad(a\ge0),
 \qquad v=3(\log3)^2/16 .
$$
Use $i=\lfloor t-aw(t)\rfloor$. This is the distribution
of $\sqrt v\,|Z|/\gamma$ for a standard normal $Z$.
The binomial theorem at a general nonzero offset remains an
explicit external input. The two clock limits and the
orders of all fixed percentiles above need no such input.

## Equal counts with unequal sums

Take $N=256^n$, $X=432^n$, $t=8n$. Keep each different
entry at least $X$ once. Write $A$ for the values seen through
time $4n$ and $B$ for the rest. See
[the exact lists at a smaller cutoff](../lean/Collatz/HighSplit.lean)
and [two larger examples](../research_directions/height-front-2026-12-14/discoveries.txt).

### The same conditional height law

**Theorem.** Both groups have asymptotically half the count.
In either group the fraction reaching $bX$ tends to $1/b$
for every fixed $b\ge1$.

**Proof.** For each $b>0$ count distinct entries above or
at $bX$ once. Multiply by $(27/4096)^n$. Through step $8n$
this tends to $K/b$ and through step $4n$ to $K/(2b)$.
Indeed $\log(bX/N)=4n\gamma+\log b$. The shift $\log b$
is constant so the earlier table is still at the center,
whereas the full table is far past it. The multiplicative
normalization for the profile is $b(27/4096)^n$.
Subtract the two counts, then divide the count in each group
by the corresponding count at $b=1$.
[HighFraction](../lean-mathlib/CollatzAnalysis/HighFraction.lean)
also gives the transfer for observation times $i\le8n$
tending to infinity with $\gamma(4n-i)/w(i)\to z$.
The count reaching $bX$ by $i$, divided by $|A|+|B|$,
tends to $q/b$ given the binomial limit $q$ at $z$.

### The late group carries almost the entire high sum

The early group's share of the sum over $A\cup B$ tends
to **zero** and the late group's share to **one**. Thus the
late group alone carries half the sum of the whole table in
the limit.

**Proof.** The early group consists of entries seen through
$4n$ that fail the fixed height test $y<X$. These are part
of the [error for the time prediction](#a-finite-bound-for-the-fixed-test).
That error divided by the entire sum tends to zero. The sum
of the high list divided by the entire sum tends to $1/2$.
Divide to conclude. [EarlySum](../lean-mathlib/CollatzAnalysis/EarlySum.lean)
checks `equal_counts`, `same_tails` and `unequal_sums`.

For every fixed factor both groups have the same limiting
tail. A tail proportional to $1/b$ has divergent first
moment. The proportions at fixed factors leave room for
very different contributions from factors that grow with
the table. This is also why the different sampling conventions
in [the comparison with the literature](#which-normal-distribution-is-this)
matter here. The normal laws of [Kontorovich and Lagarias,
§§3,5](https://arxiv.org/abs/0910.1944) concern a model or
trajectories sampled at their inputs.

## Raising the cutoff in both groups

Keep $N=256^n$, $X=432^n=Ne^{4n\gamma}$ and the split
at time $4n$ through $8n$. Let $H=|A|+|B|$. For $b\ge1$
write $A_b$ and $B_b$ for the parts of the two groups
at least $bX$. Raising the cutoff commutes with splitting
by first appearance. See [the core list proof](../lean/Collatz/HeightFactors.lean).

### A square root on the logarithmic scale

Let $b=b_n\ge1$ and $\log b=o(n)$. Then
$b(|A_b|+|B_b|)/H\to1$. Separately,

$$
 \frac bH(|A_b|,|B_b|)\longrightarrow
 \begin{cases}
 (1/2,1/2)&\log b=o(\sqrt n),\\
 (0,1)&\log b/\sqrt n\to\infty .
 \end{cases}
$$

**Proof.** In the full table the gap between the typical
log height of the last column and the cutoff, both relative
to $N$, is $4n\gamma-\log b$. We need only that gap divided
by $w(8n)=\sqrt{8n+1}$ tend to positive infinity. The scaled
count tends to $K$, as it does at $b=1$. In the early table
the offset from the center is $\log b$. Apply the midpoint
or the estimate ahead of the center, then divide by the
scaled count at the original threshold in the full table.
Subtract to get the late part. In between, if
$\log b/w(4n)\to z$, the [conditional transfer](../lean-mathlib/CollatzAnalysis/MovingFactor.lean)
gives $(q,1-q)$ for a supplied binomial upper tail limit $q$
at $z$. The two displayed limits use no external input.

### How far the means separate

Write $\mu_A,\mu_B$ for the arithmetic means. Then

$$
 \mu_A/X=\Theta(\sqrt n),\qquad \mu_B/(nX)\to8\gamma.
$$

**Proof.** For some $c>0$ and all sufficiently large $n$,
$2^j|A_{2^j}|/H\ge1/4$ simultaneously for all integers
$0\le j\le c w(4n)$. Otherwise choose failures with
$n\to\infty$ and $j/w(4n)\to0$, contradicting the first
limit above. The [sequence lemma](#a-sequence-lemma-for-changing-clocks)
handles the change of index. Now for any finite set $D$ of
nonnegative numbers, $X\ge0$ and any $m$,

$$
 \sum_{j<m}2^j X\,\#\{y\in D:y\ge2^jX\}
 \le 2\sum_{y\in D,\ y\ge X} y.
$$

Sum first over the geometric sequence of charges to each
$y$. Apply this with $D=A$ and $m=\lfloor c w(4n)\rfloor+1$.
It gives the lower bound $\sum_A y\ge mXH/8$. This argument
needs uniformity in $j$, beyond pointwise convergence at
each fixed multiple. For the other direction use the
[finite error bound](#a-finite-bound-for-the-fixed-test).
It gives $\sum_A y=O(N^2\sqrt n)$, and $X|A|/N^2\to K/2$.
Finally $\sum_B y/(nN^2)\to 4\gamma K$ from the half of the
table's sum carried by $B$. Divide by $X|B|/N^2\to K/2$.
[DyadicTally](../lean-mathlib/CollatzAnalysis/DyadicTally.lean)
and [GroupMeans](../lean-mathlib/CollatzAnalysis/GroupMeans.lean)
check the finite inequality, both orders and the late limit.

## Occupation times from one endpoint

To compute the leading early sum, add
the comparison probabilities at a fixed cutoff. Usually
this calls for an integral over many times. Here a bounded
correction suffices.

### An error bounded independently of the cutoff

Start $S_0=0$. Each independent step adds $a=\log(3/2)$
with probability $3/4$ or $-d=-\log2$ with probability
$1/4$. For any $k$ and real $x$,

$$
 0\le \mathbb E(S_k-x)_+-(-x)_+
    -\gamma\sum_{i=0}^{k-1}\Pr(S_i\ge x)\le 2.
$$

**Proof.** Write $Lf(x)=(f(x+d)+3f(x-a))/4$,
$R(x)=(-x)_+$ and $C(x)=(1-e^x)_+$. Put
$D=LR-R-\gamma\,1_{x\le0}$. We have $0\le D\le2(LC-C)$.

* At $x\le0$, $4D=(x+d)_+$ and $4(LC-C)=(e^{x+d}-1)_+$.
  Use $e^u\ge1+u$. The latter identity uses $(2+3\cdot2/3)/4=1$.
* At $x>0$, $4D=3(a-x)_+$ and $4(LC-C)=3(1-e^{x-a})_+$.
  For $0\le u=a-x\le a$, $1-e^{-u}\ge u e^{-u}\ge2u/3$.
  Both sides vanish when $x\ge a$.

Apply $L^i$, then sum over $i<k$. Both differences telescope.
The error is at most $2(L^k C-C)\le2$ since $0\le C\le1$.
The inclusive convention at equality matters in the first case.

### A single boundary probability

Let $p_j=\binom kj3^j/4^k$. Choose $h\in[0,k+1]$ so
$j\log3-k\log2\ge x$ exactly when $j\ge h$ for $0\le j\le k$.
Using $p_{k+1}=0$,

$$
 \mathbb E(S_k-x)_+=(\gamma k-x)\Pr(S_k\ge x)
                 +\tfrac14(\log3) h p_h.
$$

Indeed $4(j-3k/4)p_j=j p_j-(j+1)p_{j+1}$. Sum this from
$h$ through $k$. For $k=4n,x=4n\gamma$ the probability
multiplied by $\gamma k-x$ drops out. The expected excess
is exactly $\tfrac34(\log3)n m_n$ with
$m_n=\binom{4n}{3n}(27/256)^n$ from
[the center comparison](#how-the-two-regions-meet).

[WalkRamp](../lean-mathlib/CollatzAnalysis/WalkRamp.lean)
checks both finite identities in the form of sums and
iterated operators. Adjacent binomial identities and the
exponential martingale of a walk are classical tools.
This application uses a clipped exponential to estimate
the occupation time uniformly. It concerns the auxiliary
walk. Here is the transfer to the table itself.

## Two endpoints price a prediction

Use $N=N(t)$ starts and $2^t=o(N\sqrt{t+1})$. Let
$0\le k=k(t)\le t$. Compare the fixed test $y<Ne^{\gamma k}$
with the rule “first seen by step $k$”. Pay $y$ for each
distinct mismatch. Call the payment $D$ and the least
possible payment from a rule depending only on first discovery
$D_*$. The rule minimizing cost may see the table before voting.

### A formula valid for every time cut

Write $R_i(x)=\mathbb E(S_i-x)_+$ and $w(t)=\sqrt{t+1}$.
For either $D'=D$ or $D'=D_*$,

$$
 \frac{D'}{N^2}=K\left(2 R_k(\gamma k)-R_t(\gamma k)
                       +\gamma(t-k)\right)+o(w(t)).
$$

In particular $D-D_*=o(N^2 w(t))$ uniformly in $k$. The
statement is additive. It need not give a relative estimate
when the leading expression is small. The proof works for
every sequence of choices, so it also works for the cut
with greatest absolute error for each $t$.

### Summing small errors near a moving center

Suppose $0\le e_{t,i}\le r_i\to0$ for $i<t$, and
$|i-k|^2 e_{t,i}\le C w(t)^2$ with $C\ge0$. Then
$\sum_{i<t}e_{t,i}=o(w(t))$. This allows arbitrary centers
$k=k(t)$. Choose $b\ge1$ and take $m$ so $r_i\le b^{-2}$
for $i\ge m$. Put $d=|i-k|$, $w=w(t)$ and
$P(d)=4(C+1)w^2/(bw+d)$. For $i\ge m$,

$$
 e_{t,i}(bw+d)(bw+d+1)\le4e_{t,i}(b^2w^2+d^2)
 \le4(1+C)w^2.
$$

Thus $e_{t,i}\le P(d)-P(d+1)$ there. There are at most
two indices per distance. The total is bounded by
$\sum_{i<m}r_i+8(C+1)w/b$. Divide by $w$, let $t$ grow
and then $b$ grow. See [NarrowBand](../lean-mathlib/CollatzAnalysis/NarrowBand.lean).

### The most one can save by changing answers

Let $p_i=\Pr(S_i\ge\gamma k)$. For the new discoveries in
column $i+1$, put $q_i=p_i$ for $i<k$ and $q_i=1-p_i$
otherwise. Let $s_i$ be the corresponding high or low model
weight. The model weight of all discoveries is $d_i$. Put

$$
 e_{t,i}=|s_i-\gamma K q_i|+(2s_i-d_i)_+ .
$$

The first term measures the cost error. The second is the
whole saving possible by switching answers. Both vanish
uniformly in $k$ as $i\to\infty$. Indeed the [one-column
comparison](#a-distribution-for-one-column) gives
$|s_i-d_i q_i|\le\delta_i\to0$, while $d_i\to\gamma K$.
By monotonicity of the binomial tail,
$q_i\le1/2+|\Pr(S_i\ge\gamma i)-1/2|$. The last absolute
difference tends to zero by [pairing](#a-direct-proof-at-the-center).
For the square decay, both $q_i$ and $s_i$ obey the
[earlier variance bounds](#a-finite-bound-for-the-fixed-test).
Also $e_{t,i}\le3s_i+\gamma Kq_i$. Apply the small-error
lemma. See [GapCharge](../lean-mathlib/CollatzAnalysis/GapCharge.lean).

[CutVotes](../lean-mathlib/CollatzAnalysis/CutVotes.lean)
checks the decomposition into fresh columns, the minimum
and the transfer to the actual table. At the initial column
every entry passes the fixed test. The added absolute error
in units of $N^2$ is bounded by $28R(N,t)$ with
$R(N,t)=130(2^t/N+t2^t/N^2)$. This follows by summing the
geometric error bounds for successive layers. It is $o(w(t))$.
Thus $D'/N^2=\gamma K\sum_{i<t}q_i+o(w(t))$. Now

$$
 \sum_{i<t}q_i=2\sum_{i<k}p_i-\sum_{i<t}p_i+t-k .
$$

Apply [the bounded correction](#an-error-bounded-independently-of-the-cutoff)
twice. The error in the bracket of the endpoint formula
is at most four. [EndpointPrice](../lean-mathlib/CollatzAnalysis/EndpointPrice.lean)
proves the formula and the savings bound.

### The interior constant and the boundary mean

Write $L=\lim_n w(n)m_n$ and $\sigma=\sqrt{2v/\pi}$, where
$v=3(\log3)^2/16$. The [central excess](../lean-mathlib/CollatzAnalysis/CenterRamp.lean)
satisfies

$$
 R_t(\gamma t)/w(t)\to (3\log3/8)L=\sigma/2.
$$

For multiples of four use the [single mass](#a-single-boundary-probability).
Adding up to three more steps changes the centered positive
part by at most $3\log3$. To evaluate $L$, put
$a_j=j!/(\sqrt{2j}(j/e)^j)$ for $j\ge1$. The [factorial identity](../lean-mathlib/CollatzAnalysis/FactorialRatio.lean)
$(a_{4n}/(a_{3n}a_n))^2=(3/2)n m_n^2$ and Mathlib's
[Stirling limit](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Stirling.html#Stirling.tendsto_stirlingSeq_sqrt_pi)
$a_j\to\sqrt\pi$ give $L=\sqrt{2/(3\pi)}$.

For $k<t$, the last endpoint satisfies

$$
 0\le R_t(\gamma k)-\gamma(t-k)\le
 \frac{v t}{4\gamma(t-k)}.
$$

For $d=\gamma(t-k)>0$, apply $u_+\le (u+d)^2/(4d)$ to
$u=S_t-\gamma k$. If $k/t\to a\in(0,1)$ the upper bound
is $O(1)$. Hence $D'/(N^2\sqrt{k})\to K\sigma$.
Dividing by the limiting total in units of $tN^2$ proves
[the prediction asymptotic](#the-best-time-rule-for-a-fixed-cut).
See [InteriorPrice](../lean-mathlib/CollatzAnalysis/InteriorPrice.lean)
and [StirlingCenter](../lean-mathlib/CollatzAnalysis/StirlingCenter.lean).

At $k=t$ only **one** central excess survives. Here $D$
is exactly the sum of the high entries, those at least
$X=Ne^{\gamma t}$. Write $H$ for their number and $\mu$
for their arithmetic mean. Since $XH/N^2\to K/2$,

$$
 \frac{\mu}{X w(t)}\to \sigma.
$$

For $N=256^n,t=4n$ this is the early group at $X=432^n$.
In particular $\mu_A/(432^n w(n))\to2\sigma$. Even without
Stirling, $\mu_A/(432^n n m_n)\to(3/2)\log3$. See
[CenterValues](../lean-mathlib/CollatzAnalysis/CenterValues.lean).
The elementary charge for every doubling gives an independent
lower bound and locates the range of heights contributing to
this average.

The mean time left gives the same constant after rescaling by
the drift, as follows from the more general identity below.

## Height and the time left

In the shortcut table through column $t$ from $0,\ldots,N-1$,
keep each distinct $y\ge X$ once. Let $J(y)$ be the first
column in which it is present. Set
$Y=\sum y$ and $A=\sum (t-J(y))$ over this high list.

**Theorem.** Suppose $2^t=o(N\sqrt{t+1})$ and $X/N\to\infty$.
For any fixed real $z$, allow any sequence of real cutoffs
satisfying $X\le N\exp(\gamma t+z\sqrt{t+1})$ eventually.
Then

$$
 \frac{Y}{X A}\longrightarrow\gamma=\tfrac34\log3-\log2 .
$$

In particular $N=2^t$ works. Both means in this comparison
use a uniform choice from the *same* list. Each entry is
counted once. This statement about means supplies neither
a pointwise estimate nor a delay bound for a trajectory.
The proof uses two different sums of binomial probabilities.
It needs no normal approximation. See [the Lean statement](../lean-mathlib/CollatzAnalysis/BeyondCenter.lean)
and [the worked example](../lean/Collatz/TimeAndHeight.lean).

### A uniform estimate for every real cutoff

Set $x=\log(X/N)$, $s=e^x$ and $p_i(x)=\Pr(S_i\ge x)$.
Use the two pairs of finite and limiting profiles
$(f_t,g)=(sE_t(s),sE(s))$ and $(s^2P_t^>(s),s^2P(s))$,
viewed as functions of $x$. Both satisfy

$$
 \sup_{x\in\mathbb R}|f_t(x)-g(x)p_t(x)|\longrightarrow0 .
$$

Thus for $H_i$ the number of distinct entries at least $X$
by time $i$, the [finite table estimate](#high-values-in-an-actual-table)
gives $XH_t/N^2=sE(s)p_t(x)+o(1)$ uniformly in $s>0$
under the same growth condition on $N$. Fixed small $s$ require
the actual $sE(s)$. The constant $K$ suffices when $s\to\infty$.
None of the statements asserts small *relative* error far
ahead of the center.

**Proof.** Write $t=n+m$ with $m=\lfloor(t+1)^{3/4}\rfloor$
for large $t$, $w(i)=\sqrt{i+1}$, $d=\sqrt{w(m)w(t)}$
and $a=\gamma m/3$. Conditional on the first $n$ steps,
Chebyshev for the last $m$ and the [single mass estimate](#a-direct-proof-at-the-center)
sandwich $p_t(x)$ between $p_n(x-\gamma m+d)-vm/d^2$ and
$p_n(x-\gamma m-d)+vm/d^2$. The two bounding probabilities
differ by at most $(2d/\log3+1)2/w(n)$. All three errors
tend to zero. Denote the latter bound plus $vm/d^2$ by $B_t$.

For $x\le\gamma t-a$, use the two variance bounds for
$g-f_t$ and $1-p_t$. Their maximum is at most
$W(t,a)=(4v+32)(t+1)/a^2$. For $x\ge\gamma t-a$,
choose $c$ so that for every $y\ge c$ one has
$g(y)\le B$ and $B-g(y)\le\epsilon$, with $0\le B\le2$.
This is possible since $g$ tends to $K$. Eventually $c\le a$,
$x-\gamma n\ge2a$ and $x-c-\gamma n\ge a$.
Apply the [two comparisons](#what-lean-needs-from-the-binomial-law)
for $f_t-f_n$ and $g-f_t$ (`Front.first` and `Front.last`).
The error terms $f_n(x)$ and $p_n(x-c)$ each cost at most
$W(t,a)$. Altogether

$$
 |f_t(x)-g(x)p_t(x)|\le\epsilon+2B_t+2W(t,a)+W(m,d).
$$

All terms after $\epsilon$ tend to zero. This proves the
uniform statement. See [BlurWidth](../lean-mathlib/CollatzAnalysis/BlurWidth.lean)
and [RealBand](../lean-mathlib/CollatzAnalysis/RealBand.lean).

### Two sums of one walk probability

The identity $A=\sum_{i<t}H_i$ follows by counting each
$y$ at all earlier deadlines $J(y),\ldots,t-1$. The table,
starting interval and height are fixed within this sum.
Set $O_t(x)=\sum_{i<t}p_i(x)$. Uniformly along sequences
of heights $x\ge0$,

$$
 \begin{aligned}
  XA/N^2 &= g(x)O_t(x)+o(w(t)),\qquad g(x)=sE(s),\\
  Y/N^2 &= \sum_{i<t} d_i p_i(x)+o(w(t)),
           \qquad d_i=(Q_{i+1}-Q_i)/2\to\gamma K.
 \end{aligned}
$$

Use [the summation lemma](#summing-small-errors-near-a-moving-center),
now centered at $\lfloor x/\gamma\rfloor$. The time to score
comparison uses
$\gamma^2|i-\lfloor x/\gamma\rfloor|^2
\le2(x-\gamma i)^2+2\gamma^2$.
For the first sum, the new uniform bound at time $i$ supplies
$r_i\to0$. The variance estimates on either side of the
threshold give
$(x-\gamma i)^2 |f_i(x)-g(x)p_i(x)|\le(4v+32)(i+1)$.
The finite count errors sum to at most $4R(N,t)=o(w(t))$
by geometric summation. [UnusedSteps](../lean-mathlib/CollatzAnalysis/UnusedSteps.lean)
also proves that the number of earlier deadlines containing
an entry from layer $j$ is $t-j$.

For the second sum, use the [weight of each new high layer](#a-distribution-for-one-column).
The error relative to $d_i p_i(x)$ is uniformly small as
$i$ grows. To bound the same error times $(x-\gamma i)^2$,
use the low part when $x<\gamma i$ and the high part when
$x\ge\gamma i$. The low probability is $1-p_i(x)$, and the
high probability has upper bound $p_i(x-\log(3/2))$. This
costs at most $(2v+2\log^2(3/2))d_0(i+1)$. Telescope
the model weights through $t$ and use the finite estimate
for a whole table. See [HeightGap](../lean-mathlib/CollatzAnalysis/HeightGap.lean).

### Why the common time sum is large enough

For every fixed $z$, $p_t(\gamma t+z w(t))$ is bounded
away from zero eventually. The midpoint limit and the
single-mass estimate first give a lower bound $1/4$ at
$z=(\log3)/16$. Split $t$ into two nearly equal parts $n,m$.
Then $w(n)+w(m)\ge(4/3)w(t)$. If the bound at $z\ge0$
is $b$, two successes give bound $b^2$ at $(4/3)z$. Iterate
a fixed number of times and use monotonicity. This argument
concerns independent steps of the comparison walk only.

Apply that lower bound with $z+1$. Clearing $x+w(t)$
contributes at least $w(t)$ to the final positive part.
Hence the [bounded correction](#an-error-bounded-independently-of-the-cutoff)
gives $O_t(x)\ge c_z w(t)$ eventually with $c_z>0$.
Divide both sums by $O_t(x)$. The first tends to $K$.
In the second the weights $p_i(x)$ are nonnegative, bounded
by one and have diverging sum, so the weighted mean of $d_i$
tends to $\gamma K$. Indeed every fixed initial segment
has vanishing weight and the remaining terms can all be
made as close to the limit as desired. This elementary form
of the Toeplitz lemma is `Table.row_average` in
[TailRatios](../lean-mathlib/CollatzAnalysis/TailRatios.lean).
Since $K>0$ the required ratio follows. The more general
Lean statement `Fits.height_time` needs just the lower bound
on $O_t(x)$ and $x\to\infty$ in addition to the starting
interval condition.

### A mean time with no distribution hypothesis

At $X=Ne^{\gamma t}$ the average of $t-J(y)$ over the
distinct high entries satisfies

$$
 \frac{A}{H_t\sqrt{t+1}}\to\frac{\sqrt{2v/\pi}}{\gamma}.
$$

Use either the [central high mean](#the-interior-constant-and-the-boundary-mean)
and the ratio just proved, or the occupation sum at the
center and $XH_t/N^2\to K/2$. [MeanAge](../lean-mathlib/CollatzAnalysis/MeanAge.lean)
takes the second route. Merely knowing [the limiting distribution](#identification-of-the-distribution-nolean)
would not ensure convergence of the mean. The proof controls
the summed tails directly.

### A different answer at the top

For $N=2^t,t\ge2$ take $X=3^{t-1}$. This still has
$X/N\to\infty$. With $r=3^{t-2}$ the [top three](#the-last-three-entries-of-one-row)
are $4r-1,6r-1,9r-1$. They leave two, one and zero steps.
Thus $Y/(XA)=(19r-3)/(9r)\to19/9>\gamma$.
[TopAges](../lean-mathlib/CollatzAnalysis/TopAges.lean)
checks the limit. See [the independent calculation](../research_directions/height-front-2026-12-14/ages.txt)
for small cases. This gives a counterexample to dropping
the upper restriction altogether.

**Open question** How far above $\gamma t$ can the log
cutoff grow in excess of every fixed multiple of $\sqrt t$
while keeping the height to time ratio equal to the drift
in the limit?

## Three laws for the same discovery time

Use all starts $0\le x<N$ and shortcut columns $0$ through $t$.
As before $V_{N,t}$ is the set of **distinct** values in the
table. Define

$$
 W_p(N,i)=\sum_{y\in V_{N,i}} y^p,\qquad
 B_p(N)=N^{p+1},\qquad
 \alpha_p=\frac{1+3^p}{2^{p+1}},\qquad
 q_p=\frac{3^p}{1+3^p}.
$$

Count $0^0$ as one. We use fixed real powers $p\ge0$. A value
receives all its weight at its first appearance anywhere among
the $N$ rows.

**Theorem.** Suppose $t\to\infty$, $N\ge2^t$, $0\le k\le t$,
both $k$ and $t-k$ tend to infinity, and $k/t\to a$. Then

$$
 \frac{W_p(N,k)}{W_p(N,t)}\longrightarrow
 \begin{cases}
 1&0\le p<1,\\
 a&p=1,\\
 0&p>1 .
 \end{cases}
$$

The starting interval is identical in the numerator and denominator.
For $p=1$ this is [the earlier discovery law](#height-at-the-moment-of-discovery)
under a stronger size condition on the interval. The two other
answers have finite bounds. In fact for $N\ge\max(2,2^t)$ and
all $0\le k\le t$, with constants depending only on $p$,

* for $0\le p<1$, $W_p(N,t)\asymp_p B_p(N)$ and the missing
  fraction after column $k$ is $O_p(\alpha_{(1+p)/2}^k)$,
* for $p>1$, $W_p(N,t)\asymp_p B_p(N)\alpha_p^t$ and the
  fraction seen through column $k$ is $\asymp_p\alpha_p^{k-t}$.

At $p=1$ the total is asymptotic to $\gamma K t B_1(N)$.
The three comparison functions thus differ by a linear factor
at the boundary and an exponential factor above it.
[ThreeClocks](../lean-mathlib/CollatzAnalysis/ThreeClocks.lean)
proves the limit for real $p$. The sublinear total estimate also
follows from the displayed missing-weight bound before normalizing,
as detailed below.

### Covering each new column

Strict convexity of $x^p$ for $p>1$ applied at 1 and 3 gives
$\alpha_p>1$. Strict concavity for $0<p<1$ gives $\alpha_p<1$.
Both $\alpha_0$ and $\alpha_1$ equal one. See [PowerFactor](../lean-mathlib/CollatzAnalysis/PowerFactor.lean).

For $N=d2^i$ a word in column $i$ with $h$ rises has $d$ slots
$y_j$ with $3^h j\le y_j<3^h(j+1)$. This uses the exact affine
progressions and keeps the additive ones. Charge all $d$ slots
the same upper bound $(d3^h)^p$, allowing all coincidences.
Their sum over the words is

$$
 B_p(d)(1+3^p)^i=B_p(N)\alpha_p^i.
$$

For $2^i\le N$ cover the column by that for
$(\lfloor N/2^i\rfloor+1)2^i\le 2N$ starts. Only the bound
on a column is taken in the larger table. A first appearance
for $N$ might already have occurred in that larger table.
[PowerTables](../lean-mathlib/CollatzAnalysis/PowerTables.lean) proves

$$
 W_p(N,t)-W_p(N,k)
 \le B_p(2)B_p(N)\sum_{k<i\le t}\alpha_p^i.
$$

Use $p=1$ only as an upper bound here. That calculation
alone gives no positive asymptotic fraction for the new values.

### The initial end of the table

At time zero, $\lfloor N/2\rfloor$ different values are at
least $\lfloor N/2\rfloor\ge N/3$ for $N\ge2$. Hence
$W_p(N,0)\ge B_p(N)/B_p(3)$. Every later new value is
at least $N$. For $0\le p<1$ choose $r=(p+1)/2$. Since
$y^p/B_p(N)\le y^r/B_r(N)$ when $y\ge N$,

$$
 \frac{W_p(N,t)-W_p(N,k)}{B_p(N)}
 \le B_r(2)\frac{\alpha_r^{k+1}}{1-\alpha_r}.
$$

This also proves tightness of the first discovery time when
simply **counting** the values. Applying the column estimate
directly at zero would sum a string of ones.
[PowerBounds](../lean-mathlib/CollatzAnalysis/PowerBounds.lean)
gives the unnormalized estimate. Take $k=0$ and use
$W_p(N,0)\le B_p(N)$ for the upper bound on the total.

### A fixed share of words survives

Assign weight $z^h$ to a word with $h$ rises. A rise earns a
point and a fall costs two. Let $D(s,m)$ be the total weight
of the words of length $m$ which never overdraw an initial
credit $s$. For **every real $z\ge3$**,

$$
 D(s,m)\ge (1-(4/5)^{s+1})(1+z)^m .
$$

Indeed, set $b_s=1-(4/5)^{s+1}$ for $s\ge0$, and zero for
negative $s$. Check $(1+z)b_s\le b_{s-2}+zb_{s+1}$ at $s=0,1$.
For $s\ge2$ it reduces to $(5/4)^2+4z/5\le 1+z$.
Induct on $m$ with $D(s,0)=1$ and the exact first-letter
recursion $D(s,m+1)=D(s-2,m)+z D(s+1,m)$, interpreting negative
credit as failure. In particular at least a fifth of the weight
survives from zero. This elementary exponential estimate in
[PowerWords](../lean-mathlib/CollatzAnalysis/PowerWords.lean)
avoids an asymptotic argument about the ballot numbers.

### Why the final columns matter for large powers

First take $N=b2^t$, $t\ge1$. Use column $m=t-1$ and keep the
$b$ slots $b\le j<2b$ of each surviving word. For each fixed $h$
the [credit argument](../lean/Collatz/OnePeriod.lean) separates
all these endpoints. For different $h$ they belong to disjoint
intervals $[b3^h,2b3^h)$. Each slot contributes at least $(b3^h)^p$.
For $p\ge1$ take $z=3^p$ and get

$$
 W_p(N,t)\ge W_p(N,t-1)
 \ge \frac{B_p(b)(1+3^p)^{t-1}}5
 =\frac{B_p(N)\alpha_p^t}{5(1+3^p)}.
$$

For a partial extra period, take $b=\lfloor N/2^t\rfloor$.
Now $b2^t\ge N/2$ and discarding the extra rows costs at most
$B_p(2)$ in this lower estimate. For $p>1$ the geometric
upper bound on the full sum has the same order. Compare totals
through $k$ and $t$ on the same interval to get both sides of
the time estimate, using the initial column for $k=0$.
[PowerSlots](../lean-mathlib/CollatzAnalysis/PowerSlots.lean)
checks the separation. [PowerClocks](../lean-mathlib/CollatzAnalysis/PowerClocks.lean)
does the final comparisons. This argument bounds the fraction
seen through $k$. It does not give a lower bound for discoveries
in any particular column.

### Squares and the contribution of the maximum

For $N=2^t$ and $t\ge1$ the preceding estimates, with no
rounding, give
$$
 10^t/50\le W_2(2^t,t)\le 5\cdot10^t.
$$
For the upper bound sum $(5/4)^i$ through $t$ and multiply
by $8^t$. For the lower use $3^2=9$ in the slot argument.
More generally, at any fixed $p\ge1$, every subset $S$ of
the table has weight fraction at most

$$
  5(1+3^p)|S|\,q_p^t .
$$

Indeed all entries are less than $3^t$. In particular even
one whole row contributes at most $50(t+1)(9/10)^t$ of the
squares. The proof in [PowerPeak](../lean-mathlib/CollatzAnalysis/PowerPeak.lean)
allows the set to be chosen after examining the entire table.
See [exact checks and rounded shares](../research_directions/power-clocks-2026-12-14/powers.txt).

The upper bound counts all occurrences and the lower one keeps
only a special family of endpoints. The [subsequent argument](power_limit.md)
proves that $W_2(2^t,t)/10^t$ converges, and that the exact
limiting fraction from the last column is $1/5$. It also gives
the height law. The full proof is written, with the word
identities and the finite bounds checked in Lean.

### Relation to the multiplier model

The moment of one fair choice of slope $1/2$ or $3/2$ is
$\alpha_p$. Its power $\alpha_p^i$ follows immediately by
multiplication in the random product model. See the discussion
of multiplicative walks in [Kontorovich and Lagarias](https://arxiv.org/abs/0910.1944),
and the [related work](../lean/book/related-work.html). In a full
binary period the same calculation counts the slopes of actual
words with multiplicity. Neither calculation controls how often
the **same value** occurs at different places. The separation
above is what lets the exponential rate survive the removal of
all repeated values. At power one we use the earlier inverse
profile instead. This comparison makes no priority claim.
