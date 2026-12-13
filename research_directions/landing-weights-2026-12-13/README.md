# One ternary weight controls both kinds of return

Use the shortcut $T$, the ordered parity marks $E$ and the
[rank on their returns](../optimal-prefixes-2026-12-13/RANKING.md).
Let $S=27\mathbb N+20$. Write $F$ for the index version of
the first positive return to $S$, with 1 as a terminal alternative.
We work up to termination. All dates count shortcut steps.

At a landing $y=27k+20$ put
$$
                 c(y)=1+v_3(4k+3).
$$
This integer bounds **how many marked departures** an incoming
gap can contain, including all possible resets, and also **how
long a growing gap** can last. These are different restrictions.
The first remains valid even if the gap contracts. The second
accounts for intermediate rises and falls over any number of
landings.

**The least source of each landing.** [The 48-rule formula](MINIMUM.md)
gives the smallest input in the section with a prescribed first
return. Its word has the form $U1^d0b$, where $d=c(y)-1$ and
$|U|\le20$. At most eleven inputs are even. Both bounds are sharp.

**Two returns.** [A polynomial separation](TWO.md) shows why
choosing the smallest predecessor repeatedly fails. Even the
first $\lfloor y^{1/500}\rfloor$ predecessors in numerical order
can all cost more than $y^{1/4}$ times the optimal two-step source.

**Recovering the optimum.** [The exact algorithm](RECONSTRUCT.md)
computes the minimum over two returns in time polynomial in the
target's bit length. A bound on every suffix controls the affine
constant. Strong divisibility then identifies the possible return
times in geometrically growing intervals. Run
`python3 -B two.py 29787490175` here.

**Long climbs in actual shortcut time.** The [two-climb family](PEAKS.md)
achieves the largest possible first landing at its input size, and
the length of the next climb can be prescribed. For lengths at
least three, this also gives an exact family of minimum sources
over two returns.

## The shifted interval

If $a<b$ are consecutive visits to $S$ and $y=x_b$, then

* $[a-1,b-1)$ contains at most $c(y)$ marked inputs when $a\ge1$.
* $[a,b)$ contains at most $c(y)+1$ marked inputs even at $a=0$.
* Over any lap of a nontrivial cycle, $V\le C$ where $V$ counts
  marks and $C$ sums $c(y)$ over the $S$ visits in the lap.

A missed decrease of the floor pair on $T$ or $J$ can start only
at a mark. This was proved in the [three-clock comparison](../optimal-prefixes-2026-12-13/CYCLE_RANKS.md).
[Actual positive examples](SINGLE.md) attain both bounds for
every weight, even with all those marks giving misses and no new
arrival from $[1,2n]$ during the interval.

### Proof

Take a marked input $u=2^r w-1$ at date $i$, with $w$ odd.
The first $r$ parities are 1. The next parity is 0. The prefix
test excludes 10, 1100 and 11100, so $r\ge2$, and $r\ge4$ if
the last two letters of this block of length $r+2$ are 00.
The [odd-run calculation](../../lean/Collatz/Adjacent.lean) gives

| Input word | Endpoint $y$ | Assigned integer $d$ |
|---|---|---:|
| $1^r01$ | $4y+1=3^{r+1}w$ | $r-2$ |
| $1^r00$ | $4y+1=3^r w$ | $r-3$ |

In both rows $y\in S$ and $0\le d<c(y)$ since $4y+1=27(4k+3)$.
This is the first visit at least two steps after $i$. After two
or more of the odd steps the residue is 8 modulo 9, and after
the first halving it is 4 modulo 9. The first step itself could
hit $S$. This explains the shift.

The pair (arrival date, $d$) determines the marked date uniquely.
The last input parity on the actual path selects a row, hence the
length is $d+4$ or $d+5$. Every mark in the shifted interval is
therefore assigned to a distinct integer at the right endpoint.
For the ordinary gap one more mark is possible at $b-1$.
At the initial date one may prepend $2x_0$ to supply a predecessor.
On a lap the one-step shift changes no counts. The same proof
bounds marks in $[0,t)$ by the sum of weights at dates $2,\ldots,t+1$
provided only that $x_{t+1}\in S$.

## The balance identity

For any positive integer $x$ define
$$
 c(x)=(v_3(4x+1)-2)_+,\qquad
 R(x)=v_3(x+1)+(v_3(2x+1)-1)_+ ,
$$
where $(z)_+=\max(z,0)$. The first definition extends the displayed
landing weight by zero off $S$, and $R$ is one on $S$.
Define the nonnegative loss $\ell(x)$ as follows.

| Condition | $\ell(x)$ |
|---|---:|
| $x$ odd or $x\equiv 2\bmod 3$ | $0$ |
| $x$ even and $3\mid x$ | $1$ |
| $x$ even and $x\equiv 1\bmod 3$ | $v_3(Tx+1)+(2-v_3(2x+1))_+$ |

Then
$$
 2(x\bmod2)+R(x)+\ell(x)=1+c(Tx)+R(Tx).
$$
For odd $x$, use $2(Tx+1)=3(x+1)$ and $4Tx+1=3(2x+1)$.
For even $x$ use $2Tx=x$ and the three residue classes modulo 3.
On a path starting in $S$, no multiple of three can occur. The
positive losses there occur at even inputs congruent to 1 modulo
3, which can only follow an even step.

For a segment $x\to y$ of $t$ steps between section points put
$h=\#$ odd inputs, $C=\sum_{i=1}^t c(x_i)$ and
$L=\sum_{i=0}^{t-1}\ell(x_i)$. Telescoping gives
$$
                    2h-t=C-L.
$$
In a single first return $C=c(y)$. For a full lap the identity
holds at any cut. Above the base through 32 we also have
$$
                2^{t+4L}y^5 \le 2^{4C}x^5 ,
$$
strictly if $h>0$. Indeed $2^t y\le(100/33)^h x$ and
$(100/33)^5<2^8$. A segment of only halvings can attain equality.

**Consequences.** If $t>0$ and $y\ge x$, then $t+4L<4C$.
In particular a growing first return ending at $27k+20$ takes
at most $3+4v_3(4k+3)$ steps. A nontrivial cycle of least
period $P$ has $P+4L<4C$ as well as $V\le C$. A lower bound
on the total weight is not a lower bound of the same size on
the number of landings. The weights are unbounded.

[A short visitor](VISITOR.md) uses the balance to find a second
source of the same endpoint. Its shifted height falls exponentially
in the total number of even inputs relative to the original height.
The visitor requires at most one extra step.

## Can a bounded weight force progress?

[The signed example](NEGATIVE.md) has alternating returns of lengths
4 and 7 with weights 1 and 3, once the first block has passed.
One pair has seven odd steps, $C=4$, $L=1$, so $t+4L=15$ against
$4C=16$. The product of the two slopes is $2187/2048>1$.
This gives arbitrarily many missed decreases with small individual
weights, even while the set of arrivals from $[1,2x]$ stays fixed
at exactly 30 sources. Here $x$ is the initial positive input.

[The general construction](PADDED.md) realizes **any finite list**
of the 27 growing marked jumps from the [ranking note](../optimal-prefixes-2026-12-13/RANKING.md)
as consecutive misses with no new arrivals on a simple positive
path. The monitored height and the allowed extra time can both grow.
A proof that relies on ruling out a finite list solely from those
conditions cannot succeed. These constructions change the starting
integer and leave open a bound in terms of that integer. Both are
written proofs with [signed](check_negative.py) and [general](check_padded.py)
checks. For the connection to Lee's use of a negative cycle see
[the signed argument](NEGATIVE.md).

## Context and verification

The section comes from [Monks, Monks, Monks and Monks, Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22).
Earlier [dyadic lifts](../sufficient-set-mergers-2026-12-08/arithmetic/DYADIC_LIFTS_AND_RUN_FAMILY.md)
and [adjacent runs](../adjacent-runs-2026-12-12/THREE.md) use the
same valuation for individual inverse paths. The
[record analysis](../shifted-runs-2026-12-12/RECORD.md) uses the
balance $2h-t$. Here we count all marks across successive landings
and obtain the exact nonnegative correction to the balance. We
make no priority claim.

* [MarkRun](../../lean/Collatz/MarkRun.lean) and
  [LandingMarks](../../lean/Collatz/LandingMarks.lean) supply the
  arithmetic, assignments, shifted and ordinary bounds and cycle
  count using [SlotCount](../../lean/Collatz/SlotCount.lean).
* [Threes](../../lean/Collatz/Threes.lean) and
  [LandingBalance](../../lean/Collatz/LandingBalance.lean) give
  the identity, power estimate and cycle bound. See the
  [23 axiom checks](../../lean/landing_balance_verification.txt).
* [Sharpness](SINGLE.md) is a written proof with
  [exact checks](check_single.py). No uniform bound on total
  weight or number of resets is established.
