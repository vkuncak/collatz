# What changes on a cycle or a mod-27 landing?

Use the [two ranks](RANKING.md) on the shortcut trajectory
$x_i=T^i n$. Write $J$ for the next mark or base and $S$ for the
class $20\bmod 27$. The map `landing` takes the first positive
step count to $S$ or 1. The index version $F$ codes $27k+20$ by
$k$ and identifies the terminal state with index zero. On a
nontrivial cycle only the $S$ landings occur.

## Exact comparison of the clocks

Take the pair $R_D=(p_D,c_D)$ from the ranking note. Above 32,
a step from $x$ misses a strict decrease exactly when
$$
 x\in H_D,\qquad p_D(Tx)\ge x.
$$
Outside $H_D$ the target is fixed and the clock loses one. Inside
$H_D$ the starting pair is $(x,0)$. For nondecreasing
$D\ge\lfloor\log_2 x\rfloor$ every member of $H_D$ is marked,
and the exact same condition characterizes missed $J$ jumps.
Thus the two sets of **departure dates** coincide. There is no
loss in counting misses of the pair on the original trajectory.

Over any interval staying above the base, a missed decrease of
the pair between the endpoints requires a missed departure inside
the half-open interval by transitivity. Hence each missed landing
comparison may be assigned its own missed marked departure. Its
$J$ jump can finish beyond the landing. The growing set of arrivals
$A_t$ must be sampled at the actual shortcut dates as well.
Equality of the counts at two landings gives equality throughout
the gap. The equivalence of miss dates above concerns the pair.
A new arrival inside a jump can repair a miss of the pair when
the arrival coordinate is included.

## Every long growing marked jump crosses the landing section

A nondecreasing mark-to-mark jump of more than three shortcut steps
has length 6 or 11, with 4 or 7 odd inputs, respectively. Its score
$5h-3t$ is 2 in either case. Every nonempty prefix has at least
this score. In particular its first three bits must be 111.

Three odd steps give residue 26 modulo 27. Further odd steps keep
this residue. The first even step gives 13, and either parity next
gives 20. The jump has at least two even inputs, so there is room
for that next step. The visit can be at the endpoint.

**Counting consequence.** At most one growing marked jump of
length 6 or 11 can **start** between consecutive $S$ visits,
including the left visit and excluding the right one. Indeed its
end is no earlier than the right visit, and successive marked
jumps do not overlap in their interiors. On a nontrivial cycle
the number of these jumps per lap is at most the number of $F$
transitions per lap, even if one jump crosses several visits.
The same applies to all six low cases of the ranking note.
Short growth jumps of lengths 1 and 3 remain possible.

The length bound of eleven is specific to growing $J$ jumps.
For example, choose $s\ge4$ and a positive odd $w$ with
$2^s w\equiv7\bmod9$. Then $x=3\cdot2^s w-1$ belongs to $S$.
Its $s$ initial odd steps give residues 17, then 26 until the run
ends. The next two visits are 13 and 20. Thus the landing gap is
$s+2$. Its value is at least $(3^s/2^{s+2})x>x$. These growing
landing gaps are unbounded on ordinary positive inputs. This
example makes no periodicity claim.

## A lap has many marks but may have a single miss

Let $M$ be the minimum of a hypothetical nontrivial cycle, $P$
its least shortcut period, $q$ the odd count and $V$ the number
of marked inputs in one lap. The verified base gives $M>32$.
The minimum is in $H_D$ for every deadline. Its jump must miss,
since no value anywhere on the cycle is smaller. Applying the
score and growth estimates around the lap based at $M$ gives
$$
 5P<8q,\qquad 5q\le3P+2V,\qquad P+5\le16V.
$$
These count marks, **not** misses or $S$ visits.

If $D(M)\ge P-1$, every other value sees $M$ within its own
deadline. Only $M$ is hard, and the pair misses exactly once
per lap on both $T$ and $J$. Along the cycle the rank is then the
constant first coordinate $M$ followed by distance to $M$. The
landing samples miss once too, on the unique half-open interval
containing the departure from $M$. This includes a one-visit
landing loop. The arrival count eventually stabilizes for each
fixed finite source bound. Repeating an existing cycle can then
spend no more of that count. None of this bounds the period.

## A stronger comparison for landing values

There is an incoming path to every $y=27k+20$,
$$
 16k+11\to24k+17\to36k+26\to18k+13\to27k+20.
$$
Its start $m$ satisfies $16y=27m+23$. A smaller visitor can be
off the cycle. In particular comparing it to the **cycle minimum**
alone does not give a contradiction.

Monitor $1\le m\le B$ with arrival slack $L$ as in the ranking
note. Suppose $A_a=A_j$, $j>a+4$ and $x_j=y\in S$. Then
$$
 16y\ge27B+50
 \quad\text{or}\quad
 x_{a+4}=x_v\text{ for some }a+4<v\le j+a+L.
$$
Indeed, if the incoming source is monitored it must have already
joined at date $a$, giving the repetition. Otherwise $m\ge B+1$.

**First lap.** Start on a cycle of least period $P$. Distinct
dates separated by less than $P$ have different values. The
separation in the alternative above is at most $j+L-4$. Thus
for $j+L<P+4$ the inequality is forced, even if $v$ wraps into
a later lap. With zero slack this covers the closing landing
$j=P$. In particular each landing below the threshold at date
$5\le j\le P$ requires a new arrival during the last five steps.
More generally, if $j+L<P$, no monitored source reaches $x_j$
in fewer than $j-a$ steps while the count is unchanged.

**Ternary refinement.** Suppose $4k+3=3^d w$. Then
$4y+1=3^{d+3}w$. The source $m=2^{d+2}w-1$ reaches $y$ by
$d+2$ odd steps followed by 01, using the
[odd run identity](../../lean/Collatz/Adjacent.lean).
For a constant interval with $j-a>d+4$ on the first lap
($j+L<P$), the necessary inequality is
$$
 2^{d+2}w\ge B+2,\qquad
 16y+4\ge27(3/2)^d(B+2).
$$
One may truncate $d$ to the available time. This is a reason
to track ternary digits of $F$ together with elapsed shortcut
time. Large heights can still satisfy the inequalities.

## Scope and sources

* The mod-27 hitting theorem is due to
  [Monks, Monks, Monks and Monks, Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22).
  [Landing](../../lean/Collatz/Landing.lean) and
  [Index](../../lean/Collatz/Index.lean) give the exact sampling and
  index convention. See [the preceding note](RANKING.md) for
  relative termination and the distinction between growth and resets.
  No priority claim is made.
* [LandingRanks](../../lean/Collatz/LandingRanks.lean) proves the
  step, marked and sampled miss comparisons and `long_jump_lands`.
  [CycleMarks](../../lean/Collatz/CycleMarks.lean) assumes a
  minimum above the base and proves the counts and long-deadline
  equivalence. [LapArrivals](../../lean/Collatz/LapArrivals.lean)
  proves the repetition, first-lap bounds and variable inverse word.
  The [19 checks](../../lean/cycle_ranks_verification.txt) use
  standard Lean axioms. The counting consequences for a lap of
  landings and the unbounded landing examples are written arguments.
