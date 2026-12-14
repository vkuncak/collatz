# One degree of growth per four additional falls

[Guide](../guide/loop_spacing.md) · [Chapter 16](../lean/book/Chapter16.html) ·
[Last-step recurrence](last_step_counts.md) · [Lean verification](../lean-mathlib/README.md#the-distance-between-loops)

## The degree of the intersection

Fix $d\ge2$. Write $t=h+d$. Use the $(t+1)$-bit starts
with $d$ falls and $h$ rises in their first $t$ shortcut
steps. Let $U_d(h)$ count their different heights after
those steps. Let $B_d(h)$ count the heights attained
**both** by a word ending in a fall and by a word ending in
a rise. At $h=0$ take $B_d(0)=0$.

**Theorem.** The eventual polynomial for $B_d(h)$ has
positive leading coefficient and exact degree
$$
 r=\left\lfloor\frac{d-2}4\right\rfloor.
$$
In particular, $B_2$ through $B_5$ are eventually constant,
$B_6$ through $B_9$ are eventually linear with positive
slope, and $B_{10}$ is eventually quadratic. This concerns
the intersection term, not the degree of $U_d$ itself.

[Lean proves the full theorem](../lean-mathlib/CollatzAnalysis/IntersectionDegree.lean)
as `intersection_degree`. Set $d=b+2$ and
$H=(d+1)^2(d+2)$. In the Lean statement the count
`(overlap (b+1) (threshold (b+2)+n)).card` is $B_d(H+n+1)$.
The extra one is part of the overlap convention, so that the
last step exists in both groups. The proof uses the
[counting polynomials](fixed_falls.md) and
[last-step recurrence](last_step_counts.md).

## Histories as paths

Use the [reversed fall counts](fixed_falls.md#one-digit-per-rise).
Compare a pair of lists with the rise-ending word first.
From $(d,d,0)$ read digits $c,e$ and go from $(a,b,q)$
to $(c,e,s)$ exactly when
$$
 c\le a,\quad e\le b,\quad 3s=2^c-2^e+2q.
$$
The first move has $c=d$ and $e<d$. Every such path of
length $h$ gives a pair reaching a common height, and every
ordered pair of this type has exactly one path. We fix the
orientation, so no factor of two is needed.

The carry is bounded by $2^d$ in absolute value. A state
is called a **loop** if it has a move to itself, equivalently
$q=D(a,b)=2^a-2^b$. All moves to different states strictly
decrease the rank
$$
 a(d+1)(d+2)+\operatorname{rank}(d,a,b,q)
$$
from the [single-list comparison](fixed_falls.md#stability-inside-a-long-block).
In particular removing self transitions leaves a path of
bounded length depending only on $d$.

Throughout a path $2^{\min(a,b)}$ divides $q$. Indeed this
factor for the new pair of digits divides the numerator
and is coprime to three. If $c\ne e$, after division by
$2^{\min(c,e)}$ the numerator is odd. With $c=e$ a zero
output carry would require a zero input carry. Thus after
the first difference the carry **never returns to zero**.
At a loop its two digits must therefore differ. On the
first move, $e\le d-2$, since the difference of consecutive
powers of two cannot be divisible by three.

These facts are proved in [PairedCarries](../lean/Collatz/PairedCarries.lean),
particularly `loop_iff`, `move_rank`, `move_aligned`,
`travels_different` and `first_move`.

## Recovering the length of a sum of drops

Set $\rho=2/3$. A normalized sum has length one if it is
constructed as $1$. From a constructed $x$ of length $n$
obtain a sum of length $n+1$ by taking
$$
 1+2\rho^j x,\qquad j\ge0.
$$
All these sums have odd numerators over powers of three,
and lie in $[1,2^n-1]$ at length $n$.

**Lemma.** A normalized sum determines its length.
No finite normalized sum equals 9.

**Proof.** Values greater than one determine $j$ from the
exponent of two in the value minus one, which is $j+1$.
This recovers $x$ and proves uniqueness by induction. The
value $9=1+2\rho^2\cdot 9$ would require itself at a
strictly smaller length. This is impossible.

**Lemma.** Suppose $P,Q$ are normalized sums of lengths $n,m$
with $P=3^e Q$, $e>0$. Unless $n=m+e$, both $n$ and $m+e$
are at least four.

**Proof.** For $e\ge2$ we have $P\ge9$, so $n\ge4$.
If $m+e\le3$, we need $m=1,e=2$, giving the impossible
value $P=9$. For $e=1$ separate three cases.

1. If $Q=1$ then $P=3$ has length two, giving $n=m+1$.
2. If $Q=1+2\rho^{j+1}x$, then
   $P=1+2(1+2\rho^j x)$. Length uniqueness gives $n=m+1$.
3. If $Q=1+2x$, then $P\ge9$, so $n\ge4$. If $m+1\le3$,
   then $x=1$ and again $P=9$.

See [DropFractions](../lean-mathlib/CollatzAnalysis/DropFractions.lean)
for cancellation of powers of two (`scaled_odd`) and
[DropLength](../lean-mathlib/CollatzAnalysis/DropLength.lean)
for `drop_unique`, `drop_nine` and `drop_gap`.

## Four units between loops

**Theorem.** Consider a path between two different loops
with nonzero carries. Write their digit pairs as $(A,B)$
and $(c,f)$. Then
$$
 \min(c,f)+4\le \min(A,B).
$$

**Proof.** At the first loop initialize $X=Y=0$. On a move
from digits $a,b$ to $i,j$ put
$$
\begin{aligned}
 X'&=\rho(X+2^a-2^i),\\
 Y'&=\rho(Y+2^b-2^j).
\end{aligned}
$$
Subtracting the two updates gives $X'-Y'=s-D(i,j)$
if $X-Y=q-D(a,b)$. Therefore $X=Y$ at the last loop.
A zero total requires that no digit dropped on that
side. Since the loops are different both totals are
strictly positive.

A decrease from $a$ to $i$ adds the sum of the powers
$2^{a-1}$ through $2^i$. Split that addition into unit
drops before multiplying by $\rho$. After at least one
drop, the total for current digit $c$ has the form
$2^c\rho^k P$, where $P$ is a normalized sum of length
$A-c$. Indeed another unit drop adds $2^{c-1}$ and
changes the normalized value to $1+2\rho^k P$. Each
multiplication by $\rho$ simply increments $k$.

Interchange the sides if necessary so $f=c+e$ with
$e>0$. Equality of the two totals now gives
$$
 2^c\rho^k P=2^{c+e}\rho^\ell Q.
$$
Comparing exponents of two gives $k=\ell+e$, so
$P=3^e Q$. The two quantities compared in the length
lemma are $A-c$ and $(B-f)+e=B-c$. They cannot be
equal since $A\ne B$. Both must be at least four.

[DroppedPowers](../lean-mathlib/CollatzAnalysis/DroppedPowers.lean)
proves the factorization and the minimum bound for equal
totals. [LoopDistance](../lean-mathlib/CollatzAnalysis/LoopDistance.lean)
proves `loop_separation` on arbitrary paths. After the
initial move, `room_first` and `room_spent` give a budget
of $1+r$ distinct loops.

## A chain attaining the spacing

Begin with digits $d,d-2$. Put $k=d-2$. The carry is
$2^k$ and the next state $(k+1,k,2^k)$ is a loop.
For $k\ge4$ translate the following three moves by $k-4$
digits, multiplying each carry by $2^{k-4}$.
$$
\begin{aligned}
 (5,4,16)&\to(1,4,6)\\
        &\to(0,4,-1)\\
        &\to(0,1,-1).
\end{aligned}
$$
This reduces the smaller digit by exactly four and
exchanges the orientation. Interchanging the sides and
negating the carry gives the next three moves when
another four units are available. Iteration gives
$r+1$ loops in $2+3r$ steps. The first move leaving
each loop changes the state. This lets us recognize
exactly how many repetitions were inserted.

See [LoopSpacing](../lean/Collatz/LoopSpacing.lean), especially
`entrance_start`, `entrance_move`, `ledge_loops` and `switch_loop`.

## A uniform bound on witnesses

**Theorem.** For $d>0$ any one height has at most $2^d-1$
witnesses in the layer, independently of $h$.

**Proof.** The affine constant of a list satisfies
$$
 3^h-2^h\le C\le 2^d(3^h-2^h).
$$
This follows by replacing each factor $2^{a_i}$ in the
[expansion](fixed_falls.md#one-digit-per-rise) by 1 or
$2^d$. Thus $3^h\le C+2^h<2^d3^h$ when $d>0$. For a
fixed height the remainder of $C+2^h$ modulo $3^h$ is
fixed. Its quotient has only $2^d-1$ choices. Each
constant identifies its word by the existing `C_inj`,
hence its start. See [WitnessBound](../lean-mathlib/CollatzAnalysis/WitnessBound.lean),
including `positive_mult_bound`.

## From pairs to an exact degree

**Upper bound.** The directed graph has only finitely
many states for fixed $d$. Erase all self transitions
from a path. The resulting path has bounded length by
the rank argument, so there are only finitely many
possibilities. At most $r+1$ of its states permit waits.
If there are $j>0$ such states, distributing the extra
length $N$ gives $\binom{N+j-1}{j-1}=O_d(h^r)$ choices.
With no loop the path contributes at most one choice.
Thus there are $O_d(h^r)$ pairs and at most that many
shared heights.

**Lower bound.** Take the chain just constructed. For
$h\ge2+3r$ distribute $h-2-3r$ extra self transitions
among its $r+1$ loops. Distinct distributions give
distinct paths and hence distinct ordered pairs, since
the sequence of digit pairs determines the carries.
There are $\binom{h-2-2r}r$ distributions. A single
height accounts for at most $(2^d-1)^2$ pairs, giving
$$
 B_d(h)\ge\frac{\binom{h-2-2r}r}{(2^d-1)^2}.
$$
Together these bounds give order $h^r$ for fixed $d$.
The recurrence expresses $B_d$ eventually as a polynomial.
Its degree must be $r$ with positive leading coefficient.

## Verification in Lean

[PathCounts](../lean-mathlib/CollatzAnalysis/PathCounts.lean)
defines the count of continuations from a state. At zero
remaining length this count is one. At positive length it
is a sum over all allowed next states (`cont_succ`).
The paths beginning with the prescribed first digits form
`matching`. Its image on heights is exactly `overlap`.
The inequalities `overlap_le_pairs` and `pairs_le_overlap`
give the comparison with the number of different heights.

The [induction for the upper bound](../lean-mathlib/CollatzAnalysis/LoopCounts.lean)
allows an independent budget $k$ on the number of loops
that can still occur. At budget zero the sum of the counts
over **all** lengths is bounded. At positive budget the
count at length $n$ is at most a constant times
$(n+1)^{k-1}$. With no self transition, sum over the next
states and use the rank. At a loop write the recurrence as
$f(n+1)=f(n)+g(n)$, where $g$ counts the continuations that
leave the loop. The loop budget of every exit is one less,
so summing $g$ proves the estimate (`grows_repeat`).

[LoopFamily](../lean-mathlib/CollatzAnalysis/LoopFamily.lean)
uses the two disjoint choices of waiting one step or starting
a three-step transition. The resulting Pascal inequality
proves `many_loops`. After the initial two steps this gives
the stated binomial lower estimate (`overlap_lower`).

Finally [DegreeFromCounts](../lean-mathlib/CollatzAnalysis/DegreeFromCounts.lean)
bounds the polynomial above and below by positive multiples
of shifted powers of degree $r$. A positive polynomial on
all natural numbers has positive leading coefficient. If
it is bounded above by another polynomial, its degree
cannot be larger. This follows by applying the leading
term comparison to the difference. The resulting
`degree_from_bounds` does not depend on Collatz.

## A computation and its scope [NoLean]

[The independent script](../research_directions/isolated-peaks-2026-12-14/overlap.py)
uses the generating functions from the earlier count.
If $\sum U_d(h)z^h=Q_d(z)/(1-z)^{d+1}$, the recurrence gives
$$
 \sum_{h\ge0}B_d(h)z^h=\frac{Q_{d-1}(z)-Q_d(z)}{(1-z)^d}.
$$
The [computed coefficients](../research_directions/isolated-peaks-2026-12-14/overlap.txt)
give eventual constants $1,1,2,8$ for two through five
falls, $2h+19$ for six and $10h+64$ for seven. The
degree at ten is two. All 99 layers with $2\le d\le10$
and $d+h\le16$ match direct iteration including the
type of last step. These computations are independent
of the uniform degree proof.

## Relation to earlier work

For the parity correspondence, rational bases and
fixed-count entropy, see [the earlier comparison](fixed_falls.md#comparison-with-earlier-work).
Here the factor $2/3$ discounts past drops in a comparison
of two histories. We need only finite expansions. The
argument counting a bounded number of loops is elementary.
For the more general theory of polynomial growth in regular
languages see [Krieger, Rampersad and Shallit, §3.1, Theorem 5](https://arxiv.org/abs/0711.4990).
They contract disjoint cycles and count how many contracted
vertices a path can visit. Here every cycle has length one,
so waits can have arbitrary lengths and the lower bound
holds at every sufficiently large length. The arithmetic
restriction is the four-unit separation
between loops, together with an example that can be iterated.
We make no claim of literature priority.

**Open question** How do the degrees of the intersection
terms control the first coefficients of the counting
polynomials as the fall budget increases?
