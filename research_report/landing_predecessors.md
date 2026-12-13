# Supplement to Part XIV · First-return predecessors and inverse optimization

13 December 2026. [Research checkpoint](https://github.com/vkuncak/collatz/tree/8df168a6dc987f514041ad1bc9c8c6ffb09f3de2/research_directions/landing-weights-2026-12-13).
This supplement follows §95 and is separate from the published
609-page PDF. See the [worked example](../guide/landing_predecessors.md).

## Statements and dependencies

Let $S=27\mathbb N_0+20$. A first return $L$ stops at 1 or at
the next positive-time visit to $S$. For $y\in S$ set
$$
 M_i(y)=\min\{x\in S:L^i(x)=y\},\qquad M=M_1 .
$$
The target here is an actual section value. At index zero $F$
also admits paths terminating at 1.

1. **Weight and duration.** Let $c(y)=v_3(4y+1)-2$. On the
   incoming first-return interval shifted back by one shortcut
   step, the number of ordered marks is at most $c(y)$. On a
   segment between section points, twice the odd count minus
   the elapsed time equals the sum of landing weights less
   explicit nonnegative losses. For any nontrivial cycle, with
   period $p$, total weight $C$, total loss $E$ and $V$ marks,
   $V\le C$ and $p+4E<4C$. [Proof](../research_directions/landing-weights-2026-12-13/README.md) and
   [sharp gap examples](../research_directions/landing-weights-2026-12-13/SINGLE.md).
2. **No exclusion by growth words alone.** Every finite
   concatenation of the 27 growing marked jumps can occur on
   a simple path with no new monitored arrivals during those
   jumps. [Construction](../research_directions/landing-weights-2026-12-13/PADDED.md). Even uniformly
   small individual landing weights permit arbitrarily many
   missed decreases [as the start varies](../research_directions/landing-weights-2026-12-13/NEGATIVE.md).
   A [short visitor estimate](../research_directions/landing-weights-2026-12-13/VISITOR.md) instead
   relates every halving to the actual height and the deadline.
3. **Exact one-return inverse.** Write
   $4y+1=3^{d+3}w$, $3\nmid w$, $P_y=2^dw$.
   The [48 affine rules](../research_directions/landing-weights-2026-12-13/MINIMUM.md) compute $M(y)$
   from $P_y$ with the choice fixed by $P_y\bmod3^{11}$.
   We have $6P_y-1\le M(y)<171P_y$. Its first-return path
   takes at most $d+22$ steps and has at most eleven even
   inputs, both sharp. In particular this applies at the
   first gap of a least nonconverging section member.
4. **Failure of greedy optimization.** For arbitrarily large
   $y$ with $c(y)=1$, every one of the first
   $\lfloor y^{1/500}\rfloor$ section predecessors $p$ in
   numerical order satisfies $M(p)>y^{1/4}M_2(y)$.
   [Proof](../research_directions/landing-weights-2026-12-13/TWO.md). The comparison uses the opposite
   parities of two suitably scaled affine constants at unequal
   arrival times, plus the earlier multiplicity theorem.
5. **Exact two-return inverse.** [Reconstruction](../research_directions/landing-weights-2026-12-13/RECONSTRUCT.md)
   computes $M_2(y)$ in time polynomial in the bit length of
   $y$. On a last return $2^t y=3^h p+B$ set $K=4B-3^h$.
   The suffix estimate bounds $|K|$ by $48\cdot2^t(3/2)^d$.
   A competitive intermediate satisfies $P_p\le900P_y$, forcing
   strong ternary divisibility of $4\cdot2^t y-K$. Grouping
   times by distance from $d$ leaves $O(1+\log\log y)$ groups
   with only a bounded number of possible scaled corrections
   in each. The candidates are checked by actual forward steps.

## Supplementary growth result

In [the two-climb family](../research_directions/landing-weights-2026-12-13/PEAKS.md),
$x=3\cdot2^{6a-2}-1$ attains the sharp first-landing bound.
At date $6a+1$ the value $(729^a-1)/8$ runs through every
residue modulo $2^r$ as $a$ varies over any interval of $2^r$
positive integers. This permits a second climb of any specified
length. If it lasts at least three steps, $M(L^2(x))=L(x)$
and $M_2(L^2(x))=x$. The two peaks can have unbounded ratio
while $T^t(x)+1\le(3/2)^t(x+1)$ always holds.
[Seven further Lean checks](../lean/README.md#two-long-climbs)
cover the bound and the construction. The inverse comparison
is a written proof.

**Equality in shortcut time.** For every $t\ge0$,

$$
2^t(T^t(x)+1)=3^t(x+1)
\quad\Longleftrightarrow\quad 2^t\mid x+1
\quad\Longleftrightarrow\quad
\forall i<t,\ T^i(x)<T^{i+1}(x).
$$

The equality implies the divisibility by coprimality. For the converse
write $x+1=2^t w$ and replace one factor of two by three at each step.
A single even input gives strict inequality in the one-step bound,
so equality requires all steps to rise. This elementary consequence
of the odd-run identity is included for teaching. It gives no upper
bound on the time until descent. See
[`ceiling_iff` and `ceiling_iff_rises`](../lean/Collatz/GrowthLab.lean)
and the [new lesson checks](../lean/lessons_verification.txt).

## Relation to earlier work

The section comes from [Monks, Monks, Monks and Monks, Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22).
[Hercher, Lemma 9](https://arxiv.org/pdf/2201.00406v3) supplies an
adjacent-run comparison used in the earlier
[unit merger bound](../research_directions/adjacent-runs-2026-12-12/BOUND.md).
That bound enters the conditional twelve-even-step application
of the visitor theorem. The sharper eleven-step bound follows
independently by minimizing over actual first predecessors.
The comparison with [Lee's negative-cycle construction](../research_directions/landing-weights-2026-12-13/NEGATIVE.md)
concerns the finite examples in statement 2.
The fixed-odd-count question in [Frosio Roncalli](../research_directions/optimal-prefixes-2026-12-13/RELATED.md)
uses a different feasible set. Here all positive first-return
times and odd counts compete subject to the specified section.

The [earlier 134 classes](../research_directions/index-restrictions-2026-12-12/MINIMUM.md)
decide $M(y)<y$ and their density follows again from the 48
rules. Earlier two-return results also preclude a fixed modulus
for detecting a smaller ancestor within two returns. Statement 5
uses a variable modulus and recovers the minimum. The
[111 progressions](../research_directions/odd-landing-2026-12-12/TIGHTER.md)
still provide a sparser sufficient set when larger starts are
permitted. No priority claim is made.

## Verification and limitation

Lean 4.37.0-rc1 verified the [weight laws](../lean/README.md#landing-weights),
[short visitors](../lean/README.md#visitors-to-a-landing),
[coverage and feasibility of all 48 rules](../lean/README.md#least-first-predecessors)
and [unequal clocks and suffix estimates](../lean/README.md#two-first-returns).
The four receipts cover 46 statements with standard axioms only.
The first-match minimum and densities depend on a written proof
and exact finite certificate. The constructions, polynomial
separation and complexity theorem are written arguments.
[Independent forward checks](../research_directions/landing-weights-2026-12-13/check_two.py) cover the
first 512 section targets. No new initial convergence cutoff
is asserted.

The results give no bound on cycle lengths or the number of
landings needed to exclude every least counterexample.
For $M_3(y)$ the budget is on $M_2(p)$, so bounding $P_p$
requires new information. [Continuation](../CONTINUATION.md).

## Greedy inversion on growing returns

Write $m=M_1$ here to avoid confusion with the fixed-time maximum
$M(k,t)$. The [one-fall comparison and family](../research_directions/word-growth-2026-12-13/GREEDY.md)
give the sharp two-step order
$m(m(z))/M_2(z)\ll z^{1-1/\kappa}$ for $\kappa=\log_2 3$, attained
up to constants on an infinite sequence. Every greedy jump in these
examples grows and has one fall. At any fixed depth $h\ge2$ this
extra condition remains compatible with unbounded $m^h(z)/M_h(z)$.
[Lean](../lean/Collatz/GreedyGap.lean) proves the arbitrary-factor
version via an actual competing path. The real-power estimate uses
the written single-landing bound. The earlier many-intermediate
separation has a separate multiplicity conclusion.

At every fixed $h\ge2$ the limsup of
$\log(m^h(z)/M_h(z))/\log z$ is exactly $1-1/\kappa$.
The [bounded-visit estimate](../research_directions/word-growth-2026-12-13/BOUNDED.md#5-application-to-inverse-optimization)
controls the optimal path up to the penultimate state, while each
step of greedy inversion costs at most a constant factor. For
$h>2$ the exponent statement allows a subpower loss.

## A strict change of order from depth three

Let $\beta=1-1/\kappa$. On infinitely many targets $z$ the ratio
$m^h(z)/M_h(z)$ is at least a constant times $z^\beta$ for $h=2$
and $z^\beta(\log z)^\beta$ for every fixed $h\ge3$. These lower
bounds still hold when all greedy jumps have gap three. The order
$O(z^\beta)$ therefore fails at every depth from three onwards.
The [proof](../research_directions/word-growth-2026-12-13/SHORTEST.md) matches a single 17-step
word to either two or three shortest jumps by the identity
$2^{17}(L(a)+7)=81(a+11968)$. A long last climb before $a$
resolves the ternary constraint and the binary digits of $a$ can
be chosen at will. [Lean](../lean/Collatz/ShortestFork.lean)
checks the simultaneous path and size requirements. The upper
exponent remains the same and the upper order beyond depth two
is open.

[Greedy.lean](../lean-mathlib/CollatzAnalysis/Greedy.lean) now
checks the ratio bounds in logarithmic form using actual minima
over the section. The upper exponent uses `SubspaceAtTwo`.
The two lower bounds and the change of logarithmic scale between
start and target are unconditional.

The [threshold theorem](../research_directions/word-growth-2026-12-13/HEIGHTS.md#a-threshold-in-the-inverse-problem)
is unconditional and proved in Lean as `CollatzAnalysis.pure_power_iff`.
The uniform $O(y^\beta)$ comparison holds exactly for depths
at most two, with no assumption on the target beyond membership
in $S$.
