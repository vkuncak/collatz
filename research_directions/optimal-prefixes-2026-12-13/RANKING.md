# Ranking returns and their incoming paths

[Part XIV](../../research_report/sections/finite_tuples.tex) asks
how often a fixed tuple may fail to decrease. Here are two ranks we
can actually construct. The first uses a future minimum selected by
a stopping rule. The second counts past meetings with bounded
sources. Together they leave a concrete question about repeated
failures **while the same set of sources has joined**.

## What to borrow from rewriting

[Yolcu, Aaronson and Heule, §§2.1, 3 and 4](https://arxiv.org/pdf/2105.14697v3)
([journal article](https://doi.org/10.1007/s10817-022-09658-8))
use relative termination and rule removal on string rewriting.
For the version we need, prove that one well-founded label never
increases on the whole current relation and decreases strictly on
the transitions being removed. An infinite run must eventually avoid
those transitions. Their single-rule deletion experiments in §4.3
do not prove termination of the union. The matrix obstruction of
Theorem 3.8 concerns their unary system.

Our [normalization argument](../../guide/parts/07_symbolic_termination.md)
in guide §7.6 explains why merely changing the treatment of the
administrative rules leaves a rank obligation on the decoded
integers. Instead, use complete arithmetic returns, labelled with
their actual histories. One must include **all connecting paths**
when going from one residual transition to the next. The first
rank below may increase at specified events. It is the second rank
that is weak on every transition and permits unconditional relative
removal. These are our applications of standard ideas, with no
claim of priority.

## A rank computable before knowing convergence

Write $x_t=T^t n$ for the shortcut. Recall the [marks](HYDRA.md)
$E$ and the first return $J$ to a mark or the base $[1,32]$.
Choose any nondecreasing primitive recursive (PR) function
$D(x)\ge\lfloor\log_2 x\rfloor$. The minimal choice already works.
Define
$$
 H_D=\{x>32:T^i x\ge x\text{ for }1\le i\le D(x)\}.
$$
The inequality allows equality, so the test retains cycle minima.
From any $x$, stop at the **first** member of $H_D$ or the base,
including time zero. Let $c(x)$ be that time and $p(x)$ that value.
Use
$$
 R_D(x)=(p(x),c(x)),\qquad K_D(x)=p(Tx).
$$

**Theorem.** The scan takes at most $xD(x)$ steps. Its target is
strictly below every earlier value. Every member of $H_D$ is marked.
For every marked $x$,
$$
 R_D(Jx)\ \ge_{\rm lex}\ R_D(x)
 \quad\Longleftrightarrow\quad x\in H_D\ \text{ and }\ K_D(x)\ge x.
$$
Every such miss has $Jx\ge x$ and $Jx$ marked.

**Proof.** Outside the stopping set there is a strictly smaller
value within $D(x)$ steps. Restart there. Induction on $x$ gives
the scan bound since deadlines cannot increase at these restarts.
To see the strict minimum property, take the last occurrence of the
least value $v$ before the stop. If the target were at least $v$,
the drop promised from $v$ must come after the target. Its remaining
distance is at most $D(v)$, so the target would have its own
witness of descent, or $v$ would already be in the base. Both
contradict the first stop. The same argument applies to any suffix.

Each tested prefix from $H_D$ stays above 32 and ends at least as
high. The growth inequality below gives more than $5/8$ odd inputs,
which implies the mark test. No interior of a $J$ jump can therefore
be a stop. If $x$ is outside $H_D$, the target remains the same
and the clock decreases by the gap. Otherwise the starting rank is
$(x,0)$ and the next first coordinate is $K_D(x)\le Jx$. This proves
the equivalence. The base case is automatic.

For $D(x)=\lfloor\log_2 x\rfloor$ the jump $287\to431$ lowers the
rank from $(287,0)$ to $(29,15)$. The jump $927\to991$ changes
$(927,0)$ to $(991,0)$, a genuine miss. The latter example makes
no assumption about protection against competitors.

## An arithmetic restriction on all missed jumps

Above 32 a segment of $t>0$ steps with $h$ odd inputs and
nondecreasing endpoints has $5t<8h$. Indeed each odd numerator
is at most $(100/33)x$, and $(100/33)^5<2^8$.

For any segment **ending at a mark** with $r$ marked inputs before
that endpoint and all inputs above 32, we also have $5h-3t\le2r$.
Charge a mark at most two. From an unmarked input take a witnessing
block of nonpositive score $5h-3t$. If it overshoots the endpoint,
the excess portion has positive score by the endpoint mark test.
It fits that test since the binary logarithm can fall by at most
one per step. Truncating the witness thus still gives nonpositive
score. Repeat until the endpoint.

Consequently **any $r$ successive mark-to-mark jumps finishing no
lower than they started use at most $16r-5$ shortcut steps**.
Indeed $5t+1\le8h$ implies $t+5\le8(5h-3t)$. For one such jump
every nonempty prefix has score at least the terminal score, since
the complementary suffix has no marked inputs. The integer
inequalities and this order test give the following counts.

| Steps $t$ | Odd steps $h$ | Possible words | Competitor supplied | Remaining |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 | 1 |
| 3 | 2 | 1 | 0 | 1 |
| 6 | 4 | 2 | 1 | 1 |
| 11 | 7 | 23 | 17 | 6 |

The counts refer to the arithmetic word test. Every candidate
has $3^h>2^t$. There is **no finite forbidden concatenation** of
these growth words on unrestricted actual jumps. Given any such
list, its joint parity word occurs on one progression of step
$2^t$, with final values in a progression of odd step $3^h$.
Choose the final value $2^M u-1$ there with $1\le u\le3^h$ by
inverting $2^M$ modulo $3^h$, for arbitrarily large $M$. It is
marked because the first $M$ ones absorb at most
$\lfloor\log_2 u\rfloor+1$ further bits. All intermediate values
can be made arbitrarily large. Each boundary is marked by
concatenating positive prefixes, since the final mark has at
least the needed bit length. Each interior position fails by
its nonpositive suffix to the next boundary in at most 11 steps.
This proves realizability. It says nothing about infinite paths
from a single positive integer or about concatenating misses.

## What incoming paths buy

For a nondecreasing jump $x\to y$, the finite table gives
$2048y\ge2187x+1024$. On 18 of the 27 words there is also a
positive $m<x$ meeting $y$ in at most ten steps with
$9m+5\le8y$. Three other words have $9x+5\le8y$ directly. As an
example, $x=879+2048q$ on the 11-step word `11110110010`
has $m=835+1944q$ reaching the same value in three steps
with equality $9m+5=8y$. The other rows use the same affine
calculation. For $x=r+2^t q$ and a rival $m=b+2^u c q$,
compare the constant terms and slopes of the two endpoints by
[walk_lift](../../lean/Collatz/Lift.lean).

**Low endpoint theorem.** Suppose $N\le x$, no positive $m<N$
reaches $y$ in at most ten steps, and $8y<9N+5$. Every missed
jump then has exactly eleven steps and
$$
 N\le x\le 256N/243,\qquad
 x\bmod2048\in\{191,303,927,935,1095,2031\}.
$$
The same conclusion holds for every nondecreasing marked jump.
The bound on $x$ uses $8y\le9N+4$ in the universal gain inequality.
On a simple path this allows at most
$6(1+\lfloor13N/(243\cdot2048)\rfloor)$ such sources for fixed $N$.
A smaller competitor at an interior $x$ may still exceed the
original start. The comparison with $N$ is essential.

## A second rank that can raise the comparison floor

Fix a source limit $B$ and nonnegative slack $L$ once per trajectory.
For instance take $B=2n$ and $L=0$. At time $t$ put
$$
 A_t=\{1\le m\le B:\exists\,0\le u\le t+L,\ T^u m=x_t\},
 \qquad M_t=B-|A_t|.
$$
Every meeting persists by appending the common suffix. Thus $M_t$
never increases and falls at most $B$ times. Use the triple
$(M_t,p(x_t),c(x_t))$ on the actual marked dates. A triple miss
needs a miss of $R_D$ with **no new arrival**. Time is part of
the state, so this is a rank on histories. It is PR when $B,L$
are PR in the initial value.

**Protection on a constant interval.** Suppose $a<j$ and $M_a=M_j$.
For every $m\le B$ with $m>0$ and $T^u m=x_j$ at $u<j-a$, the
main trajectory has a repetition
$$
 x_{a+u}=x_{j+s},\qquad a+u<j+s\le j+a+L.
$$
Indeed $m\in A_j=A_a$, so $T^s m=x_a$ for some $s\le a+L$.
Apply $T^u$ to this equality. In particular a return to $[1,B]$
during the interval gives a period at $x_a$ by taking $u=0$.

Hence if there is no repetition on $[a,j+a+L]$, every date after
$a$ through $j$ is above $B$. A jump starting at date $i>a$
and ending at $j>a+10$ is protected for **all** visitor times up
to ten with threshold $N=B+1$. If it misses and its endpoint is
low relative to this new threshold, the six-class theorem applies.
This argument justifies changing the threshold. Merely arriving
at a larger integer does not. The finite lookahead for repetitions
is required even when only a finite main prefix is being tested.

## Which obligation remains?

Here is one precise sufficient target for a primitive recursive
time bound. Work from each initial mark $n$, with fixed PR choices
$D,B,L$. Find a PR $q(n)$ bounding the **number of missed $R_D$
jumps per interval of constant $M$** up to the base. Count only
jumps whose two endpoint dates lie in that interval. It suffices
to prove the bound on every finite prefix. The total number of
misses is then at most
$$
 B+(B+1)q(n).
$$
There are at most $B$ boundary crossings and $B+1$ constant
intervals. The [reset theorem](TUPLES.md) converts this to a PR
deadline, even for paths with cycles. Equivalently, try to orient
the relation **from one such miss to the next within the interval**
by a fixed PR tuple, including all the intervening transitions.
A gap until a miss or exit is PR bounded by the two-coordinate
deadline. For the tuple argument take the gap to the next miss,
change of $M$, or exit, whichever comes first.

On a nonrepeating trajectory the first ten dates and the six-class
count already pay for low endpoints (allow also a jump starting at
$a$). The next target is the high endpoints with no new arrivals.
For a possible cycle, one must independently rule out indefinite
repetition or include that case in the bound. A repetition in the
protection lemma is evidence of a cycle, never evidence of descent.

A useful test for synthesis is to carry the exact inverse steps
$z\mapsto2z$ and $z\mapsto(2z-1)/3$ when integral. On a constant
interval starting at $a$, an incoming path of **any** length
$u<j-a$ from $[1,B]$ to $x_j$ forces the displayed repetition.
For example try $r$ odd inputs followed by $s$ even inputs.
The conditions are $3^r\mid 2^s x_j+1$ and
$1\le 2^r(2^s x_j+1)/3^r-1\le B$, with $r+s<j-a$.
[Earlier run tests](../inverse-competition-2026-12-13/ONE.md)
had a different balance constraint. Use compositions with many
changes here. No fixed inverse depth can suffice at arbitrary
heights since $T^u m\le2^u B$. Unlike the [fixed-charge entry
bound](ENTRIES.md), this test counts bounded sources and allows
different odd counts and delays with no specified charge.

This is a smaller **local** obligation. At the level of existence,
a global PR time bound would itself bound all these counts. We have
neither the uniform $q$ nor a lower bound requiring transfinite
degree.

## What was checked

* [JumpGrowth](../../lean/Collatz/JumpGrowth.lean) proves the score
  estimates, $16r-5$, the four possibilities and the order test.
* [FloorRank](../../lean/Collatz/FloorRank.lean) proves the deadline,
  first minimum, exact `miss_iff` and `miss_grows`. [Arrivals](../../lean/Collatz/Arrivals.lean)
  proves persistence, strict and weak decrease, `repeat_of_short`
  and `protected_of_flat`. These use only standard Lean axioms.
* [JumpBand](../../lean/Collatz/JumpBand.lean) proves the competitor
  disjunction, `low_miss`, `low_source` and `flat_miss`. These
  use one `native_decide` table. [CheckJumpBand](../../lean/CheckJumpBand.lean)
  checks the two examples by kernel reduction. See the
  [axiom record](../../lean/jump_band_verification.txt).
* Run `python3 check_jump_band.py` for an independent enumeration
  of words and a search for rival arms using exact integer arithmetic.
  [The script](check_jump_band.py) may choose different witnesses.
  The concatenation proof, count per interval and application of PR
  closure are written arguments.
