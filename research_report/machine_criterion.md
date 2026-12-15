# Deciding unsigned termination by counting two bits

[Chapter 57](../lean/book/Chapter57.html) ·
[Guide](../guide/machine_criterion.md) ·
[Lean dependencies](../lean/charge_verification.txt) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#36-two-bit-counts)

Fix $b\ge1$. On the first $t$ **inputs** of the exact
shortcut orbit from $x>0$ count
$$
 h=\sum_{i<t}(T^i x\bmod2),\qquad
 H_b=\sum_{i<t}\big(\lfloor T^i x/2^b\rfloor\bmod2\big).
$$
These are two column sums in binary, including the start
and excluding the endpoint. All exact statements use
the full natural-number numerator. The separate unsigned
question uses $W_{b+1}(x)=T(x)\bmod2^b$ and exits at 0 or 1.

## Equality of the best constants

For nonnegative integers $m,\ell,B$ the following are
equivalent, including the **same** $B$.

1. $mh\le\ell t+B$ on the unsigned machine for every
   $r<2^b$ and every $t$, counting odd machine inputs.
2. $mh\le\ell t+B$ on exact walks whenever $H_b=0$.
3. $mh\le\ell t+B(H_b+1)$ on every exact walk.

From 1 to 3 restart the comparison after each set bit,
as proved in [the digit estimate](digit_frequency.md).
From 3 to 2 specialize. To recover 1 from 2 use
[finite lifting](bit_readings.md#machine-paths).
Every finite machine path from $r<2^b$ is realized
in the low $b+1$ bits of an entire progression of
positive integers. Bit $b$ is zero even at the endpoint
and all parities agree. See
[ExactCharges](../lean/Collatz/ExactCharges.lean).
In particular a bound on exact paths with one bit
clear cannot improve on the optimal machine constant.

## The termination criterion

The following statements are equivalent for each $b\ge1$.

* All unsigned $(b+1)$-bit inputs stop.
* Some finite $B$ makes $5h\le3t+B(H_b+1)$ hold on all
  positive exact walks of all lengths.
* Some finite $D$ makes $2h\le t+D(H_b+1)$ hold on those walks.
* At some one length $t$, **every** exact walk with $H_b=0$
  has $53h<32t$.

The first two inequalities can each be restricted to
$H_b=0$ by the preceding result. In particular for 64 bits
one can ask whether the odd-count excess is uniformly
bounded on arbitrarily long runs missing bit 63.

If all words stop, put $L=2^b$. From $r<L$ the
exit must occur by time $L$, since any repeated state
before an exit lets us delete a loop. Continuing the
map, each pair of consecutive inputs after exit contains
at most one odd number. Hence $2h\le t+L+1$ and
$5h\le3t+3(L+1)$ on the machine. These bounds
suffice to prove existence. For the one-length statement
use $t>53B$. See [StoppedScore](../lean/Collatz/StoppedScore.lean).

## A failure forces progressions at every length

Conversely take the least failing word $r$. Its
trajectory stays at least $r$ and $r\ge7$.
Even inputs drop, and 3 and 5 drop or exit quickly,
including at the small widths. At every odd input $u$
we have $2W_{b+1}(u)\le3u+1\le(22/7)u$.
For the $i$-step path from $r$ with $h_i$ odd inputs,
$$
 2^i r \le 2^i W_{b+1}^i(r) \le (22/7)^{h_i} r .
$$
Since $(22/7)^{96}\le2^{159}$, cancellation gives
$96i\le159h_i$ or $53h_i\ge32i$. In particular
$$
           5h_i-3i\ \ge\ \lceil i/53\rceil .
$$
Thus neither excess has a finite upper bound.
[LeastScore](../lean/Collatz/LeastScore.lean) uses
only integer arithmetic.

For **each** $n$ the lift of this one machine path
produces a class modulo $2^{b+1+n}$ attaining all the
lower bounds for $i\le n$ and missing bit $b$ through
the endpoint. One class is enough to violate the
one-length test. The start may change as $n$ changes.
[ScoreBridge](../lean/Collatz/ScoreBridge.lean)
proves the equivalences without any compiled axiom.

## Bit 31 is sharp on exact starts

For $b=31$ the smallest $B$ in the first inequality
is 104. The upper bound uses the [compiled odd-count
test](digit_frequency.md#a-sharp-finite-score-bound).
The exact start

`13479918551110007416249548710638096449767632033984500735`

has 112 odd inputs in 152 steps and bit 31 clear at
all 153 times. Its score is $5\cdot112-3\cdot152=104$.
[ExactCharges32](../lean/Collatz/ExactCharges32.lean)
checks this 184-bit representative in the kernel.
The equivalence therefore gives another proof of 32-bit
termination from the odd-count test alone. It does not
use either the direct 32-bit first-drop test or the
32-bit exact height computation.

## A stronger single-length criterion at 64 bits

At 64 bits all words stop if and only if there is an
$n$ such that **every** exact walk with bit 63 clear on
its first $n$ inputs satisfies $401h_n<253n$.

For sufficiency, if termination fails, the least failing
word has all inputs above $2^{32}$ by the [exact height
bound](machine_words.md#which-64-bit-paths-are-still-possible).
The [height inequality](digit_frequency.md#height-and-visits)
with $k=0$ yields $401h_i\ge253i$ at every prefix of
the machine path. Every finite lift inherits this
simultaneous lower bound. Conversely if the uniform
score constant is $B$, take $n>401B/62$.

On the same progression of lifted starts for length $n$,
every exact iterate at a positive time through
$\min(n,125742)$ also exceeds its own start.
Indeed [the power comparison](../lean/Collatz/WrapBudget.lean)
gives $3^r>2^i$ for the number $r$ of unwrapped odd
steps by time $i$. Since $r\le h_i$, use
$2^iT^i x\ge3^{h_i}x$. See
[ExactCharges64](../lean/Collatz/ExactCharges64.lean).
This strengthened statement uses the earlier compiled
exact interval test. The basic equivalence at 64 bits
does not.

**Open question.** Does such an $n$ exist? A density
bound that leaves even one possible progression at every
length cannot decide this condition by itself.

## Relation to previous work

[Monks et al., Proposition 6.5](https://arxiv.org/abs/1204.3904)
relate odd fractions on modular cycles to visits to
specified residues. [Nashida, Lemma 2.4](https://doi.org/10.5281/zenodo.23081448)
gives the finite lifting principle used for the return
implication. The boundedness of a path score in a finite
weighted graph in the absence of positive cycles is
elementary. Here the particular weight is positive on
**every** nonterminating machine cycle and nonpositive
on both exit tails over whole periods. The quantitative
consequences are the equality of optimal constants,
the uniform alternative at every prefix and the exact
32-bit witness. These are statements about all starts
and all finite lengths. A single 2-adic infinite path
need not come from a positive integer.
