# Predicting a first drop with two fixed integer increments

[Guide](../guide/drop_scores.md) · [Chapter 48](../lean/book/Chapter48.html) ·
[Lean axiom report](../lean/drop_scores_verification.txt)

For the shortcut $T$ let $h_i$ count odd inputs in its first
$i$ steps. Test the **first** $i>0$ with
$$
                 s_i=75235h_i-47468i\le0.
$$
Equivalently, start at zero, add 27,767 on a rise and
subtract 47,468 on a fall. A first drop means $T^i x<x$.
The counter and the actual first drop agree for every integer
$x\ge2$ at every budget through **125,742**, including when
neither has happened. This time limit is sharp for this counter.

## A kernel check through 447

A drop always requires $3^{h_i}<2^i$ by the affine formula.
It suffices to prove that $3^{h_i}\ge2^i$ while the orbit
has stayed at least $x$ through time $i$.
[Timely](../lean/Collatz/Timely.lean) proves this implication
suffices for equality of the two bounded searches. For example,
the eighth visit from 7 is 8 with multiplier below one. An
earlier drop to 5 explains why it is irrelevant.

For $2\le x<2^{16}$ a small tree settles **all** times.
Even starts drop at once and $1\bmod4$ drops at step two.
Start the tree with $3+4m$ at time zero, $8+9m$ at time
two. In a family $(x+Qm,y+Pm)$, $y<x$ with $P<Q$
proves descent for the whole family. Otherwise require
$P\ge Q$, split $m$ into even and odd cases, and advance
one step. At depth 16 check the remaining singletons
until a drop. [CutTree](../lean/Collatz/CutTree.lean) has
the kernel reduction and [CheckCut](../lean/Collatz/CheckCut.lean)
proves soundness by backward induction.

For $x\ge2^{16}$ use the [gap argument](fall_clock.md).
For $0<i\le447$, $3^h<2^i$ implies
$3^h<400(2^i-3^h)$. Use the neighboring power comparisons
$3^{253}<2^{401}$ and $2^{84}<3^{53}$. The fraction $h/i$
cannot lie strictly between $253/401$ and $53/84$.
On the contracting side one can write
$(i,h)=u(401,253)-v(84,53)$ with $u\ge1,v\ge0$.
Thus $3^h/2^i\le3^{253}/2^{401}\le399/400$.
The correction bound of `WordComparison.Accurate` applies
because $201L\le 2(N+1)$ and $3L(c+1)\le16(N+1)$
for $L=447$, $N=2^{16}$ and $c=400$.
See [SharpFarey](../lean/Collatz/SharpFarey.lean).

[ShortRange](../lean/Collatz/ShortRange.lean) combines
these facts with the score comparison below. It also proves
the [inverse error bound](../lean/Collatz/ErrorMaximum.lean)
for all deadlines $n\le447$ and targets $y$. Write $a$ for the
least start and $p$ for the largest multiplier reaching $y$
by $n$. Then $\lfloor y/p\rfloor-a$ is bounded by the tag
of the [extremal word](../lean/Collatz/LastRise.lean) at $n$.
Only a return at or below the starting value is needed here,
which includes the path from 1 back to 1.

## How many starts remain

For $2\le x\le2^{64}$ exactly **27,542,195,013,871,668**
starts have yet to drop by step 64. Since the upper endpoint
is even, dropping it from the count has no effect.
[WaitCount](../lean/Collatz/WaitCount.lean) identifies the
waiting list below $2^d$ with the growing-word tree whenever
$d\ge2$ and the first-drop property holds through $d$.
The classes of 0 and 1 fail the word test by step two.
The tree count by the number of falls reuses the same
recurrence as the [maximum search](../lean/Collatz/RecordCount.lean).
The calculation from the [earlier note](../research_directions/certified-prefix-2026-12-12/SURVIVORS.md)
now has a kernel proof. None of this requires listing the
surviving starts. On its own the count certifies no drop
on any of those surviving rows.

## The least increments and the first failure

The fractions
$$
  \frac{47468}{75235}<\log_3 2<\frac{31867}{50508}
$$
have determinant one. Their denominator sum is 125,743.
For every $0<i\le125742$, the comparison
$2^i<3^h$ is precisely $47468i<75235h$. The same
decomposition as above gives ratios of at most
$99999/100000$ on the contracting side and at least
$200000/199999$ on the expanding side. All these power
checks use exact integer arithmetic.

To test sharpness, take $h$ rises followed by $t-h$
falls. [ExtendCounts](../lean/Collatz/ExtendCounts.lean)
realizes this path at arbitrarily large starting integers,
using the two choices at each binary lift. Choose $x>3^t$.
The bound $2^t(T^t x+1)\le3^h x+3^t$ makes any
strict contraction a real drop, and every prefix with
multiplier above one is safe. For the following words
the score increases and then decreases. All proper
positive prefixes have positive score.

| $h$ | $t$ | $s_t$ | $3^h$ vs $2^t$ | First drop by $t$ |
|---:|---:|---:|:---:|:---|
| 31,867 | 50,508 | 1 | greater | no |
| 47,468 | 75,235 | 0 | smaller | at $t$ |
| 79,335 | 125,743 | 1 | smaller | at $t$ |

Consider **any** fixed natural increments $+a,-b$, initial
score zero and a stop at the first nonpositive score after
time zero. Being correct through date 75,235 implies
$31867a-18641b\ge1$ and $27767b-47468a\ge0$.
Multiplying the first by 27,767 and the second by 18,641,
then adding, gives $a\ge27767$. Using 47,468 and 31,867
instead gives $b\ge47468$. The third word gives a false
negative for our counter. All sharpness claims in
[SharpCounter](../lean/Collatz/SharpCounter.lean) have
kernel proofs. A different rule can have a different range.

## Three uses of the compiled interval

[LongRange](../lean/Collatz/LongRange.lean) adds the
[compiled deadline](drop_scan.md) through $2^{32}$.

1. For $2\le x\le2^{32}$ every start drops by step 447.
   So the first coefficient test agrees for **all** budgets.
   Above $2^{32}$ use the second power gap, with the
   same two inequalities at $L=125742$, $N=2^{32}$ and $c=100000$. This proves the
   first-drop counter guarantee for all starts.
2. The same first-return argument proves the inverse
   error bound at every $n\le125742$.
3. At every bit length $k>0$ use the score in blocks
   of at most 125,742 steps to reconstruct the **running**
   maximum. Keep the actual value at the earliest largest
   score on each row in the block, including its left end.
   Take their maximum together with the previous running
   maximum. For $k\ge32$ the gap estimate applies directly
   on every record path. For $16\le k<32$ such a path
   must set its record before its first exit, hence before
   step 447. For $k<16$ transfer the earlier native
   small-band comparison via the common ordering of all
   multipliers in a block. This last use adds a second
   compiler axiom. No assumption about intermediate
   bands is needed.

## Comparison with prior results

[Terras](https://doi.org/10.4064/aa-30-3-241-252)
posed the unrestricted first coefficient question.
[Rozier and Terracol, Corollary 5.4](https://arxiv.org/pdf/2502.00948v5#page=17)
and [Gurwell, Corollary 4.2](https://doi.org/10.5281/zenodo.22022716)
support a much larger time threshold, 10,439,860,591 for
a possible first disagreement. Our [earlier formal result](../lean/book/results.html#r-first-coefficient)
takes the small-start assertion as an explicit external input.
Here we obtain a self-contained range with the two trust
levels specified above and prove optimality in a restricted
class of implementations. The last example fails only for
the integer approximation.

[Angeltveit, §4](https://arxiv.org/abs/2602.10466)
uses a closely related score, $485h-306i$, to discard
starts during interval verification. The first-drop test
here has no lower cutoff beyond $x\ge2$ in its stated
range. For short windows one could still prefer a smaller
counter. The [cycle threshold](local_periods.md) uses
the same neighboring powers for a different purpose.
