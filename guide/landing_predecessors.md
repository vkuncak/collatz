# What is the smallest starting number for a given landing?

Supplement to §§4.40 and 7.6, 13 December 2026. This page is
separate from the published PDF. The question here is how **small**
a starting number can be. All paths must be first visits. Among
such paths we allow any number of shortcut steps.

## From a missed decrease to a landing

A long path can be sampled at each shortcut step $T$, at each of
the ordered marks defining $J$, or on return to
$S=27\mathbb N_0+20$. Use $L$ for the last map on actual
values and $F$ on the indices. The value $27k+20$ has index $k$.
Stop at 1 and code that stop by index zero.

Tracking missed rank decreases on $J$ gives the same departure
dates as on $T$ for the [floor rank](../research_directions/optimal-prefixes-2026-12-13/CYCLE_RANKS.md).
One $F$ step may contain several such dates.
At a landing $y=27f+20$ write $4f+3=3^dw$, $3\nmid w$.
A single integer $d+1$ bounds the number of marks in the
incoming interval shifted one step earlier. It also bounds the
time of a growing return by $4d+3$ above the base through 32.
[Proof and the boundary shift](../research_directions/landing-weights-2026-12-13/README.md).

Why keep looking? Even alternating weights 1 and 3 permit
[arbitrarily long runs of missed decreases](../research_directions/landing-weights-2026-12-13/NEGATIVE.md).
The examples change the initial value. A
[short competing path](../research_directions/landing-weights-2026-12-13/VISITOR.md) brings the original
height back into the comparison through a factor for each halving.

## Inverting one landing

To find the smallest index mapping to $f>0$, replace **every
factor of 3** in $4f+3$ by a factor of 2. Call the result
$P=2^dw$. Take the first matching [table row](../research_directions/landing-weights-2026-12-13/rules.tsv)
using at most eleven ternary digits of $P$. Its short prefix $U$
leads to $3^{3-b}P-1$. Invert that prefix to get the source. The
rest of the path has $d$ odd steps and the last two parities $0,b$.

For $f=87$, $351=27\cdot13$ gives $P=104$. The matching row has
$U=011$, $b=1$. The prefix ends at $9\cdot104-1=935$.
Working backwards gives $935\leftarrow623\leftarrow415\leftarrow830$.
The source index is 30. The full word is `01111101`.
Index 4435 also reaches 87, but 30 is smallest. Every such
minimum has at most **eleven halvings** in its first return.
[Why the first matching row wins](../research_directions/landing-weights-2026-12-13/MINIMUM.md).

## Inverting two landings

Try the target index $29\,787\,490\,175$. The first line below
uses the smallest available predecessor twice. The second minimizes
the starting index over the whole pair.

| Choice | Source index | Intermediate index | Target index |
|---|---:|---:|---:|
| Greedy | 111577100831 | 125524238435 | 29787490175 |
| Optimal | 19884107 | 211822152360 | 29787490175 |

The larger intermediate has $4k+3=3^{25}$. Replacing 25 factors
of 3 by 2 makes its own predecessor cheap. Even keeping a list
of small predecessors growing as a power of the target can
[miss every optimum](../research_directions/landing-weights-2026-12-13/TWO.md).

The [exact algorithm](../research_directions/landing-weights-2026-12-13/RECONSTRUCT.md) uses the target
and a range of possible return times to recover those large
intermediates. The key is to bound the small additive term in
the path formula and find it by divisibility. Work grows
polynomially in the number of bits of the target.

```sh
cd research_directions/landing-weights-2026-12-13
python3 -B least.py 87
python3 -B two.py 29787490175
```

At target index zero the minimum index is zero. The section
calculation for a literal visit to 20 is a different question.
When testing a hypothetical cycle, the cheapest predecessor may
start outside it. The test can exclude the least failing input
in a basin without excluding a point of the cycle itself.

## How fast can an actual trajectory grow?

Write the values in two rows. The second adds one to each entry.

| Shortcut steps | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| From 15 | 15 | 23 | 35 | 53 | 80 |
| Shifted | 16 | 24 | 36 | 54 | 81 |

The shifted row multiplies by $3/2$ at every step. An even input would
give a strictly smaller factor. In general, starting at $2^r-1$ gives
$r$ rises ending at $3^r-1$. This is the smallest positive start that
works for each $r\ge1$. [Chapter 3 of the Lean book](../lean/book/README.md)
proves the exact equality test. To explore waiting times instead,
[Chapter 4](../lean/Collatz/SearchLab.lean) searches for the first value
below the start. Four rises say little about how soon that happens.

For an example with two climbs, starting at
$3\cdot2^{172}-1$, the orbit rises for 172 steps. Three steps
later it begins nine more increases and reaches a peak over
14 times the first. The [general construction](../research_directions/landing-weights-2026-12-13/PEAKS.md)
prescribes any length of the second climb within the extremal
first-landing family. For a second climb of length at least
three, both greedy predecessors are optimal. This gives a useful
case to compare with the preceding example.

## What to carry forward

The [report supplement](../research_report/landing_predecessors.md)
records the proof dependencies and literature. The main open step
is to control the same source through more returns. The lower
bound on a one-return cost does not transfer to the two-return
cost. The [Lean inventory](../lean/README.md#two-first-returns)
separates formal statements from finite certificates.

## A growing greedy path can be arbitrarily expensive

An immediate predecessor can be easy to recognize. If a return
to 20 modulo 27 has just one fall, every rival starts higher.
In fact, in the shifted coordinate the rival must start higher by
a factor greater than $49/48$. Can we just apply this rule twice?

Read these two paths of section values from left to right.

$$
\begin{aligned}
11475803&\to19365419\to32679146,\\
8491007&\to275419298\to32679146.
\end{aligned}
$$

The first line has two growing returns with parity word `1101`.
Working backwards from the target, it gives the smallest predecessor
at each step. Yet the second line starts lower, by allowing a much
larger intermediate value. The [general family](../research_directions/word-growth-2026-12-13/GREEDY.md)
makes the ratio as large as we wish even when all greedy arrows
grow, at any fixed depth of at least two. Lean checks the
[one-return comparison](../lean/Collatz/CleanReturn.lean) and the
[arbitrary-depth construction](../lean/Collatz/GreedyGap.lean).
This minimum for a given endpoint differs from the
[maximum at a given time](coordinated_climbs.md).

The [fixed-visit theorem](coordinated_climbs.md#how-many-climbs-must-cooperate)
even tells us the exponent of the worst possible error. At each
fixed depth at least two, the ratio can reach $y^{1-1/\log_2 3}$
up to a constant for infinitely many targets $y$, and no sequence
can improve the exponent. Minimizing the last jump alone already
gives an upper bound on the penultimate state of the greedy path.
Apply the growth theorem to the competing path up to that time.

## Does greed work when every jump is as short as possible?

A shortest jump has the word `101` and takes $x+7$ to $9(x+7)/8$
in shifted coordinates. Consider 19676. Three such jumps reach it
from 13817. A 17-step return from 31838528 reaches it in one jump.
The second path has used two fewer jumps. We can spend those two
jumps on a pair of long climbs before this return.

To fit the pieces together move the common target along
$19683v-7$. The 17-step path must then start at
$2^{17}3^5v-11968$. A long second climb supplies the required
factors of three. We can arrange the low bits independently.
This produces infinitely many examples where all the greedy jumps
are shortest, and the true minimum is much smaller.

There is a [change in the worst error](../research_directions/word-growth-2026-12-13/SHORTEST.md).
Write $\beta=1-1/\log_2 3$. For two jumps the error ratio is at
most a constant times $y^\beta$. From three onwards, for every
fixed depth $j$, it can reach at least $c_j y^\beta(\log y)^\beta$
at arbitrarily large targets $y$. Its upper exponent stays $\beta$.

To see the precise difference between the two optimizations open
[the Mathlib definitions](../lean-mathlib/CollatzAnalysis/Greedy.lean).
`best j` minimizes over the starts of whole paths. `greedy j`
iterates `best 1`. The lower bounds use the former only through
the fact that one explicitly constructed rival is eligible.

## A constant works at exactly the first two positive depths

Write $m_j(y)$ for the smallest start after optimizing the whole
path, and $m=m_1$. Then
$$
 \exists C_j>0:\ \forall y\in S,\quad m^j(y)\le C_jm_j(y)y^\beta
$$
holds if and only if $j\le2$. The [complete Lean theorem](../lean-mathlib/CollatzAnalysis/Heights.lean)
combines the one-return upper bound with the extra logarithm.
It uses no external theorem about linear forms.
