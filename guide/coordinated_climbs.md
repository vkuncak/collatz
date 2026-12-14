# Can a trajectory climb higher by falling occasionally?

[Chapter 3](../lean/book/Chapter03.html) · [Proofs and limitations](../research_report/coordinated_climbs.md) · [Back to the guide](README.md)

Use the shortcut $T$. Halve an even input. For an odd input, multiply
by three, add one and halve, all in a single step. A climb is a run of
odd inputs. The next even input makes the value fall by half.

## A maximum with a clock

Write $M(k,t)$ for the largest value after **exactly** $t$ steps
from any starting number with $k$ binary digits. The winner can
change. Among five-bit numbers, 31 reaches 242 at step 5. At step
8 it is 27 that reaches 242, while 31 has fallen to 91. See
[Chapter 1](../lean/Collatz/FixedTime.lean) for the definition
and Lean checks. If we also maximize over time we recover the
largest [maximum excursion](../research_directions/word-growth-2026-12-13/LITERATURE.md)
in the band. The exponent 2 predicted for maximum excursion remains
conjectural for the integer map.

## One climb sets the scale

When $x$ is odd, $T(x)+1=3(x+1)/2$. This explains the start $2^r-1$.
Adding one gives $2^r$, so exactly $r$ odd steps take us to $3^r-1$.
In terms of the size of the **start**, this grows like $x^\kappa$,
where $\kappa=\log_2 3=1.5849625\ldots$. In terms of **elapsed time**,
the shifted value grows by at most $3/2$ per step on positive inputs.
There is no conflict between those statements.

A fall looks expensive. Why put one in deliberately? It gives us
choices about the trajectory. Some of the resulting trajectories
begin with much smaller numbers than the length of their parity
description might suggest.

## A new gain for almost every length

Here is a target to keep in mind while reading the examples.
Write $n=\lfloor(\log_2 k)/20\rfloor$. At almost every bit length
$k$ there are many starts with exactly $n$ falls by step $k+5n$ and
$
 T^{k+5n}(x)>x^\kappa(\log_2 x)^{1/15},
 \qquad 2M(k,k+5n)>3^k k^{1/15}.
$

Each time we fall, we climb at least twice before falling again or
finishing. Two rises more than recover a halving since $9/8>1$.
So every peak and the endpoint beat every earlier value. If we
give up this spacing rule, we can increase $1/15$ to $1/13$ at
time $k+18\lfloor(\log_2 k)/54\rfloor$.

[The proof](../research_directions/word-growth-2026-12-13/DENSITY.md)
and the [Mathlib checks](../lean-mathlib/CollatzAnalysis/Excursions.lean)
are unconditional. The word “almost” refers to the lengths $k$.
Within one successful length the guaranteed starts can form a tiny
fraction of the $2^{k-1}$ possibilities. Also, a power of $\log x$
still falls short of any fixed positive power of $x$.

## Looking for the next winner

At step $k+1$ the best possible value is exactly $(3^k-1)/2$.
Every start must have fallen by then. Can a different start arrange
its one fall earlier and take the lead later? At eight bits, compare
ten steps. The top start 255 is down to 1640. But 239 starts with
four rises, falls once and then rises five more times to 4616.

There is a [short search](../lean/Collatz/BinaryRoot.lean) for all
the starts with a single fall. Try each position $a$ of the fall,
counting from zero. Write $x+1=2^a d$. Solve $3^a d+1=0$ modulo
$2^{t-a}$ one bit at a time. Keep $x$ if it fits the band. Here
there are just two candidates, 239 and 159. For $k\ge3$, $t>k$
and a nonempty list, [the largest candidate wins](../research_directions/word-growth-2026-12-13/FIRST.md).
Lean proves both the rule and this numerical example.

## How much does the compulsory fall cost?

Without a fall, continuing $s$ steps after the first $k$ would
suggest about $3^k(3/2)^s$. One fall replaces a factor $3/2$ by
$1/2$, costing a factor of three. How closely can actual integers
approach the resulting bound?

For each fixed $s\ge1$, at almost every bit length $k$ we have

$
 M(k,k+s)\sim\frac{3^k(3/2)^s}{3}.
$

Almost every **length** can have a very special winner. The proof
picks a fall position and solves for the low digits of the odd
part of $x+1$. We can require its high digits to be all ones.
Now reveal a few more binary digits of $k$. One choice guarantees
the extra rises. If this fails, move the prescribed fall earlier
and try the next group of digits. The fraction of lengths where
every attempt fails tends to zero.

[Chapter 5](../lean/Collatz/FallLengths.lean) proves a finite count
in Lean. The [limit argument](../research_directions/word-growth-2026-12-13/NEAR.md)
also works for a slowly growing number of extra steps. With
overlapping groups the tested positions have a Poisson limit
in a specific range. Putting a single fall in the right place
can give nearly the best possible short continuation. Much longer
continuations may need several coordinated falls.

## A twenty-step example

Start at 116507. The first steps are

$$
116507\longrightarrow174761\longrightarrow262142\longrightarrow131071.
$$

The fall leaves $131071=2^{17}-1$. So the next seventeen steps are
all rises and the endpoint is $3^{17}-1=129140162$. We got twenty
steps out of a seventeen-bit start, paying for just one fall. Indeed
$129140162^{32}>116507^{51}$. This comparison checks a high value
at a specified time. The trajectory may go higher later.

Can we spot the first three steps before running them? For two odd
inputs and one even input, the shifted value after the three steps is
$(9(x+1)+4)/8$. This is an integer exactly when $x$ is 3 modulo 8.
The start 116507 passes. Chapter 3 proves in `word_iff` that the
same divisibility method characterizes any finite parity list.

Now arrange twenty steps per block, with the single fall anywhere
from offset 2 to offset 17, counting from zero. The last climb of
one block joins the first climb of the next. There are at least four
rises between successive falls. Already two rises more than repay
the halving, so each successive peak is higher.

## Why three saved bits matter

One block contributes at least $3^{19}/2^{20}$ to the growth factor.
Seventeen more bits of starting size cost us $2^{17(\kappa-1)}$
when comparing the ratio of the final value to $x^\kappa$. The quotient is

$$
 \frac{3^{19}}{2^{20}\,2^{17(\kappa-1)}}=\frac98.
$$

So every block wins a factor $9/8$, **provided** we can fit $n$ blocks
into a $17n$-bit start. A prescribed pattern of odd and even inputs
fixes the starting value modulo $2^{20n}$. Finding a small representative
is the hard part. In a test of all $16^{10}$ patterns, exactly 526 fit
the desired bit length. The [Lean example](../lean/Collatz/Coordinated.lean)
goes further, from a 238-bit start to a 380-bit endpoint in 14 blocks.

## A test without blocks

Let $k$ be the number of bits of the start. After $k$ steps put
three marks on a sheet for each fall so far. Continue on the same
trajectory. Each rise erases one mark and each fall adds two. Allow
a negative number of marks so that an early surplus is remembered.

For example, 31 has five bits. Its first five steps take it to 242,
with no marks. The next nine steps lead through
$121,182,91,137,206,103,155,233,350$. Six rises cancel the cost of
three falls. At time 14 the balance is exactly zero.

For $n+2\le k$, having no marks left or a surplus at time $k+3n$ is
**equivalent** to reaching at least $\frac12 3^k(9/8)^n$ at that time.
The [explanation](../research_directions/word-growth-2026-12-13/README.md)
uses a sharp upper estimate as well as a lower one. It works for
any ordering of rises and falls, including ones the block search skips.

## Buying more choices with an initial climb

We may begin with $m$ extra odd steps and allow $m$ extra starting bits.
This leaves the factor $(9/8)^n$ intact. It also lets us change the
required residue by multiplying it by $3^{-m}$ modulo $2^{20n}$.
This means dividing by a power of three in modular arithmetic.

How big must $m$ be? There are three different answers worth separating.

* **Most sizes.** For almost every bit length $k$, take
  $n=\lfloor(\log_2 k)/20\rfloor$ and $m=k-17n$. There are many
  successful starts of that size. The extra factor grows without
  bound, but only as a power of the logarithm of the start.
* **Any prescribed pattern** beginning with the fall at offset 2.
  An interval of $2^{13n+5}$ consecutive choices for $m$ suffices.
  Requiring every pattern to work somewhere in a common interval
  forces its length to grow exponentially.
* **One good pattern.** Finding just one pattern with $m\le100n$
  for arbitrarily large $n$ would give $T^{m+20n}(x)>x^{46/29}$.
  Since $46/29>1.585$, this would settle the fixed improvement question.
  We do not yet know how to do this.

The difference is visible even at $n=3$. Fix the first fall at
offset 2. No choice for the remaining two blocks works at $m=0$.
A lead of five steps suffices. The [search](../research_directions/coordinated-climbs-2026-12-13/README.md)
can reproduce both answers. Try allowing the first fall to move as well.

## Can we always get the right number of odd steps?

Yes. Start with $2^n(2^{m+19n}-1)$. We remove the $n$ trailing zeros
by halving, then climb for $m+19n$ steps. That gives just the right
count. The difficulty is that this start has $m+20n$ bits for $n>0$,
which spends the three bits per block we wanted to save.

Here is a way to save those bits when we can choose $m$. Fix $n>0$
and try just the starts

$$
 x=2^m(2^{17n-1}+20)-1.
$$

Each has $m+17n$ bits. Prescribe the fall at position 2 in each
block. After $m$ initial rises the shifted value $x+1$ has changed
to $3^m(2^{17n-1}+20)$. The first five requested steps work for
odd $m$. For each additional step there is a choice of keeping $m$
or adding a power of two. The two choices preserve all the parities
already fixed and give opposite next parities. Choose the one we need.

[Lean proves](../lean/Collatz/Realize.lean) that this always works.
For every $n$ we get a start with the promised factor $(9/8)^n$.
The price is that $m$ can be large. With $n=1$ this particular recipe
gives $m=45811$, although the earlier twenty-step example worked at
$m=0$ by allowing a different start. This is why the freedom to
choose the starting residue and the fall positions still matters.

## Letting all the falls move together

Imagine putting all the possible starting residues on a circle.
Can any gap between neighboring points be wide enough to hide our
target interval? If every gap is shorter, we can use the answer even
when we have no preliminary climb at all.

Try wider blocks, each with 512 possible positions for its one fall.
A direct drawing quickly gets unwieldy. Six blocks already give
$512^6$ points. Instead, wrap the circle around itself $h$ times and
look at the center of mass of the points on the unit circle. When the
points spread out, the arrows from the origin tend to cancel. The
useful fact is that the average arrow for all patterns is the **product**
of the average arrows for the individual blocks. This holds because
the starting residue is the sum of one choice from each block and
adding angles multiplies their complex exponentials.

The [phase test](../research_directions/coordinated-climbs-2026-12-13/PHASES.md) proves that if
there is a gap of the required size, some wrapping number below
$2^{3n+2}$ must produce appreciable alignment in many blocks together.
The test plus direct gap checks establish coverage at $m=0$ for
$n=1,\ldots,6$. If this continues for unbounded $n$, the wider blocks
still give $149/94=1.585+1/9400$. The computation only proves those
six sizes.

## How many climbs must cooperate?

A way to count is to mark each arrival at $20\bmod 27$, even if it
repeats an earlier value. Stop anywhere. With any fixed budget of
marks, the largest possible growth exponent is still $\log_2 3$.
The single run starting at $2^k-1$ shows why this is sharp even
with zero marks when $6\mid k$ and we stop at the end of the run.
Its first two outputs have residues 14 and 8 modulo 27. From
step three through step $k$ all outputs have residue 26.

Why can we avoid raising the exponent to a power at every return?
The only stretch that can keep growing indefinitely in the residue
graph without a mark is a repeated step from 26 to 26. Group the
intervening portions as whole affine maps. Their additive terms
may be large, but each costs at most its duration plus a constant
in binary digits. Those same durations reappear on the other side
of the divisibility test. The remaining cost is the **total** time
spent repeating the step from 26 to 26, paid for once from the
starting value.

The [proof](../research_directions/word-growth-2026-12-13/BOUNDED.md) uses the Subspace Theorem.
The [optional Lean project](../lean-mathlib/README.md) makes the
number-theoretic input explicit. This is a restriction on candidates
for a fixed extra power of growth. Such candidates must visit the
section an unbounded number of times, even when a bounded number
of visits permits arbitrarily complicated parity words.

One part already works for **any** number of arrivals. Suppose $x$
has $k$ bits and at time $k+3n$ the score is nonnegative. Write $J$
for the actual arrival count. The walk must spend at least
$\max(k+n-2J-3,k-n-3)$ steps going from 26 to 26 modulo 27.
[Lean proves this](../lean/Collatz/VisitPieces.lean) using only the
residue table and the score. A proposed construction has to find
these repeated steps as well as the marks.

The [real-log proof in Lean](../lean-mathlib/CollatzAnalysis/Visits.lean)
gives two tests for approaching this exponent with a fixed number
of visits. Almost all the steps must be $26\to26$, and $x+1$
can have only $o(\log x)$ factors of three. Either a positive
proportion of other steps or a positive proportion of such factors
forces a smaller exponent. The cutoff in this argument is ineffective.

## The exponent hides an unbounded factor

A single landing satisfies a constant times $x^\kappa$. With two,
one can already attain $c x^\kappa(\log x)^{\kappa-1}$ infinitely
often. In fact this remains true after any fixed number of additional
landings, with a constant depending on the number of jumps.
[Prescribe the low bits](../lean/Collatz/PeakReturns.lean) of the
second landing to arrange that all these extra jumps have the
shortest possible gap. The same freedom also changes the
[worst error in greedy inversion](landing_predecessors.md#does-greed-work-when-every-jump-is-as-short-as-possible).

## A second sharp family on the landing clock

For a single jump from $S$, the largest family is
$x=3\cdot2^{6n+4}-1$. It attains
$4L(x)+1=3^{2-\kappa}(x+1)^\kappa$. What happens when we exclude
all these starts? The next [sharp inequality](../research_directions/word-growth-2026-12-13/HEIGHTS.md)
is particularly easy to remember,
$$
 4L(x)+1\le (x+2)^\kappa .
$$
Equality means $x=2^{18n+14}-2$, starting at 16382. Instead of
starting the climb immediately, first halve $x$ to get a number
whose binary digits are all ones. This explains the change from
$x+1$ to $x+2$. The two inequalities concern a single landing.
We have seen why repeating the jump can already introduce
an additional logarithm at the second visit.

## A gap that works for every fall count

Keep the number $E$ of falls from $x\in S$ all the way to its
landing $L(x)$. Taking a logarithmic exponent $\alpha=\log_3 2$
converts the powers of three at the end of a climb back to powers
of two. The [result](../research_directions/word-growth-2026-12-13/COST.md) is
$$
 (4L(x)+1)^\alpha-4\le U,\qquad
 U=\frac{16}{9}(3/4)^E(x-2).
$$
There are **no values** between $2U/3$ (included) and $U$ (excluded).
A fall can fit exactly into the optimal pattern. The first fall
that breaks it costs a factor strictly below $1/2$ instead of
$3/4$. The jump can also lose at its last two steps. This explains
why the gap persists even when the number of falls is large.

## What does a perfect jump look like?

Write `0` for a fall and `1` for a rise. Every perfect jump has the
same simple shape
$$
 \underbrace{01\ldots01}_{d\text{ pairs}}\quad
 \underbrace{11\ldots1}_{a\text{ rises}}\quad01.
$$
The useful coordinate is $x-2$. Each of the first $d$ pairs
multiplies it by exactly $3/4$. To end up at $3\cdot2^a-1$ we
therefore need
$$
 x=2+9\cdot4^d\frac{2^a-1}{3^{d+1}}.
$$
For which $a$ is this an integer in $S$? The answer is exactly
$a=2\cdot3^d(3n+2)$ with $n\ge0$. This gives infinitely many
perfect jumps for each $E=d+1$. At the other edge of the gap,
$x=2^{18n+11}-3$ misses $2U/3$ by just $3/2$ however large $n$ is.
See the [arithmetic and examples](../research_directions/word-growth-2026-12-13/COST.md#all-equality-cases)
and the [Lean equivalence](../lean-mathlib/CollatzAnalysis/Family.lean).

## Can two perfect jumps fit together?

No. If the first ends at $y$, then $4y+1$ is a power of three.
If the second were perfect too, its starting formula would give
$$
 2^{b+2m}-3^{a+m}=4^m-3^m
$$
where $m$ is the second fall count, $b\ge4\cdot3^{m-1}$, and
$4y+1=3^{a+2}$. The right side is too small. This is exactly
where the [power gap](../research_directions/word-growth-2026-12-13/PAIR.md)
from the older Mersenne work helps.

Each pair loses a factor strictly better than $2/3$ against the
product of the two bounds. A small fraction can still mean a very
large landing because the bound itself grows as a power.
The original [Mathlib proof](../lean-mathlib/CollatzAnalysis/Rhin.lean)
made an estimate of Rhin explicit. The [new proof](../lean-mathlib/CollatzAnalysis/NoRepeat.lean)
needs no such assumption. The key is how small a counterexample
would make the difference of logarithms, at most $2^{-K}$. The
estimate needed to [limit the length of a cycle](cycle_bound.md)
already rules this out for huge $K$. Two interval comparisons from
that calculation and the original check of the first 126 exponents
cover everything else. This consequence for successive jumps holds
independently of the cycle hypothesis and the computational
verification of an initial interval.

## Why a plus sign changes the exponent

Start from $2^k-1$ and the first $k$ steps are rises. They reach
$3^k-1$. Start from $2^k+1$ and even if you may choose **any** time
with at most $J$ visits to $20\bmod27$, the largest possible
exponent is only one, in the limit with $J$ fixed.

The [general result](../research_directions/word-growth-2026-12-13/SPARSE.md)
explains why the sign matters. Write $x$ as a sum of a fixed number
of positive terms $2^a3^b c$. Powers of two and three are free.
Pay $\log_2 c$ for every cofactor. The total cost $C$ gives
$$
 \log_2 T^t(x)\le\log_2 x+(\kappa-1)C+o(\log x).
$$
For instance a bounded number of nonzero binary or ternary digits
costs zero. Subtraction would let $2^k-1$ cost zero as well. That
would be false as a growth bound. The [Mathlib proof](../lean-mathlib/CollatzAnalysis/Positive.lean)
shows where positivity is needed in applying the Subspace Theorem.

This also explains a property of the large jumps above.
If $4y+1=3^h u$, then $4(y+1)=3+3^h u$. The same reasoning gives
$T^t(y)\le y^{1+o(1)}u^{\kappa-1}$ for bounded further visits.
A perfect jump has $u=1$. It can be followed by a logarithmic gain
even though a further fixed power is impossible. The [formal theorem](../lean-mathlib/CollatzAnalysis/Sparse.lean)
holds for every shortcut date with the visit bound, including
dates strictly between landings.

## A price for the word even when the visits are unbounded

Define $\mu_d(N)$ by allowing at most $d+1$ positive terms and
rounding each cofactor's bit cost up. For one term strip all
factors of two and three. For one more term try every split into
a first term and a remainder. For example $\mu_0(104)=4$ since
$104=8\cdot13$. Yet $\mu_1(104)=0$ since $104=96+8$.

Now look at the **correction** in the word formula
$2^t(T^t(x)+1)=3^h(x+1)+C(w)$. Use $\mu_d(C(w))$ as a price.
It obeys a useful rule for joining words,
$$
 \mu_{d+e+1}(C(uv))\le\mu_d(C(u))+\mu_e(C(v)).
$$
The powers by which we scale the two halves are free.

For $x<2^k$ and $t\ge k$, sufficiently long words need price
at least $t-k-o(t)$ at every fixed term budget. This time there
is **no visit bound**. At $t=k+3n$, $k\le4500n$, the price is
at least $(3-o(1))n$. In particular if a word with at most $n$
falls covers all its falls by a fixed number of intervals, those
intervals must contain more than $1.26n$ rises for large $n$.
Covering a cluster of falls gives a cheap term because all the
rises outside it can be trimmed for free.

See [the proof and the double-base literature](../research_directions/word-growth-2026-12-13/WORD_COST.md),
[the certified minimum](../lean/Collatz/DigitCost.lean) and
[the implications in Mathlib](../lean-mathlib/CollatzAnalysis/Words.lean).
This test excludes some possible shapes for a fast-growing word.
A high price does not guarantee that the word has a small start.

## How many lengths will realize a useful word?

Suppose we like $N$ words with $e$ falls in $L\ge1$ steps. Take
$m$ initial rises, a fall, $P-1$ rises with $P\ge2$, and any one
of those words. For a start of $k=m+L+2$ bits we get $P-2$ extra
steps past the bit length. Can we fit the start into this band?

Yes for many $m$ when $N$ is large enough. In **every** interval
of $2^{L+P-2}$ consecutive nonnegative $m$, at most a fraction
$8\cdot2^P/N$ fail to give at least $N/2^{P+1}$ distinct starts.
The suffixes may be chosen for their other properties, such as
a minimum number of rises between falls.

The trick is to first translate the desired interval at random.
Two different words then have a helpful bound on the probability
of both succeeding. The common prefix lets us remove the translation
for all words at once. See [the proof and comparison with hashing](../research_directions/word-growth-2026-12-13/HASH.md)
and [the unconditional counting theorem](../lean-mathlib/CollatzAnalysis/Trials.lean).
The length of the interval still matters for the fixed-power question.

## Do the same climbs occur on the landing map?

Yes. Start with $x=27i+20$. A positive number of rises followed
by $01$ makes exactly one return. The residues after the rises
are 17 and then 26. A fall gives 22 or 13, respectively, and
one more rise gives 20. Thus if two rises separate the falls
we can cut just after the first rise following each fall.

For example, the words $1101$, $101$, $101$ take index
$37\to63\to71\to80$ under $F$. Each arrow increases the index
and uses the smallest immediate predecessor when read backwards.
[Lean checks](../lean/Collatz/CleanWords.lean) this and a larger
example with a 17-step middle jump.

Write $K$ for the bit length of the **index** and put
$n=\lfloor\log_2(K+5)/20\rfloor$. At almost every $K$ there
are at least $2^{\lfloor n/16\rfloor-19}$ distinct indices
with distinct endpoints and
$$
 F^n(i)>2i^\kappa(\log_2 i)^{1/15}.
$$
They have the same increasing and local minimum properties.
[The counting trick](../research_directions/word-growth-2026-12-13/INDEX.md)
lets us prescribe the initial residue modulo any odd number
large or small, with a corresponding cost. For 27 we need just
a constant number of additional bits. The
[theorem about $F$](../lean-mathlib/CollatzAnalysis/IndexGains.lean)
is unconditional. Minimizing the input of an entire chain can
give a different answer from minimizing each immediate source.

## Who else could reach the same point?

Match both the endpoint and the balance, counting one for a rise
and minus one for a fall. Starting at 47, six steps give
$$
 47\to71\to107\to161\to242\to121\to182 .
$$
The balance is four. Another way to get there starts at 62. Take
$62\to31\to47$ and follow the same path. This adds two steps
without changing the balance. Starting at 63 also works. Six
rises lead to 728 and two falls give 364 and 182. This competitor
misses the earlier meeting at 121.

These are the three smallest starts that work, **even allowing
unlimited time**. The example is an instance of a general rule.
Take $x>26$ with $3\mid x+1$. If the whole path has $d$ falls,
start with $A\ge3d+1$ rises, one fall and at least
$\max(1,2d-2)$ rises. At every prefix $x$ is both the fastest
and the smallest source. The next smallest is $(4x-2)/3$.
Its neighbor $(4x+1)/3$ joins from step $A+2$ onwards.
Each takes exactly two extra steps.

The same theorem applies to the two families on the landing map
above. Neither extra source is in the section. This explains how
these fast-growing paths can be extremal in a second sense, even
when the comparison looks back to the very start. The balance
requirement is essential. See [the proof](../research_directions/word-growth-2026-12-13/SECOND.md)
and [the Lean example](../lean/Collatz/TwoRivals.lean).

## What if we keep only the time and endpoint?

A surprisingly short test works. Start with two rises and put at
least two rises between each pair of falls. At every positive
time $i$ along this path, the two smallest starts reaching
$T^i(x)$ in $i$ steps are exactly $x$ and $3x+1$.

For example, 7 takes five steps to 20 via 11, 17, 26 and 13.
The next smallest start is 22. It joins at 11. Why can no
start from 8 through 21 join in time? With the same number of
rises a rival must have the same first two bits and differ by
less than four. With fewer rises it needs at least triple our
start. The [inductive proof](../research_directions/spaced-inverses-2026-12-13/README.md)
also shows that more rises are impossible. This works even
when there are many falls for each initial rise.

## What if we fix the number of rises?

Trace back from the endpoint to the input of the last rise,
then to the input of the previous rise, and so on. Each stop
gives the smallest possible start and the shortest possible time
for that many rises. You can allow arbitrary extra halvings.

For the path $7\to11\to17\to26\to13\to20$ the answers at rise
counts $0,1,2,3,4$ are $20,13,17,11,7$. Notice that going from
one rise to two increases the least start. The extra rise also
forces us to include a fall.

If we allow **at most** four rises, the first two sources are
now 7 and 11. In general the second is $T^3(x)$ when the word
starts with $110$, and $T(x)$ otherwise. This extends Lee's
comparison for the repeated word $110$ to unequal climbs.
[Proof and reference](../research_directions/spaced-inverses-2026-12-13/DEPTH.md) ·
[Formalization](../lean/Collatz/OddFront.lean).

## A hole between two possible starts

Go from 27 to 182 in ten steps. The reference word $1101111101$
has eight rises. We can also reach 182 in ten steps from 250
and 252, each with six rises. Why is 251 missing?

For any word with two rises before every fall, the complete menu
at two fewer rises is $9x+5,9x+6,9x+7,9x+9,9x+10$. Which ones
work depends only on the beginning and on whether the word has a
fall followed by a rise, sometimes after the first block. The
omission of $9x+8$ explains 251.

Here is the useful trick. Remember the number of missing rises
and the difference between the proposed start and its theoretical
minimum. After reading either $1$ or $110$ we can update those
two integers without knowing $x$. Lean verifies a closed set
of 57 impossible pairs. This excludes whole families for arbitrary
word lengths. See [the seven exact tests](../research_directions/spaced-inverses-2026-12-13/STATES.md)
and [the example in Lean](../lean/Collatz/TwoDeficits.lean).

## Can the other start be another visit?

A visit means a value of $20$ modulo 27 (`InS`). With the same
spacing of falls, start at such an $x>26$ and keep both the
endpoint and the difference between rises and falls (`Padded.Meets`).
There is only one way for a different visit to join us with up to
four extra steps, or from a start at most $16x/9$. It must take
the four steps $1100$ to $x$. For example, from 1235 one visits
1853, 2780, 1390 and 695. In indices this reads $F(45)=25$.
In general it is $F(16m+13)=9m+7$. Counting visits too rules out
this alternative because it inserts one extra visit.
[All nearby sources](../research_directions/spaced-inverses-2026-12-13/SECTION.md) ·
[Lean](../lean/Collatz/FiveSources.lean).

## What if both paths make the same number of visits?

Try $F$ twice. Starting at index 14629 we get index 27773. Starting
at 61649 gives the **same** second image. In ordinary section values
the paths are
$$
\begin{array}{rcl}
395003&\xrightarrow{1101\mid101}&749891,\\
1664543&\xrightarrow{1111101\mid0101001100}&749891 .
\end{array}
$$
The bars mark the first returns. Both paths have three more rises
than falls. One uses 7 shortcut steps, the other 17.

The difference of ten steps is the **least possible** under the
following conditions. The starts are different members of $S$. They
reach the same endpoint with the same balance and the same number of
visits, excluding the start. The first path has at least two rises
before its first fall and between successive falls. We put no such
condition on the second path. Calling the starts $x$ and $y$, even
an arbitrarily long rival must have $243y\ge1024x+877$.

Why ten? Cut off the extra steps at the start of the rival path.
The only surviving ten-step prefix ends at $9x+10$ and adds one visit.
Over the next four steps the reference goes from 20 back to 20 modulo
27. The rival goes from 1 to 8 modulo 27, missing the visit. Thereafter
their remaining visit counts agree. This also explains why the previous
four-step construction fails. Its extra visit cannot disappear.

[Proof and infinite family](../research_directions/return-rivals-2026-12-13/README.md) ·
[Sharp bound](../lean/Collatz/TenSteps.lean) ·
[Return indices](../lean/Collatz/EqualReturns.lean).

## How much can a smaller start catch up?

Drop the condition that the two paths have the same balance.
A smaller start can now catch up. Here are two actual paths, with
a bar at the first visit to $S=20+27\mathbb N$ after the start.
$$
\begin{array}{rcl}
43598459&\xrightarrow{1101\mid101}&82768952,\\
36291071&\xrightarrow{1^9 01\mid0101001100}&82768952.
\end{array}
$$
The lower start needs fourteen more shortcut steps. Is this typical,
or can we save a few? Under the same spacing condition on the
larger start, **fourteen is the minimum**. There must be at least
nine more rises and five more falls.

We can even price a head start of any size. Fix any return number
$j\ge2$, say the hundredth. The two starts $x>y$ are in $S$ and must
have the same $j$-th landing in $S$. Require two rises before the first
fall and between falls on the path from $x$. The path from $y$ is
unrestricted. If $y$ takes $d$ extra steps, how large can
$(x+1)/(y+1)$ be? The answer is a strict bound
$$
               \frac{x+1}{y+1}<\frac{(3/2)^d}{243}.
$$
For $d\ge14$ we can get arbitrarily close, even if we insist on
arbitrarily large starts. To beat a factor of 100 we need exactly
25 extra steps. On indices $i,k$ substitute $(9i+7)/(9k+7)$
and require a positive common index.

The factor 243 has a simple origin. With $r$ extra rises, compare
the two paths **backwards** from their shared endpoint. The comparison
forces $32x+35\le(3/2)^r(y+1)$. Since at least five extra steps must
be falls, $r\le d-5$. Combining gives $32(3/2)^5=243$.

For sharpness, take the word $(110)^j1$. Each block multiplies
$x+5$ by $9/8$, so $2^{3j+1}\mid x+5$ supplies all the bits we need.
An additional congruence places the second start in $S$. The same
construction works for every $j\ge2$ because the two paths can
continue together after meeting. This makes a prescribed return
different from a prescribed **first** meeting.

[Proof and construction](../research_directions/unequal-returns-2026-12-13/README.md) ·
[Chapter 12](../lean/book/Chapter12.html) ·
[Exact threshold in Lean](../lean/Collatz/ReturnRatio.lean).

## Why can’t we do this with just one jump?

Follow the residues on the larger path. There is an initial rise.
It sends $20$ to $17$, and any further rises give $26$. The next
fall sends $17$ to $22$ or $26$ to $13$. A rise then gives $20$.
These two steps cannot be separated by another fall because of the
spacing assumption. Every completed jump therefore costs one fall.

The [one-fall result](../lean/Collatz/CleanReturn.lean) says that the
source of such a jump is the smallest possible. So it is impossible
to beat the larger path at jump one. At jump two a smaller rival
can take a different route. In fact the choice of least predecessor
can be locally correct at **every** jump and lose by an arbitrarily
large factor overall. See [the complete test](../lean/Collatz/SpacedReturns.lean).

## When do the two starts first meet?

A pair that meets after two jumps stays together at every later
jump. To distinguish a genuinely later meeting, require that the
second landings differ. Here is a pair to try with the shortcut
map. Read each row at the indicated landing number, even though
the clocks tick at different times.

| Jump | From $43\,409\,790\,695$ | Steps | From $42\,825\,510\,911$ | Steps |
|---|---:|---:|---:|---:|
| 1 | 109881032699 | 5 | 4167339906845 | 14 |
| 2 | 185424242681 | 9 | 2637144784802 | 21 |
| 3 | 208602273017 | 12 | 208602273017 | 31 |

The smaller start takes **19 extra steps**. This is the minimum
when the second landings must differ. Keep the spacing condition
on the larger start and set a target $R\ge1$ for $(x+1)/(y+1)$.
The [exact test](../lean/Collatz/LaterRatio.lean) becomes

$$
               j\ge3 \quad\text{and}\quad (3/2)^d>2187R.
$$

Why does the earlier 243 change to 2187? The rival needs seven
extra falls in place of five. Substituting a fall for a rise costs
a factor of three in the ratio estimate, hence a factor of nine
for the two. The [digit rule](formalizations.md) helps prove the
lower bound. The last ten steps of the extra time fix enough digits
to tell how many falls the reference can still make before the
paths agree. Only two rows allow them to stay apart for two jumps.

The [construction](../research_directions/unequal-returns-2026-12-13/LATER.md)
can continue for any prescribed number of jumps after the first
agreement at three. It gives no way to postpone **first** agreement
to an arbitrary jump.
