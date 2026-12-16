# Computing a thousand steps without a thousand machines

[Research overview and open questions](../research_report/binary_review.md) ·
[The final tree and a worked example](../research_report/record_tree.md)

[Proof and state count](../research_report/binary_transducers.md) ·
[Reproduction and sources](../research_directions/binary-transducers-2026-12-16/README.md)

Give the machine a positive integer in binary, low bit first.
Ask for the value after exactly $k$ shortcut steps, even if the
orbit has already reached 1. How much of the input has to be saved?

## Three steps from 13

Ordinary binary writes 13 as 1101. We read the bits in the order
1, 0, 1, 1. After each input bit, let $u$ stand for the unread
high part. The middle column says exactly what remains to be computed.

| Bits read, low first | Remaining computation | Output so far, low first |
|---|---|---|
| empty | $T^3(u)$ | empty |
| 1 | $T^2(3u+2)$ | empty |
| 10 | $T(3u+1)$ | empty |
| 101 | $3u+2$ | empty |
| 1011 | $3u+2$ | 1 |

On the last line $u=0$. Emit the remaining 2, written 01 low bit
first. The output is 101, or 5. Indeed $13\to20\to10\to5$.

Starting at 12 gives the same result. There is a stronger reason
than the two numerical examples. The low three bits of 12 and 13
both leave the same formula $3u+2$. Put **any** common high bits
in front of 100 and 101 in the usual written order. They still
meet in three steps. One state suffices for both.

## Why three integers suffice

Keep the remaining clock $r$, the multiplier $q$ and a carry $c$.
The unfinished calculation is $T^r(qu+c)$. Initially these three
integers are $k,1,0$. Reading bit $b$ replaces $u$ by $2v+b$.
Set $z=qb+c$.

* While time remains, spend one step. If $z$ is even, halve $z$
  for the new carry. If it is odd, use $(3z+1)/2$ and triple $q$.
* Once time is up, emit $z\bmod2$ and keep $\lfloor z/2\rfloor$
  with the same $q$. At end of input evaluate what remains at $u=0$.

The number of states grows exponentially. The number of **bits**
to record a state grows only linearly. Most states are ordinary
carries for multiplication by powers of three. For $k=8$ the
smallest machine has 9,995 states, including 6,561 for the single
multiplier $3^8$. All 6,561 are needed even if we insist that the
first eight input bits are ones.

This is a different question from [detecting one bit](bit_readings.md)
or asking whether all starts converge. There is no bound here on how
long to run before reaching 1.

[Chapter 64](../lean/book/Chapter64.html) proves the minimum for
both clocks in Lean. The subtle point is that a different machine
might have written a different number of bits. Comparing the
remaining answers after removing all their common low bits handles
this freedom in the timing of the output.

## One first return defeats every fixed machine

Use the original landing index map $F$ on a very simple regular
family. Write the strings in the usual order. Put $n$ copies of 10
before 1010011. All indices lie in the sufficient class $83\bmod128$.

| Copies | Input index | Output index | Shortcut time |
|---:|---:|---:|---:|
| 0 | 83 | 0 | 10 |
| 1 | 339 | 6 | 12 |
| 2 | 1,363 | 60 | 14 |
| 3 | 5,459 | 546 | 16 |
| 4 | 21,843 | 4,920 | 18 |

The input grows by a factor close to four per block. The output
follows $y\mapsto9y+6$. The extra time is spent in an uninterrupted
climb. Appending two ones to the output gives exactly $3\cdot9^n$
for $n>0$. Even the **parity of its length** defeats every binary
finite automaton on the inputs. This is a low-complexity sequence.
Only $2l$ different blocks of length $l$ occur.

[Chapter 65](../lean/book/Chapter65.html) proves the arithmetic
obstruction. The [report](../research_report/landing_transducers.md)
extends the conclusion to every ordinary integer base, using the
whole progression through each input in the table. The distinction
between fixed time and a single variable-length jump matters even on
this one class. The family says nothing about convergence after the jump.

## Prove a property without storing the machine

A shortcut step starting at a number prime to three cannot end at
a multiple of three. How hard is it to prove this in binary using
the [bounded clauses of Esparza, Raskin and Welzel-Mohr](https://arxiv.org/abs/2205.03060)?

Take all numbers prime to three as possible starts, all padded to
eight bits. Group two steps per transition and keep just the edges
with both endpoints in range. To exclude 3 by induction we must
also exclude 12, 48 and 192. Each is the only possible predecessor
of the previous one. Each needs a separate clause of individual bit
tests. These four clauses suffice. For example, the clause for 3
requires one of the high six bits to be 1 or one of the low two
bits to be 0.

In general, with $k$ steps per transition and at most $b$ clauses
per invariant, their intersection proves safety up to and including
width $kb+1$. At the next width 3 survives. In contrast, one
auxiliary bit recording coprimality to three makes one clause enough
at every width. [Chapter 66](../lean/book/Chapter66.html) proves the
threshold. The [report](../research_report/regular_invariants.md)
also gives the smallest automata for the resulting approximation.

## Checking a supplied answer costs more

Suppose we already have a proposed answer and read its low bits
together with the input. At three shortcut steps the verifier
can be forced to remember the first two output bits even when
it knows exactly which two steps it just performed. Both the
carry and the proposed answer matter. After the third step
only their **difference** matters.

| Task | Three steps | Eight steps | Exponential base |
|---|---:|---:|---:|
| Write the answer to $T^k$ | 47 | 9,995 | 3 |
| Check aligned words for $T^k$ | 90 | 24,342 | 3.90517… |
| Write the answer to $C^k$ | 17 | 158 | 1.73205… |
| Check aligned words for $C^k$ | 30 | 1,028 | 2.33177… |

For the machine writing the answer the dominant cost is
multiplication **after** the clock expires. In the checker the
dominant cost moves **before** expiry. If we pick a state uniformly
from a large checker, about 60.9% of the steps of the shortcut
already accounted for are rises. This prediction comes from counting
the [different heights](fixed_falls.md) that the machine needs to
remember. It does not describe a random orbit.

[Chapter 67](../lean/book/Chapter67.html) proves the classification
for the shortcut. The [report](../research_report/paired_transducers.md)
also explains the ordinary clock and derives the rates.

## How much hardware do the states need?

A machine with $3^h$ possible carries can keep one carry in
about $1.585h$ bits. This alone tells us little about the logic
for the next clock cycle. We need a Boolean circuit with sharing.

Write the carry in groups of ternary digits. A group storing $a$
in $j$ trits takes in one bit $b$. It divides $a+3^jb$ by two,
keeps the quotient and passes the remainder to the next group.
Since $3^j$ is odd, this remainder is the XOR of $b$ and the low
bit of $a$. All the incoming bits can be computed together.
A rise appends the trit 2 at the right end.

This gives **linear size in the power $k$**. The
[generator](../research_directions/binary-transducers-2026-12-16/hardware/README.md)
writes a Boolean circuit or Verilog for either clock. For 1,024
shortcut steps it needs 1,708 register bits and 52,471 shared
two-input AND gates. Input length is unrestricted.

[Chapter 68](../lean/book/Chapter68.html) explains why a fixed
code for each state requires linearly many gates, even with free
fan-out. The proof cannot follow just from counting the states.
A shift register alone can have an exponential number of states.
The [report](../research_report/sequential_circuits.md) distinguishes
the gate proof, arithmetic proof and circuit tests.

## Choose the observation first

Suppose we are already in the multiplication component of size
27. To know whether the **final carry** will be at least 9 after
any continuation, keep just the leading ternary digit. The
three-state component acts on that digit exactly. If the question
is whether the carry is divisible by 3, all 27 states are needed.

Here is how to decide in advance. Mark each place $a$ where the
answer changes between carries $a-1$ and $a$. If a mark is
divisible by exactly $j$ factors of three, mark every cut with
that same number of factors. Merge each interval between marks.
This gives precisely the distinctions required, for any observation.
For instance the single threshold 9 marks cuts 9 and 18. A threshold
of 1 forces all 18 cuts prime to three.

[Chapter 69](../lean/book/Chapter69.html) proves this rule. The
[report](../research_report/carry_abstractions.md) explains how it
specializes the refinement method of
[Bouajjani, Habermehl and Vojnar](https://doi.org/10.1007/978-3-540-27813-9_29),
and how to generate a shortest word witnessing a false merger.

## A single bit about the actual orbit

For any $X\ge2^k$ the low $k$ input bits suffice to answer
**is $T^k(X)$ below $X$?** Count the odd steps $h$ and compare
$3^h$ to $2^k$. The smaller multiplier wins even after accounting
for all the added ones. The proof uses the project's separation of
powers. It works after earlier drops, too. At $k=4$ compare
25 and 26. After two bits both have one rise. Their carries are
1 and 2. The same remaining two bits give $T^4(25)=44$ and
$T^4(26)=5$. So simply counting the rises so far cannot be enough.

For any threshold $B$ on the total rises, stop as soon as the
answer is forced. Otherwise, with $r$ steps left, retain the rise
count and **only the low $r$ bits of the carry**. Two prefixes
at this depth have the same remaining test exactly when these
descriptions match. Unlike the final carry problem, we now
discard high binary digits. The deadline is what makes that safe.

[Chapter 70](../lean/book/Chapter70.html) proves the exact test,
the [report](../research_report/height_automata.md) counts its
states and the [hardware example](../research_directions/binary-transducers-2026-12-16/hardware/README.md#a-circuit-returning-one-bit)
implements the decision. This tests a fixed deadline on one
input. It cannot justify extrapolating a convergence check.

## Squaring and two different meanings of size

[Chapter 71](../lean/book/Chapter71.html) starts from
$T^{2k}(x)=T^k(T^k(x))$. Thirteen steps need only the list
$1,2,3,6,12,13$. The same module definition can appear twice
in one join. Its two calls see different values, so a small list
need not mean a small flattened circuit.

* **One bit at a time.** No upper bound on input length is needed.
  Compose two powers by adding their clocks and rise counts and
  concatenating their ternary carries. We can also keep the copies
  separate and place registers between them. More registers can
  shorten a hardware cycle at the cost of a longer wait for the
  first digit.
* **All bits at once.** Choose input width $n$ independently of
  the power $k$. Split the $k$ low bits in half. The first half
  tells us how to transform the next half before the second call.
  The high part of a long input needs just one more multiply and
  add. At $n=k$ this gives size $O(k^{\log_2 3})$ using Karatsuba,
  or $O(k\log^2(k+1))$ with the theoretical multiplier of
  [Harvey and van der Hoeven](https://doi.org/10.4007/annals.2021.193.2.4).
  Asking just whether the endpoint is below the start still
  needs all $k$ low input bits in the worst case for $X\ge2^k$.

The [report](../research_report/squaring_circuits.md) distinguishes
description length, gates, cycle depth and latency. For an induction
proof we need a further distinction. Evaluating one integer cheaply
and deciding a property of **every** integer in a class are different
tasks.

## Can the small description prove descent on a whole class?

Consider $x+2^b q u$ with $q$ odd. A common drop deadline on the
tail exists exactly when some prefix through the first $b$ bits
contracts at $x$. That same time works for **all** $u>0$.
At $u=0$ check $x$ itself. When the test fails we can force as
many extra rises as we like by choosing the high part. This
extends the [three-way classification](../lean/book/Chapter49.html)
to arbitrary odd strides and bounds the gaps between witnesses.

Keep each word of low bits with no contraction yet. An **escaping
orbit exists iff some positive integer's digits, followed by
zeros forever, stay in this set at every length**. The difficult
direction uses the earlier result that the multiplier of an
escaping orbit tends to infinity. Some suffix must avoid every
contraction, or we could concatenate contractions indefinitely.

Equivalently, to rule out escape, for every $x>0$ find one $n$
with $x<2^n$ for which $2^n+x$ drops below its own start by
step $n$. This leaves cycles as a separate problem.

[Chapter 72](../lean/book/Chapter72.html) proves that replacing
the surviving words by **any single regular superset** cannot
do this job. After enough low ones the approximation accepts
every continuation. It even keeps every prefix of arbitrarily
large numbers known to reach 1. See the
[proof and examples](../research_report/regular_escape.md).
This is a reason to study families of summaries with growing
memory, with a proof of what each one preserves.

## One counter or a whole stack?

Let a **separator** keep every surviving prefix and reject at
least one prefix of each positive integer continued with zeros.
A context-free separator exists **if and only if** there is a
constant $C$ such that every positive $x$ has a coefficient
contraction by $C$ times its bit length.

Here is why. In a grammar emitting one bit per step, a prefix of
$n$ bits leaves at most a constant times $n$ symbols waiting on
the stack. If the remaining string of zeros is long enough, one
symbol must emit many zeros. A repeated symbol in its derivation
lets us insert a whole extra block of zeros. We can take the
same increment $D$ for every word. If the padded digits of $x$
survived long enough, the separator would accept $D$ consecutive
lengths to which this argument applies. It would have to accept
every later length as well.

Conversely, under such a bound it is enough to remember the
position $n$ of the most recent 1, accepting a nonempty word of
length $d$ exactly when $d<Cn$. The empty word is kept separately.
One counter suffices if we guess the last 1. In a bounded-width
circuit we can simply store the two positions. With either
representation the hard question is **coverage**. Proving that
this short test contains the surviving words proves the requested
time bound itself.

See [Chapter 73](../lean/book/Chapter73.html) and the
[report](../research_report/grammar_escape.md) for the Lean
theorems, the two-symbol grammar and the use of
[Greibach's normal form](https://doi.org/10.1145/321250.321254).

## Why the same test on a smaller number controls the peak

For a $k$-bit band we want to know when to stop looking for new
records of $M(k,t)$. Let $L>k$ be a proposed deadline. Two
finite checks suffice.

1. Every $k$-bit start has a coefficient contraction by $L$.
2. Every $0\le r<L/3$ has one by $J$ with $J<k$ and
   $L+J\le3\cdot2^{k-J}$.

When both succeed, **every record occurs before step $L$**.
Why does a much smaller test appear? At the first contraction
the output is less than the start plus $L/3$. A winner must
still be above the entire starting band. So it now looks like
$2^k+r$ with $3r<L$. The second test forces this value back below
$2^k$. While waiting it cannot beat the earlier peak $3^k-1$.
The extra $J$ steps do not extend the peak deadline.

Apply this observation recursively under the hypothetical
coefficient bound $Cn$ on $n$-bit starts. For $C\ge2$ the
all-time peak on $k$ bits would already be present by $Ck-1$
when $k\ge16C^2$. No estimate on logarithms is used. This
would make the peak polynomial in the starting size.

For time to **repetition** we get $O(k^{16})$ if we additionally
use the two-logarithm estimate `RhinTwo`. This leaves a fixed
finite set to check for convergence. See [Chapter 74](../lean/book/Chapter74.html)
and the [proof and dependencies](../research_report/recursive_peaks.md).
The coefficient bound itself remains open.

## What a count remembers

Take 7 and 11 as four-bit prefixes, read low bit first.
After four steps each has had three rises. Their values are
13 and 20. Appending the bit 1 adds 27 at that point. To avoid
a coefficient contraction we need the fifth step to be odd.
Thus 7 needs a 0 and 11 needs a 1. Both have exactly one
successful continuation, but they are different continuations.

[Chapter 75](../lean/book/Chapter75.html) proves that for a
complete block of $2^r$ continuations the count ignores the
carry. A stronger fact is that the count alone determines the
answer on every future **parity word**. Each next parity can
be processed knowing just the count and the remaining horizon.
For a stream of ordinary input digits the circuit still needs
to find those parities.

Why is the count so informative? A prefix multiplier $Q$ faces
comparisons with $2^i/3^m$ when the next $i$ steps have $m$
rises. A larger $Q$ can only help on a common parity word.
Equal counts therefore force identical answers word by word.
Across all surviving prefixes there are exactly
$1+\sum_{i=1}^r\lceil i\log_3 2\rceil$ different counts.
For 64 more bits this means 1,345 labels. Eleven bits identify
a label in a table. Writing the count itself can take 65 bits.

See the [proof](../research_report/continuation_counts.md)
and [exact table generator](../research_directions/binary-transducers-2026-12-16/stairs.py).
The count doesn't tell us that a particular infinite path drops.

## What an ordinary binary stream must remember

Ask whether $T^i(X)\ge X$ for every $1\le i\le k$ and assume
$X\ge2^k$. One drop followed by a recovery still counts as a
drop. For a prefix of $d$ low bits with value $x$, let $h$
count its rises and $c=T^d(x)$. Set
$$
    H=\lfloor k\log_3 2\rfloor,\qquad
    s=\lfloor H\log_2 3\rfloor+1.
$$
Then $s=k$ or $k-1$. After $s$ steps a surviving orbit has
at least $H+1$ rises, enough to survive to the deadline.
At six steps we can stop after five. At 64 steps we need
all 64 bits.

Once there has been a coefficient contraction we can reject
forever. Once a surviving prefix has $H+1$ rises we can accept.
In every other case **the rise count and exactly the low
$s-d$ bits of the carry** distinguish all the different
tests on higher digits. Equal states have identical answers.
Different states can be distinguished by a common suffix.

| At 64 steps | Meaning |
|---|---|
| 23 bits | Lean lower bound on binary streaming storage, even with a free clock |
| 29 bits | Exact minimum from two state enumerations with a free clock and unrestricted logic |
| 47 bits | Implemented stream with a buffer for the first half and 45,619 AND gates |
| 100 bits | Implemented stream with two arithmetic registers and 1,822 AND gates |
| 0 internal bits | All 64 input wires at once and 54,181 AND gates |

The two streaming designs include the clock and accept one
digit per tick. The one with more storage also has a shorter
path of gates between ticks. These are circuits for a single
Boolean output. The transducer at the start of this guide
produces the full integer for an input of **arbitrary** length.

The cheapest version depends on what is supplied. With the
**parities** as inputs, add 17 on a rise and subtract 29 on
a fall, starting at zero. Reject on the first nonpositive score
after a step. For 64 steps, no smaller difference between the
two integer increments works with that convention. This circuit
uses 20 register bits and 159 gates. It assumes the parities have
already been computed.

[Chapter 76](../lean/book/Chapter76.html) proves the state and
counter theorems. The [report](../research_report/survival_machines.md)
gives the counts and circuit comparisons. This still leaves the
[escape question](../research_report/regular_escape.md) of how a
fixed starting integer behaves under arbitrarily many zero
extensions.

## Exchange time and rank

For $X\ge2^k$ we can use the counter for the full $k$ steps
to order **all** the heights. If two scores coincide, put the
earlier height first. At time $i$ the start is still at least
$2^{k-i}$, so the comparison theorem applies to any segment
from $i$ to a later time. No two actual heights tie.

Take all starts from 32 through 63. Rank zero is the largest
height among the six at times zero through five. There are
seven starts with rank 3 at time 2, and seven with rank 2 at
time 3. One pair is

| Start | Time 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| 54 | 54 | 27 | **41** | 62 | 31 | 47 |
| 57 | 57 | 86 | 43 | **65** | 98 | 49 |

This works for every time and rank on every complete block.
It still works after selecting a fixed total rise count.
We can exchange the two marked points by changing only the low
bits. In particular, counting the heights above the starting
point has the same distribution as asking when the peak occurs.

The trick is to read the steps on each side **towards** the
mark. Sort the letters on each side according to whether
the segment from that letter to the mark has multiplier
above or below one. Keep the order in the two resulting
lists. Their combined sign tells us which list supplied the
first letter, so this can be undone. Exchange the positive
lists of the two halves and undo the sort. The time of the
new mark is the old rank.

This use of [Feller's construction](https://arxiv.org/abs/2007.13991)
fits [Sparre Andersen's identity](https://doi.org/10.7146/math.scand.a-10407)
and the symmetric conditioning in
[Brandt's generalization](https://doi.org/10.7146/math.scand.a-10640).
[Chapter 77](../lean/book/Chapter77.html) proves the result
for exact Collatz heights. The [report](../research_report/time_rank.md)
gives the full table formula and relates it to the earlier
increase in the count of successful continuations.

## Working backwards from 1

Allow every binary representation, including any number of
leading zeros. Which words have reached 1 after **exactly**
$n$ steps? Which have reached it **by** $n$ steps? The shortcut
runs $1\to2\to1$, so the first collection $E_n$ alternates.
The second collection $B_n$ grows. In fact $B_{n+1}$ is the
disjoint union of $E_n$ and $E_{n+1}$. The union over all
deadlines consists of every binary word containing a 1
exactly if the conjecture holds.

Both searches use the same small operation. Start with
$E_0=\{1\}$ or $B_1=\{1,2\}$. In the next graph the low
bit 0 sends us to the **entire previous graph**. The low bit
1 sends us to a copy reading $3q+2$ in that graph, where
$q$ is the unread integer. This needs only three possible carries.
Share nodes whenever the two children agree. Empty continuations
and zero padding give the same answer.

At time 64, the [program](../research_directions/binary-transducers-2026-12-16/backward.py)
finds 266,121,949 integers in the cumulative language, with
861,962 states. Yet the first missing positive integer remains
27 from step 16 through step 69. Then it jumps to 54 and 73.
Those gaps and the update rules are proved in
[Chapter 78](../lean/book/Chapter78.html). The [full table](../research_report/backward_languages.md)
is computational. [Stérin](https://arxiv.org/abs/1907.00775)
uses the related clock which charges only for the odd steps.

## Why not just compress every backwards level?

Take $n$ steps and split a padded input into $d$ low bits
of value $x$ and an unread integer $q$. After $d$ steps
the answer has to be looked up at $3^h q+c$, where $h$
counts the odd steps. For $d\ge4h$, every $c$ prime to
three below $3^h$ is possible. The earlier inverse bound
is exactly what makes the binary and ternary questions match.

There is a cost to telling these questions apart. A positive
multiple of $2^s$ has a neighborhood of radius $3^r$ with no
**other** possible visit to 1 by time $s+r$, provided $s\ge4r$
and $r>0$. Take all $a$ prime to three reaching 1 at time
$r$ and use the quotient and remainder of $2^s a$ modulo $3^r$.
Each matching pair gives a solution. Every mismatch lands in
the excluded neighborhood of a multiple.

Thus even a nondeterministic machine, reading from either
end, needs at least $2^k$ states for $n\ge36k$, for being
at 1 at time $n$ or for having visited 1 by then. This holds
regardless of whether the conjecture is true. The size at
a finite deadline and the size of the limiting language are
different issues. See [Chapter 79](../lean/book/Chapter79.html)
and the [rates obtained from pruned inverse trees](../research_report/backward_states.md).

## Can the limiting question have a finite machine?

[Chapter 80](../lean/book/Chapter80.html) gives a striking
equivalence. The padded binary language of the integers that
ever reach 1 is regular **if and only if** they are all the
positive integers. If finite, its minimal machine has two
states. It just remembers whether a 1 has appeared.

The crucial change from a deadline is that the membership bit
$S(x)$ now agrees with $S(Tx)$. All the questions $S(c+3^h q)$
on unit classes appear after reading binary prefixes. Hence a
finite binary machine also gives a finite **ternary** kernel
for $g(q)=S(3q+1)$. By
[Cobham's theorem](https://doi.org/10.1007/BF01746527), $g$
is eventually periodic. The two identities
$g(4x+1)=g(x)$ and $g(6x+1)=g(2x)$ then force it to be
constant. This works for any invariant yes/no question on
positive numbers.

The [proof and literature comparison](../research_report/regular_limit.md)
explain the connection to [Bell and Lagarias](https://arxiv.org/abs/1408.6884)
on rational generating functions. Lean proves the needed two-base
theorem (`TwoBases.cobham`), rigidity (`TwoBases.rigidity`)
and the equivalence (`Basin.least`).

**Open question.** Can we bound the number of distinct questions
about *eventual* acceptance after reading low bits? The number
about arrival by a finite deadline grows exponentially.

## Which limit should we measure?

[Chapter 81](../lean/book/Chapter81.html) fixes $d$ low bits,
puts one row per low value and one column per high part below
$2^k$, and asks whether each start reaches 1 by step $n$.

* Let $n$ grow first on each finite table. If Collatz holds, all
  positive cells eventually say yes. There are two different
  rows for $d\ge1$. If Collatz fails, at least $d+1$ rows can
  be distinguished permanently using finitely many high parts.
* Let $k$ grow first. At all sufficiently late deadlines,
  the rows distinguish exactly the pairs of rise count and
  height after $d$ steps. Even guessing the state at the cut
  needs one choice per pair. For $d=4$ there are 12.

The [criterion and experiment](../research_report/fixed_cut.md)
give a way to phrase the first question without infinite rows.
Fix even one $d\ge2$. Collatz holds iff arbitrarily large
$k,n$ together give at most $d$ distinct rows. The kernel
checks this criterion (`Basin.thin_tables`), the second
order of limits (`Basin.full_cut`) and an example of two
rows that merge and separate again (`Basin.meet_once`).

## The two separate limits at exact dates

[Chapter 82](../lean/book/Chapter82.html) proves that reaching
1 at an **even** date is a nonregular language. So is reaching
it at an **odd** date. This is unconditional. They form a
disjoint partition of the convergent starts. If every positive
start converges, their union has a two-state machine.

The main theorem applies to any question unchanged after a
fixed number $m>0$ of steps. If the question is regular it must
be constant on the positive integers (`Basin.Stride.rigid`).
The two phases are unchanged after two steps, yet 1 and 2 have
different phases.

The [proof and table](../research_report/arrival_phase.md)
also classify arbitrary observation dates. Sampling at powers
of two gives a nonregular language. Sampling at squares detects
all convergent starts because both parities recur arbitrarily
late. Lean checks this classification (`Basin.scheduled`).

## Prescribing the first visit itself

[Chapter 83](../lean/book/Chapter83.html) asks whether the
**first** arrival at 1 falls on a permitted date. For any set
of dates $A$, the resulting binary language is regular exactly
when $A$ is finite or when $A$ is cofinite and Collatz holds
(`Basin.first_dates`). In particular sampling at squares
gives the whole basin, but requiring first arrival at a square
date gives a nonregular language (`Basin.square_dates`).

On powers of two a finite reader would force an ultimately
periodic pattern of dates. We prove that the pattern would
actually have to become constant. The [argument](../research_report/first_dates.md)
uses a stronger form of rigidity, allowing a finite set of
exceptions to the block invariance (`Basin.TailStep.units`).

## Representing the starts still needing work

[Chapter 84](../lean/book/Chapter84.html) uses ordered binary
decision diagrams with one shared test for each distinct future
question that needs the current bit. Switching the answer from
known to unknown preserves all the internal nodes (`Obdd.complement`).
For ordinary bits read low first, the [minimal machine](../research_report/survival_machines.md)
already needs every next test at each undecided prefix (`Obdd.actual`).
Through step 64 this gives 2,411,472,684 nodes by enumeration.
Even the single layer at bit 31 has a verified lower bound of
5,687,369 (`Obdd.layer64`).

Instead change the evidence. Take all heights reached in a few
steps from a known lower interval. Advance the new band as a
set, dropping known heights and merging identical ones. Lean
proves the equivalence at every step (`Obdd.frontier_iff`).
The [experiment and order comparisons](../research_report/decision_diagrams.md)
show why fewer remaining starts need not imply smaller diagrams.
The dramatic saving at 64 steps comes from changing coordinates.

## A small diagram for a very large set

On a full $k$-bit block use the $k$ orbit parities, in time
order. This bijection changes the variables themselves.
[Chapter 85](../lean/book/Chapter85.html) counts exactly 501
tests for coefficient survival through 64 steps (`Obdd.parity64`).
A generalization includes the [shorter rival test](inverse_sieve.md)
with at most $j$ odd steps. After $h$ rises we can reconstruct
the current height modulo $3^{\min(j,h)}$ without knowing the
start (`Obdd.move_correct`). Thus at layer $d$ we need at most
$(d+1)3^j$ slots. Lean proves the reduction from convergence
to checking accepted addresses (`Obdd.check_words`).

At $j=12$ a [pair of implementations](../research_report/parity_diagrams.md)
gives 15,107,022,683,661,712 accepted starts below $2^{64}$.
The diagram uses 385,190 internal nodes. A remaining task
is to check these paths without listing all those starts.
Every winning word survives even unrestricted comparison
of this kind (`Obdd.live_word`).

## How many paths can a meeting test leave?

Suppose we compare the height of $x$ at step $i$ against
every smaller start. A visitor may catch up either by step
$i$ or with at most as many odd inputs as our path, even
if it takes longer. Also reject repeats. The survivors
(`Obdd.Solo`) have distinct heights at every common date.
One comparison at the last date actually tests all earlier
dates, since a rival can follow the same remaining path.

[Chapter 86](../lean/book/Chapter86.html) and the
[proof](../research_report/isolated_starts.md) show that
on $[2^n,2^{n+1})$ even $n+o(n)$ steps leave
$2^{(0.949955527\ldots+o(1))n}$ such starts. This is the
same exponent as simply testing for a drop. Lean with
Mathlib checks the limit (`Survival.binary_rate`).
Even restricting to any fixed odd modulus and residue
leaves this exponent.

Why? Take parity prefixes that win the multiplier comparison
**whatever the next $m$ parities are**. Above the critical
bias late losses have exponentially small probability. A
single losing extension would already use up a fraction
at least $(1-p)^m$ of the prefix's probability. For a
sufficiently small positive $m/n$ this leaves many prefixes.
Taking $m$ hypothetical falls shows that the actual height
at step $n$ is already at least $2^m x$.

This limits explicit enumeration and merging equal heights.
A diagram may still do much better. Also, a visitor who
comes later with more odd inputs is outside the theorem.

## What happens after the available bits run out?

Suppose the input has $k=40$ bits. At $t=41$ no new first
drop is possible. A graph on the first 40 parities takes
204 nodes. Requiring the next parity as input and checking
it against the starting range takes 737,082 in the experiment.

[Chapter 87](../lean/book/Chapter87.html) handles either
choice. Test $t$ parities with a counter and require the
address below $2^k$ (`Obdd.windowTest`). We can then hide
the final variables (`Obdd.hideLast`). Exactly one completion
of a prefix has a legal address. The test on $k$ variables
therefore addresses the actual bounded search.

For each rise count at a given step, a prefix accepts a
moving **interval** of suffixes, ordered by the part they
contribute to the address. Each suffix can switch in and
out only once around the circle. For $A$ prefixes and $S$
viable suffixes we need at most $\min(A,2S)$ different
nonempty rows. Since $AS$ counts the passing paths through
this state, the [whole diagram](../research_report/window_diagrams.md)
has size polynomial in $t$ times the square root of the
number of passing words before the cutoff. Lean verifies
the row bound (`Obdd.projected_square`). The construction
stores intervals whenever a recursive call returns a node,
allowing later offsets to reuse it.

## Chapter 88 · A program for an arithmetic progression

[Book](../lean/book/Chapter88.html) ·
[Argument with the inverse estimates](../research_report/credit_programs.md)

If a smaller positive start reaches our height, convergence
transfers. Fix a date $d$ and let the smaller start take up
to $d+c$ steps. This is the existence question in
[Weaver 207](https://rstation.ai/problems/collatz/papers/207/v1).
The answer includes any earlier meeting with at most $c$
extra steps since the two paths can continue together.

Write $r=\lfloor(c+1)\log_3 2\rfloor$ and $P=2^d3^r$.
For each $0\le x<P$ query the inverse tree at $T^d(x)$
with `Credit.emit d c r x`. The output has two cases.

* No pair. None of $X=x+Pu$, $u\ge1$, have a smaller
  visitor meeting the deadline.
* A pair $(s,v)$. Let $h$ count rises in our $d$ steps
  and $a$ in the rival's $s$ steps at the base. On every
  such lift the smaller source is $v+2^s3^{h+r-a}u$.
  Check it once using `Credit.Ticket`.

The base itself can be queried via `Credit.test`. That
distinction matters whenever a class is represented by
a small number. A program can accelerate a proof by
reusing work on arbitrarily large starts. Finding all
the winning classes separately could still be expensive.

A useful test case is $X=1275+1296u$. No smaller start
can ever reach this multiple of three. At the fourth
height the answer changes when $c$ goes from five to six.
In ten steps $1007+1024u$ reaches that height. Allowances
of three, four and five always agree once $X\ge27\cdot2^d$.
The proof uses the same inverse search for reachability,
the meeting question and the construction of a formula.
Core Lean checks positive certificates. The Mathlib file
[StreamCreditExact](../lean-mathlib/CollatzAnalysis/StreamCreditExact.lean)
also justifies failure on a whole class.

## Chapter 89 · What a whole table can tell us

[Book](../lean/book/Chapter89.html) ·
[Mass, counting and literature comparison](../research_report/credit_density.md)

For the date $d$, let rivals use $R$ more rises.
Test one whole period of $2^d3^R$ starts. A replacement
that beats an ordinary winner must take both more steps
and more rises. Give it $i$ more steps and $j$ more rises.
For fixed $i,j$ the replacement determines the original
start. It lives in a table of size $2^{d+i}3^{R-j}$
and satisfies $2^i\le3^j$. This is the counting step
worth remembering (`Credit.link` and `Extra.ledger`).

In an experiment that chooses each chronological parity
with probability $2/3$ of a rise, then chooses the extra
ternary digits uniformly, at least $3/200$ of the mass
passing the ordinary test survives **any finite allowance**.
Only a geometrically small part of the original mass can
be lost by refining much further. Lean proves uniform
bounds on both quantities. These are weighted statements.
For ordinary counts the [companion proof](../lean-mathlib/CollatzAnalysis/StreamCountTail.lean)
controls absolute error on the scale $3^R2^{\eta d}$ with
$\eta=H_2(\log_3 2)$. Exponents for full periods already
follow from the sharper unweighted order in
[Weaver 178](https://rstation.ai/problems/collatz/papers/178/v1).
The Lean proof uses the finite replacement argument.

A count of surviving starts is different from a statement
about the cost of a symbolic algorithm. One instruction
can handle a large number of starts. Conversely a small
error in mass cannot justify discarding a single untested
case in an exhaustive check.

## Chapter 90 · The same tree answers two questions

[Book](../lean/book/Chapter90.html) ·
[Proofs and example](../research_report/record_tree.md) ·
[Where the chapters fit together](../research_report/binary_review.md)

At $y=71$ we have $T^2(31)=T^5(27)=71$.
Read the trits of 71 from the low end. The winning path
at depth two comes from $31$. The next winning path is
at depth four and comes from $27$. We have learned both
that three extra steps suffice to beat the first visit,
and that the ratio of the best earlier multiplier to the
new one is $2^3/3^2=8/9$. The latter was just what we
needed in Chapter 21 for first appearances.

An occupied node stores a date and the source for the
least target with this ternary address. For the other
targets add the multiple of a power of two given by
`Credit.lookup`. At consecutive occupied nodes the extra
time $i$ and extra rises $j$ satisfy
$2\cdot3^{j-1}\le2^i<3^j$. The first possible extra times
are $1,3,6,9,11,14,17,19$. The generator `Credit.slot`
uses only comparisons of integers. Every nonempty ordinary
winner is responsible for exactly one first removal
(`Extra.edge_count`). This lets the program answer many
questions in one pass through the winners.

## Where to look next

**Open question.** How many starts remain when both the
observation date and the allowed time for the rival are
just past the bit length? The full period bound in Chapter
89 is insensitive to where survivors are located within
that period. Start with its biased mass and try the
late-meeting argument of Chapter 19 on both sides of the
cut in Chapter 86. Chapter 90 restricts the possible gaps.

For a symbolic implementation, use ordinary counters for
rise counts and affine formulas for the possible endpoints.
Test an inverse query by fixing the endpoint, and a meeting
by equating endpoints. Retain the winning tree only for
questions it preserves. The useful standard for adding an
operation is a proof that it eliminates a whole class,
shares work across queries or gives a certified error.

For the separate question about maxima, study which
near ties in the old multiplier occur on these edges.
Compare with actual peak times on the same starting band.
For interval verification, the challenge is to generate
few **tasks**, even when there are many surviving inputs.
[The closing assessment](../research_report/binary_review.md)
gives concrete tests for each suggestion.
