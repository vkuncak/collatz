# Counting a whole block versus deciding one continuation

[Chapter 75](../lean/book/Chapter75.html) · [Guide](../guide/binary_transducers.md) ·
[Code](../research_directions/binary-transducers-2026-12-16/stairs.py) ·
[Core receipt](../lean/stream_counts_verification.txt) ·
[Mathlib receipt](../lean-mathlib/stream_counts_verification.txt)

After consuming $d$ low bits of value $v$, let $h$ count the odd
steps and let $c=T^d(v)$. Fix $r$ more bits whose value $u$
is still unknown. We call the prefix **surviving** if every
coefficient through $d$ is at least one. [Chapter 70](height_automata.md)
asked about the endpoint alone. Here the test must pass at
**every** step.

For instance take $d=4$ and $r=1$. Both 7 and 11 survive with
three rises. Their carries are 13 and 20. Since the fifth step
must be a rise, 7 needs $u=0$ and 11 needs $u=1$. The number of
successful choices is equal, but the successful bits differ.

## An exact count without the carry

**Theorem 1.** Suppose the first $d$ bits survived. The number of
$0\le u<2^r$ for which $v+2^d u$ survives through $d+r$
is $N(r,d,h)$ defined as follows.

* At $3^h<2^d$ set $N=0$.
* Otherwise set $N(0,d,h)=1$ and use
$$
 N(r+1,d,h)=N(r,d+1,h)+N(r,d+1,h+1).
$$

This holds even with the state at the cut $3^h u+c$ replaced
by $a u+c$ for **any odd $a$** and any $c\ge0$. We continue to
use the prescribed initial multiplier $3^h/2^d$. In particular
the result holds on every complete block of high parts in a
progression of odd stride. Pair the even and odd choices of $u$.
One gives each parity. The two maps on the remaining input have
odd multipliers $a$ and $3a$, so the count follows by induction.
See [StreamSurvival](../lean/Collatz/StreamSurvival.lean) and
[StreamMass](../lean/Collatz/StreamMass.lean).

The recurrence is a backward version of the classical active-word
count of [Terras](https://doi.org/10.4064/aa-30-3-241-252).
[Chapter 4](../lean/book/results.html#r-record-count) computes the
forward counts and [Chapter 50](../lean/book/Chapter50.html)
studies partial blocks, where the positions of the words matter.
The result above does not allow dropping the high-part restriction
in a partially covered block.

## What a single count remembers

**Theorem 2.** Consider two surviving prefixes, possibly of
different lengths. At the same horizon $r$ the following are
equivalent.

1. Their values of $N$ agree.
2. Their multipliers $Q=3^h/2^d$ meet exactly the same thresholds
   $2^i/3^m$ for $0\le m\le i\le r$.
3. They agree on survival for every common continuation specified
   by its **orbit parities**.

This implies equality of all shorter counts. It also determines
both next counts, indexed by the next parity. In particular
we recover the entire distribution of the first failure through
$r$ on the uniform high block. The number failing first at
$i$ is $(2N(i-1,d,h)-N(i,d,h))2^{r-i}$ for $1\le i\le r$.

**Proof.** The larger $Q$ accepts at least everything the smaller
one does on common parity words. Every parity word occurs once
in the complete block. Equality of counts forces equality
pointwise. If a threshold $2^i/3^m$ separates the two, take $m$
rises then $i-m$ falls, and finish with rises up to length $r$.
The least relative multiplier occurs at the start or after those
$i$ steps, which distinguishes the two. Conversely every check
made by a word is one of these comparisons.

[StreamProfile](../lean/Collatz/StreamProfile.lean) proves
recovery by applying monotonicity separately to the two children.
[StreamParityState](../lean/Collatz/StreamParityState.lean)
proves equivalence on arbitrary continuations described by the
same integer realizing their parities. The
[address theorem](../lean/Collatz/WordAddress.lean) justifies
using such integers to name the parity words.

At a fixed $d$ the exact state for counts is especially simple.
Merge all $h$ with $3^h\ge2^{d+r}$ into a single state of
count $2^r$. Keep each other surviving $h$ separately.
Indeed the first failed comparison with only falls distinguishes
those remaining values of $h$, since $3>2$. All feasible pairs
$(d,h)$ occur, by putting the rises first and using a parity
address. [StreamLevel](../lean/Collatz/StreamLevel.lean)
checks both facts.

## Exact size allowing arbitrary earlier lengths

**Theorem 3.** With $r$ fixed, the number of distinct counts
on all surviving prefixes of all lengths is
$$
        K_r=1+\sum_{i=1}^r\lceil i\log_3 2\rceil
            =\tfrac12(\log_3 2)r^2+O(r).
$$
There is one more state for already failed prefixes. Thus
$K_r$ is also the exact number of distinct residual tests on
parity words after surviving prefixes when the earlier length
is unrestricted. A family with one specified total length
usually uses only part of this table.

The thresholds greater than 1 are all distinct by unique
factorization. At each $i$ these have $m<i\log_3 2$ and
$m\ge0$, giving the ceiling. Include 1 as the default. The
greatest threshold reached captures exactly the comparisons
in Theorem 2.

Every interval between consecutive thresholds and the last
unbounded interval contains a realizable $Q$. In logarithms
we need $h\log(3/2)-f\log 2$ with nonnegative integers $h,f$.
By irrationality and the pigeonhole principle two multiples of
$\log(3/2)$ have distinct arbitrarily close remainders modulo
$\log 2$. Taking the later minus the earlier gives a tiny signed
step of the required form. If negative, start at $\log(3/2)$
and take as many of these steps as possible while staying
positive. There is no tie at zero. Multiples of a tiny positive
step meet any prescribed positive interval. Take all $h$
rises before all $f$ falls.

[StreamScores](../lean-mathlib/CollatzAnalysis/StreamScores.lean)
proves separation and density, [StreamCuts](../lean-mathlib/CollatzAnalysis/StreamCuts.lean)
proves the threshold classification, and
[StreamCounts](../lean-mathlib/CollatzAnalysis/StreamCounts.lean)
proves the exact formula for ordinary low prefixes. There is
no assumption on orbits or analytic estimates.

| Unread bits $r$ | Distinct positive counts | Bits to select one | Count from the empty prefix |
|---:|---:|---:|---:|
| 4 | 9 | 4 | 3 |
| 8 | 28 | 5 | 19 |
| 16 | 95 | 7 | 2,114 |
| 32 | 350 | 9 | 41,347,483 |
| 64 | 1,345 | 11 | 27,542,195,013,871,668 |
| 1,024 | 331,625 | 19 | omitted |

These are labels for a **given horizon**. Writing the full
answer may take $r+1$ bits. Generating the next parity from
ordinary input bits can itself require substantial storage.

## Computing the whole table by splitting at the minimum

**Counting formula.** Let $P_s$ count words with
every nonempty prefix multiplier above one. Let $D_{i,m}$ count
words of length $i$ with $m$ rises and every nonempty prefix
multiplier below one. Both arrays start with one empty word and
obey Pascal's rule with entries on the wrong side set to zero.

At threshold 1 the count is $P_r$. The increase when $Q$
reaches $2^i/3^m>1$ is exactly
$$
                    D_{i,m}P_{r-i}.
$$
Indeed, split a future word at its unique minimum, including
the empty prefix in finding the minimum. Read the first part
backwards. Its nonempty prefix multipliers are below one.
Every nonempty prefix multiplier of the second part is above
one. The choices are independent and determine the word.
[Chapter 77](../lean/book/Chapter77.html) now verifies this
increase in `OrderWalk.jump` and the connection with the preceding
counts in `OrderWalk.counted`. See the [time and rank report](time_rank.md).

This is the minimum decomposition in the
[earlier report](sections/landing_modify.tex) related to
[Sparre Andersen](https://doi.org/10.7146/math.scand.a-10407),
here keeping the rise count and using the answer as a function
of the incoming multiplier.

The [script](../research_directions/binary-transducers-2026-12-16/stairs.py)
builds every jump from two triangular tables and sorts the
exact fractions. This uses $O(r^2)$ arithmetic entries and
$O(r^2\log(r+1))$ comparisons. The entries themselves can
have order $r$ bits. To transition from a label, take its lower
threshold $q$. Look up $q/2$ or $3q/2$ in the table for one fewer
step, using the rejecting state for values below one.
Theorem 2 justifies using the label. The comparison at the
threshold is inclusive, so the lower endpoint has the same
profile as points immediately to its right.

For $r=3$ the thresholds are $1,4/3,2,8/3,4,8$ and the
counts are $2,3,4,6,7,8$. The value 5 never occurs.
[StreamStairs](../lean/Collatz/StreamStairs.lean) checks an
example for each of the six possible answers and the opposite
fifth-bit example by kernel reduction.
