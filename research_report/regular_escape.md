# What can finite automata prove about escape?

[Chapter 72](../lean/book/Chapter72.html) · [Guide](../guide/binary_transducers.md) ·
[Reproduction](../research_directions/binary-transducers-2026-12-16/README.md) ·
[Core receipt](../lean/stream_coverage_verification.txt) ·
[Mathlib receipt](../lean-mathlib/stream_coverage_verification.txt)

The [cost of computing a power](squaring_circuits.md) is one measure
of a circuit. A different measure asks whether an abstraction of
the calculation still lets us prove something about **every** start
in a class. We examine one such proof strategy and its precise limit.

Let $T$ denote the shortcut. A **drop** from $x$ at time $i$ means
$T^i(x)<x$. A **contraction** means $3^{h_i}<2^i$, with $h_i$
the number of rises before time $i$. A drop implies contraction.
A prefix **survives** if it contains no contraction, even at its end.
A positive orbit **escapes** if it eventually exceeds every bound.
This is equivalent to having no repetition.

## An exact test for progressions

**Theorem 1.** Fix a deadline $K$, start $x\ge0$, $b\ge0$ and
positive odd $q$. In the progression
$$
                      X_u=x+2^b q u
$$
the following are equivalent.

1. All sufficiently large indices $u$ give a drop by $K$.
2. Every $u\ge1$ gives a drop by $K$.
3. Some $i\le\min(K,b)$ contracts at $x$.

For **every** $u\ge0$ include in addition the test of actual
descent from $x$ by $K$. In particular allowing any finite
deadline for the tail adds nothing to testing the first $b$ steps.
If item 3 fails, every block of $2^{\max(0,K-b)}$ consecutive
indices has a member without a drop by $K$.

For $i\le b$ all members have the same first $i$ parities. Their
outputs increase by $2^{b-i}3^{h_i}q$ per unit of $u$. Thus 3
implies 1 by the slopes. For 2 use the exact comparison at
$X_u\ge2^b$ from [Chapter 70](height_automata.md). To prove the
other implication, assume 3 fails. For $K\le b$ there can be no
drop. Otherwise write $r=K-b$ and choose $u$ solving
$$
                  T^b(x)+3^{h_b}q u\equiv -1\pmod{2^r}.
$$
The odd coefficient gives one solution in each block of $2^r$
indices. The next $r$ steps are rises. All the multipliers stay
at least one and a drop is impossible. Increasing the deadline
may change the counterexample.

**Scope.** The core proofs [StreamProgression](../lean/Collatz/StreamProgression.lean)
and [StreamPostpone](../lean/Collatz/StreamPostpone.lean) give
$1\Leftrightarrow3$ and the bounded gaps unconditionally.
[StreamCoverage](../lean-mathlib/CollatzAnalysis/StreamCoverage.lean)
discharges power separation for 2 and for the initial-member rule.
The $q=1$ large-lift alternatives are already in
[Chapter 49](../lean/book/results.html#r-forced-lifts).
This argument extends to arbitrary odd stride, quantifies the
gaps, and removes any lower cutoff for the positive indices.
[Terras](https://doi.org/10.4064/aa-30-3-241-252) introduced the
first coefficient test. Compare [Lagarias, Theorem E](https://doi.org/10.1080/00029890.1985.11971528)
and the project's [review](../research_directions/related-work-dyadic-holomorphic-2026-12-08/LAGARIAS_1985.md)
on the least representative of a parity cylinder. No inference
about its actual descent follows from testing the larger members.

**Consequence [NoLean].** For ultimately periodic sets, the largest
tail one can cover by a uniform drop deadline with period dividing
$2^b q$ uses exactly the residues whose first $b$ steps contract.
Indeed apply the theorem separately to the finitely many classes.
The maximal density is $1-U_b/2^b$, where $U_b$ counts surviving
words of length $b$. Adding odd factors cannot increase it. For
$b=64$ the [surviving count](../lean/Collatz/ShortRange.lean)
is 27,542,195,013,871,668. This concerns **bounded** drop times
on the entire tail, not a test on a finite interval. A proof using
smaller predecessors, mergers or a different return map can ask a
different question.

## A language whose infinite paths detect escape

Write $A$ for the following language. A word of $d$ low-first
binary digits has value $0\le x<2^d$, with zeros allowed at the
high end. Accept iff the word survives. This is well defined
by lifting. The empty word survives and $A$ is prefix closed.
Every surviving word has a surviving one-bit extension since one
can choose the next step to be a rise.

**Theorem 2.** The following statements are equivalent.

* Some positive orbit escapes.
* There is a positive integer $x$ such that **every** prefix
  of its binary digits, continued with zeros forever, belongs to $A$.
* For some positive $x$, no integer $n$ with $x<2^n$ gives
  a drop from $2^n+x$ by time $n$.

For a fixed $x$ the last two tests are equivalent. If a padded
copy drops by $n$, then some contraction at or before $n$ is
shared with $x$. Conversely a contraction at $x$ forces every
sufficiently large padded copy to drop at that same time by the
slope calculation. Thus it is equivalent to ask for one successful
padding or a common deadline on the tail of the regular family
$2^n+x$. These are statements about actual drops of the copies.

To prove the first equivalence, all truncations surviving means
$3^{h_t(x)}\ge2^t$ for every $t$. No bounded positive trajectory
has this property. With upper bound $B$, the earlier
[accumulation inequality](../lean/Collatz/ClockLimits.lean) gives
$$
             (3B+h_t)3^{h_t}x\le 3B\,2^t T^t(x).
$$
Take $t=6B^2+1$. Survival would force $h_t>3B^2$ since
$3^{h_t}\le4^{h_t}$. This contradicts the inequality. A
repetition would bound the orbit, so the path escapes.

Conversely on an escaping trajectory the multiplier tends to
infinity by `FallClock.escape_product`, which uses the earlier
bound on the correction along a simple high arc. If every suffix
had a contracting prefix, we could append such prefixes and
obtain multipliers at most one at arbitrarily late times. This
contradiction supplies a suffix that survives forever. The suffix
may start at a different integer. In fact one can start the search
arbitrarily late on the escaping trajectory.

[StreamEscape](../lean/Collatz/StreamEscape.lean) and
[StreamPadding](../lean/Collatz/StreamPadding.lean) prove these
implications **in core Lean**. No coefficient stopping time
conjecture is assumed. `Coverage.conjecture` gives the complete
logical split. Proving a successful padding for every positive
integer would rule out escape. One must **also** exclude
nontrivial cycles to obtain universal convergence.

## A positive-density error in every regular cover

Call a language a **cover** if it contains $A$. For a proof of
no escape it suffices that for every positive integer at least
one prefix of its infinite low-first expansion is outside the
cover. Rejection at a single length is enough. There is no
assumption that the cover itself is prefix closed.

**Theorem 3.** A deterministic finite automaton with $N$ states
covering $A$ accepts every continuation after $N-1$ ones.
For each $d\ge N-1$ it accepts some word of length $2d+1$ outside
$A$. In particular, no regular language can separate all positive
integer paths in this way.

Follow the states on an all-one input starting at length zero.
By time $N-1$ the path is on a loop, since there are only $N$
states. Fix any suffix of length $r$. After $d$ ones there have
been $d$ rises. For $d\ge 2r$ even all falls in the suffix cannot
bring the multiplier below one, since $2^{d+r}\le3^d$.
Take the same state on a sufficiently late turn of the loop.
It accepts that suffix and therefore already did so at length
$N-1$. On the other hand after $d$ ones we can prescribe $d+1$
falls, giving multiplier $3^d/2^{2d+1}<1$.

The accepted proportion at every length from $N-1$ on is at
least $2^{1-N}$. The proportion in $A$ tends to zero, already by
counting words with more than $n\log_3 2$ rises out of $n$ via
the parity bijection. Thus even an approximation accurate to
vanishing **absolute** error at large lengths is impossible for
one fixed regular cover. The sharper
[positive-prefix count](fall_clock.md#first-arrivals-above-a-band)
also applies here. The density deduction is [NoLean].
[StreamCover](../lean/Collatz/StreamCover.lean),
[StreamRegular](../lean/Collatz/StreamRegular.lean) and
[StreamMistakes](../lean/Collatz/StreamMistakes.lean) verify the
inclusions, forced false positive and impossibility of equality.

## A known converging path kept forever

**Theorem 4.** For any such machine, take **any** $d\ge N$,
$h=d+1$, $e=3^d$. Set
$$
                x=2^h\frac{2^e+1}{3^h}-1.
$$
The [one-climb theorem](../lean/book/results.html#r-one-climb)
makes this a positive integer with $T^{h+e}(x)=1$. It starts
with $h$ ones in the reading direction. Shorter prefixes all
survive, and the machine accepts every continuation of those
$h$ ones. It therefore accepts every prefix of this ordinary
positive integer, including every zero extension, although the
true test rejects some prefix. See [StreamFalsePath](../lean/Collatz/StreamFalsePath.lean).
This gives arbitrarily large certified false paths. We do not
need to assume convergence for Mersenne numbers.

### Where the limitation applies

The question here is a specific one about finite prefixes.
[Bouajjani, Habermehl and Vojnar](https://doi.org/10.1007/978-3-540-27813-9_29)
permit refinement and [Esparza, Raskin and Welzel-Mohr](https://arxiv.org/abs/2205.03060)
study regular overapproximations of reachability. Nothing prevents
these methods from deciding other questions. For this proof strategy
**every fixed regular cover** has the stated limitation, independent
of the refinement algorithm. Intersecting finitely many such covers
is again subject to it. A family with a growing amount of memory can
behave very differently. A separate condition on infinite runs would
also require a separate soundness argument.
