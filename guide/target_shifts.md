# Why shift the target?

[Chapter 25](../lean/book/Chapter25.html) ·
[Proofs and computations](../research_report/target_shifts.md) ·
[Correcting a record](recovery_rows.md)

Return to [27](fixed_copies.md). In five shortcut steps
we have
$$
           27\to41\to62\to31\to47\to71.
$$
No smaller start reaches 71 by then. The multiplier
$3^4/2^5=81/32$ is also the best available. Yet if we
divide 71 by this multiplier and round down, we get **28**.
We picked the right path. We ignored the additions on
four odd steps.

The [Lean example](../lean/Collatz/MissIntervals.lean)
proves this is the largest possible error for five
steps over *all* targets. We want to know how far an
example can propagate and whether two different paths
can trade places.

## A race between starts

Keep the five-step deadline. Raise the target by $243=3^5$.
Every way of getting there moves too. For the path from
27, add $96=32\cdot3$ to the start. The same steps
now take 123 to 314. The empty path used to start at
71 and now starts at 314. Each starting value moves
by its own stride. A larger multiplier means a smaller
stride.

For a general deadline $n$ compare two choices of start.

* $a$ is the smallest integer reaching the target by the deadline.
* $b$ is the smallest such integer among paths with the best multiplier.

What if $b$ has to catch up with $a$? It has at most
$\lfloor n/3\rfloor$ to make up by [the cost estimate](corner_records.md).
The surprise is that **any** difference between strides
is larger than this. So when we add $3^n$ to the target,
the translated $b$ is already the least start. This is
[the one-shift theorem](../research_report/target_shifts.md#one-period-suffices).

## Where to look for errors

The estimate and $b$ move by exactly the same amount.
The error can only go down on the first shift, and
then stays constant. We can find the worst error at
any one deadline by looking only at the first $3^n$
targets, including zero. Even that search grows rapidly.

The [larger example](recovery_rows.md) repeats as well.
At time 57 it costs exactly five starting values to
ignore the additions. That difference occurs at
arbitrarily large targets with the same deadline. The
table sizes in the family need not be powers of two.
Having a constant absolute error is compatible with
a vanishing relative error.

An [independent check](../research_directions/rival-ranges-2026-12-14/shift.txt)
found no strict decrease through ten steps [NoLean].
The [comparison of the clocks](clock_agreement.md)
proves there is none through 1,024 steps in Lean,
with one native check. The error due to the additions
alone can be [arbitrarily large](bounded_winners.md) [NoLean].

**Open question** Does the best multiplier ever force us
to use a larger start? If it does, at the same deadline
we will see the error decrease strictly on shifting the
target once.
