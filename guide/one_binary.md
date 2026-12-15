# One race per deadline

[Chapter 25](../lean/book/Chapter25.html) ·
[Proofs](../research_report/one_binary.md) ·
[The old test with complete tables](fixed_copies.md)

Fix a positive integer $x$. At step $n$, add $2^n$ to it
and run the shortcut map for $n$ steps. Could a smaller
starting number have reached the same value by that time?
Include the start itself at time zero on each path.

For $x=15$ and $n=6$, compare two paths.

| Start | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| 79 | 119 | 179 | 269 | 404 | 202 | 101 |
| 39 | 59 | 89 | 134 | 67 | 101 | |

The first path stays above 79. The second still beats it
to 101. The answer to the question is yes.

## Three tests, one answer

Let $u=x+2^n$. The following are equivalent.

1. The first $n$ steps from $x$ win the [word test](multiplier_order.md).
   A path wins if no path to the same target by the deadline
   has a higher multiplier, or an equal one from a smaller start.
2. No smaller start reaches $T^n(u)$ in at most $n$ steps.
3. In the rectangle with rows $0$ to $u$ and columns $0$ to $n$,
   the bottom right value occurs only there.

Why choose $u$? Its low $n$ bits are the same as $x$'s, so
its odd and even steps occur in the same order. When we
add a whole binary period to the start, the starting
values of slower competitors have to increase by **more**
to keep up. This makes the word test visible in a table
of actual trajectories. The converse uses an inequality
about powers of two and three. The [Lean proof](../lean-mathlib/CollatzAnalysis/BinaryMinimum.lean)
uses an existing formal estimate and requires no conjecture.

## What the test tells us about one orbit

The [criterion in manuscript 207](https://rstation.ai/problems/collatz/papers/207/v1)
is that all shortcut trajectories are bounded exactly
when **for every fixed positive $x$, the answer to the
question at the top is yes at least once**. This is
[formalized in core Lean](../lean/Collatz/OneBinary.lean).
A yes eliminates that $x$ as a representative that passes
the word test forever. Another member of its component
might still pass forever. A single yes therefore gives no
convergence certificate for $x$.

The new connection to words also tells us when to stop
this particular test. Once a smaller visitor exists,
there is one at every later deadline, even though both
the start and target change. At $x=27$ the first yes is
at step 59. At $x=6$ the number of visitors drops from
three to two. Only the yes or no answer has to persist.

## What remains

For the shifted row we now know exactly which of the
three tests succeed. For the **original** row, if the
start is below $2^n$, the comparisons may be harder.
[The scan through $2^{22}$](../research_report/one_binary.md#least-starts-arriving-before-the-deadline)
checks for disagreement between least starts and the
best multiplier at every deadline [NoLean]. It found none.

The [comparison on the original row](clock_agreement.md)
now proves agreement through 1,024 steps for **all** starts
and at every deadline for $0<x<2^{20}$, with one native
Lean check. Agreement leaves the first loss time open.

**Open question** Must every positive $x$ eventually
get a yes? A proof would establish boundedness. We
would still need to exclude nontrivial cycles to establish
convergence to one.
