# What could go wrong at the first start?

[Chapter 26](../lean/book/Chapter26.html) ·
[Proofs](../research_report/odd_visitors.md) ·
[The test with a deadline](one_binary.md)

The shortcut map $T$ takes $x$ to $x/2$ for even $x$ and
$(3x+1)/2$ for odd $x$. Let a visitor to the same height
take as long as it likes, provided it uses **no more odd
inputs** than we did. Can it start lower?

For odd starts and odd targets this is the natural question
for the odd map $S$. Each jump from $x$ uses one odd input
and then all the halvings needed to reach the next odd number.
Record the number of divisions by two, including the first.
It is $\nu_2(3x+1)$, the valuation.

| Start | Two jumps | Valuations | Total divisions | All starts with this word |
| --- | --- | --- | --- | --- |
| 7 | $7\to11\to17$ | $(1,1)$ | 2 | $7+8j$ |
| 29 | $29\to11\to17$ | $(3,1)$ | 4 | $29+32j$ |

Here $j\ge0$. The same number of jumps can cost different
amounts of time. From 29, the path from 7 is already a
smaller visitor. From 7, the only arrival at 17 from an
odd start at most 7 in at most two jumps is our own.
[Lean checks](../lean/Collatz/OddCylinder.lean) the verdicts
for both entire classes.

## An infinite class needs one individual test

For a word with $h$ jumps and $n$ total divisions, the
starts form a single odd class modulo $2^{n+1}$. Call
it a cylinder. At each odd target after $i$ jumps,
compare with visitors using at most $i$ jumps. Going
back along our own path is allowed. Every other predecessor
must be larger than our starting number. Require also that
each nonempty prefix has multiplier greater than one.

[Manuscript 152, Definition 1.2](https://rstation.ai/problems/collatz/papers/152/v1)
and [manuscript 167](https://rstation.ai/problems/collatz/papers/167/v1)
distinguish two requirements. The **eventual** one asks
that the comparisons hold for all sufficiently large
starts in the cylinder. The **strict** one asks that they
hold for every positive start in it.

1. Take the least start $x$ in the cylinder. Check the
   [multiplier competition](multiplier_order.md) for its
   $n$ shortcut steps. Winning is equivalent to the
   eventual requirement. It settles the actual comparisons
   for **every** $x+j2^{n+1}$ with $j\ge1$.
2. If the word wins, test the least start itself. At
   the final odd target, every smaller visitor with at
   most $h$ jumps uses fewer than $2h$ shortcut steps.
   Include the possibility of a second visit from $x$.
   One endpoint suffices since a rival at any earlier
   prefix could continue to this endpoint.

There is a shortcut to step 2. Put $e=n-h$, the number
of falls. If $x\ge4\cdot2^e$, the word is already strict.
The bound follows by comparing how much the additive
term of the shortcut map can affect the two trajectories.
It is unconditional in [Lean with Mathlib](../lean-mathlib/CollatzAnalysis/ExceptionMass.lean).

## The cost of asking for every start

At fixed $h$, let $E_h$ be the fraction of odd starts
in cylinders passing step 1 but failing step 2.
One cylinder contributes $2^{-n}$ because half the
residue classes modulo $2^{n+1}$ are odd.

**Theorem.** For $h\ge2$,
$$
          E_h\le160\cdot2^{-h},\qquad 2^h E_h\longrightarrow0.
$$
The [formal sum](../lean-mathlib/CollatzAnalysis/OddMass.lean)
counts each exceptional cylinder exactly once. This
improves the upper bound in [167, Proposition 6](https://rstation.ai/problems/collatz/papers/167/v1).
That manuscript already obtains the same exponential
survival rate for the two families.

The reason for the gain connects two earlier parts of
the book. The [search tree](../lean/book/Chapter04.html)
limits how many small starts can keep growing on every
prefix in the multiplier sense. The [fall clock](fall_clock.md)
forces another fall after a bounded time for every start
on such a finite list. The [proof](../research_report/odd_visitors.md#the-mass-of-exceptional-cylinders)
uses both.

[Adding all the depths](visitor_sum.md) gives a stronger
asymptotic statement. The rescaled fractions form a
summable sequence, and even $h\,2^h E_h$ tends to zero.

The [comparison on the original row](clock_agreement.md)
excludes every exception through 646 odd steps and,
at any depth, with at most 341 falls (Lean with one
native check). This uses a separate argument.

**Open question** Can the least member ever fail step 2
after the word passes step 1? The mass estimate alone
does not answer this. A single cylinder can have very
small weight. The separate question of [one fixed
start](fixed_copies.md) surviving at all depths is even
closer to the problem of unbounded trajectories.
