# How much survives at the threshold?

**Setup.** For the shortcut map, take all $2^n$ starting
rows $0\le x<2^n$ and read the height at exactly $n$ steps.
A row wins if it has the largest multiplier among arrivals at
that height by the deadline, with ties going to the smallest
start. The competitors can start anywhere. All winning rows
have distinct heights. See [the comparison](multiplier_order.md).

Give each parity word with $h$ odd steps mass
$p^h(1-p)^{n-h}$ and let $W_n(p)$ be the winning mass.
For $n=4$ the winners $7,11,15$ give $2p^3(1-p)+p^4$
([Lean](../lean/Collatz/WinningRows.lean)). A random
uniform row would use $p=1/2$. Squaring the heights
leads to $p=9/10$ as in [the earlier result](surviving_words.md).

## What changes at zero mean?

The log multiplier in bits is $S_n=h\log_2 3-n$.
It has zero mean at $p=\alpha=\log_3 2$.
[Below that bias](surviving_words.md) the winning mass
decays exponentially. [Above it](late_rivals.md) the
winning mass tends exponentially fast to a positive limit.

**At the threshold (Lean)** there are positive constants
$a,b$ with
$$
 a\le \sqrt n\,W_n(\alpha)\le b
 \quad(n\ge1).
$$
Moreover, the winning rows retain a positive limiting
total score $\Lambda$ after weighting them by their word
probabilities. Consequently their mean log multiplier
conditional on winning grows on the scale $\sqrt n$.
The claims concern complete tables at fixed times.
They give no growth law for an individual starting integer.

## Why the comparison is possible

A winning path has stayed at score zero or above at every
prefix. Call any such path ballot. First retain all ballot
paths and give each credit $1+S_n$. The expected total
credit decreases, because both children have nonnegative
credit and the step has mean zero. Even after rejecting
children with negative score the total of $S_n$ itself is
at least the contribution at the first rise.

The extra cost of assigning these words to winners has
two parts. A large number of saved falls is exponentially
unlikely. A long discarded prefix could be expensive,
except that it must end at low score. The expected number
of visits to low scores **before leaving the ballot set**
is finite. That estimate also lets us restrict how large
the additive term in the affine formula may become.
Summing over all deadlines then gives $\Lambda>0$.
For the last step, square the credit and use Cauchy–Schwarz.

[Chapter 20](../lean/book/Chapter20.html) walks through the
calculation. [The report](../research_report/critical_words.md)
gives the full argument, links to the Lean proofs and the
comparison with the literature. The reusable result
[`spread_transfer`](../lean-mathlib/CollatzAnalysis/SeriesTransfer.lean)
applies to any nonnegative decreasing sequence with two
summable delays.

## How long does winning last?

The [exact version](../research_report/critical_words.md#the-exact-constant)
is also proved in Lean. Write $v=\log_2 3-1$,
$c=\Lambda/\sqrt{\pi v/2}$ and $\tau$ for the first time
a row loses to any rival. Then
$$
 \sqrt n\,\Pr(\tau>n)\to c,\qquad
 \frac{\mathbb E[\min(\tau,n)]}{\sqrt n}\to 2c .
$$
So a first loss is certain, yet the mean time is infinite.
If a word wins through step $n$, its probability of still
winning at $4n$ approaches one half. For $a\ge1$ the limit
at $\lfloor an\rfloor$ is $1/\sqrt a$.

Among those winning at $n$, the mean log multiplier
in bits divided by $\sqrt n$ tends to $\sqrt{\pi v/2}$.
The factor $\Lambda$ cancels. In contrast the sensitivity
to a change of bias retains that factor. The derivative
$W'_n(\alpha)$ tends to $\Lambda/(1-\alpha)$.
This differentiates the finite probabilities first.

The argument has two parts. A bounded replacement for the
score gives the exact growth of the power series of $W_n$
near one. A [classical sequence theorem](../research_report/critical_words.md#a-sequence-theorem-for-square-root-growth)
then recovers a single coefficient using monotonicity. The
Mathlib project includes a proof of the needed special case.
[The example from 15](../lean/Collatz/WaitingRows.lean)
explains how to compute a capped waiting time at a given start.
