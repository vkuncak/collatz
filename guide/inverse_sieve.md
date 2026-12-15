# Using earlier starts while checking a whole interval

[Chapter 56](../lean/book/Chapter56.html) ·
[Proofs and timings](../research_report/inverse_sieve.md)

If the aim is **convergence**, one may stop as soon as
a known trajectory joins ours. If the aim is the **first
drop**, one still has to find where our own trajectory
falls below its start. Here is a case where the distinction
saves work.

| Start | Time | Odd inputs | Endpoint | Score |
|---:|---:|---:|---:|---:|
| 81,691 | 20 | 13 | 124,211 | 28,695 |
| 77,543 | 12 | 8 | 124,211 | 32,264 |

The first start is still waiting for a drop. The
second has a larger multiplier and is smaller. The
meeting repeats for every lift of the first start by
a multiple of $2^{20}$, as [Lean verifies](../lean/Collatz/InverseExample.lean).
Can we find such meetings without running all earlier
starts again?

## A table read from the destination

Use the [integer score](drop_scores.md) that adds 27,767
on an odd step and subtracts 47,468 on an even step.
For destination $y$ let $R_j(y)$ be the largest score
of a route ending there with up to $j$ odd steps.
The empty route is allowed.

Imagine the last odd step was followed by two halvings.
It must have led to $4y$. The input must have been
$(8y-1)/3$. When this is an integer, add the already
known score with one fewer odd step to the score for
an odd step and two halvings. Do the same for every
affordable number of halvings. A route with $j$ odd
steps can pay for at most $\lfloor27767j/47468\rfloor$
halvings before it does worse than the empty route.

Dividing by three spends one ternary digit, so this table
has $3^j$ slots. With eight odd steps it has just 6561.
At $y=124211$ the best score for seven odd steps is
27,767. The eighth is the first to beat the top row
of our example. The test through 20 steps can find the
whole lifting family from one binary representative.

## Combining two kinds of digits

When checking the next $b$ steps from $y$, a binary
table has only $y\bmod2^b$. How can it calculate
**ternary** lookups? After $i\le b$ steps with $h_i$
odd inputs, the endpoint is known modulo $3^{h_i}$.
So we allow at most $h_i$ odd inputs on the competing
route, counting anew after the cut. We can still use
the [cyclic lookup](modular_screen.md). A comparison
which needs more information is left to further work.

[Angeltveit, §§2 and 4](https://arxiv.org/abs/2602.10466)
already uses a meeting with an odd predecessor along a
trajectory. We maximize the score of a whole inverse
path and prove when a bigger score implies a smaller
earlier start. The [interval theorem](../lean/Collatz/InverseCertificate.lean)
makes the resulting reduction explicit. The timings in
the report measure a 32-bit C++ experiment. They do not
extend the verified initial interval.

## A caveat at 64 bits

On the [unsigned map](machine_words.md), a smaller
route only helps if the machine actually follows it.
Suppose $x$ were the least start that fails to exit
and $y$ one of its later states. With eight odd steps,
a maximizing route uses at most four halvings.
Consequently it fits if $y<2^{59}$. Its score cannot
beat the score of the prefix from $x$, through 125,742
steps. In computing the forward score each wrapped odd
step counts as a fall. See the
[guard and proof](../research_report/inverse_sieve.md#the-unsigned-condition).
