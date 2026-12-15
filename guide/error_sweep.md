# Can the worst order actually win?

[Chapter 28](../lean/book/Chapter28.html) ·
[Proofs](../research_report/error_sweep.md) ·
[Why the order matters](fall_charges.md)

At deadline 19 take the shortcut parity word

`1101101101011011010`.

This string keeps the multiplier just above one, taking
a fall as soon as possible. Each rise is an odd input,
with step $(3x+1)/2$. Each fall is an even input, with
step $x/2$. At the last position we had a choice. Keeping
the fall gives a two-row error on large copies of this
word. Taking a rise makes it **three**. No target at this
deadline can give a bigger error.

## What is being maximized?

Pick a target $y$. Allow any starting number and any
number of steps up to $n$. Let $a$ be the smallest start
that reaches $y$. The multiplier method takes the best
ratio $p=3^h/2^s$ among visits in $s$ steps with $h$
odd inputs and guesses $\lfloor y/p\rfloor$ for $a$.
The error counts the table sizes for which that guess
would wrongly exclude the target.

**Result with native Lean checks.** For every deadline
$n$ through 8,192, the following rule gives the largest
error over all targets. Start the multiplier at one.
Take a fall whenever allowed by the lower bound one,
except on the last step, when we always rise. Add
$1/(3m)$ for each rise, using the multiplier $m$
**before** that rise. Round the sum down once at the end.

| Deadline | Maximum error |
| ---: | ---: |
| 5 | 1 |
| 19 | 3 |
| 51 | 8 |
| 100 | 15 |
| 1,000 | 151 |
| 4,096 | 621 |
| 8,192 | 1,243 |

[The earlier proof](fall_charges.md) already gave an upper
bound when we can check the first return condition.
To exhibit equality at arbitrarily large targets, the
word chosen by the rule must also win against other
paths to its endpoint.

## Why the calculation is small

Imagine splicing a competing path into our timeline so it
finishes at the same instant. If the rival is shorter, start
it later. Choose a shortest rival that beats us. It can have
only a small advantage. Otherwise deleting its first step
would still leave a rival that beats us.

Now compare the two paths at a first loss.

1. The rival starts when our accumulated multiplier exceeds
   two. Relative to the remaining steps on our side, it
   has just **one** extra rise.
2. Its first step is a rise against our fall. From now on
   it can never have more rises left than we do. If it
   had even one extra, it could start afresh here and
   still beat us.
3. Just before the end our input $X$ is odd. Its input
   must be $3X+1$ so that a fall reaches our destination.
   Thus we must arrive at a very specific difference.

[Two integers](../lean/Collatz/GapStep.lean) suffice to follow
the rival. Keep our surplus $k$ in the remaining rises
and the difference of the current rival value and $3^k$
times our own. Evenness of that difference means that the
next bits agree. Oddness means that they disagree.
We need only test whether both integers can become one.
This checks all possible places for the final rise in one
pass along each proposed comparison.

## What the check leaves open

The [Lean proof](../lean/Collatz/OrderNative.lean) uses
three `native_decide` checks for the range and one more
for the last numerical value. The [axiom list](../lean/order_verification.txt)
separates those computations from the underlying proof.
The [independent calculation](../research_directions/inverse-error-2026-12-15/verify.txt)
tries a broader list. In it the last rise improves the
integer answer at 403 deadlines. The snapshot at 51
steps has a [kernel-only proof](../lean/Collatz/RowReturn.lean).

**Open question** Will this order keep winning? We can
also ask how large the error must get without settling
a particular word. Both questions allow the start to
vary with the deadline. For [boundedness](one_binary.md)
the central question is whether each fixed positive
integer eventually loses.
