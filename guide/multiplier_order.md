# A race to the same number

Take one shortcut step by halving an even number or
using $(3x+1)/2$ on an odd number. What would a path
to infinity have to look like? It is easy to produce
a long initial climb. A more selective test asks
whether another path to the same destination grew
faster.

## A six-step example

Call an odd input a rise. A path of $t$ steps with
$h$ rises has **multiplier** $q=3^h/2^t$. This is the
factor multiplying the start in the affine path formula,
before we add the contributions of the ones in $3x+1$.

| Start | Successive values | Rises | Multiplier |
| ---: | --- | ---: | ---: |
| 15 | 23, 35, 53, 80, 40, 20 | 4 | $81/64$ |
| 7 | 11, 17, 26, 13, 20 | 4 | $81/32$ |

At time six the path from 15 has stayed strictly
above its starting point. Its multiplier is greater
than one. Yet it loses at 20. The path from 7 gets
there a step sooner with the same four rises.

We compare two paths when they reach the same value.
The larger multiplier wins. On a tie use the smaller
starting number (`Multiplier.Wins`). Once the paths meet,
every step multiplies both scores by the same factor.
The decision is permanent.

## What escape would imply

Suppose a path tends to infinity. Look at all the starts
that ever meet it, no matter how soon or how late. Call
this set its component.

**Theorem.** In this component there is exactly one start
that never loses any comparison (`Multiplier.best_source`).
It need not be the start from which we began our search.
Conversely, any start that never loses must escape.

Why should a best start exist in an infinite set? Follow
the escaping path far enough to a value $z$ after which
all values stay high. The key [estimate](../lean/Collatz/BestSource.lean)
says that any rival matching or beating $z$ has to start
at most $10z/9$, however late they meet. This leaves
only a finite set of possible improvements. A rival
beating an improvement would also beat $z$.

For the converse, the empty path at the current endpoint
competes too. It has multiplier one. So the best path
has multiplier at least one on **every** prefix. The
added ones then prevent the path from staying bounded.
The [proof](../research_report/multiplier_order.md#one-start-for-a-whole-component)
uses only integer inequalities.

## Which finite calculations suffice?

For a given prefix we can ignore rivals that take more
steps. This makes a difference to an individual test.
But there is still an escaping component exactly when
some positive start passes at all times. A best start
passes, and the empty path still competes.

In fact we can run this test using only the first $t$
parities (`Multiplier.rejected`). For the table above
every $x\equiv15\bmod64$ loses at time six. Replacing
15 by $15+64j$ adds $81j$ to the endpoint. Replacing
7 by $7+32j$ adds exactly the same amount. More generally
even a rival with too many rises can be shortened to
one with the original number of rises. The proof that
we can always move a competitor back to the smallest
binary representative is in [WordTest](../lean/Collatz/WordTest.lean).

There are $2^{22}$ possible words of length 22.
[The count](../research_directions/isolated-peaks-2026-12-14/word_selection.txt)
leaves 93,222 if we compare every prefix only with
the empty path, and 52,176 with the full deadline test.

**Open question.** Does each positive integer eventually
have a rejected prefix? A yes answer would prove
boundedness. It would leave the cycle problem. A failure
on one prefix only excludes this particular start as
the best one in a hypothetical escaping component.

There is no uniform finite depth at which all candidates
disappear. Every word consisting entirely of rises wins.
Its starts are $-1\bmod 2^t$, so no one positive integer
realizes all these words.

[Chapter 19](../lean/book/Chapter19.html) ·
[Proofs, algorithm and literature](../research_report/multiplier_order.md)
