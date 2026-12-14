# Keep the low bits and insert zeros

[Chapter 23](../lean/book/Chapter23.html) ·
[Proofs](../research_report/fixed_copies.md) ·
[Examples at one depth](first_winners.md)

Write 27 in binary as 11011. Choose $M=9$ periods and the
last copy $j=8$. Put the bits of 8 on the left. Each time
we take one more step, insert a zero between the two blocks.

| Steps $n$ | Starting bits | Starting number | Number of rows |
| ---: | --- | ---: | ---: |
| 5 | `1000 11011` | 283 | 288 |
| 6 | `1000 0 11011` | 539 | 576 |
| 7 | `1000 00 11011` | 1051 | 1152 |
| 8 | `1000 000 11011` | 2075 | 2304 |

Run the shortcut map for $n$ steps from this starting number.
Does any row, starting at zero through the last row, reach
its endpoint sooner? In a tie take the smaller start.
For each row of this display our chosen start wins that race.
It keeps winning through step 58. It loses at 59 and at
every later step. [Lean checks all this](../lean/Collatz/ScreenRivals.lean)
without building an exponentially large table.

## Who got there first?

The [opening example](../lean/Collatz/FixedTime.lean) gives
$M(5,5)=M(5,8)=242$. Here $M(k,t)$ is the maximum over
the $k$-bit starts at time $t$. The winner at step 5 is
31 and the winner at step 8 is 27. The earlier visit is
the key to the fraction $8/9$.

At time 8, copy $j$ of 27 reaches $242+2187j$. To reach
that same height at time 5, take copy $9j$ of 31. There
are two fewer rises on the shorter path, hence the factor
$3^2$. The [same calculation](../lean/Collatz/ScreenRivals.lean)
works when we add $n-8$ steps to both. The rival starts
at $31+9j2^{n-3}$, inside our table precisely when $9j<8M$.

With eight periods at step 8 the last copy is 1819 and its
rival is 2047, the last available start. With nine periods
the last copy is 2075 and its rival is 2335, just outside
the table of 2304 starts. To conclude that 2075 is first
we must still exclude **every other** rival. The check at
step 58 and the prefix theorem do that.

## A simple experiment for boundedness

Repeat with an arbitrary fixed positive $x$ in place of 27
and an arbitrary fixed $M>0$. Use the high block $j=M-1$
and only depths with $2^n>x$.

* Once a race is lost, no additional zero can restore first place.
* If **every** pair $x,M$ eventually loses a race, every
  shortcut trajectory is bounded.
* Conversely an escaping trajectory would have a representative
  $x$ in the same component and a single $M$ for which the last
  copy wins every race. Two starts are in the same component
  when their trajectories meet, possibly at different times.

The [previous test](../research_report/first_winners.md#how-many-periods-suffice)
uses $3^n$ periods to work uniformly for every word at time $n$.
In this one test the same two blocks suffice forever. We still
need to test all pairs. A positive answer to boundedness
would leave the cycle problem open.

## Why one number can decide all the races

Initially let $j$ be any integer from zero to $M-1$. The
[grid test](../research_report/first_winners.md#a-whole-interval-of-copies)
says that if the word from $x$ wins, the copy is first when
$$
          M b_n \le j+v_n .
$$
Here $b_n$ measures how close the best earlier arrival gets
to the multiplier of the path, and $v_n$ is the height of
the row from $x$ divided by $3$ raised to its number of rises.
If the word loses, no copy works.

Suppose the word keeps winning. It follows that $x$ escapes.
An earlier visitor that matters must then come from a fixed
finite list. Each one can join the path only with a fixed lead,
because a different lead forces a repeat. So the ratio $b_n$
eventually stops changing. Write it as $a/b$. From then on,
the last test reads $M a\le b j + b v_n$. We have $v_n\to0$.
Eventually $b v_n<1$. It is now too small to change the answer
for **any** integers $M,j$. The single rule is $j/M\ge a/b$.

For 27 this last rule holds with cutoff $8/9$ at depths
8 through 58. The eventual cutoff for 27 is one. The
[finite plateau](../research_report/fixed_copies.md#a-51-step-plateau-from-27)
is a warning about trying to infer a permanent answer from
a long sequence of identical comparisons.
