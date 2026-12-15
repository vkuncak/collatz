# How many starting rows can the inverse test miss?

[Chapter 27](../lean/book/Chapter27.html) ·
[Proofs and scope](../research_report/fall_charges.md) ·
[The example from 27](target_shifts.md)

Suppose 71 is the height we want to reach by the fifth
step. The least start is 27. The four odd steps and one
even step give a multiplier of $81/32$. Discard the
additions and solve for the input. Rounding down gives
28. Starting a table at zero and stopping just before 28,
we would wrongly predict that 71 has not appeared.

Call this a **one-row error**. If the estimate exceeded
the minimum by eight, there would be eight choices of
table size giving the wrong answer about this height.

## How much of a table needs a second look?

Let the rows be the starts $0,\ldots,N-1$ and the columns
be times $0,\ldots,n$ for the shortcut map $T$. For each
target $y$ use the **best** multiplier $p$ over all visits
to $y$ in at most $n$ steps, allowing all starts.
The estimate is $D=\lfloor y/p\rfloor$. Accept when $D<N$.

This never accepts a missing height. To recover all the
heights it omits, it suffices to add the visits from the
last $\lfloor n/4\rfloor$ rows. If that is more than the
whole table, use the whole table. To see the factor of
four, look at a path from the true minimum, with $h$
odd inputs and $e$ even ones.

* In the ordinary coordinate each odd step adds a term.
  The best multiplier bounds the effect of the remaining
  path. The error is at most $h/3$.
* In the coordinate $x+1$, an odd step multiplies exactly
  by $3/2$. Only the even steps add terms. The error in
  rows is at most $e$.

An error of $d$ needs at least $3d$ rises and $d$ falls.
This [bound](../lean/Collatz/FallCharge.lean) works for
every deadline. The [older correction list](recovery_rows.md)
has a different advantage. Its size depends only on the bit
length of the table and it works at all times.

## What if we only want the highest value?

For $N=2^k$, $k>0$, suppose **some** $k$-bit start
can reach step $n$ with at most $b$ even inputs.
Then the inverse test plus the last $b$ starting rows
recovers the exact **running maximum** through step $n$.
The same rows suffice at every earlier deadline.

This is a consequence of [the two clocks](fall_clock.md).
At the first time the record appears, a row attaining it
can afford that same budget. The row that witnessed
the budget need never have held the record. The
[Lean statement](../lean/Collatz/ClockError.lean) even
tests the first time a threshold is crossed. Finding the
largest accepted target still requires optimizing the
inverse test. We have counted extra forward paths.

## A rule for making the error large

Write 1 for a rise and 0 for a fall. Try to keep the
multiplier at least one on every prefix. This is the
ballot condition. With $i$ steps and $h$ rises so far,
take a fall when $3^h\ge2^{i+1}$ and a rise otherwise.
There is one exception. **End with a rise.**

Why? Picture the additions as a credit $A$ on the starting
number. Prepending a fall doubles the credit for the
remaining steps. Prepending a rise changes $A$ to
$(1+2A)/3$. Thus moving a fall forward from 10 to 01
helps when permitted. On the last step there is no
remaining credit to double. [Lean proves](../lean/Collatz/LastRise.lean)
the rule maximizes $A$ over all ballot words **of length
at most the deadline**.

This gives a candidate for the largest inverse error.
Two issues are left. Does the word win against every
rival reaching the same target? Could a least visit
use a non-ballot word?

## The exact answer at 51 steps

The rule gives 33 rises. Put
$$
  x=352581544991739,\quad y=870424693770230.
$$
At step 51 the path from $x$ reaches $y$. The best
multiplier is $3^{33}/2^{51}$. The estimate is $x+8$.

1. The error is at most 12 by the first bound. A smaller
   start could therefore be only $x-4,\ldots,x-1$.
   None reaches $y$ in time. This word wins.
2. [Every copy](../lean/Collatz/ErrorWitness.lean) with
   start $x+2^{51}j$ and target $y+3^{33}j$ has the
   same error, including $j=0$.
3. If a first visit from the minimum has a contracting
   prefix, that prefix must have stayed **strictly above**
   the start despite the contraction. By step 51 a
   comparison of powers limits the start to below 400.
   Testing those rows rules out this possibility.

So [eight is the largest possible error](../lean/Collatz/RowReturn.lean)
at time 51 over **all** targets. The kernel checks the finite
calculations. These examples concern the smallest start
to a prescribed height. There is no claim that this height
sets a record.

**Open question** Does the candidate always win?
A yes would force large inverse errors, even when the
least start has the best multiplier. This is a question
about words selected separately for each deadline.
[Boundedness](one_binary.md) still requires controlling
what happens at all depths of a fixed positive integer.
