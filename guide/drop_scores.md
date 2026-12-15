# The first drop as a running score

[Chapter 48](../lean/book/Chapter48.html) · [Proof and prior results](../research_report/drop_scores.md) ·
[Lean dependencies](../lean/drop_scores_verification.txt)

Start at any $x\ge2$. Look for the first visit below $x$.
In the shortcut convention an odd input includes the
division by two. Start a score at zero.

* On an odd input add 27,767.
* On an even input subtract 47,468.
* After each step, stop if the score is **zero or negative**.

For 7 the first four steps go through $11,17,26,13$.
The score is still positive. Step five rises to 20.
After the next two halvings the value is 5 and the score
is $4\cdot27767-3\cdot47468=-31336$. Step seven
is the first drop. The next value is 8 with the score
still negative. This illustrates why the claim is about
the first crossing.

## What range does this cover?

| Question | Answer | Lean input |
|---|---|---|
| All starts, through 447 steps | Exact, even if neither test succeeds | Kernel |
| Starts through $2^{32}$ | The answer occurs by 447 | Also the compiled interval check |
| All starts, through 125,742 | Exact at every budget | Same compiled check |
| Step 125,743 | Arbitrarily large starts defeat the score | Kernel |

For the last row take 79,335 rises and then 46,408
falls. The final score is 1 but the multiplier is below
one. The word occurs on arbitrarily large integers.
In the same model of two natural increments and a
nonpositive stopping test, neither increment can be
reduced while retaining correctness through 75,235.

## How this helps a computer

A parity word can be tested with additions and comparisons.
Words of length 64 correspond exactly to the $2^{64}$
low-bit patterns. Grouping by odd count and discarding
nonpositive scores at every step counts **exactly**
27,542,195,013,871,668 starts in $[2,2^{64}]$ that still
need work after the first 64 steps of this test.
An earlier [calculation](../research_directions/certified-prefix-2026-12-12/SURVIVORS.md)
now has a kernel proof. That is about 0.1493% of the
starts. A proof of convergence needs a way to handle
every remaining possibility.

The score also selects one time per row in a block
of at most 125,742 steps. Reset at the beginning,
include the initial score zero and keep the actual value
at the **first maximum score**. The greatest value kept
across all rows of a bit length and all blocks so far
is the running band maximum. This theorem additionally
uses the earlier small-band compiled check. It keeps
the path from each original row across successive blocks.
