# Recover all first visits with one list

[Chapter 24](../lean/book/Chapter24.html) ·
[Proofs](../research_report/recovery_rows.md) ·
[Reproduce the examples](../research_directions/rival-ranges-2026-12-14/miss.py)

Start at every number from 0 to 31. We ask which heights
have appeared at least once by a specified time.
The inverse profile works backwards from a target.
It keeps the largest multiplier, where each odd step
multiplies by $3/2$ and each even step by $1/2$.
Dividing the target by this multiplier, then rounding down,
estimates the smallest starting number we need.

## A record that needs a correction

At step 9 from 31 we reach 137. The largest multiplier
to 137 by then is $2187/512$. The profile estimates
that the smallest start is
$$
         \lfloor137\cdot512/2187\rfloor=32.
$$
This falls just outside the table. So the profile misses
137. At step 14 the same row supplies **350**, a strict
new record missed by the same test. At five bits we can
repair **every** miss at all times with the rows
$23,27,31$. [Lean checks both examples](../lean/Collatz/RecoveryRows.lean).

## Why the list works

Take $N=2^k$ and imagine looking at the first time a
missed height appeared.

* That time must be later than $k$. The prediction is
  exact through $k$ because the starting interval is
  made up of complete binary periods.
* At every earlier positive time the row stayed at or
  above $N$. If it had returned to the table we could have
  started there instead.
* The [bound on correction](rival_ranges.md) means we
  need only look near the upper edge of the table. With
  sufficiently large $N$, even the last one percent of
  rows suffices for all deadlines. The proof works for
  every fixed positive percentage.

Choose the number $d$ of low bits by the
[explicit formula](../research_report/recovery_rows.md#a-sparse-correction-in-a-binary-table).
At five bits this gives $d=4$. Generate the low bits
one at a time and check that the multiplier exceeds one
after each step. The surviving four-bit residues are
7, 11 and 15. Fill the remaining high bit with a one
to obtain the three starting numbers.

The same recipe at any bit length gives a fixed list
for **all** deadlines. Combine its visits with the
inverse predictions. This tells us when each value was
first seen. In particular we can recover the maximum
**through** time $n$. It does not tell us which old
heights also appear **at** step $n$. The inverse search
itself can still be expensive.

## Why do we need more than the last row?

For all sizes from one through thirteen bits the
[small experiment](../research_directions/rival-ranges-2026-12-14/miss.txt)
found only misses from the last row. Here is a reason to
keep looking.

Take $N=2^{46}=70\,368\,744\,177\,664$. Five places
below the cutoff, at $N-5$, the trajectory reaches
$659\,595\,565\,270\,016$ at step 57. Again the profile
estimate lands exactly on $N$. The [older bound](corner_records.md)
leaves only $\lfloor57/3\rfloor=19$ rows to check.
None of the others reaches that height in time.
So even adding the last **four** complete trajectories
through step 57 would still miss this value.

The [Lean proof](../lean/Collatz/ProfileCheck.lean) cuts off
an inverse subtree when even a path consisting entirely of
odd steps cannot improve the proposed multiplier. The
[small script](../research_directions/rival-ranges-2026-12-14/miss.py) checks the same comparison
in 38,045 calls, followed by $19\cdot58$ forward visits.
The example concerns one missing height. We do not need
it to be the maximum.

The [worst error in rows](bounded_winners.md) is
unbounded as the deadline increases [NoLean]. The
relative estimate is still useful. It controls how far
apart [two permanent winners](escape_windows.md)
in one escaping component could be at a table cutoff.
