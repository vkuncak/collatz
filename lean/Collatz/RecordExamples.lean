import Collatz.RecordSearch

/-!
# A rejected candidate and two accepted ones

In the table with 28 rows, 27 reaches 91 at step
eleven with three falls. It already reached 242 at
step eight with only one. Our test rejects the
three-fall record. With 32 rows the rival list
(`Multiplier.watch`) contains only 27 and 31. At
step fourteen 31 reaches 350, a missed record.

A larger example shows the value of allowing more
than the very last row. With 105 rows a missed
six-fall record of 1079 comes from **103**, in
22 steps. There are nine rows on the list of
potential competitors with fewer falls.
All three tests use kernel reduction.
-/

namespace Collatz.Multiplier
open FirstRows WordGrowth

theorem watch32 :
    watch 32 5 3=[27,31] := by decide +kernel

theorem three_fall_tables :
    walk 11 27=91 ∧ walk 8 27=242 ∧ falls 11 27=3 ∧
    walk 14 31=350 ∧ falls 14 31=3 ∧ foundRecord 32 5 14 3 ∧
    ¬foundRecord 28 4 11 3 := by decide +kernel

theorem six_fall_table : walk 22 103=1079 ∧ falls 22 103=6 ∧
    tries 105 ((6+1)/2)=1 ∧ tryRow 105 0=103 ∧
    (watch 105 6 6).length=9 ∧ foundRecord 105 6 22 6 := by
  decide +kernel

/-!
## Exercise 46.1

**Statement.** With $N=105$ and $b=6$, which
rows can be missed winners? Why does the bound
$\lceil b/8\rceil=1$ not mean the last row?

<details class="proof" markdown="1">
<summary>Solution</summary>

$2(N-v)\le7$ leaves 102, 103 and 104. Only 103
is 3 modulo 4. The bound counts eligible rows.
It says nothing about the distance to the last one.

</details>
-/

end Collatz.Multiplier
