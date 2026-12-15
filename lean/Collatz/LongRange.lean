import Collatz.SharpCounter
import Collatz.DropNative
import Collatz.ScoreNative

/-!
# What one compiled check adds

[Chapter 44](Chapter44.html) gives a deadline of
447 through $2^{32}$ (`DropScan.deadline32`).
Hence every one of these starts has the correct
first-drop answer at **all** budgets. For larger
starts, the second gap calculation applies through
125,742. Together they give the exact range of our
integer counter (`DropScan.exact_range`) for
all starts at least two. The upper limit follows
from the last lesson by kernel proof alone.

The same bound of 125,742 applies to the inverse
estimate (`DropScan.error125742`). We also get a
block rule for the running maximum of **every**
bit length (`DropScan.all_bands`). Reset the score
at the start of each block. Keep the actual value at
the earliest largest score on each row, including
the left end. The maximum of those samples and the
previous running maximum is the new running maximum.
The claim concerns the maximum across the band.
An individual row can have its own maximum elsewhere.

Both uses of the 447 deadline inherit the existing
native check. For the smallest bands the block
theorem also uses the [earlier native score check](results.html#r-uniform-counter).

## Exercise 48.2

**Statement.** On $x=7$ the first drop is at step
seven. Does a negative score at step eight imply that
the eighth value is still below seven?

<details class="proof" markdown="1">
<summary>Solution</summary>

No. The path is $7,11,17,26,13,20,10,5,8$.
There are five odd inputs through step eight,
so the score is $5\cdot75235-8\cdot47468=-3569$.
The guarantee lasts until the first drop.

</details>
-/

namespace Collatz.DropScan

open WordGrowth WordComparison Lesson BandRecord Multiplier

variable {x n i b k : Nat}

theorem bound32 : Deadline (2^32) 447 := (deadline32 _).mpr (Nat.le_refl _)

theorem agrees32 (h : 2≤x) (u : x≤2^32) : Agrees x :=
  fun _ => timely_search (fun _ _ => bound32.timely at16 small_timely h u _)

theorem timely125742 (x : Nat) (u : 2≤x) (i : Nat) (l : i≤125742) : Timely x i := by
  rcases Nat.le_total x (2^32) with p|p
  · exact bound32.timely at16 small_timely u p i
  exact high_timely at32 p l

theorem exact_range (L : Nat) : RightSigns 27767 47468 L ↔ L≤125742 :=
  ⟨sharp_limit,fun l => right_signs (fun x h i m => timely125742 x h i (by omega)) l⟩

theorem search125742 (h : 2≤x) (l : b≤125742) :
    dropTime? x b=coefficientDrop? x b ∧ dropTime? x b=scoreDrop? x b := by
  have c := bound32.search_all at16 small_timely at32 h l
  exact ⟨c,c.trans (score_search x l)⟩

theorem error125742 (l : n≤125742) (y : Nat) : excess n y≤tag (errorWord n) :=
  error_bound_of_return (return_of_timely (fun x h i m => timely125742 x h i (by omega))) y

theorem all_bands (hk : 0<k) (a : Nat) (l : n≤125742) :
    runningMax k (a+n) = max (runningMax k a) (scoreBlock 75235 47468 k a n) := by
  rcases Nat.lt_or_ge k 16 with w|w
  · rw [local_counter.block l,← same_counter.block l]
    exact (small_records checked_scores hk (by omega) _).block same_counter hk l
  rcases Nat.lt_or_ge k 32 with v|v
  · have d := bound32.exits (by omega : 2≤k) (Nat.pow_le_pow_right (by decide) (by omega))
    have p := d.records hk at16 (Nat.pow_le_pow_right (by decide) w) local_counter (by decide)
    exact p.block local_counter hk l
  exact (at32.records local_counter hk (Nat.pow_le_pow_right (by decide) v)).block
    local_counter hk l

end Collatz.DropScan
