import Collatz.MissSchedule
import Collatz.ScreenRivals

/-!
# The same 47 heights in two tables

Compare cutoffs $28$ and $32$. Write
$y_i=T^i(31)=T^{i+3}(27)$, using $T^3(27)=31$.
Consider $9\le i\le55$, beginning at $137$ and
ending at $46$.

* At cutoff 28, row 27 first reaches $y_i$ at date
  $i+3$. The prediction misses it forever by
  [the sole visit argument](results.html#r-lost-peak).
* At cutoff 32, row 31 gets there at $i$ but can
  no longer supply a prediction. Row 27 supplies
  the first prediction **three dates later**.

We need to check the competition for 47 heights.
One check for the last height (`Multiplier.arrivals_at_46`)
already covers them all. Append the suffix from $y_i$
to 46 to any visit by $i+3$. The only possible visits
to 46 in time are those from 31 and 27. Two
comparisons of the normalized cost at opposite
ends of the interval now suffice.
-/

namespace Collatz.Multiplier

open FirstRows

variable {i v s t : Nat}

theorem join31 (i : Nat) : walk i 31=walk (i+3) 27 := by
  rw [Nat.add_comm,show walk (3+i) 27=walk i (walk 3 27) from orbit_add ..]
  rfl

theorem two_visits31 (b : i≤55) (u : v<32) (l : s≤i+3)
    (h : walk s v=walk i 31) :
    (v=27 ∧ s=i+3) ∨ (v=31 ∧ s=i) := by
  have g := extend_visit h (55-i)
  rw [Nat.add_sub_of_le b,show walk 55 31=46 by decide +kernel] at g
  have w : (v=27 ∧ s+(55-i)=58) ∨ (v=31 ∧ s+(55-i)=55) :=
    arrivals_at_46 ⟨v,by omega⟩ ⟨s+(55-i),by omega⟩ g
  omega

theorem first31 (b : i≤55) : First T 32 i 31 := by
  refine ⟨by decide,fun s l v u h => ?_⟩
  have := two_visits31 b u (by omega) h
  omega

theorem three_later (a : 9≤i) (b : i≤55) :
    Due 32 (i+3) (walk i 31) := by
  refine due_first.mpr ⟨?_,?_⟩
  · refine prediction_path.mpr ⟨27,i+3,by decide,Nat.le_refl _,(join31 i).symm,?_⟩
    intro h
    exact (by unfold Over;decide +kernel : ¬Over 32 58 27) (h.later (by omega))
  intro t l q
  obtain ⟨v,s,h,c,e,f⟩ := prediction_path.mp q
  rcases two_visits31 b h (by omega) e with w|⟨rfl,rfl⟩
  · omega
  exact f ((by unfold Over;decide +kernel : Over 32 9 31).later a)

theorem same47 (a : 9≤i) (b : i≤55) :
    First T 32 i 31 ∧ Due 32 (i+3) (walk i 31) ∧
    First T 28 (i+3) 27 ∧ ∀ t, ¬Predicted 28 t (walk i 31) := by
  have w := permanent_misses (i:=i+3) (by omega) (by omega)
  exact ⟨first31 b,three_later a b,w.1,fun t => by rw [join31];exact w.2 t⟩

/-!
# Which peak did the inverse search miss?

Consider $4616$. Row 27 reaches it at date 45, and
row 31 at date 42. In the five-bit band this is a
new running maximum (`WordComparison.runningMax`)
at 42. The table with cutoff 32 can see it in the
inverse estimate only at 45. At cutoff 28 the same
date 45 is the true first date, with no predicted
date at all.

In particular a long run of delayed predictions
can occur on a converging trajectory. The eventual
delay theorem for escaping components should not be
read backwards from finite observations.
-/

open WordComparison

theorem peak_three_later :
    runningMax 5 41<4616 ∧ runningMax 5 42=4616 ∧
    walk 42 31=4616 ∧ Due 32 45 4616 ∧
    walk 45 27=4616 ∧ ∀ t, ¬Predicted 28 t 4616 := by
  have h : walk 42 31=4616 := (join31 42).trans missed_peak.1
  have g := three_later (i:=42) (by decide) (by decide)
  rw [h] at g
  exact ⟨by decide +kernel,by decide +kernel,h,g,missed_peak⟩

/-!
## Exercise 38.1

**Statement.** For which three deadlines does the
table with cutoff 32 contain 4616 while the prediction
does not?

<details class="proof" markdown="1">
<summary>Solution</summary>

The deadlines are 42, 43 and 44. The prediction
becomes true at 45 and stays true at all later
deadlines. The discovery occurred once, so the
height contributes one to the number of missing
heights at each of these three dates.

</details>
-/

end Collatz.Multiplier
