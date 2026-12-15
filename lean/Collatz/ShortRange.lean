import Collatz.WaitCount
import Collatz.CheckCut
import Collatz.SharpFarey
import Collatz.ErrorMaximum

/-!
# An exact stopping test without logarithms

Start the score at zero. At time $i$ it is
$$s_i=75235h_i-47468i.$$
Equivalently, add 27,767 on a rise and subtract
47,468 on a fall. Search for the **first positive
time** with $s_i\le0$ (`DropScan.scoreDrop?`).
Only the parity word enters the comparison.

For every $x\ge2$ the answer is exact at **every
budget through 447** (`DropScan.search447`).
We have now proved the count at 64 bits using
only kernel checks (`DropScan.survivors64`).
The same test gives the [inverse error bound](Chapter27.html)
at every deadline through 447 (`DropScan.error447`).
There we allow a return to the starting value,
so the path $1,2,1$ is covered too.

## Exercise 48.1

**Statement.** Explain why an exact counter through
447 steps for all inputs does not prove that
every input drops within 447 steps.

<details class="proof" markdown="1">
<summary>Solution</summary>

The test can also answer that there was no drop.
For example $2^{447}-1$ begins with 447 rises.
Its score stays positive throughout. The same
argument works at any fixed deadline.

</details>
-/

namespace Collatz.DropScan

open WordGrowth WordComparison Lesson BandRecord Multiplier

variable {x n i b L : Nat}

def scoreDrop? (x b : Nat) :=
  first? (fun i => decide (0<i ∧ score 75235 47468 x i ≤ 0)) b

theorem score_sign (x : Nat) (h : 0<i) (l : i≤125742) :
    0<score 75235 47468 x i ↔ 2^i<3^oddCount i x := by
  rw [local_counter _ _ h l]
  unfold WordComparison.score
  omega

theorem score_drop (x : Nat) (l : i≤125742) :
    (0<i ∧ score 75235 47468 x i ≤ 0) ↔ 3^oddCount i x<2^i := by
  rcases Nat.eq_zero_or_pos i with rfl|p
  · simp [oddCount]
  have := score_sign x p l
  have := unequal p (oddCount i x)
  omega

theorem score_search (x : Nat) (l : b≤125742) :
    coefficientDrop? x b=scoreDrop? x b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    specialize ih (by omega)
    unfold coefficientDrop? scoreDrop? at ih ⊢
    rw [first?,first?,ih]
    simp only [score_drop x l]

theorem timely447 (x : Nat) (u : 2≤x) (i : Nat) (l : i≤447) : Timely x i := by
  rcases Nat.lt_or_ge x (2^16) with p|p
  · exact small_timely x u p i
  exact high_timely at16 p l

theorem search447 (h : 2≤x) (l : b≤447) :
    dropTime? x b=coefficientDrop? x b ∧ dropTime? x b=scoreDrop? x b := by
  have a := timely_search (b:=b) (fun _ i => timely447 x h _ (by omega))
  exact ⟨a,a.trans (score_search x (by omega))⟩

theorem survivors64 : (waitingRows 64).length=27542195013871668 :=
  (waiting_count (by decide) (fun x h i l => timely447 x h i (by omega))).trans count64.1

theorem small_agrees (h : 2≤x) (l : x<2^16) : Agrees x :=
  fun _ => timely_search (fun _ _ => small_timely x h l _)

theorem return_of_timely (g : ∀ x, 2≤x → ∀ i≤n, Timely x i) : ReturnByContraction n := by
  intro x i l c
  rcases Nat.eq_zero_or_pos i with rfl|p
  · simp [oddCount] at c
  rcases Nat.lt_or_ge x 2 with w|w
  · rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · exact ⟨1,by decide,p,by decide⟩
    have : 2≤i := by
      by_cases z : i=1
      · subst i
        revert c
        decide
      omega
    exact ⟨2,by decide,this,by decide⟩
  apply Classical.byContradiction
  intro h
  apply Nat.not_lt_of_ge (g x w i l ?_) c
  intro j m
  rcases Nat.eq_zero_or_pos j with rfl|e
  · exact Nat.le_refl _
  exact Nat.le_of_not_gt fun k => h ⟨_,e,m,Nat.le_of_lt k⟩

theorem error447 (l : n≤447) (y : Nat) : excess n y≤tag (errorWord n) :=
  error_bound_of_return (return_of_timely (fun x h i m => timely447 x h i (by omega))) y

end Collatz.DropScan
