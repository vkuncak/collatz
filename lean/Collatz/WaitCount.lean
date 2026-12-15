import Collatz.Timely
import Collatz.RecordCount

/-!
# How many starts still need work?

A word is growing (`BandRecord.Growing`) if its
multiplier exceeds one at **every** positive prefix.
The strict sign is harmless, since a positive power
of two cannot be a power of three. Under our first-drop
condition, the growing words pick out exactly the starts
that are still waiting (`DropScan.Waiting`). For $d\ge2$
the representatives 0 and 1 already fail the word test.

Take the full range $2\le x<2^d$. Its waiting rows
are a list (`DropScan.waitingRows`). Do not build this
list at 64 bits. Instead group the growing words by
their number of falls. The two binary lifts add one fall
and zero falls respectively. This is exactly the count
(`BandRecord.sizeAt`) from the record search.

For 64 steps we get **27,542,195,013,871,668** growing
words. The next lessons supply the missing first-drop
hypothesis. This count concerns the work left by one
particular test. A meeting with a smaller start could
already settle some of these rows.
-/

namespace Collatz.DropScan
open WordGrowth WordComparison Lesson BandRecord

variable {x t d k b : Nat}

def Waiting (d x : Nat) := 2≤x ∧ ∀ i≤d, x≤walk i x

instance (d x : Nat) : Decidable (Waiting d x) := by
  unfold Waiting
  infer_instance

def waitingRows (d : Nat) := (List.range' 0 (2^d)).filter fun x => decide (Waiting d x)

theorem unequal (h : 0<t) (b : Nat) : 2^t≠3^b := by
  have e : 2^t%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)
  intro q
  rw [q,odd_three_pow] at e
  contradiction

theorem grows_above (p : Growing d x) : BeforeDrop x d := by
  intro i l
  rcases Nat.eq_zero_or_pos i with rfl|e
  · exact Nat.le_refl _
  exact Nat.le_of_not_gt (fun z => Nat.not_lt_of_ge
    (Nat.le_of_lt (p _ l e)) (drops z))

theorem waiting_iff (l : 2≤d) (g : ∀ x, 2≤x → ∀ i≤d, Timely x i) :
    Waiting d x ↔ Growing d x := by
  constructor
  · rintro ⟨h,u⟩ i m p
    exact Nat.lt_of_le_of_ne (g x h i m (fun j v => u j (by omega))) (unequal p _)
  intro r
  refine ⟨?_,grows_above r⟩
  have a := r 2 l (by decide)
  apply Nat.le_of_not_gt
  intro low
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> revert a <;> decide

theorem waiting_tree (l : 2≤d) (g : ∀ x, 2≤x → ∀ i≤d, Timely x i) :
    waitingRows d=tree d d := by
  rw [waitingRows,tree_eq]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, late_possible (by omega : 0<d) (Nat.le_refl d),waiting_iff l g]

theorem waiting_count (l : 2≤d) (g : ∀ x, 2≤x → ∀ i≤d, Timely x i) :
    (waitingRows d).length=sizeAt d d := by
  rw [waiting_tree l g,sizeAt_eq,starts,List.length_map]

theorem count64 : sizeAt 64 64=27542195013871668 ∧ sizeAt 64 47=757930439168126 := by
  decide +kernel

end Collatz.DropScan
