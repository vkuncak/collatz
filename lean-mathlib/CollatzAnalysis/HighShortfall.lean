import CollatzAnalysis.HighValues

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# The difference table for the entire upper band

Use t itself as the variable. The excess loss in a
whole band is a sum of shifted single-layer shortfalls.
The last layer has the highest degree, and contributes
one to the top difference.
-/

def bandExcess (d t : ℕ) : ℚ := excessLoss d t

def abundant (d t : ℕ) : ℚ := ∑ i ∈ range (d+1), (t.choose i:ℚ)

def bandLoss (d t : ℕ) : ℚ := losses d t

def startTime (d : ℕ) := threshold d + d

theorem start_increases : Monotone startTime :=
  fun _ _ p => Nat.add_le_add (threshold_mono p) p

theorem start_late (d : ℕ) : d < startTime d := by
  have h : 0 < threshold d := by unfold threshold Fibers.cap; positivity
  unfold startTime
  omega

theorem abundance_rows {d t : ℕ} (l : d<t) :
    abundant d t = (Peaks.highRows t d).card := by
  simp [Peaks.high_count l,abundant]

theorem abundance_step (d t : ℕ) :
    abundant (d+1) (t+1)=abundant (d+1) t+abundant d t := by
  unfold abundant
  rw [sum_range_succ', sum_range_succ' (fun i => (t.choose i:ℚ)) (d+1)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,Nat.choose_zero_right,sum_add_distrib]
  ring

theorem diff_succ_eq {f g : ℕ → ℚ} (p : ∀ n, f (n+1)=f n+g n) (k n : ℕ) :
    diff (k+1) f n = diff k g n := by
  induction k generalizing n with
  | zero =>
    rw [diff_step,diff_zero,diff_zero,p]
    ring
  | succ k ih =>
    rw [diff_step (k+1),ih,ih,diff_step]

theorem abundance_top (d t : ℕ) : diff d (abundant d) t=1 := by
  induction d with
  | zero => simp [diff_zero,abundant]
  | succ d ih => rw [diff_succ_eq (abundance_step d),ih]

theorem diff_ext_tail {f g : ℕ → ℚ} {t u : ℕ}
    (e : ∀ i, f (t+i)=g (u+i)) (k : ℕ) : diff k f t = diff k g u := by
  induction k generalizing t u with
  | zero => simpa only [Nat.add_zero,diff_zero] using e 0
  | succ k ih =>
    rw [diff_step,diff_step,ih e,ih (u:=u+1) (t:=t+1)]
    intro i
    rw [Nat.add_assoc,Nat.add_assoc]
    exact e _

theorem diff_additive {f g : ℕ → ℚ} (k t : ℕ) :
    diff k (fun n => f n+g n) t = diff k f t + diff k g t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [diff_step,ih,ih,diff_step,diff_step k g]
    ring

theorem bandExcess_three (t : ℕ) : bandExcess 3 t=0 := by
  suffices excessLoss 3 t=0 by simp [bandExcess,this]
  apply sum_eq_zero
  intro i h
  have l : i≤2 := by have := mem_range.mp h; omega
  rw [deficitCount,through_three l,Nat.sub_self]

theorem add_last (b t : ℕ) :
    bandExcess (b+4) t=bandExcess (b+3) t+shortfall b (t-(b+4)) := by
  unfold bandExcess excessLoss shortfall
  rw [sum_range_succ,Nat.cast_add]

theorem short_difference {t b : ℕ} (l : startTime (b+4)≤t) (k : ℕ) :
    diff k (bandExcess (b+4)) t =
      diff k (bandExcess (b+3)) t + diff k (shortfall b) (t-(b+4)) := by
  have z := (start_late _).trans_le l
  have h : bandExcess (b+4) = fun n => bandExcess (b+3) n + shortfall b (n-(b+4)) :=
    funext (add_last b)
  rw [h,diff_additive]
  congr 1
  apply diff_ext_tail
  intro i
  rw [show t+i-(b+4)=t-(b+4)+i by omega]

theorem excess_top {b t : ℕ} (p : startTime (b+4) ≤ t) :
    diff (b+1) (bandExcess (b+4)) t = 1 := by
  induction b generalizing t with
  | zero =>
    rw [short_difference p,shortfall_diff (by unfold startTime at p;omega),diff_step,diff_zero,
      bandExcess_three,bandExcess_three]
    norm_num
  | succ b ih =>
    have l : startTime (b+4)≤t :=
      (start_increases (Nat.le_succ (b+4))).trans p
    rw [short_difference p,shortfall_diff (by unfold startTime at p;omega),diff_step,
        ih (l.trans (Nat.le_succ _)),ih l]
    norm_num

theorem excess_polynomial (b : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree=b+1 ∧ P.leadingCoeff = 1/((b+1).factorial:ℚ) ∧
      ∀ n : ℕ, P.eval (n:ℚ) = bandExcess (b+4) (startTime (b+4)+n) :=
  leading_from_diff one_ne_zero fun _ l => excess_top l

theorem band_excess_high {d t : ℕ} (l : startTime (d+2)≤t) :
    diff (d+1) (bandExcess (d+2)) t=0 := by
  obtain rfl|rfl|⟨b,rfl⟩ : d=0 ∨ d=1 ∨ ∃ b, d=b+2 := by
    by_cases q : d≤1
    · omega
    · exact Or.inr (Or.inr ⟨d-2,by omega⟩)
  · have z : ∀ n, bandExcess 2 n=0 := by
      intro n
      unfold bandExcess excessLoss
      rw [sum_eq_zero]
      · rfl
      · intro i h
        have u : i≤2 := by have := mem_range.mp h; omega
        rw [deficitCount,through_three u,Nat.sub_self]
    rw [diff_step,diff_zero,z,z,sub_zero]
  · rw [diff_step,diff_step,diff_step,diff_zero,bandExcess_three,bandExcess_three,bandExcess_three]
    ring
  · exact higher_zero (d:=b+1) (N:=startTime (b+4))
      (fun u h => by rw [diff_step,excess_top (h.trans (Nat.le_succ _)),excess_top h,sub_self])
      (by omega) l

theorem loss_decompose {d t : ℕ} (l : d+1<t) :
    bandLoss (d+1) t =
      abundant d (t-1) + (bandExcess (d+1) t - (↑(d+1):ℚ)) := by
  rw [abundance_rows (by omega : d<t-1),bandLoss,bandExcess]
  have e := congrArg (Nat.cast (R:=ℚ)) (top_losses l)
  push_cast at e ⊢
  linarith

theorem loss_top {d t : ℕ} (l : startTime (d+2)≤t) :
    diff (d+1) (bandLoss (d+2)) t=1 := by
  have hi := (start_late _).trans_le l
  let f n := abundant (d+1) (n-1)
  let g n := bandExcess (d+2) n - (↑(d+2):ℚ)
  have e : ∀ i, bandLoss (d+2) (t+i) = f (t+i) + g (t+i) :=
    fun i => loss_decompose (d:=d+1) (t:=t+i) (by omega)
  have p : ∀ i, f (t+i) = abundant (d+1) (t-1+i) := by
    intro i
    unfold f
    rw [show t+i-1=t-1+i by omega]
  have q : ∀ k u, diff (k+1) g u=diff (k+1) (bandExcess (d+2)) u := by
    intro k
    induction k with
    | zero =>
      intro u
      rw [diff_step,diff_step,diff_zero,diff_zero]
      unfold g
      ring
    | succ k ih =>
      intro u
      rw [diff_step,ih,ih,diff_step (k+1)]
  rw [diff_ext_tail (g:=fun n => f n+g n) (u:=t) e,diff_additive,
    diff_ext_tail p,q,band_excess_high l,abundance_top,add_zero]

theorem loss_polynomial (d : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree=d+1 ∧ P.leadingCoeff = 1/((d+1).factorial:ℚ) ∧
      ∀ n : ℕ, P.eval (n:ℚ) = bandLoss (d+2) (startTime (d+2)+n) :=
  leading_from_diff one_ne_zero fun _ l => loss_top l

end

end CollatzAnalysis.Collisions
