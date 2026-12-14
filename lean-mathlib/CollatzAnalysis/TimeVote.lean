import CollatzAnalysis.TimeCut
import Collatz.DiscoveryHeight

/-!
# A prediction from the exact discovery time

A time rule can accept or reject the entire new column. It can
be different for every table. Compare any such rule with the
integer test applied at the moment of discovery. The symmetric
difference splits into a disjoint sum over first arrivals.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset
open Collatz.FirstRows (atStep)

/-- Keep the discoveries passing the moving integer test. -/
def moving (N : ℕ) : ℕ → Finset ℕ
  | 0 => destinations N 0
  | t+1 => moving N t ∪ (fresh N t).filter (atStep N (t+1) ·)

/-- A forecast based only on the first column. -/
def forecast (N : ℕ) (vote : ℕ → Bool) : ℕ → Finset ℕ
  | 0 => if vote 0 then destinations N 0 else ∅
  | t+1 => forecast N vote t ∪ (if vote (t+1) then fresh N t else ∅)

theorem table_step (N t : ℕ) : destinations N t ∪ fresh N t = destinations N (t+1) := by
  unfold fresh
  ext y
  rw [mem_union,Finset.mem_sdiff]
  have h : y∈destinations N t → y∈destinations N (t+1) := fun e => table_sub N t e
  tauto

theorem moving_sub (N t : ℕ) : moving N t ⊆ destinations N t := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih =>
    rw [moving,← table_step N t]
    exact union_subset_union ih (filter_subset ..)

theorem forecast_sub (N : ℕ) (vote : ℕ → Bool) (t : ℕ) :
    forecast N vote t ⊆ destinations N t := by
  induction t with
  | zero => simp [forecast]; split <;> simp
  | succ t ih =>
    rw [forecast,← table_step N t]
    apply union_subset_union ih
    split <;> simp

theorem disjoint_fresh {N t : ℕ} {a b : Finset ℕ}
    (h : a ⊆ destinations N t) (e : b ⊆ fresh N t) : Disjoint a b := by
  rw [disjoint_left]
  intro y x z
  exact (Finset.mem_sdiff.mp (e z)).2 (h x)

theorem tally_add {a b : Finset ℕ} (h : Disjoint a b) :
    tally (a ∪ b) = tally a + tally b := sum_union h

theorem tally_moving (N t : ℕ) : tally (moving N t) = atDiscovery N t := by
  induction t with
  | zero => simp [moving,atDiscovery,tally_table]
  | succ t ih =>
    rw [moving,tally_add (disjoint_fresh (moving_sub N t) (filter_subset ..)),ih]
    simp only [atDiscovery,sum_range_succ,Nat.cast_add,Nat.cast_sum,tally,atStep,
      decide_eq_true_eq,add_assoc]

theorem forecast_cut {k t : ℕ} (N : ℕ) (h : k ≤ t) :
    forecast N (fun j => decide (j≤k)) t = destinations N k := by
  have yes (i : ℕ) (e : i≤k) :
      forecast N (fun j => decide (j≤k)) i = destinations N i := by
    induction i with
    | zero => simp [forecast]
    | succ i ih =>
      simp only [forecast,ih (Nat.le_of_succ_le e),decide_eq_true_eq,ite_eq_left e,table_step]
  induction t,h using Nat.le_induction with
  | base => exact yes k le_rfl
  | succ t e ih =>
    simp only [forecast,ih,decide_eq_true_eq,ite_eq_right (by omega : ¬t+1≤k),union_empty]

theorem mismatch_step {N t : ℕ} {a b c d : Finset ℕ}
    (h : a ⊆ destinations N t) (u : b ⊆ destinations N t)
    (r : c ⊆ fresh N t) (s : d ⊆ fresh N t) :
    mismatch (a∪c) (b∪d) = mismatch a b + mismatch c d := by
  have e : (a∪c) ∩ (b∪d) = a ∩ b ∪ c ∩ d := by
    ext y
    have v : y ∈ a → y ∈ d → False := fun z w => disjoint_left.mp (disjoint_fresh h s) z w
    have w : y ∈ b → y ∈ c → False := fun z w => disjoint_left.mp (disjoint_fresh u r) z w
    simp only [mem_inter,mem_union]
    tauto
  rw [mismatch_eq,e,tally_add (disjoint_fresh h r),tally_add (disjoint_fresh u s),
    tally_add (disjoint_fresh (Subset.trans inter_subset_left h) (Subset.trans inter_subset_left r)),
    mismatch_eq,mismatch_eq]
  ring

noncomputable def movingStep (N i : ℕ) := freshBelow N i (speed*(i+1:ℕ))

theorem movingStep_eq (N i : ℕ) :
    tally ((fresh N i).filter (atStep N (i+1) ·)) = movingStep N i := by
  simp only [tally,atStep,decide_eq_true_eq,sum_filter,movingStep,freshBelow,own_cut]

theorem step_miss (N i : ℕ) (v : Bool) :
    mismatch (if v then fresh N i else ∅) ((fresh N i).filter (atStep N (i+1) ·)) =
      if v then freshTotal N i-movingStep N i else movingStep N i := by
  have h : tally (fresh N i) = freshTotal N i := rfl
  have e : tally ∅ = 0 := by simp [tally]
  cases v <;> simp [mismatch_eq,e,h,movingStep_eq]
  ring

theorem vote_miss (N t : ℕ) (v : ℕ → Bool) :
    mismatch (forecast N v t) (moving N t) =
      (if v 0 then 0 else (heightSum N 0:ℝ)) +
      ∑ i ∈ range t, if v (i+1) then freshTotal N i-movingStep N i else movingStep N i := by
  induction t with
  | zero =>
    have e : tally ∅ = 0 := by simp [tally]
    rw [forecast,moving,mismatch_eq]
    cases h : v 0 <;> simp [e,tally_table]
    ring
  | succ t ih =>
    have f : (if v (t+1) then fresh N t else ∅) ⊆ fresh N t := by split <;> simp
    rw [forecast,moving,mismatch_step (forecast_sub N v t) (moving_sub N t) f
      (filter_subset ..),ih,step_miss,sum_range_succ,add_assoc]

end CollatzAnalysis.Table
