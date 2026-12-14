import CollatzAnalysis.GapCharge
import CollatzAnalysis.TimeVote

/-!
# What an arbitrary column rule can save

An entry discovered at step $i+1$ lies in the new layer of
the table. Its prediction depends on just that step. A
choice for every layer partitions the errors into disjoint
sets. The best rule can even be chosen after looking at the
entire table.

The price of improving the prefix rule is controlled by the
smaller of two bounds, one near the boundary and one far
away. We can sum their minimum on the square-root scale.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

noncomputable def voteBill (N k i : ℕ) (v : Bool) :=
  if v then freshTotal N i-freshBelow N i (speed*k)
  else freshBelow N i (speed*k)

theorem fixed_start (N k : ℕ) : fixedCut N 0 k = destinations N 0 := by
  apply filter_true_of_mem
  intro y h
  have e : destinations N 0 = range N := by
    ext z
    simp only [destinations,List.mem_toFinset,Collatz.FirstRows.all_seen,mem_range,
      Nat.le_zero]
    simp [Collatz.orbit]
  rw [e] at h
  rw [← own_cut]
  apply lt_of_lt_of_le (Nat.cast_lt.mpr (mem_range.mp h))
  exact le_mul_of_one_le_right (by positivity)
    (one_le_exp_iff.mpr (mul_nonneg speed_pos.le (by positivity)))

theorem fixed_step (N k i : ℕ) (v : Bool) :
    mismatch (if v then fresh N i else ∅)
      ((fresh N i).filter fun y => 16^k*y^4 < 27^k*N^4) = voteBill N k i v := by
  have h : tally (fresh N i) = freshTotal N i := rfl
  have e : tally ∅ = 0 := by simp [tally]
  have f : tally ((fresh N i).filter fun y => 16^k*y^4 < 27^k*N^4) =
      freshBelow N i (speed*k) := by
    simp only [freshBelow,tally,sum_filter,own_cut]
  cases v <;> simp [voteBill,mismatch_eq,e,h,f]
  ring

theorem fixed_vote (N k t : ℕ) (v : ℕ → Bool) :
    mismatch (forecast N v t) (fixedCut N t k) =
      (if v 0 then 0 else (heightSum N 0:ℝ)) + ∑ i ∈ range t, voteBill N k i (v (i+1)) := by
  induction t with
  | zero =>
    have e : tally ∅ = 0 := by simp [tally]
    rw [forecast,fixed_start,mismatch_eq]
    cases h : v 0 <;> simp [e,tally_table]
    ring
  | succ t ih =>
    have f : (if v (t+1) then fresh N t else ∅) ⊆ fresh N t := by split <;> simp
    have g : fixedCut N (t+1) k = fixedCut N t k ∪
        ((fresh N t).filter fun y => 16^k*y^4 < 27^k*N^4) := by
      unfold fixedCut
      rw [← table_step N t,filter_union]
    have b : fixedCut N t k ⊆ destinations N t := filter_subset ..
    rw [forecast,g,mismatch_step (forecast_sub N v t) b f
      (filter_subset ..),ih,fixed_step,sum_range_succ,add_assoc]

theorem prefix_vote (N : ℕ) {k t : ℕ} (h : k≤t) :
    distance N t k = ∑ i ∈ range t, voteBill N k i (decide (i<k)) := by
  rw [distance,← forecast_cut N h,fixed_vote,ite_eq_left (by simp),zero_add]
  rfl

noncomputable def lighter (N k : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (voteBill N k i true ≤ voteBill N k i false)

noncomputable def leastBill (N t k : ℕ) :=
  mismatch (forecast N (lighter N k) t) (fixedCut N t k)

theorem least_bill (N t k : ℕ) (v : ℕ → Bool) :
    leastBill N t k ≤ mismatch (forecast N v t) (fixedCut N t k) := by
  rw [leastBill,fixed_vote,fixed_vote,lighter,ite_eq_left rfl]
  apply add_le_add
  · split <;> positivity
  apply sum_le_sum
  intro i _
  rw [lighter]
  cases v (i+1) <;> by_cases h : voteBill N k i true ≤ voteBill N k i false
  all_goals simp [decide_eq_true,h,le_of_not_ge]

theorem least_prefix (N : ℕ) {k t : ℕ} (h : k≤t) :
    leastBill N t k ≤ distance N t k := by
  rw [distance,← forecast_cut N h]
  apply least_bill

theorem prefix_column {N : ℕ} (p : 0<N) (k i : ℕ) :
    |voteBill N k i (decide (i<k))/(N:ℝ)^2 - side k i| ≤ 4*bill N (i+1) := by
  have u := abs_le.mp (fresh_total_error p i)
  have v := abs_le.mp (fresh_below_error p i (speed*k))
  have w := split_gain i (speed*k)
  simp only [voteBill,decide_eq_true_eq,side,abs_le]
  split
  · rw [sub_div]
    constructor <;> linarith
  constructor <;> linarith

theorem gain_column {N : ℕ} (p : 0<N) (k i : ℕ) (v : Bool) :
    (voteBill N k i (decide (i<k)) - voteBill N k i v)/(N:ℝ)^2 ≤
      gainRoom k i + 10*bill N (i+1) := by
  have h := abs_le.mp (prefix_column p k i)
  have u := abs_le.mp (fresh_total_error p i)
  have b : 0 ≤ bill N (i+1) := by unfold bill;positivity
  have z : 0 ≤ gainRoom k i := le_max_right ..
  have m : 2*side k i-added i ≤ gainRoom k i := le_max_left ..
  by_cases g : decide (i<k) = v
  · rw [g,sub_self,zero_div];positivity
  have a : voteBill N k i (decide (i<k)) + voteBill N k i v = freshTotal N i := by
    cases v <;> cases d : decide (i<k) <;> simp [d] at g ⊢ <;> simp [voteBill]
  rw [← a,add_div] at u
  rw [sub_div]
  linarith

/-!
## A common bound for two rules

The hypothesis on the vote holds both for the prefix rule
and for a rule minimizing the error. We pay for the larger
of the two one-sided errors in each column.
-/

theorem cost_columns (K : ℝ) {N k t : ℕ} (p : 0<N) (u : k≤t)
    (v : ℕ → Bool) (noWorse : mismatch (forecast N v t) (fixedCut N t k) ≤ distance N t k) :
    |mismatch (forecast N v t) (fixedCut N t k)/(N:ℝ)^2 -
      speed*K*∑ i ∈ range t, chance k i| ≤
      ∑ i ∈ range t, combined K k i + 28*bill N t := by
  let b (i : ℕ) := combined K k i + 14*bill N (i+1)
  have h : ∑ i ∈ range t, b i ≤ ∑ i ∈ range t, combined K k i + 28*bill N t := by
    unfold b
    rw [sum_add_distrib,← mul_sum]
    have q := bill_sum N t
    rw [← mul_sum] at q
    linarith
  have upper (i : ℕ) :
      voteBill N k i (decide (i<k))/(N:ℝ)^2 - speed*K*chance k i ≤ b i ∧
      speed*K*chance k i - voteBill N k i (v (i+1))/(N:ℝ)^2 ≤ b i := by
    have r := abs_le.mp (prefix_column p k i)
    have j := gain_column p k i (v (i+1))
    rw [sub_div] at j
    have g := (gain_bounds k i).1
    have m : 0 ≤ bill N (i+1) := by unfold bill;positivity
    have z := abs_le.mp (le_refl |side k i-speed*K*chance k i|)
    unfold b combined
    constructor <;> linarith
  apply le_trans _ h
  rw [abs_le]
  constructor
  · have d := sum_le_sum (s:=range t) (fun i _ => (upper i).2)
    rw [sum_sub_distrib,← mul_sum,← sum_div] at d
    rw [fixed_vote,add_div]
    have m : 0 ≤ (if v 0 then 0 else (heightSum N 0:ℝ))/(N:ℝ)^2 :=
      div_nonneg (by split <;> positivity) (by positivity)
    linarith only [d,m]
  have g := div_le_div_of_nonneg_right noWorse (by positivity : (0:ℝ)≤(N:ℝ)^2)
  rw [prefix_vote N u] at g
  have d := sum_le_sum (s:=range t) (fun i _ => (upper i).1)
  rw [sum_sub_distrib,← mul_sum,← sum_div] at d
  linarith only [d,g]

end CollatzAnalysis.Table
