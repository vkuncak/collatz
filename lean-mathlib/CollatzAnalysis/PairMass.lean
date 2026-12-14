import CollatzAnalysis.PairLabel

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# Total weight of first meetings with prescribed data

Charge a pair of words the square root of the product
of their probabilities. This symmetric quantity can
pay for an original row whenever its weight is no
greater than either of the two word weights.
-/

def bridge (z : ℝ) (u v : Word) := √(wt z u * wt z v)
def paid (z : ℝ) (s : PairData) (u v : Word) :=
  if Encounter u v ∧ label u v=s then bridge z u v else 0

def pairs (n : ℕ) (s : PairData) :=
  ((words n) ×ˢ (words n)).filter fun t =>
    Encounter t.1 t.2 ∧ label t.1 t.2=s

def joint (z : ℝ) (n : ℕ) (s : PairData) :=
  ∑ t ∈ pairs n s, bridge z t.1 t.2

def branch (z : ℝ) (n : ℕ) (s : PairData) (i j : Bool) :=
  ∑ u ∈ words n, ∑ v ∈ words n, paid z s (i::u) (j::v)

def unitCost (z : ℝ) (i j : Bool) :=
  if i=j then (if i then riseChance z else fallChance z) else crossChance z

theorem unit_pos {z : ℝ} (hz : 0<z) (i j : Bool) : 0<unitCost z i j := by
  cases i <;> cases j <;> simp [unitCost,riseChance,fallChance,crossChance] <;> positivity

theorem bridge_cons {z : ℝ} (hz : 0<z) (i j : Bool) (u v : Word) :
    bridge z (i::u) (j::v)=unitCost z i j * bridge z u v := by
  unfold bridge
  rw [← sqrt_sq (unit_pos hz i j).le,← sqrt_mul (sq_nonneg _)]
  congr 1
  cases i <;> cases j <;>
    simp [unitCost,riseChance,fallChance,crossChance,div_pow,sq_sqrt hz.le] <;>
    simp only [wt,ones_rise,ones_fall,List.length_cons,pow_succ,div_mul_eq_mul_div] <;> field_simp

theorem joint_sum (z : ℝ) (n : ℕ) (s : PairData) :
    joint z n s=∑ u ∈ words n, ∑ v ∈ words n, paid z s u v := by
  rw [joint,pairs,sum_filter,sum_product]
  rfl

theorem joint_step (z : ℝ) (n : ℕ) (s : PairData) :
    joint z (n+1) s =
      branch z n s false false + branch z n s true true +
      (branch z n s false true + branch z n s true false) := by
  rw [joint_sum,split_words]
  simp only [split_words,sum_add_distrib,branch]
  ring

theorem branch_wrong {z : ℝ} {n : ℕ} {s : PairData} {i j : Bool}
    (bad : ¬(s.diff%2=0 ↔ i=j)) : branch z n s i j=0 := by
  apply sum_eq_zero
  intro u _
  apply sum_eq_zero
  intro v _
  rw [paid,ite_eq_right]
  rintro ⟨_,rfl⟩
  exact bad (offset_even ..)

theorem branch_bound {z : ℝ} (hz : 0<z) (n : ℕ) (i j : Bool) (t : PairData) :
    branch z n (extendPair i j t) i j≤unitCost z i j * joint z n t := by
  rw [branch,joint_sum,mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  unfold paid
  split
  · next h =>
      have a := (extend_injective i j) ((label_cons ..).symm.trans h.2)
      rw [ite_eq_left ⟨h.1.tail,a⟩,bridge_cons hz]
  split
  · exact mul_nonneg (unit_pos hz i j).le (sqrt_nonneg _)
  simp

theorem branch_cases (z : ℝ) (n : ℕ) (s : PairData) (i j : Bool) :
    branch z n s i j=0 ∨ ∃ t, s=extendPair i j t := by
  by_cases h : ∃ t, s=extendPair i j t
  · exact Or.inr h
  left
  apply sum_eq_zero
  intro u _
  apply sum_eq_zero
  intro v _
  rw [paid,ite_eq_right]
  exact fun a => h ⟨label u v,a.2.symm.trans (label_cons ..)⟩

variable {z : ℝ}

def estimate (P : Prices z) (n : ℕ) :=
  ∀ s, joint z n s ≤ 2*speed P^n * shield P (place s) (imbalance s)

theorem estimate_start (P : Prices z) : estimate P 0 := by
  intro s
  rw [joint_sum]
  simp only [words,sum_singleton,pow_zero,mul_one,paid]
  split
  · next h =>
      rw [← h.2]
      have a := (shield_range P (place (label [] [])) (imbalance (label [] []))).1
      have x : place (label [] [])=0 := by simp [place,label,Multiplier.offset,C]
      rw [outer_small P (by rw [x,abs_zero];exact P.size.le)] at a
      simp only [bridge,wt,ones,List.count_nil,List.length_nil,pow_zero,div_one,
        one_mul,sqrt_one]
      linarith [P.half]
  exact mul_nonneg (by norm_num) (shield_pos ..).le

theorem branch_price {P : Prices z} {n : ℕ} (e : estimate P n)
    (s : PairData) (i j : Bool) {w : ℝ} (hw : 0≤w)
    (h : ∀ t, s=extendPair i j t → shield P (place t) (imbalance t)≤w) :
    branch z n s i j≤2*speed P^n * (unitCost z i j*w) := by
  have hz : 0<z := by linarith [P.bias]
  have u := unit_pos hz i j
  have b := (speed_range P).1
  rcases branch_cases z n s i j with q|⟨t,rfl⟩
  · rw [q]
    positivity
  apply (branch_bound hz n i j t).trans
  rw [mul_left_comm (2*speed P^n)]
  exact mul_le_mul_of_nonneg_left
    ((e t).trans (mul_le_mul_of_nonneg_left (h t rfl) (by positivity))) u.le

theorem step_match_bound {P : Prices z} {n : ℕ} (e : estimate P n) (s : PairData)
    (even : s.diff%2=0)
    (valid : 1/2≤|imbalance s| ∨ (imbalance s=0 ∧ 1/2≤|place s|)) :
    joint z (n+1) s ≤ 2*speed P^(n+1) * shield P (place s) (imbalance s) := by
  rw [joint_step,branch_wrong (i:=false) (j:=true) (by simp [even]),
    branch_wrong (i:=true) (j:=false) (by simp [even]),zero_add,add_zero]
  have a := branch_price e s false false (shield_pos P (place s/2) (imbalance s)).le
    (by rintro t rfl;rw [← (step_even t).1,← (step_even t).2])
  have b := branch_price e s true true
    (shield_pos P ((3*place s+imbalance s)/2) (imbalance s)).le
    (by rintro t rfl;rw [← (step_odd t).1,← (step_odd t).2])
  refine (add_le_add a b).trans ?_
  rw [← mul_add,pow_succ,← mul_assoc,mul_assoc (2*speed P^n)]
  have h := (speed_range P).1
  exact mul_le_mul_of_nonneg_left (pay_match P (imbalance_bound s) valid) (by positivity)

theorem step_mismatch_bound {P : Prices z} {n : ℕ} (e : estimate P n) (s : PairData)
    (odd : s.diff%2≠0) :
    joint z (n+1) s ≤ 2*speed P^(n+1) * shield P (place s) (imbalance s) := by
  rw [joint_step,branch_wrong (i:=false) (j:=false) (by simp [odd]),
    branch_wrong (i:=true) (j:=true) (by simp [odd]),zero_add,zero_add]
  have t := (speed_range P).1
  have f (i j : Bool) (h : i≠j) :
      branch z n s i j≤2*speed P^n *
        (crossChance z*((2*P.k)^P.t*outer P (place s))) := by
    have a : 0<P.k := by linarith [P.margin]
    have b := (outer_range P (place s)).1
    have c : unitCost z i j=crossChance z := by rw [unitCost,ite_eq_right h]
    rw [← c]
    exact branch_price e s i j (by positivity)
      (by rintro u rfl;exact shift_cost P (step_different h u) _)
  refine (add_le_add (f false true (by decide)) (f true false (by decide))).trans ?_
  rw [← mul_add,← two_mul,← mul_assoc 2 (crossChance z),pow_succ,← mul_assoc 2 (speed P^n),
    mul_assoc (2*speed P^n)]
  exact mul_le_mul_of_nonneg_left (pay_mismatch P _ _) (by positivity)

theorem joint_decay (P : Prices z) (n : ℕ) : estimate P n := by
  induction n with
  | zero => exact estimate_start P
  | succ n ih =>
    intro s
    rcases (pairs (n+1) s).eq_empty_or_nonempty with h|⟨⟨u,v⟩,h⟩
    · rw [joint,h,sum_empty]
      have a := (speed_range P).1
      exact mul_nonneg (by positivity) (shield_pos ..).le
    by_cases g : s.diff%2=0
    · simp only [pairs,mem_filter,mem_product,mem_words] at h
      apply step_match_bound ih s g
      rw [← h.2.2]
      exact label_valid h.2.1 (by have := h.1.1;intro l;rw [l] at this;simp at this)
    exact step_mismatch_bound ih s g

theorem first_meet_exp {z : ℝ} (hz : 0<z) (d : 0<drift z) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ n s, joint z n s ≤ 2*ρ^n := by
  obtain ⟨P⟩ := prices_exist hz d
  have a := (speed_range P).1
  refine ⟨_,a,(speed_range P).2.1,fun n s => (joint_decay P n s).trans ?_⟩
  exact mul_le_of_le_one_right (by positivity)
    ((shield_range P _ _).2.1.trans (outer_range ..).2)

end

end CollatzAnalysis.Survival
