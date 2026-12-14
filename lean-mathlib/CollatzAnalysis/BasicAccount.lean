import CollatzAnalysis.CountCuts

/-!
# Reducing arbitrarily large periods to a finite range

Choose the least **recorded** cut $m$. It need not be the least
integer on the cycle. It plays two roles. All the payments are
bounded using $m$, and we can start the elementary climb estimate
at an actual cut of size $m$. This gives, for at most 97 visits,
$$
    0<\Lambda <333/m,\qquad P < 2^{68}(\log_2(m+1)+2).
$$
Marshall's estimate now applies as in `LandingLog.period_lt`.
Two continued-fraction comparisons then force at least one
recorded cut small enough for the finite window calculation.
This entire reduction is independent of the binary search.
-/

namespace CollatzAnalysis.Lap

open Collatz Ledger Windows Gelfond

theorem least_entry {r : List Entry} (ne : r ≠ []) :
    ∃ a ∈ r, ∀ b ∈ r, a.value≤b.value := by
  induction r with
  | nil => exact False.elim (ne rfl)
  | cons e l ih =>
    by_cases nil : l=[]
    · exact ⟨e,List.mem_cons_self,by simp [nil]⟩
    obtain ⟨a,m,h⟩ := ih nil
    rcases le_total e.value a.value with d|d
    · refine ⟨e,List.mem_cons_self,?_⟩
      intro b mem
      rcases List.mem_cons.mp mem with rfl|f
      · exact le_rfl
      · exact d.trans (h b f)
    · refine ⟨a,List.mem_cons_of_mem _ m,?_⟩
      intro b mem
      rcases List.mem_cons.mp mem with rfl|f
      · exact d
      · exact h b f

theorem payment_bound {e : Entry} (big : 2048≤e.value) :
    payment e * e.value ≤ 2001/1000 := by
  have h : (2048:ℝ)≤e.value := by exact_mod_cast big
  rw [payment,div_mul_eq_mul_div,div_le_iff₀ (by linarith only [h] : 0<(e.value:ℝ)-1)]
  linarith only [h]

theorem pay_at_least {r : List Entry} {m : ℕ} (big : 2048≤m)
    (low : ∀ e ∈ r, m≤e.value) :
    (r.map payment).sum * m ≤ (2001/1000:ℝ)*r.length := by
  induction r with
  | nil => simp
  | cons e r ih =>
    have a := low e List.mem_cons_self
    have b := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a)
      (show 0≤payment e by
        have h : (2048:ℝ)≤e.value := by exact_mod_cast big.trans a
        exact div_nonneg (by norm_num) (by linarith only [h]))).trans (payment_bound (big.trans a))
    have c := ih (fun f m => low f (List.mem_cons_of_mem _ m))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul]
    linarith only [b,c]

set_option exponentiation.threshold 3000 in
theorem base_height {x n : ℕ} (small : x+1≤2^(n+1)) :
    Bound x ((1000*n:ℕ):ℤ) := by
  have a := Nat.pow_le_pow_left small 1000
  have h := Nat.pow_le_pow_right (by decide : 0<2)
    (show 585*height (x%27)≤1755 from Nat.mul_le_mul_left 585 (ht_le _))
  apply scaled_nat.mpr
  refine Nat.le_trans (Nat.mul_le_mul h a) ?_
  rw [← Nat.pow_mul,← Nat.pow_add,show 1755+(n+1)*1000=1000*n+2755 by omega,
    Nat.pow_add]
  exact Nat.mul_le_mul_left _ (by decide +kernel)

theorem from_powers {R B j : ℕ}
    (h : (1000*R+2000)*200^j≤B*317^j) :
    (R:ℝ)+2≤(B/1000:ℝ)*rate^j := by
  have a : (1000*(R:ℝ)+2000)*200^j≤B*317^j := by exact_mod_cast h
  rw [rate,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [a]

theorem basic_control {x n : ℕ} (high : Large x) (small : x+1≤2^(n+1)) :
    Controls x 0 (n+2) := by
  intro e j ok path
  have h := from_powers (Entry.later ok high (base_height small) path)
  push_cast at h
  linarith only [h]

set_option maxRecDepth 4000
set_option exponentiation.threshold 400

/-- Growth from the least cut, with no search involved. -/
theorem Account.growth {P O J M : ℕ} {r : List Entry} (a : Account P O J r M)
    (few : J≤97) {m : Entry} (mem : m∈r) :
    (P:ℝ)<2^68*((Nat.log 2 (m.value+1):ℝ)+2) := by
  let n := Nat.log 2 (m.value+1)
  let D : ℝ := n+2
  have d : 2≤D := by unfold D; simp
  have pos : 0≤D := by linarith
  have fresh : ∀ e ∈ r, e.value<m.value+1 → Controls e.value 0 D := by
    intro e belongs small
    exact basic_control (a.good e belongs).2.2.1
      (le_trans (by omega : e.value+1≤m.value+1) (Nat.lt_pow_succ_log_self (by decide) _).le)
  have hit : 0<below (m.value+1) r := below_pos.mpr ⟨m,mem,by omega⟩
  have h := a.total pos fresh hit
  have j : (J:ℝ)≤97 := by exact_mod_cast few
  have c : rate^(1+(J-below (m.value+1) r)) ≤ rate^97 :=
    pow_le_pow_right₀ rate_one (by omega)
  have f := mul_le_mul_of_nonneg_left c (show 0≤D/(117/200) by positivity)
  have g := mul_le_mul_of_nonneg_right j pos
  have num : (194:ℝ)+rate^97/(117/200)<83/317*2^68 := by norm_num [rate]
  have bound := mul_le_mul_of_nonneg_right num.le pos
  change (P:ℝ)<2^68*D
  generalize rate^97=z at f bound
  linarith only [h,j,d,g,f,bound]

theorem Account.small_value {P O J M : ℕ} {r : List Entry} (a : Account P O J r M)
    (few : J≤97) {m : Entry} (mem : m∈r) (low : ∀ e ∈ r, m.value≤e.value) :
    Lam P O*m.value < 333 := by
  have big := a.base.trans (a.good m mem).1
  have h := pay_at_least big low
  rw [a.size] at h
  have pos : (0:ℝ)<m.value := by exact_mod_cast (show 0<m.value by omega)
  have j : (J:ℝ)≤97 := by exact_mod_cast few
  linarith only [h,j,mul_lt_mul_of_pos_right a.price pos]

theorem Account.reduction {P O J M : ℕ} {r : List Entry} (a : Account P O J r M)
    (few : J≤97) : P<2^77 ∧ 0<below (2^90) r := by
  obtain ⟨m,mem,low⟩ := least_entry a.nonempty
  have g := a.growth few mem
  have s := a.small_value few mem low
  have big := a.base.trans (a.good m mem).1
  have pos : (0:ℝ)<m.value := by exact_mod_cast (show 0<m.value by omega)
  have p : P<2*10^100 := by
    apply LandingLog.period_lt a.odd a.subset pos
    · rw [abs_of_pos a.gap,le_div_iff₀ pos]
      exact s.le
    have h := Real.natLog_le_logb (m.value+1) 2
    rw [← Real.log_div_log,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
    linarith only [g,h]
  have u := mul_lt_mul_of_pos_right (Farey.middle a.gap p) pos
  have v : (m.value:ℝ)+1<2^350 := by linarith only [u,s]
  have l : Nat.log 2 (m.value+1)<350 :=
    Nat.log_lt_of_lt_pow (by omega) (by exact_mod_cast v)
  have e : (Nat.log 2 (m.value+1):ℝ)<350 := by exact_mod_cast l
  have b : (P:ℝ)<2^77 := by linarith only [g,e]
  have j : P<2^77 := by exact_mod_cast b
  have z := mul_lt_mul_of_pos_right (Farey.large a.gap j) pos
  have short : (m.value:ℝ)<2^90 := by linarith only [z,s]
  exact ⟨j,below_pos.mpr ⟨m,mem,by exact_mod_cast short⟩⟩

end CollatzAnalysis.Lap
