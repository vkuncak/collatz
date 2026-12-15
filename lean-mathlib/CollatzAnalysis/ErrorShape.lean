import CollatzAnalysis.ErrorLaw

/-!
# Near equality in the inverse bound

The penalty charges for a worse initial multiplier, time
left unused and prefixes missing the maximum possible
weight. A reverse bound makes these three tests sufficient
as well as necessary. The start is the actual minimum.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

theorem pay_lower {q : ℝ} (p : 0<q) {w : Word} {i : ℕ}
    (a : q*prefixPay w i≤1) :
    wave (phase3 q) i ≤ q*prefixPay w i+(if q*prefixPay w i≤1/3 then (1:ℝ) else 0) := by
  split
  · exact (wave_bounds ..).2.trans (le_add_of_nonneg_left (mul_pos p (prefix_pos ..)).le)
  · rename_i g
    rw [pay_exact p a (lt_of_not_ge g),add_zero]

theorem turn_lower {q : ℝ} (p : 0<q) {w : Word}
    (a : ∀ i, i<w.length → q*prefixPay w i≤1) :
    turns (phase3 q) w.length ≤ q*allPay w + thinCount q w := by
  rw [allPay,thinCount,Nat.cast_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i l
  simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    pay_lower p (a _ (mem_range.mp l))

theorem turn_upper (x : ℝ) {m n : ℕ} (g : m≤n) :
    turns x n ≤ turns x m+((n:ℝ)-m) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le g
  unfold turns
  rw [sum_range_add]
  gcongr
  simpa using sum_le_sum (s:=range i) (fun j _ => (wave_bounds x (m+j)).2)

theorem error_round (n y : ℕ) :
    (2:ℝ)^n*y/profile n y < (excess n y:ℝ)+leastInput n y+1 := by
  have e : excess n y+leastInput n y=profileStart n y :=
    Nat.sub_add_cancel (input_bounds n y).1
  have h : 2^n*y<(excess n y+leastInput n y+1)*profile n y := by
    rw [e]
    exact (Nat.div_lt_iff_lt_mul (profile_pos' n y)).mp (Nat.lt_succ_self _)
  rw [div_lt_iff₀ (pos_profile n y)]
  exact_mod_cast h

theorem lower_paid {n y : ℕ} {w : Word} (a : Line w (leastInput n y) y)
    (l : w.length ≤ n) :
    payRatio n y w * allPay w ≤
      4*(excess n y:ℝ)+4*(1-payRatio n y w)*leastInput n y+5 := by
  have d := error_round n y
  rw [ratio_endpoint n a] at d
  have q := payRatio_pos n y w
  have m := pay_cap a l (le_refl _)
  unfold prefixPay at m
  rw [List.take_length] at m
  have g := congrArg (fun z : ℝ => payRatio n y w*z) (all_pay_cost w)
  linarith only [d,m,g,q]

theorem wave_error {n y : ℕ} {w : Word} (a : Line w (leastInput n y) y)
    (l : w.length ≤ n) :
    turns (phase3 (payRatio n y w)) n ≤ 4*(excess n y:ℝ) + (9/2)*penalty n y w+5 := by
  have h := turn_lower (payRatio_pos n y w)
    (fun i g => pay_cap (i:=i) a l (Nat.le_of_lt g))
  have z := turn_upper (phase3 (payRatio n y w)) l
  have m := mul_nonneg (sub_nonneg.mpr (ratio_le a l))
    (show (0:ℝ)≤leastInput n y by positivity)
  have k : (w.length:ℝ) ≤ n := by exact_mod_cast l
  simp only [penalty]
  linarith only [h,z,k,m,lower_paid a l]

theorem turns_along {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ℕ → ℝ) :
    Tendsto (fun i : ℕ => turns (x i) (n i)/n i) atTop (𝓝 mean3) := by
  rw [Metric.tendsto_nhds]
  intro ε g
  obtain ⟨K,_,h⟩ := turns_uniform (ε:=ε/2) (by linarith)
  obtain ⟨N,v⟩ := exists_nat_gt (max 0 (2*K/ε))
  filter_upwards [hn.eventually (eventually_ge_atTop N)] with i hi
  have r := v.trans_le (show (N:ℝ) ≤ n i by exact_mod_cast hi)
  have p : (0:ℝ) < n i := (le_max_left ..).trans_lt r
  have d := (div_lt_iff₀ g).mp ((le_max_right ..).trans_lt r)
  rw [Real.dist_eq,div_sub' p.ne',abs_div,abs_of_pos p,div_lt_iff₀ p]
  have s := h (x i) (n i)
  rw [mul_comm mean3] at s
  linarith

theorem shape_iff {n y : ℕ → ℕ} {w : ℕ → Word} (hn : Tendsto n atTop atTop)
    (a : ∀ i, Line (w i) (leastInput (n i) (y i)) (y i))
    (l : ∀ i, (w i).length ≤ n i) :
    Tendsto (fun i => (excess (n i) (y i):ℝ)/n i) atTop (𝓝 slope3) ↔
      Tendsto (fun i => penalty (n i) (y i) (w i)/n i) atTop (𝓝 0) := by
  have g := turns_along hn (fun i => phase3 (payRatio (n i) (y i) (w i)))
  have z (k : ℝ) : Tendsto (fun i => k/(n i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  constructor
  · intro h
    have r := ((z 1).add g).sub (h.const_mul 4)
    rw [zero_add,slope3_eq,sub_self] at r
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
    · exact fun i => div_nonneg (penalty_nonneg (a i) (l i)) (by positivity)
    intro i
    simp only [← mul_div_assoc,← add_div,← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [error_wave (a i) (l i)]
  intro h
  have r := (((g.sub (h.const_mul (9/2))).sub (z 5))).div_const 4
  have u := ((z 1).add g).div_const 4
  have m : mean3/4=slope3 := by linarith [slope3_eq]
  rw [mul_zero,sub_zero,sub_zero,m] at r
  rw [zero_add,m] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le r u
  · intro i
    simp only [← mul_div_assoc,← sub_div]
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [wave_error (a i) (l i)]
  intro i
  simp only [← add_div]
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [error_wave (a i) (l i), penalty_nonneg (a i) (l i)]

end CollatzAnalysis.Survival
