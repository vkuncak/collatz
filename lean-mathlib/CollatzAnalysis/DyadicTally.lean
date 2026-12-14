import CollatzAnalysis.MovingFactor

/-!
# A finite sum of tail counts

Use thresholds X, 2X, ..., 2^(m−1)X. For a single y the
sum of thresholds y reaches is at most twice y. Summing the
same inequality in the other order gives a lower bound on
the total weight above the original cutoff.
-/

namespace CollatzAnalysis.Table

open Real Finset Filter Topology Visits

theorem dyadic_cost {X : ℝ} (p : 0≤X) (y : ℝ) (m : ℕ) :
    (∑ j ∈ range m, if 2^j*X ≤ y then 2^j*X else 0) ≤ 2^m*X := by
  induction m with
  | zero => simp [p]
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    have : 0≤2^m*X := by positivity
    split <;> linarith

theorem dyadic_charge {X : ℝ} (p : 0≤X) (y : ℝ) (m : ℕ) :
    (∑ j ∈ range m, if 2^j*X ≤ y then 2^j*X else 0) ≤
      2*(if X≤y then y else 0) := by
  induction m with
  | zero =>
    rw [range_zero,sum_empty]
    split <;> linarith
  | succ m ih =>
    rw [sum_range_succ]
    by_cases e : 2^m*X ≤ y
    · have a : X≤y := (le_mul_of_one_le_left p (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans e
      rw [ite_eq_left e,ite_eq_left a]
      linarith [dyadic_cost p y m]
    rwa [ite_eq_right e,add_zero]

theorem dyadic_total (A : Finset ℕ) {X : ℝ} (p : 0≤X) (m : ℕ) :
    (∑ j ∈ range m, 2^j*X*((A.filter fun y : ℕ => 2^j*X≤y).card:ℝ)) ≤
      2*tally (A.filter fun y : ℕ => X≤y) := by
  have h := sum_le_sum (s:=A) (fun y _ => dyadic_charge p (y:ℝ) m)
  rw [sum_comm,← mul_sum,← sum_filter] at h
  rw [tally]
  apply le_trans _ h
  apply sum_le_sum
  intro j _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem early_lower : ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
    c*width (4*n)*432^n*(large n).card ≤ tally (over 1 n (4*n)) := by
  obtain ⟨c,p,s⟩ := early_uniform
  refine ⟨c/8,by positivity,?_⟩
  filter_upwards [s,base_many] with n e h
  let m := ⌊c*width (4*n)⌋₊ + 1
  have w : c*width (4*n)≤m := (Nat.lt_floor_add_one (c*width (4*n))).le.trans (by simp [m])
  have u : ∑ _j ∈ range m, (432:ℝ)^n*(large n).card/4 ≤
      ∑ j ∈ range m, (2:ℝ)^j * 432^n * (over (2^j) n (4*n)).card := by
    apply sum_le_sum
    intro j jlt
    have t : (j:ℝ)≤c*width (4*n) :=
      Nat.le_floor_iff (mul_nonneg p.le (width_pos _).le) |>.mp (Nat.le_of_lt_succ (mem_range.mp jlt))
    have r := e j t
    unfold raised at r
    have d := (le_div_iff₀ (by positivity : (0:ℝ)<(large n).card)).mp r
    linarith only [mul_le_mul_of_nonneg_left d (by positivity : (0:ℝ)≤432^n)]
  have k := dyadic_total (destinations (256^n) (4*n)) (by positivity : (0:ℝ)≤432^n) m
  have z : over 1 n (4*n) = (destinations (256^n) (4*n)).filter (fun y : ℕ => 432^n≤(y:ℝ)) := by
    simp [over]
  rw [z]
  rw [sum_const,card_range,nsmul_eq_mul] at u
  have y := u.trans k
  have b := mul_le_mul_of_nonneg_right w (by positivity : (0:ℝ)≤432^n*(large n).card)
  linarith only [y,b]

end CollatzAnalysis.Table
