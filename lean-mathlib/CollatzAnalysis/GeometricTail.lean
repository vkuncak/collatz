import CollatzAnalysis.SavingSplit

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier

/-!
# Summing errors with a polynomial factor

The result for sequences applies at any natural degree $k$.
If the differences are bounded by $A(n+1)^k b^n$, choose
$a<1$ with $b≤a^{k+1}$. Sum the geometric series after
using $n+1$ copies of $a^n$ to bound each linear factor.
-/

theorem geom_point {a : ℝ} (ha : 0<a) (la : a<1) (n : ℕ) :
    ((n:ℝ)+1)*a^n ≤ 1/(1-a) := by
  rw [le_div_iff₀ (by linarith)]
  suffices ((n:ℝ)+1)*a^n*(1-a) ≤ 1-a^(n+1) from
    this.trans (sub_le_self _ (by positivity))
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h : a^(n+1)≤a^n := by rw [pow_succ];exact mul_le_of_le_one_right (by positivity) la.le
    have t := mul_le_mul_of_nonneg_right h
      (show 0≤((n:ℝ)+1)*(1-a) by have := sub_pos.mpr la;positivity)
    rw [pow_succ a (n+1)]
    linarith

theorem absorb_poly {b a : ℝ} {k : ℕ} (hb : 0<b) (ha : 0<a) (la : a<1)
    (c : b≤a^(k+1)) (n : ℕ) :
    ((n:ℝ)+1)^k*b^n ≤ (1/(1-a))^k*a^n := by
  calc
    _ ≤ ((n:ℝ)+1)^k*(a^(k+1))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le c _) (by positivity)
    _ = (((n:ℝ)+1)*a^n)^k*a^n := by
      rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n k,Nat.add_mul,
        Nat.one_mul,pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (geom_point ha la n) k) (by positivity)

theorem tail_sequence {u : ℕ → ℝ} {L A b a : ℝ} {k : ℕ}
    (lim : Tendsto u atTop (𝓝 L)) (p : 0≤A)
    (hb : 0<b) (ha : 0<a) (la : a<1) (c : b≤a^(k+1))
    (step : ∀ n : ℕ, u n-u (n+1)≤A*((n:ℝ)+1+1)^k*b^(n+1)) (n : ℕ) :
    u n-L≤A/(1-a)^(k+1)*a^(n+1) := by
  let D := A/(1-a)^(k+1)
  have de : D*(1-a)=A*(1/(1-a))^k := by
    unfold D
    have := sub_pos.mpr la
    rw [pow_succ,div_pow,one_pow]
    field_simp
  have m : Monotone (fun i => u i-D*a^(i+1)) := by
    apply monotone_nat_of_le_succ
    intro i
    have g := mul_le_mul_of_nonneg_left (absorb_poly hb ha la c (i+1)) p
    push_cast at g
    rw [pow_succ a (i+1)]
    linarith [step i,congrArg (· * a^(i+1)) de]
  have h := lim.sub (((tendsto_pow_atTop_nhds_zero_of_lt_one ha.le la).mul_const a).const_mul D)
  simp only [zero_mul,mul_zero,sub_zero,← pow_succ] at h
  exact sub_le_comm.mp (m.ge_of_tendsto h n)

theorem survival_error {z a : ℝ} (P : SavingRate z)
    (ha : 0<a) (la : a<1) (c : P.b≤a^5) (n : ℕ) :
    0≤wins z n-share z Live ∧
      wins z n-share z Live ≤ 5/(1-a)^5*a^(n+1) := by
  have hz : 0<z := lt_of_lt_of_le (by norm_num) P.bias
  have h : Tendsto (wins z) atTop (𝓝 (share z Live)) := probability_limit hz live_closed
  exact ⟨sub_nonneg.mpr ((wins_le hz).le_of_tendsto h n),
    tail_sequence (k:=4) h (by norm_num : (0:ℝ)≤5) P.positive ha la c
      (first_step_error P) n⟩

theorem exponential_error {z : ℝ} (hz : 0<z) (d : 0<drift z) :
    ∃ a : ℝ, 0<a ∧ a<1 ∧ ∀ n : ℕ, 0≤wins z n-share z Live ∧
      wins z n-share z Live ≤ 5/(1-a)^5*a^(n+1) := by
  obtain ⟨P⟩ := saving_rate hz d
  have f : ContinuousAt (fun t : ℝ => t^5) 1 := by fun_prop
  have g : ∀ᶠ x : ℝ in 𝓝[<] 1, x<1 := self_mem_nhdsWithin
  have l : P.b<(1:ℝ)^5 := by simpa using P.slow
  obtain ⟨a,la,h,k⟩ := (g.and (eventually_nhdsWithin_of_eventually_nhds
    ((lt_mem_nhds (by norm_num : (0:ℝ)<1)).and (f.eventually (lt_mem_nhds l))))).exists
  exact ⟨a,h,la,survival_error P h la k.le⟩

end

end CollatzAnalysis.Survival
