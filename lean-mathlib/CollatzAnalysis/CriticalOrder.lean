import CollatzAnalysis.CriticalVariance

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# Inverse square root survival at the threshold

These two finite estimates work at every positive horizon.
The constants are chosen to keep the proof short. The
lower bound uses the positive limit of the score left in play.
-/

variable {z : ℝ}

theorem sqrt_sum {u : ℕ → ℝ} {C : ℝ} (hc : 0≤C)
    (h : ∀ n : ℕ, 0<n → u n*√(n:ℝ) ≤ C) (n : ℕ) :
    partialSum u (n+1) ≤ u 0+2*C*√(n:ℝ) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partial_step _ (n+1)]
    have a : 0<√((n+1:ℕ):ℝ) := by positivity
    have e : 1≤2*(√((n+1:ℕ):ℝ)-√(n:ℝ))*√((n+1:ℕ):ℝ) := by
      have f := sq_sqrt (Nat.cast_nonneg (α:=ℝ) (n+1))
      simp only [Nat.cast_add,Nat.cast_one] at f ⊢
      nlinarith [sq_nonneg (√((n:ℝ)+1)-√(n:ℝ)),sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
    have g : u (n+1)≤2*C*(√((n+1:ℕ):ℝ)-√(n:ℝ)) := by
      apply le_of_mul_le_mul_right _ a
      nlinarith [h (n+1) (by omega),mul_le_mul_of_nonneg_left e hc]
    linarith

def scaleFactor (z : ℝ) := 2+2*ceilingFactor z

theorem critical_second (hz : 0<z) (d : drift z=0) {n : ℕ} (hn : 0<n) :
    1+(kappa-1)*partialSum (wins z) n ≤ scaleFactor z*√(n:ℝ) := by
  have p : 0≤ceilingFactor z := by unfold ceilingFactor;positivity
  have a : 0≤partialSum (wins z) n :=
    sum_nonneg (fun _ _ => mass_nonneg hz Live _)
  have g : partialSum (wins z) n ≤ 1+2*ceilingFactor z*√(n:ℝ) := by
    have t := sqrt_sum (u:=wins z) p (fun _ => critical_upper hz d) n
    rw [wins_zero hz,partial_step] at t
    exact le_trans (le_add_of_nonneg_right (mass_nonneg hz Live n)) t
  have q : 1≤√(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  unfold scaleFactor
  nlinarith [kappa_bounds.2]

theorem critical_lower (hz : 0<z) (d : drift z=0) {n : ℕ} (hn : 0<n) :
    reserve z ^ 2 / scaleFactor z ≤ wins z n * √(n:ℝ) := by
  rw [div_le_iff₀ (by unfold scaleFactor ceilingFactor;positivity),mul_assoc,mul_comm _ (scaleFactor z)]
  exact (capital_square hz d n).trans
    (mul_le_mul_of_nonneg_left (critical_second hz d hn) (mass_nonneg hz Live _))

theorem critical_order (hz : 0<z) (d : drift z=0) :
    ∃ a b : ℝ, 0<a ∧ ∀ n : ℕ, 0<n → wins z n * √(n:ℝ) ∈ Set.Icc a b := by
  exact ⟨_,_,div_pos (pow_pos (reserve_pos hz d) 2)
    (by unfold scaleFactor ceilingFactor;positivity : 0<scaleFactor z),
    fun _ h => ⟨critical_lower hz d h,critical_upper hz d h⟩⟩

end

end CollatzAnalysis.Survival
