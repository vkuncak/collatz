import CollatzAnalysis.ErrorShape
import Collatz.WorstRow

/-!
An upper bound uniform over targets also bounds the actual
maximum in core Lean. The matching lower bound holds at
any sufficiently large winning deadline. An unbounded
sequence of deadlines can be used instead of all integers.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

theorem worst_rate {ε : ℝ} (e : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (worstError n:ℝ) ≤ (slope3+ε)*n := by
  filter_upwards [uniform_inverse_error e] with n h
  exact h (worstTarget n)

theorem tight_along {n : ℕ → ℕ} (h : Tendsto n atTop atTop)
    (a : ∀ᶠ i in atTop, Live (lowWord (n i)) ∨ Live (errorWord (n i))) :
    Tendsto (fun i => (worstError (n i):ℝ)/n i) atTop (𝓝 slope3) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  have p : 0 < ε/2 := by linarith
  filter_upwards [a,h.eventually (eventually_gt_atTop 0),h.eventually (large_rate p),
    h.eventually (worst_rate p)] with i b pos lo hi
  obtain ⟨y,_,k⟩ := lo 0 b
  have u : (excess (n i) y:ℝ) ≤ worstError (n i) := by
    exact_mod_cast (worst_spec (n i)).2.1 y
  have d : (0:ℝ)<n i := by positivity
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ d,sub_lt_iff_lt_add,div_lt_iff₀ d]
  constructor <;> linarith [mul_pos e d]

theorem linear_needs_rows {c : ℝ} (p : 0<c) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ y, c*n ≤ (excess n y:ℝ) → A*n < leastInput n y := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((A+1)/c)
  obtain ⟨K,h⟩ := error_source q
  filter_upwards [eventually_gt_atTop K] with n hn
  intro y b
  have g : (q:ℝ)*excess n y ≤ (leastInput n y:ℝ)+K := by exact_mod_cast h n y
  have s : (K:ℝ)<n := by exact_mod_cast hn
  have d := mul_lt_mul_of_pos_right ((div_lt_iff₀ p).mp hq) ((Nat.cast_nonneg K).trans_lt s)
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg q)]

theorem along_row (x : ℕ) :
    Tendsto (fun n : ℕ => (excess n (walk n x):ℝ)/n) atTop (𝓝 0) := by
  have u : Tendsto (fun n : ℕ => (fixedCap x:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
  · intro n; dsimp; positivity
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast cap_error (x:=x) (Nat.le_refl n) rfl

end CollatzAnalysis.Survival
