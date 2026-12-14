import CollatzAnalysis.SeriesTransfer

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# Positive score survives at critical bias

The chance of winning goes to zero. Its first moment in
$1+S_n$ decreases to a strictly positive number. To see
this, first keep ballot words with bounded affine offset.
The two summable costs of assigning them to winning rivals
are the time spent near the boundary and the number of
extra falls. A rival's terminal credit covers the assigned
word's credit.
-/

variable {z r : ℝ}

theorem capital_packing (hz : 0<z) (hr : 0<r) (K n : ℕ) :
    assets z (capped K) n ≤
      K*exp r*smooth (shrink z r) (spread (visits z r) (capital z)) n := by
  refine le_trans (score_packing hz K n) ?_
  rw [smooth,mul_sum]
  apply sum_le_sum
  intro g _
  rw [spread,mul_sum,mul_sum]
  apply sum_le_sum
  intro m _
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (visits_front hz hr m g) (by positivity)) (capital_nonneg hz _)) ?_
  rw [shrink,mul_pow]
  exact le_of_eq (by ring)

theorem reserve_pos (hz : 0<z) (d : drift z=0) : 0<reserve z := by
  obtain ⟨r,hr,l,b,t⟩ := critical_rates hz d
  obtain ⟨K,c,hc,g⟩ := budget_floor hz d hr l
  let B := ((K:ℝ)+1)*exp r
  have hB : 0<B := by unfold B;positivity
  have a := visits_nonneg hz r
  have p := capital_nonneg hz
  have u (m : ℕ) :
      c/B ≤ smooth (shrink z r) (spread (visits z r) (capital z)) (1+m) := by
    rw [div_le_iff₀ hB,mul_comm]
    exact ((g m).trans (capital_packing hz hr K _)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (exp_pos r).le)
        (smooth_nonneg (shrink_pos hz _).le (spread_nonneg a p) _))
  have hv : 0<1/(tilt z r-1) := by have := sub_pos.mpr t;positivity
  refine lt_of_lt_of_le (show (0:ℝ)< (1-shrink z r)*(c/B)/(1/(tilt z r-1)) from
    div_pos (mul_pos (sub_pos.mpr b) (div_pos hc hB)) hv) ?_
  apply le_ciInf
  intro n
  rw [div_le_iff₀ hv,mul_comm (capital z n)]
  exact spread_transfer (shrink_pos hz _).le b.le a p (capital_anti hz d) (visits_sum hz hr t) u n

end

end CollatzAnalysis.Survival
