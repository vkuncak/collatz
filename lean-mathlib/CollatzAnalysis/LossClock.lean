import CollatzAnalysis.CriticalConstant

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# The waiting time for a first loss

A first loss is certain in the limit, yet the mean waiting
time is infinite. The expectation truncated at $n$ splits
into equal leading contributions from losses already seen
and paths still in play. Given survival to $n$, the chance
of surviving to a fixed multiple $a\ge1$ of that time tends
to $1/\sqrt a$.
-/

def elapsedLoss (z : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ((i:ℝ)+1)*mass z Multiplier.Fresh (i+1)

variable {z : ℝ}

theorem elapsed_split (hz : 0<z) (n : ℕ) :
    elapsedLoss z n+(n:ℝ)*wins z n=partialSum (wins z) n := by
  induction n with
  | zero => simp [elapsedLoss,partialSum]
  | succ n ih =>
    unfold elapsedLoss at *
    rw [sum_range_succ,← first_change hz,partial_step,Nat.cast_succ]
    linarith

theorem loss_certain (hz : 0<z) (d : drift z=0) :
    HasSum (fun n => mass z Multiplier.Fresh (n+1)) 1 := by
  have t : share z Live=0 :=
    tendsto_nhds_unique (probability_limit hz live_closed) (critical_vanish hz d)
  simpa only [t,sub_zero] using losses_sum hz

theorem elapsed_limit (hz : 0<z) (d : drift z=0) :
    Tendsto (fun n => elapsedLoss z n/√(n:ℝ)) atTop (𝓝 (rootConstant z)) := by
  have h := (critical_cumulative hz d).sub (critical_exact hz d)
  rw [show rootConstant z*2-rootConstant z=rootConstant z by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← elapsed_split hz]
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

theorem mean_loss_infinite (hz : 0<z) (d : drift z=0) :
    Tendsto (elapsedLoss z) atTop atTop := by
  have a := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply (a.atTop_mul_pos (rootConstant_pos hz d) (elapsed_limit hz d)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def]
  field_simp

theorem continued_survival (hz : 0<z) (d : drift z=0) {a : ℝ} (ha : 1≤a) :
    Tendsto (fun n => wins z (scaledTime a n)/wins z n) atTop (𝓝 (1/√a)) := by
  have j := zero_lt_one.trans_le ha
  have l := rootConstant_pos hz d
  have t := critical_exact hz d
  have e := (t.comp (scaledTime_top j)).div (t.mul (scaledTime_ratio j).sqrt)
    (mul_pos l (sqrt_pos.mpr j)).ne'
  rw [show rootConstant z/(rootConstant z*√a)=1/√a by field_simp] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0,(scaledTime_top j).eventually (eventually_gt_atTop 0)]
    with n hn (g : 0<scaledTime a n)
  simp only [Pi.div_apply,Function.comp_def,Real.sqrt_div (Nat.cast_nonneg _)]
  have b : 0<√(scaledTime a n:ℝ) := by positivity
  field_simp

end

end CollatzAnalysis.Survival
