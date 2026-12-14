import CollatzAnalysis.CriticalOrder

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# The slope before taking a limit

Changing the rise probability changes the weight of each
word but leaves the winning test unchanged. At zero drift
the logarithmic derivative of a word probability is just
its score divided by the fall probability.
-/

variable {p : ℝ}

theorem monomial_slope (hp : 0<p) (lp : p<1) (h k : ℕ) :
    HasDerivAt (fun x : ℝ => x^h*(1-x)^k)
      (p^h*(1-p)^k*((h:ℝ)/p-k/(1-p))) p := by
  have q := sub_pos.mpr lp
  have a := (hasDerivAt_id' p).pow h
  have b := ((hasDerivAt_id' p).const_sub (1:ℝ)).pow k
  convert a.mul b using 1
  simp only [Pi.pow_apply]
  rcases h with _|h <;> rcases k with _|k <;>
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,Nat.succ_sub_one,pow_succ,
      Nat.zero_sub,pow_zero] <;> field_simp <;> ring

theorem pattern_slope (hp : 0<p) (lp : p<1) (c : p*kappa=1) (w : Word) :
    HasDerivAt (fun x => wt (odds x) w) (wt (odds p) w * (score w/(1-p))) p := by
  have q := sub_pos.mpr lp
  have t : ones w≤w.length := List.count_le_length
  have e : (ones w:ℝ)/p-((w.length-ones w:ℕ):ℝ)/(1-p) = score w/(1-p) := by
    rw [Nat.cast_sub t,score]
    field_simp
    linarith [congrArg ((ones w:ℝ)*·) c]
  rw [wt_odds lp,← e]
  refine (monomial_slope hp lp _ _).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds lp] with x hx
  exact wt_odds hx w

theorem finite_slope (hp : 0<p) (lp : p<1) (c : p*kappa=1) (n : ℕ) :
    HasDerivAt (fun x => wins (odds x) n)
      ((capital (odds p) n-wins (odds p) n)/(1-p)) p := by
  unfold wins capital assets mass
  rw [← sum_sub_distrib,Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro w _
  convert pattern_slope hp lp c w using 1
  ring

theorem limiting_slope (hp : 0<p) (lp : p<1) (c : p*kappa=1) :
    Tendsto (fun n => deriv (fun x => wins (odds x) n) p)
      atTop (𝓝 (reserve (odds p)/(1-p))) := by
  have hz := odds_pos hp lp
  have d : drift (odds p)=0 := by rw [drift,odds_rise lp,c,sub_self]
  simp_rw [(finite_slope hp lp c _).deriv]
  simpa using ((capital_limit hz d).sub (critical_vanish hz d)).div_const (1-p)

end

end CollatzAnalysis.Survival
