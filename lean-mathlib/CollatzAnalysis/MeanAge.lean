import CollatzAnalysis.TailRatios
import CollatzAnalysis.StirlingCenter

/-!
# Mean height and mean time left

For each high entry record when it first appeared. Assign one
unit to that entry for each step remaining at that time. A
single ratio compares actual heights with actual times in the
same table. No appearance is counted twice, even if it has
many possible sources.
-/

namespace CollatzAnalysis.Table

open Finset Real Filter Topology Visits

noncomputable def highSet (N t : ℕ) (X : ℝ) :=
  (destinations N t).filter (fun y : ℕ => X≤y)

noncomputable def remaining (N t : ℕ) (X : ℝ) :=
  ∑ y ∈ highSet N t X, (unused N t y:ℝ)

theorem both_sums {N : ℕ} {X : ℝ} (p : 0<N) (b : 0<X/N) (t : ℕ) :
    upperSum N t (log (X/N)) = tally (highSet N t X) ∧
    N*exp (log (X/N))*(unusedSum N t (exp (log (X/N))):ℝ) = X*remaining N t X := by
  have r : N*exp (log (X/N))=X := by
    rw [exp_log b,mul_div_cancel₀ _ (by positivity : (N:ℝ)≠0)]
  simp only [upperSum,tally,highSet,sum_filter,r,unusedSum,remaining,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_zero,and_self]

variable {N : ℕ → ℕ} {X : ℕ → ℝ}

theorem Fits.time_height (p : Fits N)
    (top : Tendsto (fun t => X t/(N t:ℝ)) atTop atTop)
    (u : ∀ᶠ t in atTop, X t ≤ N t * exp (speed*t)) :
    Tendsto (fun t => tally (highSet (N t) t (X t)) / (X t*remaining (N t) t (X t)))
      atTop (𝓝 speed) := by
  have b := top.eventually (eventually_gt_atTop 0)
  have h : ∀ᶠ t in atTop, log (X t/(N t:ℝ)) ≤ speed*t := by
    filter_upwards [p.pos,b,u] with t a g e
    rw [log_le_iff_le_exp g,div_le_iff₀ (by positivity : 0<(N t:ℝ)),mul_comm]
    exact e
  apply (p.through_center (tendsto_log_atTop.comp top) h).congr'
  filter_upwards [p.pos,b] with t a g
  rw [Function.comp_apply,(both_sums a g t).1,(both_sums a g t).2]

theorem Fits.mean_time (p : Fits N) :
    Tendsto (fun t => unusedMean (N t) t (exp (speed*t))/width t)
      atTop (𝓝 (√(2*spread/π)/speed)) := by
  obtain ⟨K,u,_,l,_⟩ := central_unconditional
  have a : 0<K := by linarith
  have top := tendsto_natCast_atTop_atTop.const_mul_atTop speed_pos
  have b := enough_below (x:=fun t => speed*t) (Eventually.of_forall fun _ => le_rfl)
  have w := (p.unused_ratio b top l).mul (center_occupation peak_value)
  have d := w.div (p.center_count l) (by positivity)
  rw [← scale_value]
  rw [show K*(scaleAt (√(2/(3*π)))/speed)/(K/2)=
    2*scaleAt (√(2/(3*π)))/speed by have := speed_pos;field_simp] at d
  apply d.congr'
  filter_upwards [p.pos,b.top.eventually (eventually_gt_atTop 0)] with t h r
  rw [Pi.div_apply,timeStock,scaledCount,unusedMean]
  have := width_pos t
  by_cases e : count (N t) t (exp (speed*t))=0
  · simp [e]
  field_simp

end CollatzAnalysis.Table
