import CollatzAnalysis.MovingGrid

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# The power of heights first seen at a given time

For any fixed positive power the grid limit survives passage
to the actual integer table, even in a fraction of a period.
The threshold for a positive constant agrees with that for
the winning fraction. The convergence rate here applies to
approximating the constant by finite ratio means.
-/

def firstMean (s : ℝ) := testLimit (odds_positive s) (clipped s)

def discovery (s : ℝ) (N n : ℕ) := Powers.mass s (actual N n)

variable {s c : ℝ} {N n : ℕ} {A : ℕ → ℕ}

theorem periods_le (N n : ℕ) : spanPeriods N n≤N :=
  div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))

theorem start_positive (h : 0<spanPeriods N n) : 0<N := by
  exact_mod_cast h.trans_le (periods_le N n)

theorem predicted_mean (hs : 0<s) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    Tendsto (fun n => Powers.mass s (due (A n) n)/layerScale s (A n) n)
      atTop (𝓝 (firstMean s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [grid_uniform (odds_positive s) hc he,h] with n l q
  rw [Real.dist_eq,grid_identity (start_positive (hc.trans_le q))]
  exact l _ _ _ q (periods_le ..) hs

theorem discovery_limit (hs : 0<s) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    Tendsto (fun n => discovery s (A n) n/layerScale s (A n) n)
      atTop (𝓝 (firstMean s)) := by
  let D := fun n => discovery s (A n) n/layerScale s (A n) n
  let P := fun n => Powers.mass s (due (A n) n)/layerScale s (A n) n
  suffices t : Tendsto (fun n => D n-P n) atTop (𝓝 0) by
    have e : Tendsto P atTop (𝓝 (firstMean s)) := predicted_mean hs hc h
    simpa only [sub_add_cancel,zero_add] using t.add e
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (scaled_strip s hc h)
  filter_upwards [h] with n q
  have f := layerScale_pos s (start_positive (hc.trans_le q)) n
  unfold D P
  rw [Real.dist_eq,sub_zero,← sub_div,abs_div,abs_of_pos f]
  exact div_le_div_of_nonneg_right (prediction_error hs.le (A n) n).2 f.le

theorem first_positive (a : criticalPower<s) : 0<firstMean s := by
  have hs := criticalPower_pos.trans a
  apply test_pos (odds_positive s) (above_power_drift a) (clipped_test hs)
  intro b g
  exact div_pos (sub_pos.mpr (rpow_lt_one g.1 g.2 (by positivity))) (by positivity)

theorem first_zero (hs : 0<s) (a : s≤criticalPower) : firstMean s=0 := by
  have d : drift (powerOdds s)≤0 := by
    rcases a.eq_or_lt with rfl|l
    · exact zero_power_drift.le
    exact (below_power_drift l).le
  rw [firstMean,test_dead _ d (clipped_test hs)]
  simp [clipped]

theorem first_rate (a : criticalPower<s) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ r<1 ∧ ∀ m : ℕ,
      |testMean (odds_positive s) (clipped s) m-firstMean s|≤C*r^(m+1) := by
  obtain ⟨C,r,b,d,q,t⟩ := freeze_rate (odds_positive s) (above_power_drift a)
  exact ⟨C,r,b,d,q,fun m =>
    (uniform_error _ (clipped_test (criticalPower_pos.trans a)) m).trans (t m)⟩

def finiteMean (s : ℝ) (n : ℕ) := testMean (odds_positive s) (clipped s) n

theorem finite_tendsto (hs : 0<s) :
    Tendsto (finiteMean s) atTop (𝓝 (firstMean s)) :=
  test_converges (odds_positive s) (clipped_test hs)

theorem finite_mem (hs : 0<s) (n : ℕ) : finiteMean s n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Law.ge _ fun w _ => (clipped_test hs _ (barrier_mem w)).1,
   Law.le _ fun w _ => (clipped_test hs _ (barrier_mem w)).2⟩

theorem finite_anti (hs : 0<s) : Antitone (finiteMean s) := by
  intro m n l
  unfold finiteMean testMean
  rw [← prefix_mean _ l (fun w => clipped s (barrier w))]
  apply Law.mono
  intro w _
  have q := barrier_le (w.take m) (w.drop m)
  rw [List.take_append_drop] at q
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (rpow_le_rpow (barrier_mem _).1 q (by positivity)) _) (by positivity)

theorem first_le_finite (hs : 0<s) (n : ℕ) : firstMean s≤finiteMean s n :=
  (finite_anti hs).le_of_tendsto (finite_tendsto hs) n

theorem finite_start (s : ℝ) (hs : 0<s) : finiteMean s 0=1/(1+s) := by
  have e : Live [] := by
    simp [Live,Loss,Wins,Prefer,Collatz.walk,orbit,oddCount]
  rw [finiteMean,testMean,draw_zero,clipped,barrier,ite_eq_left e]
  simp [earlier,previous,Real.zero_rpow (by positivity : s+1≠0)]

end

end CollatzAnalysis.Survival
