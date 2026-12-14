import CollatzAnalysis.DiscoveryMean

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# A bound that gains one factor per extra binary digit

Use the shifted grid result on a constant random variable.
Its distribution function error can be as large as one,
but the bound still decays with the number of periods.
It estimates a layer by the finite integral mean at exactly
the same depth. No limit in the depth is used.
-/

variable {s R v : ℝ} {N n : ℕ}

theorem single_grid (g : 0≤v ∧ v<1) (hs : 0<s) (p : 0<R) (a : R≤N)
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |grid N R s b v-clipped s b|≤2/R := by
  let L := draw (odds_positive s) 0
  have h (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      |L.mean (fun _ => below u v)-u|≤1 := by
    rw [Law.const]
    exact abs_le.mpr ⟨by linarith [(below_mem u v).1,hu.2],
      by linarith [(below_mem u v).2,hu.1]⟩
  simpa only [Law.const,mul_one] using grid_error L (fun _ => v) (fun _ => g) h hs p a hb

theorem copies_error (hs : 0<s) (a : 0<N) (n : ℕ) :
    |Powers.mass s (due N n)/layerScale s N n-finiteMean s n|≤2/spanPeriods N n := by
  rw [grid_identity a,finiteMean,testMean,← Law.sub]
  refine ((draw (odds_positive s) n).abs_le _).trans ?_
  exact Law.le _ fun w _ =>
    single_grid (endpoint_mem w) hs (periods_pos a n) (periods_le N n) (barrier_mem w)

def normalizedLayer (s : ℝ) (N n : ℕ) := discovery s N n/layerScale s N n

theorem wide_layer (hs : 0<s) (a : 0<N) (n : ℕ) :
    |normalizedLayer s N n-finiteMean s n|≤
      (2+(((n/3)*(n+1):ℕ):ℝ)*riseChance (powerOdds s)^n)/spanPeriods N n := by
  have h := layerScale_pos s a n
  rw [normalizedLayer,add_div,add_comm (2/_),← relative_error s a]
  refine (abs_sub_le _ (Powers.mass s (due N n)/layerScale s N n) _).trans
    (add_le_add ?_ (copies_error hs a n))
  rw [← sub_div,abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right (prediction_error hs.le N n).2 h.le

theorem one_period_span (n : ℕ) : spanPeriods (2^n) n=1 := by
  simp [spanPeriods]

theorem wide_constant (hs : 0<s) :
    ∃ K : ℝ, 0<K ∧ ∀ N n : ℕ, 0<N →
      |normalizedLayer s N n-finiteMean s n|≤K/spanPeriods N n := by
  have f := scaled_strip s (A:=fun n => 2^n) zero_lt_one
    (Eventually.of_forall (fun n => (one_period_span n).ge))
  obtain ⟨B,h⟩ := f.bddAbove_range
  refine ⟨2+|B|,by positivity,?_⟩
  intro N n a
  refine (wide_layer hs a n).trans
    (div_le_div_of_nonneg_right (add_le_add_right ?_ 2) (periods_pos a n).le)
  have t := h (Set.mem_range_self n)
  change edgeBound s (2^n) n/layerScale s (2^n) n≤B at t
  rw [relative_error s (Nat.two_pow_pos _) _,one_period_span,div_one] at t
  exact t.trans (le_abs_self _)

end

end CollatzAnalysis.Survival
