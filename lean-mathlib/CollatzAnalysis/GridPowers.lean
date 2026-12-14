import CollatzAnalysis.CutCurve

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real MeasureTheory Mixing

/-!
# One estimate for all shifted power sums

Average the normalized power on a grid with shift $V$.
Any bound on the discrepancy of $V$ costs at most twice
that bound divided by the span of the grid. The exponent
and the lower cutoff can be chosen arbitrarily.
-/

variable {v t b R s ε : ℝ} {N : ℕ}

theorem piece_layer (a : 0≤v) (ht : t ∈ Set.Ioc (0:ℝ) 1) (hb : b≤1) (hs : 0<s) (p : 0<R) :
    layer (piece s b (v/R)) t = below R v-below (max b (t^s⁻¹)*R) v := by
  have q := rpow_le_one ht.1.le ht.2 (by positivity : 0≤s⁻¹)
  simp only [piece,below,← div_lt_one p,← div_lt_iff₀ p,lt_max_iff]
  split_ifs
  all_goals first | rw [layer_cut (div_nonneg a p.le) ht.1 hs,below]
                   | simp only [layer,Set.indicator,Set.mem_Ioc,ht.1,true_and,
                       not_le.mpr ht.1,ite_false]
  all_goals grind

variable {α : Type} (L : Law α) (V : α → ℝ)

def gridLevels (N : ℕ) (R s b t : ℝ) :=
  (∑ j ∈ range N, levels L (fun i => piece s b ((V i+j)/R)) t)/R

theorem grid_integrable (N : ℕ) (R s b : ℝ) :
    IntegrableOn (gridLevels L V N R s b) (Set.Ioc (0:ℝ) 1) :=
  (integrable_finsetSum (range N) (fun j _ => levels_int L
    (fun i => piece s b ((V i+j)/R)))).div_const R

theorem grid_area (g : ∀ i, 0≤V i ∧ V i<1) (hs : 0<s) (p : 0<R) (N : ℕ) (b : ℝ) :
    (∫ t in Set.Ioc (0:ℝ) 1, gridLevels L V N R s b t) =
      L.mean (fun i => grid N R s b (V i)) := by
  have q (j : ℕ) (i : α) : piece s b ((V i+j)/R) ∈ Set.Icc (0:ℝ) 1 := by
    have d := piece_bounds (add_nonneg (g i).1 (Nat.cast_nonneg j)) hs.le p b
    exact ⟨d.1,d.2.trans (below_mem ..).2⟩
  unfold gridLevels grid
  rw [integral_div,integral_finsetSum (range N) (fun j _ => levels_int L
    (fun i => piece s b ((V i+j)/R))),Law.div,Law.sum]
  exact congrArg (· / R) (sum_congr rfl fun j _ => levels_area L (q j))

theorem grid_cut (g : ∀ i, 0≤V i ∧ V i<1) (hs : 0<s) (p : 0<R)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (hb : b≤1) (N : ℕ) :
    gridLevels L V N R s b t =
      L.mean (fun i => (pointCount N R (V i)-pointCount N (max b (t^s⁻¹)*R) (V i))/R) := by
  simp only [gridLevels,levels,pointCount,Law.div,Law.sub,Law.sum,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← Law.sub]
  exact L.cong fun i _ => piece_layer (add_nonneg (g i).1 (Nat.cast_nonneg j)) ht hb hs p

theorem grid_error (g : ∀ i, 0≤V i ∧ V i<1)
    (e : ∀ u ∈ Set.Icc (0:ℝ) 1, |L.mean (fun i => below u (V i))-u|≤ε)
    (hs : 0<s) (p : 0<R) (a : R≤N) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |L.mean (fun i => grid N R s b (V i))-clipped s b|≤2*ε/R := by
  rw [← grid_area L V g hs p N b,← clipped_area hs hb,
    ← integral_sub (grid_integrable ..) (clipped_int hs b),← Real.norm_eq_abs]
  have u : 2*ε/R=2*ε/R*volume.real (Set.Ioc (0:ℝ) 1) := by simp [Measure.real]
  refine le_trans ?_ u.ge
  apply norm_setIntegral_le_of_norm_le_const (by simp)
  intro t ht
  rw [grid_cut L V g hs p ht hb.2,Real.norm_eq_abs]
  exact mean_band L g e p a ⟨hb.1.trans (le_max_left ..),
    max_le hb.2 (rpow_le_one ht.1.le ht.2 (by positivity))⟩

end

end CollatzAnalysis.Survival
