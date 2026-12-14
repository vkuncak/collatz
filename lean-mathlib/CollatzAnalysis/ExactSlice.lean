import CollatzAnalysis.LayerCurve

/-!
# Cut the actual table at any height

The weight represented by a root below the cut is the capped
weight minus the cap times the number of values still above
it. This cancels the sloping part beyond the cutoff and leaves
the smaller of two squares. The following estimate is uniform
over every possible threshold.
-/

namespace CollatzAnalysis.Table

open Real Filter Topology Visits Finset

theorem under_eq (t : ℕ) (x : ℝ) :
    observe (underStock x) t = clipped t x - area t x := by
  have h (z : ℝ) (p : 0 ≤ z) :
      underStock x z = clip (exp x) z - exp x * max (z-exp x) 0 := by
    unfold underStock clip
    rcases le_total z (exp x) with a|a
    · rw [min_eq_left (stock_mono a),stock_eq p,max_eq_right (sub_nonpos.mpr a)]
      ring
    rw [min_eq_right (stock_mono a),stock_eq (exp_pos _).le,max_eq_left (sub_nonneg.mpr a)]
    ring
  have e (y : ℕ) := h (U t y) (zero_le_one.trans (one_le_U t y))
  simp only [observe,e,average_sub,average_scale,clipped,area,excess]

noncomputable def bill (N t : ℕ) :=
  130 * ((2:ℝ)^t / N + (t:ℝ)*2^t/N^2)

theorem bill_height {N : ℕ} (p : 0<N) (t : ℕ) :
    5*(N+(t:ℝ)/4)*2^(t+1) / (N:ℝ)^2 +
      (120 * ((2:ℝ)^t/(N*width t)) + 5 * ((t:ℝ)*2^t/N^2)) ≤ bill N t := by
  have r : 0 < (N:ℝ) := by exact_mod_cast p
  have a : 1 ≤ width t := by
    nlinarith [width_pos t,width_sq t, Nat.cast_nonneg (α:=ℝ) t]
  have b : (2:ℝ)^t/(N*width t) ≤ 2^t/N :=
    div_le_div_of_nonneg_left (by positivity) r (le_mul_of_one_le_right r.le a)
  rw [pow_succ,bill]
  have h : 5*((N:ℝ)+t/4)*(2^t*2)/N^2 = 10*(2^t/N)+5/2*(t*2^t/(N:ℝ)^2) := by
    field_simp
    ring
  rw [h]
  linarith [show (0:ℝ)≤t*2^t/(N:ℝ)^2 by positivity]

private theorem abs_scale (N : ℕ) (v : ℝ) : |v|/(N:ℝ)^2 = |v/N^2| := by
  rw [abs_div,abs_of_nonneg (sq_nonneg (N:ℝ))]

theorem bill_full {N : ℕ} (p : 0<N) (t : ℕ) :
    |(heightSum N t:ℝ)/(N:ℝ)^2 - weight t| ≤ bill N t := by
  have w := width_pos t
  have u : 0 < (N:ℝ) := by exact_mod_cast p
  have e := div_le_div_of_nonneg_right (height_error N t) (sq_nonneg (N:ℝ))
  rw [abs_scale,show ((heightSum N t:ℝ) - N^2/2*square t)/N^2 =
    (heightSum N t:ℝ)/N^2-weight t by unfold weight;field_simp] at e
  exact e.trans (le_trans (le_add_of_nonneg_right (by positivity)) (bill_height p t))

theorem bill_part {N : ℕ} (p : 0<N) (t : ℕ) (x : ℝ) :
    |lowerSum N t x/(N:ℝ)^2 - observe (underStock x) t| ≤ bill N t := by
  have u : 0 < (N:ℝ) := by exact_mod_cast p
  have e := div_le_div_of_nonneg_right (lower_error N t x) (sq_nonneg (N:ℝ))
  rw [abs_scale] at e
  have k := finite_count p (exp_pos x).le t
  have a := (abs_sub _ _).trans (add_le_add e k)
  rw [under_eq,area]
  apply le_trans _ (bill_height p t)
  apply le_trans _ a
  exact le_of_eq (congrArg _ (by field_simp;ring))

/-- Exactly the newly discovered values when we add step t+1. -/
def fresh (N t : ℕ) := destinations N (t+1) \ destinations N t

theorem table_sub (N t : ℕ) : destinations N t ⊆ destinations N (t+1) := by
  unfold destinations
  rw [Collatz.FirstRows.seen,List.toFinset_append]
  exact subset_union_left

theorem fresh_eq (N t : ℕ) :
    fresh N t = (Collatz.FirstRows.layer Collatz.T N (t+1)).toFinset := by
  have h := Collatz.FirstRows.unique_seen Collatz.T N (t+1)
  rw [Collatz.FirstRows.seen,List.nodup_append] at h
  apply Finset.ext
  intro i
  rw [fresh,Finset.mem_sdiff]
  simp only [destinations,List.mem_toFinset,Collatz.FirstRows.seen,
    List.mem_append]
  exact ⟨fun e => e.1.resolve_left e.2,fun hi => ⟨Or.inr hi,fun a => h.2.2 i a i hi rfl⟩⟩

noncomputable def freshTotal (N t : ℕ) := ∑ y ∈ fresh N t, (y:ℝ)

noncomputable def freshBelow (N t : ℕ) (x : ℝ) :=
  ∑ y ∈ fresh N t, if (y:ℝ) < N*exp x then (y:ℝ) else 0

theorem freshTotal_eq (N t : ℕ) :
    freshTotal N t = (heightSum N (t+1):ℝ)-heightSum N t := by
  simp only [freshTotal,fresh,heightSum,Nat.cast_sum]
  exact sum_sdiff_eq_sub (table_sub N t)

theorem freshBelow_eq (N t : ℕ) (x : ℝ) :
    freshBelow N t x = lowerSum N (t+1) x-lowerSum N t x := by
  unfold freshBelow fresh lowerSum
  exact sum_sdiff_eq_sub (table_sub N t)

theorem bill_mono (N : ℕ) : Monotone (bill N) := by
  intro t u h
  unfold bill
  gcongr <;> norm_num

theorem fresh_total_error {N : ℕ} (p : 0<N) (t : ℕ) :
    |freshTotal N t/(N:ℝ)^2 - added t| ≤ 2*bill N (t+1) := by
  rw [freshTotal_eq,sub_div,added,delta]
  have e := bill_full p (t+1)
  have h := (bill_full p t).trans (bill_mono N (Nat.le_succ t))
  rw [abs_le] at e h ⊢
  constructor <;> linarith

theorem fresh_below_error {N : ℕ} (p : 0<N) (t : ℕ) (x : ℝ) :
    |freshBelow N t x/(N:ℝ)^2 - sliceGain underStock t x| ≤ 2*bill N (t+1) := by
  rw [freshBelow_eq,sub_div,sliceGain,delta]
  have e := bill_part p (t+1) x
  have h := (bill_part p t x).trans (bill_mono N (Nat.le_succ t))
  rw [abs_le] at e h ⊢
  constructor <;> linarith

end CollatzAnalysis.Table
