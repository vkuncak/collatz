import CollatzAnalysis.GridCount

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real MeasureTheory Mixing

/-!
# Area of a clipped power curve

The fraction of a unit interval above both $b$ and $t^{1/s}$
is $1-\max(b,t^{1/s})$. Its integral over $0<t\le1$ is the
power mass from $b$ to $1$. We will compare that area to an
average over shifted grids.
-/

def clipped (s b : ℝ) := (1-b^(s+1))/(1+s)

variable {s b : ℝ}

theorem clipped_test (hs : 0<s) : UnitTest (clipped s) := by
  intro b hb
  have t := rpow_le_one hb.1 hb.2 (by positivity : 0≤s+1)
  have h := rpow_nonneg hb.1 (s+1)
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩

theorem gap_int (hs : 0<s) (b : ℝ) :
    IntegrableOn (fun t : ℝ => b-t^s⁻¹) (Set.Ioc (0:ℝ) (b^s)) :=
  (continuous_const.sub (continuous_rpow_const (by positivity : 0≤s⁻¹))).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

theorem gap_area (hs : 0<s) (hb : 0≤b) :
    (∫ t in Set.Ioc (0:ℝ) (b^s), b-t^s⁻¹) = b^(s+1)/(1+s) := by
  have q := rpow_nonneg hb s
  have h : IntegrableOn (fun t : ℝ => t^s⁻¹) (Set.Ioc (0:ℝ) (b^s)) :=
    (continuous_rpow_const (by positivity : 0≤s⁻¹)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [integral_sub (integrableOn_const (by simp : volume (Set.Ioc (0:ℝ) (b^s)) ≠ ⊤)) h,
    setIntegral_const,Measure.real,Real.volume_Ioc,← intervalIntegral.integral_of_le q,
    integral_rpow (Or.inl (by have := inv_pos.mpr hs;linarith)),Real.zero_rpow (by positivity),
    Real.rpow_add_one' q (by positivity),Real.rpow_rpow_inv hb hs.ne',
    Real.rpow_add_one' hb (by positivity)]
  simp only [sub_zero,smul_eq_mul,ENNReal.toReal_ofReal q]
  field_simp
  ring

theorem clipped_int (hs : 0<s) (b : ℝ) :
    IntegrableOn (fun t : ℝ => 1-max b (t^s⁻¹)) (Set.Ioc (0:ℝ) 1) :=
  (continuous_const.sub (continuous_const.max
    (continuous_rpow_const (by positivity : 0≤s⁻¹)))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self

theorem clipped_area (hs : 0<s) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (∫ t in Set.Ioc (0:ℝ) 1, 1-max b (t^s⁻¹))=clipped s b := by
  let D := Set.Ioc (0:ℝ) (b^s)
  let g := fun t : ℝ => b-t^s⁻¹
  have sub : D ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc le_rfl (rpow_le_one hb.1 hb.2 hs.le)
  have p : IntegrableOn (fun t : ℝ => 1-t^s⁻¹) (Set.Ioc (0:ℝ) 1) :=
    (continuous_const.sub (continuous_rpow_const (by positivity : 0≤s⁻¹))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have q : IntegrableOn (D.indicator g) (Set.Ioc (0:ℝ) 1) :=
    ((gap_int hs b).integrable_indicator measurableSet_Ioc).integrableOn
  have e : ∀ t ∈ Set.Ioc (0:ℝ) 1, 1-max b (t^s⁻¹)=1-t^s⁻¹-D.indicator g t := by
    intro t ht
    have u : t≤b^s ↔ t^s⁻¹≤b := by
      rw [← Real.rpow_le_rpow_iff ht.1.le (rpow_nonneg hb.1 s) (inv_pos.mpr hs),
        Real.rpow_rpow_inv hb.1 hs.ne']
    simp only [D,g,Set.indicator,Set.mem_Ioc,ht.1,true_and,u]
    split
    · next a => rw [max_eq_left a];ring
    · next a => rw [max_eq_right (le_of_not_ge a),sub_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc (show Set.EqOn _ _ _ from e),integral_sub p q,
    unit_curve hs,setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr sub]
  unfold D g
  rw [gap_area hs hb.1,clipped,sub_div]

end

end CollatzAnalysis.Survival
