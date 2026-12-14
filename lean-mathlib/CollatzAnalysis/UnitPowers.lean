import CollatzAnalysis.LateTest

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real MeasureTheory Multiplier Mixing

/-!
# Every positive power on the unit interval

The mean of $X^s$ is the area under the curve
$\Pr(X\ge t^{1/s})$ on $0<t\le1$. Thus an error of
$\varepsilon$ in the distribution function, uniform in
the cutoff, costs at most $\varepsilon$ in the power mean.
This estimate is uniform even in the exponent $s>0$.
-/

def layer (x t : ℝ) := (Set.Ioc (0:ℝ) x).indicator (fun _ => (1:ℝ)) t

variable {x t s : ℝ}

theorem layer_integrable (x : ℝ) :
    IntegrableOn (layer x) (Set.Ioc (0:ℝ) 1) := by
  exact ((integrableOn_const (by simp : volume (Set.Ioc (0:ℝ) x) ≠ ⊤)).integrable_indicator
    measurableSet_Ioc).integrableOn

theorem layer_area (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∫ t in Set.Ioc (0:ℝ) 1, layer x t)=x := by
  have h : Set.Ioc (0:ℝ) x ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc le_rfl hx.2
  unfold layer
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr h,setIntegral_const,
    Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hx.1,smul_eq_mul,mul_one]

theorem layer_cut (hx : 0≤x) (ht : 0<t) (hs : 0<s) :
    layer (x^s) t=1-below (t^s⁻¹) x := by
  have e : x<t^s⁻¹ ↔ x^s<t := by
    rw [← Real.rpow_lt_rpow_iff hx (by positivity : 0≤t^s⁻¹) hs,
      Real.rpow_inv_rpow ht.le hs.ne']
  simp only [layer,Set.indicator,Set.mem_Ioc,ht,true_and,below,e]
  split <;> split <;> linarith

theorem unit_curve (hs : 0<s) :
    (∫ t in Set.Ioc (0:ℝ) 1, 1-t^s⁻¹)=1/(1+s) := by
  have h : IntegrableOn (fun t : ℝ => t^s⁻¹) (Set.Ioc (0:ℝ) 1) :=
    (continuous_rpow_const (by positivity : 0≤s⁻¹)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [integral_sub (integrableOn_const (by simp : volume (Set.Ioc (0:ℝ) 1) ≠ ⊤)) h,
    setIntegral_const,Measure.real,Real.volume_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by have := inv_pos.mpr hs;linarith)),Real.zero_rpow (by positivity)]
  simp only [sub_zero,one_rpow,smul_eq_mul,mul_one,ENNReal.toReal_ofReal zero_le_one]
  field_simp
  ring

variable {α : Type} (L : Law α)

def levels (X : α → ℝ) (t : ℝ) := L.mean fun i => layer (X i) t

theorem levels_int (X : α → ℝ) :
    IntegrableOn (levels L X) (Set.Ioc (0:ℝ) 1) := by
  exact integrable_finsetSum L.support (fun i _ => (layer_integrable (X i)).const_mul (L.mass i))

theorem levels_area {X : α → ℝ} (h : ∀ i, X i ∈ Set.Icc (0:ℝ) 1) :
    (∫ t in Set.Ioc (0:ℝ) 1, levels L X t)=L.mean X := by
  unfold levels Law.mean
  rw [integral_finsetSum L.support (fun i _ => (layer_integrable (X i)).const_mul (L.mass i))]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,layer_area (h i)]

theorem levels_cut {X : α → ℝ} (h : ∀ i, 0≤X i) (ht : 0<t) (hs : 0<s) :
    levels L (fun i => X i^s) t = 1-L.mean (fun i => below (t^s⁻¹) (X i)) := by
  unfold levels
  simp only [layer_cut (h _) ht hs,Law.sub,Law.const]

theorem power_error {X : α → ℝ} (h : ∀ i, X i ∈ Set.Icc (0:ℝ) 1) {ε : ℝ}
    (e : ∀ u ∈ Set.Icc (0:ℝ) 1, |L.mean (fun i => below u (X i))-u|≤ε) (hs : 0<s) :
    |L.mean (fun i => X i^s)-1/(1+s)|≤ε := by
  have d : ∀ i, X i^s ∈ Set.Icc (0:ℝ) 1 :=
    fun i => ⟨rpow_nonneg (h i).1 s,rpow_le_one (h i).1 (h i).2 hs.le⟩
  have g : IntegrableOn (fun t : ℝ => 1-t^s⁻¹) (Set.Ioc (0:ℝ) 1) :=
    (continuous_const.sub (continuous_rpow_const (by positivity : 0≤s⁻¹))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [← levels_area L d,← unit_curve hs,← integral_sub (levels_int _ _) g,← Real.norm_eq_abs]
  have u : ε=ε*volume.real (Set.Ioc (0:ℝ) 1) := by simp [Measure.real]
  refine le_trans ?_ u.ge
  apply norm_setIntegral_le_of_norm_le_const (by simp)
  intro t ht
  rw [levels_cut L (fun i => (h i).1) ht.1 hs,Real.norm_eq_abs,sub_sub_sub_cancel_left,abs_sub_comm]
  exact e _ ⟨rpow_nonneg ht.1.le _,rpow_le_one ht.1.le ht.2 (by positivity)⟩

theorem uniform_power {z : ℝ} (hz : 0<z) {X : Word → ℝ} (U : Uniform hz X)
    (fine : ∀ w, 0≤X w ∧ X w<1) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ u : Word, ∀ s : ℝ, 0<s →
      |(draw hz k).mean (fun w => X (u++w)^s) - 1/(1+s)|≤ε := by
  filter_upwards [U ε he] with k g u s hs
  exact power_error _ (fun w => ⟨(fine (u++w)).1,(fine (u++w)).2.le⟩)
    (fun t ht => (g u t ht.1 ht.2).le) hs

theorem full_power {z : ℝ} (hz : 0<z) {X : Word → ℝ} (U : Uniform hz X)
    (fine : ∀ w, 0≤X w ∧ X w<1) (hs : 0<s) :
    Tendsto (fun n => (draw hz n).mean fun w => X w^s) atTop (𝓝 (1/(1+s))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [uniform_power hz U fine (half_pos he)] with n h
  rw [Real.dist_eq]
  simpa using (h [] s hs).trans_lt (half_lt_self he)

theorem conditional_power {z : ℝ} (hz : 0<z) {P : Word → Prop}
    (closed : PrefixClosed P) (a : SlowLoss z P) {X : Word → ℝ} (U : Uniform hz X)
    (fine : ∀ w, 0≤X w ∧ X w<1) (hs : 0<s) :
    Tendsto (conditional hz P (fun w => X w^s)) atTop (𝓝 (1/(1+s))) := by
  apply conditional_limit hz closed a (fun w =>
    ⟨rpow_nonneg (fine w).1 s,rpow_le_one (fine w).1 (fine w).2.le hs.le⟩)
  intro ε he
  obtain ⟨k,h⟩ := (uniform_power hz U fine he).exists
  refine ⟨k,fun u => ?_⟩
  obtain ⟨i,j⟩ := abs_le.mp (h u s hs)
  exact ⟨by linarith,by linarith⟩

end

end CollatzAnalysis.Survival
