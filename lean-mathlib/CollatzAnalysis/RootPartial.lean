import CollatzAnalysis.IntervalPolys

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Polynomial MeasureTheory

/-!
# Square root growth of the partial sums

Apply the lower polynomial for a cutoff just inside the
unit interval and the upper polynomial for one just outside.
Their Gaussian integrals squeeze the partial sums. This
part of the argument uses no monotonicity of the sequence.
-/

variable {u : ℕ → ℝ} {A : ℝ}

theorem cut_sum (u : ℕ → ℝ) {n : ℕ} (hn : 0<n) :
    HasSum (fun i => u i*timeCut 1 (node n i)) (partialSum u n) := by
  have h : ∀ i, i ∉ range n → u i*timeCut 1 (node n i)=0 := by
    intro i e
    rw [timeCut_node hn,ite_eq_right (fun t => e (mem_range.mpr t)),mul_zero]
  convert hasSum_sum_of_ne_finset_zero h using 1
  exact sum_congr rfl (fun i e => by rw [timeCut_node hn,ite_eq_left (mem_range.mp e),mul_one])
  infer_instance

theorem upper_partial (hu : ∀ i, u i ∈ Set.Icc 0 1) (h : RootSeries u A)
    {P : ℝ[X]} (p : ∀ t ∈ Set.Icc (0:ℝ) 1, timeCut 1 t ≤ t*P.eval t)
    {n : ℕ} (hn : 0<n) :
    partialSum u n / √(n:ℝ) ≤ sampleSum u P n := by
  rw [sampleSum,← (cut_sum u hn).tsum_eq]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  exact (cut_sum u hn).summable.tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (p _ (unit_node n i)) (hu i).1)
    ((polynomial_model hu h P).2.1 n hn)

theorem lower_partial (hu : ∀ i, u i ∈ Set.Icc 0 1) (h : RootSeries u A)
    {P : ℝ[X]} (p : ∀ t ∈ Set.Icc (0:ℝ) 1, t*P.eval t ≤ timeCut 1 t)
    {n : ℕ} (hn : 0<n) :
    sampleSum u P n ≤ partialSum u n / √(n:ℝ) := by
  rw [sampleSum,← (cut_sum u hn).tsum_eq]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  exact ((polynomial_model hu h P).2.1 n hn).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (p _ (unit_node n i)) (hu i).1)
    (cut_sum u hn).summable

theorem root_partial (hu : ∀ i, u i ∈ Set.Icc 0 1) (h : RootSeries u A) (hA : 0≤A) :
    Tendsto (fun n => partialSum u n/√(n:ℝ)) atTop (𝓝 (A/√π*2)) := by
  have b : 0≤A/√π := div_nonneg hA (sqrt_nonneg _)
  have j : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have f : ContinuousAt (fun ε => A/√π*(2*(1-ε)-2*ε*√π)) 0 := by fun_prop
    have l := f.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    simp only [sub_zero,mul_one,mul_zero,zero_mul] at l
    obtain ⟨ε,e,k,t⟩ := (j.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)).and (l.eventually (lt_mem_nhds hx)))).exists
    obtain ⟨_,Q,_,q,_,m⟩ := cut_integrals hu h (sub_pos.mpr k) (sub_lt_self 1 e) e
    have z := lt_of_lt_of_le t (mul_le_mul_of_nonneg_left m b)
    filter_upwards [eventually_gt_atTop 0,(polynomial_model hu h Q).2.2.eventually
      (lt_mem_nhds z)] with n hn c
    exact c.trans_le (lower_partial hu h q hn)
  intro x hx
  have f : ContinuousAt (fun ε => A/√π*(2*(1+ε)+2*ε*√π)) 0 := by fun_prop
  have l := f.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  simp only [add_zero,mul_one,mul_zero,zero_mul] at l
  obtain ⟨ε,e,t⟩ := (j.and (l.eventually (gt_mem_nhds hx))).exists
  obtain ⟨P,_,p,_,m,_⟩ := cut_integrals hu h zero_lt_one (lt_add_of_pos_right 1 e) e
  have z := lt_of_le_of_lt (mul_le_mul_of_nonneg_left m b) t
  filter_upwards [eventually_gt_atTop 0,(polynomial_model hu h P).2.2.eventually
    (gt_mem_nhds z)] with n hn c
  exact (upper_partial hu h p hn).trans_lt c

end

end CollatzAnalysis.Survival
