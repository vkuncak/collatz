import CollatzAnalysis.BackwardSum
import CollatzAnalysis.WideLayer

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing FirstRows

/-!
# Whole tables compared with a single sequence

Add the discovery layers in reverse time. Errors near the
deadline vanish by the limit for each layer. Earlier columns
have more full binary periods, so a summable bound remains
available even when the contribution of the last column is
itself exponentially small.
-/

theorem actual_disjoint (N n : ℕ) : Disjoint (destinations N n) (actual N (n+1)) := by
  rw [Finset.disjoint_left]
  intro y h g
  obtain ⟨i,l,a⟩ := mem_seen.mp (List.mem_toFinset.mp h)
  obtain ⟨x,b,e⟩ := mem_layer.mp a
  obtain ⟨v,p,t⟩ := mem_layer.mp (mem_actual.mp g)
  exact (Nat.ne_of_lt (Nat.lt_succ_of_le l)) (b.unique p (e.trans t.symm)).1

theorem total_steps (s : ℝ) (N n : ℕ) :
    Powers.total s N n=∑ i ∈ range (n+1), discovery s N i := by
  induction n with
  | zero => rw [sum_range_one];rfl
  | succ n ih =>
    have e : destinations N (n+1)=destinations N n ∪ actual N (n+1) := by
      rw [destinations,seen,List.toFinset_append]
      rfl
    rw [sum_range_succ,← ih,Powers.total,e,Powers.mass,sum_union (actual_disjoint ..)]
    rfl

theorem total_terms (s : ℝ) (N n : ℕ) :
    Powers.total s N n/Powers.scale s N=
      ∑ i ∈ range (n+1), Powers.factor s^i*normalizedLayer s N i := by
  rw [total_steps,sum_div]
  apply sum_congr rfl
  intro i _
  have q := Powers.positive s
  rw [normalizedLayer,layerScale_eq]
  field_simp

def seriesSum (s : ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), Powers.factor s^i*finiteMean s i

variable {s c : ℝ} {A : ℕ → ℕ}

theorem factor_half (hs : 0<s) : 1/2<Powers.factor s := by
  have e : (2:ℝ)^s≤3^s := rpow_le_rpow (by norm_num) (by norm_num) hs.le
  rw [Powers.factor,lt_div_iff₀ (by positivity)]
  linarith

theorem span_shift {j n N : ℕ} (l : j≤n) :
    spanPeriods N (n-j)=spanPeriods N n*2^j := by
  rw [spanPeriods,spanPeriods,show (2:ℝ)^n=2^(n-j)*2^j by rw [← pow_add,Nat.sub_add_cancel l]]
  field_simp

theorem previous_layer (hs : 0<s) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) (j : ℕ) :
    Tendsto (fun n => normalizedLayer s (A n) (n-j)) atTop (𝓝 (firstMean s)) := by
  have u : ∀ᶠ m in atTop, c≤spanPeriods (A (m+j)) m := by
    filter_upwards [tendsto_add_atTop_nat j h] with m f
    exact f.trans (by
      rw [spanPeriods,spanPeriods]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m j)))
  have d := discovery_limit hs hc (A:=fun m => A (m+j)) u
  apply (d.comp (tendsto_sub_atTop_nat j)).congr'
  filter_upwards [eventually_ge_atTop j] with n q
  simp only [Function.comp_apply,Nat.sub_add_cancel q,normalizedLayer]

theorem table_comparison (hs : 0<s) (hc : 0<c)
    (h : ∀ᶠ n in atTop, c≤spanPeriods (A n) n) :
    Tendsto (fun n => (Powers.total s (A n) n/Powers.scale s (A n)-seriesSum s n)/
      Powers.factor s^n) atTop (𝓝 0) := by
  let a := fun n i => normalizedLayer s (A n) i-finiteMean s i
  obtain ⟨K,p,q⟩ := wide_constant hs
  have f (j : ℕ) : Tendsto (fun n => a n (n-j)) atTop (𝓝 0) := by
    simpa only [a,Function.comp_apply,sub_self] using (previous_layer hs hc h j).sub
      ((finite_tendsto hs).comp (tendsto_sub_atTop_nat j))
  have t : ∀ᶠ n in atTop, ∀ j≤n, |a n (n-j)|≤K/c*(1/2:ℝ)^j := by
    filter_upwards [h] with n b j l
    refine (q _ _ (start_positive (hc.trans_le b))).trans ?_
    rw [span_shift l,one_div,inv_pow,← div_eq_mul_inv,← div_mul_eq_div_div]
    exact div_le_div_of_nonneg_left p.le (by positivity)
      (mul_le_mul_of_nonneg_right b (by positivity))
  have e := weighted_backward (Powers.positive s) (by norm_num) (factor_half hs)
    (g:=fun _ => 0) f t
  simpa only [a,mul_sub,sum_sub_distrib,zero_div,tsum_zero,total_terms,seriesSum] using e

end

end CollatzAnalysis.Survival
