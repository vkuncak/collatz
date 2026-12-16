import CollatzAnalysis.Accurate
import Collatz.StreamSettle

/-!
# A polynomial time to a finite set

The peak consequence in the core uses only integer inequalities.
Here we ask for a bound on the time to repetition as well.
We take the external two-logarithm estimate `RhinTwo` and
the existence of the separator as independent, explicit premises.
-/

namespace CollatzAnalysis.StreamSettle

open Collatz Collatz.Overshoot Filter Topology

theorem eventual_room (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, 2*((C*k)^14+1)*(C*k)≤2^(k-1) := by
  have p := (tendsto_pow_const_div_const_pow_of_one_lt 15 (by norm_num : (1:ℝ)<2)).const_mul
    (4*(C:ℝ)^15)
  have q := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)).const_mul
    (4*(C:ℝ))
  have h := p.add q
  simp only [mul_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1]
    with k le big
  have z : 4*(C:ℝ)^15*(k:ℝ)^15+4*C*k<2^k := by
    change 4*(C:ℝ)^15*((k:ℝ)^15/2^k)+4*C*((k:ℝ)^1/2^k)<1 at le
    rw [← mul_div_assoc,← mul_div_assoc,pow_one,← add_div,div_lt_iff₀ (by positivity),one_mul] at le
    exact le
  have w : (2:ℝ)*(2*(((C:ℝ)*k)^14+1)*(C*k))<2^k := by
    convert z using 1
    ring
  have a : 2*(2*((C*k)^14+1)*(C*k))<2^k := by exact_mod_cast w
  rw [show 2^k=2*2^(k-1) from by rw [← pow_succ',Nat.sub_add_cancel big]] at a
  omega

theorem enough (rh : RhinTwo) {C : ℕ} (h : 2≤C) :
    ∃ N, Sufficient C N := by
  obtain ⟨N,room⟩ := eventually_atTop.1 (eventual_room C)
  refine ⟨N,fun k high => ⟨Comparison.rhin_gap rh ?_,room k high.le⟩⟩
  exact h.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem by_bits (rh : RhinTwo) {C : ℕ} (h : 2≤C) (early : ByBits C) :
    ∃ N B, Entry C N ∧ RepeatsBy C B := by
  obtain ⟨N,g⟩ := enough rh h
  have hit := entry early g
  obtain ⟨B,f⟩ := repeats early hit
  exact ⟨N,B,hit,f⟩

theorem grammar (rh : RhinTwo) (g : Separation.HasGrammar) :
    ∃ C N B, 2≤C ∧ Entry C N ∧ RepeatsBy C B := by
  obtain ⟨c,h⟩ := Separation.grammar_iff.mp g
  have early : ByBits (c+2) := by
    intro n x p l
    obtain ⟨i,u,d⟩ := h n x p l
    exact ⟨i,u.trans (Nat.mul_le_mul_right n (by omega)),d⟩
  obtain ⟨N,B,u,d⟩ := by_bits rh (by omega) early
  exact ⟨c+2,N,B,by omega,u,d⟩

end CollatzAnalysis.StreamSettle
