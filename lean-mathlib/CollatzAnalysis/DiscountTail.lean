module

public import CollatzAnalysis.BackwardSum

@[expose] public section

namespace CollatzAnalysis.Survival

open Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# Discounted tails of decreasing sequences

After removing all terms through n, the remaining terms use
values between the limiting value and the next one. Summing a
geometric series at each extreme gives bounds with the same limit.
-/

open Real

variable {r L : ℝ} {a : ℕ → ℝ}

theorem discount_sum (p : 0<r) (u : r<1) (q : ∀ i, 0≤a i)
    (m : Antitone a) : Summable (fun i => r^i*a i) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity) (q i))
    (fun i => mul_le_mul_of_nonneg_left (m (Nat.zero_le i)) (by positivity))
    ((summable_geometric_of_lt_one p.le u).mul_right _)

theorem discount_bounds (p : 0<r) (u : r<1) (q : ∀ i, 0≤a i)
    (m : Antitone a) (b : ∀ i, L≤a i) (n : ℕ) :
    ((∑' i, r^i*a i)-(∑ i ∈ range (n+1), r^i*a i))/r^n ∈
      Set.Icc (r*L/(1-r)) (r*a (n+1)/(1-r)) := by
  have s := discount_sum p u q m
  have h := ((summable_nat_add_iff (n+1)).mpr s)
  rw [← s.sum_add_tsum_nat_add (n+1),add_sub_cancel_left]
  have z (x : ℝ) :
      HasSum (fun i : ℕ => r^(i+(n+1))*x) (r*x/(1-r)*r^n) := by
    have e := (hasSum_geometric_of_lt_one p.le u).mul_right (r^(n+1)*x)
    rw [show r*x/(1-r)*r^n=(1-r)⁻¹*(r^(n+1)*x) by rw [pow_succ];ring]
    simpa only [pow_add,mul_assoc] using e
  have a' := z (a (n+1))
  rw [Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),
    ← (z L).tsum_eq,← a'.tsum_eq]
  exact ⟨(z L).summable.tsum_le_tsum
      (fun i => mul_le_mul_of_nonneg_left (b (i+(n+1))) (by positivity)) h,
    h.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
      (m (Nat.le_add_left (n+1) i)) (by positivity)) a'.summable⟩

theorem discount_limit (p : 0<r) (u : r<1) (q : ∀ i, 0≤a i)
    (m : Antitone a) (t : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => ((∑' i, r^i*a i)-(∑ i ∈ range (n+1), r^i*a i))/r^n)
      atTop (𝓝 (r*L/(1-r))) := by
  have h := discount_bounds p u q m (m.le_of_tendsto t)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (((t.comp (tendsto_add_atTop_nat 1)).const_mul r).div_const (1-r))
    (fun n => (h n).1) (fun n => (h n).2)

end

end CollatzAnalysis.Survival
