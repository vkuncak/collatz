import CollatzAnalysis.ScorePacking

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# A summable sequence of delays

Count all the receipts up to a common deadline. A nonnegative
delay kernel with bounded partial sums can multiply their total
by at most that bound. Applying this observation twice removes
both delays from a pointwise lower bound on the receipts.
-/

def spread (v u : ℕ → ℝ) (n : ℕ) := ∑ m ∈ range (n+1), v m * u (n-m)

variable {v u : ℕ → ℝ}

theorem spread_nonneg (hv : ∀ m, 0≤v m) (hu : ∀ m, 0≤u m) (n : ℕ) :
    0≤spread v u n := sum_nonneg fun _ _ => mul_nonneg (hv _) (hu _)

theorem spread_total (v u : ℕ → ℝ) (n : ℕ) :
    partialSum (spread v u) n = ∑ m ∈ range n, v m * partialSum u (n-m) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partial_step,ih,spread,sum_range_succ,sum_range_succ _ n,← add_assoc,← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro m e
      have a := mem_range.mp e
      rw [show n+1-m=n-m+1 by omega,partial_step,mul_add]
    · simp [partialSum]

theorem spread_bound (hv : ∀ m, 0≤v m) (hu : ∀ m, 0≤u m) (n : ℕ) :
    partialSum (spread v u) n ≤ partialSum v n * partialSum u n := by
  rw [spread_total,partialSum,sum_mul]
  apply sum_le_sum
  intro m _
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le ..)) (fun i _ _ => hu i)) (hv _)

theorem spread_transfer {b c V : ℝ} (hb : 0≤b) (cb : b≤1)
    (hv : ∀ m, 0≤v m) (hu : ∀ m, 0≤u m) (d : Antitone u)
    (hV : ∀ m, partialSum v m≤V) {k : ℕ}
    (h : ∀ m, c≤smooth b (spread v u) (k+m)) (n : ℕ) :
    (1-b)*c≤V*u n := by
  have p : 0≤V := (show 0≤partialSum v 0 by simp [partialSum]).trans (hV 0)
  have q (l : ℕ) : (l:ℝ)*((1-b)*c-V*u n) ≤ V*(partialSum u n + k*u n) := by
    have t := spread_nonneg hv hu
    have a := tail_lower (smooth_nonneg hb t) h l
    have e := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr cb)
    have j := ((e.trans (smooth_bound hb t _)).trans (spread_bound hv hu _)).trans
      (mul_le_mul (hV _) (tail_upper d hu n _) (sum_nonneg fun _ _ => hu _) p)
    rw [Nat.cast_add] at j
    linarith
  by_contra! t
  obtain ⟨l,g⟩ := exists_nat_gt (V*(partialSum u n + k*u n)/((1-b)*c-V*u n))
  exact not_lt_of_ge (q l) ((div_lt_iff₀ (sub_pos.mpr t)).mp g)

end

end CollatzAnalysis.Survival
