import CollatzAnalysis.FiniteLaw

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# Short intervals on a finite circle

The function `arc k` tests the residues 0 through k−1. When
k exceeds the modulus it still takes only the values zero and
one. We need that convention in a one-sided smoothing estimate.
-/

variable {M : ℕ} [NeZero M]

def flat (M : ℕ) [NeZero M] : Law (ZMod M) where
  support := univ
  mass _ := (M:ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M))

theorem flat_mean (f : ZMod M → ℝ) : (flat M).mean f = (∑ x, f x) / M := by
  simp only [Law.mean,flat,← mul_sum,div_eq_inv_mul]

theorem translate (b : ZMod M) (f : ZMod M → ℝ) :
    (flat M).mean (fun s => f (s+b)) = (flat M).mean f := by
  rw [flat_mean,flat_mean]
  exact congrArg (· / (M:ℝ)) (Equiv.sum_comp (Equiv.addRight b) f)

theorem reflect (b : ZMod M) (f : ZMod M → ℝ) :
    (flat M).mean (fun s => f (b-s)) = (flat M).mean f := by
  rw [flat_mean,flat_mean]
  exact congrArg (· / (M:ℝ)) (Equiv.sum_comp (Equiv.subLeft b) f)

def arc (k : ℕ) (x : ZMod M) : ℝ := if x.val < k then 1 else 0

omit [NeZero M] in
theorem arc_ge (k : ℕ) (x : ZMod M) : 0 ≤ arc k x := by unfold arc; split <;> norm_num

omit [NeZero M] in
theorem arc_le (k : ℕ) (x : ZMod M) : arc k x ≤ 1 := by unfold arc; split <;> norm_num

def point (x : ZMod M) : ℝ := if x = 0 then 1 else 0

theorem arc_points {k : ℕ} (h : k ≤ M) (x : ZMod M) :
    arc k x = ∑ j ∈ range k, point (x-(j : ZMod M)) := by
  have r (i : ℕ) (hi : i ∈ range k) : point (x-(i : ZMod M)) =
      if x.val = i then (1:ℝ) else 0 := by
    have l := ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le h)
    have q : x = (i:ZMod M) ↔ x.val=i := by rw [← (ZMod.val_injective M).eq_iff,l]
    simp only [point,sub_eq_zero,q]
  rw [sum_congr rfl r]
  simp [arc]

theorem arc_mean {k : ℕ} (h : k ≤ M) : (flat M).mean (arc k) = k / (M:ℝ) := by
  rw [flat_mean]
  simp only [arc_points h]
  rw [sum_comm]
  simp [point,sub_eq_zero]

theorem arc_upper (k : ℕ) : (flat M).mean (arc k) ≤ k / (M:ℝ) := by
  rcases le_total k M with h|h
  · exact (arc_mean h).le
  exact (Law.le _ (fun s _ => arc_le k s) : (flat M).mean (arc k) ≤ 1).trans
    ((one_le_div (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M) : 0<(M:ℝ))).mpr (by exact_mod_cast h))

theorem arc_complement {k : ℕ} (h : k ≤ M) (x : ZMod M) :
    arc k x + arc (M-k) (x-(k : ZMod M)) = 1 := by
  rw [arc_points h,arc_points (Nat.sub_le ..)]
  have l := sum_range_add (fun j => point (x-(j : ZMod M))) k (M-k)
  rw [Nat.add_sub_of_le h,← arc_points le_rfl] at l
  simpa only [Nat.cast_add,← sub_sub,arc, ZMod.val_lt,ite_true] using l.symm

theorem arc_step {k : ℕ} (h : k ≤ M) (x : ZMod M) :
    arc k (x+1) + point (x+1-(k : ZMod M)) = arc k x + point (x+1) := by
  have l := sum_range_succ' (fun j => point (x+1-(j : ZMod M))) k
  rw [sum_range_succ,← arc_points h] at l
  simpa only [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub,Nat.cast_zero,
    sub_zero,← arc_points h] using l

theorem spread {k : ℕ} (h : k ≤ M) (δ b : ZMod M) (e : b*δ=(k : ZMod M))
    (s : ZMod M) :
    (flat M).mean (fun a => arc k (s+a*δ)) = k / (M:ℝ) := by
  let F := fun u : ZMod M => (flat M).mean fun a => arc k (u+a*δ)
  have step (u : ZMod M) : F (u+1) = F u := by
    have sh := translate (-b) (fun a : ZMod M => point (u+1+a*δ))
    simp only [← sub_eq_add_neg,sub_mul,e,← add_sub_assoc] at sh
    have p := Law.cong (flat M) (fun a _ => arc_step h (u+a*δ))
    rw [Law.add,Law.add] at p
    simp only [add_right_comm u _ (1:ZMod M),sh] at p
    exact add_right_cancel p
  have same (u : ZMod M) : F u = F 0 := by
    rw [← ZMod.natCast_zmod_val u]
    induction u.val with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,step,ih]
  change F s = _
  calc
    _ = (flat M).mean F := by rw [show F = fun _ => F 0 from funext same,Law.const]
    _ = _ := by
      unfold F
      rw [Law.exchange]
      simp only [translate _ (arc k),arc_mean h,Law.const]

end

end CollatzAnalysis.Mixing
