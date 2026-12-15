import CollatzAnalysis.UnitBand

/-!
# Counting only the flagged units

First count a finite set of flagged integers, each prime to
three. The set can be the image of any subsequence of
distinct inputs on an exact trajectory.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset

theorem unit_band {m : ℕ} {S : Finset ℕ}
    (band : ∀ x ∈ S, 16*2^m ≤ x ∧ x < 32*2^m ∧ live m x)
    (unit : ∀ x ∈ S, x%3 ≠ 0) :
    ∑ x ∈ S, weight x ≤ 1/2 * share m := by
  have h (x : ℕ) (a : x ∈ S) := pair (band x a).1 (band x a).2.1 (band x a).2.2
  have inc : S.image (encode m) ⊆ unitKeys m := by
    apply image_subset_iff.mpr
    intro x a
    refine mem_filter.mpr ⟨(h x a).1,?_⟩
    change (x/2^m * 2^m + x%2^m)%3 ≠ 0
    rw [Nat.div_add_mod']
    exact unit x a
  apply le_trans (b:=∑ u ∈ S.image (encode m),price m u)
  · rw [sum_image (injective m).injOn]
    exact sum_le_sum fun x a => (h x a).2
  exact (sum_le_sum_of_subset_of_nonneg inc fun a _ _ =>
    div_nonneg (nonneg _) (by positivity)).trans (unit_capacity m)

theorem unit_pack {n : ℕ} (pos : 0 < n) {S : Finset ℕ}
    (hi : ∀ x ∈ S, 2^(n+4) ≤ x) (mark : ∀ x ∈ S, flagged x)
    (unit : ∀ x ∈ S, x%3 ≠ 0) :
    ∑ x ∈ S, weight x ≤ 1/2 * allowance n := by
  let L := S.sup Score.rank + 1
  calc
    _ = ∑ j ∈ range L, ∑ x ∈ S, if Score.rank x = n+j then weight x else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x h
      have ge := (band (hi x h)).1
      have le : Score.rank x ≤ S.sup Score.rank := le_sup (f:=Score.rank) h
      rw [sum_eq_single_of_mem (Score.rank x - n)
        (mem_range.mpr (show Score.rank x-n < L by unfold L; omega))]
      · simp [Nat.add_sub_of_le ge]
      intro j _ ne
      exact ite_eq_right (by omega)
    _ ≤ ∑ j ∈ range L, 1/2 * share (n+j) := by
      refine sum_le_sum fun j _ => ?_
      rw [← sum_filter]
      refine unit_band ?_ (fun x h => unit x (mem_filter.mp h).1)
      intro x h
      obtain ⟨hx,e⟩ := mem_filter.mp h
      have ⟨_,a,b⟩ := band (hi x hx)
      rw [← e]
      rw [pow_add,mul_comm] at a b
      exact ⟨a,b,mark _ hx⟩
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (future pos L) (by norm_num)

end CollatzAnalysis.ScoreBound
