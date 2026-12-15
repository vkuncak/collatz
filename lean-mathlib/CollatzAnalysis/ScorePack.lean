import CollatzAnalysis.ScoreBand
import Collatz.HighArc

/-!
# Packing all flagged inputs

Each flagged integer in a finite set is charged once in
its own size interval. The depth of the test grows by one
per interval. This matches the decreasing allowance for
future survivor fractions.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset

theorem bucket {n : ℕ} {S : Finset ℕ} (hi : ∀ x ∈ S, 2^(n+4) ≤ x) (j : ℕ) :
    ∑ x ∈ S, (if Score.rank x = n+j then marked x else 0) ≤ 71/100 * share (n+j) := by
  rw [← sum_filter]
  unfold marked
  rw [← sum_filter]
  apply band_cost
  intro x h
  obtain ⟨hx,t⟩ := mem_filter.mp h
  obtain ⟨hx,e⟩ := mem_filter.mp hx
  have ⟨_,a,b⟩ := band (hi x hx)
  rw [← e]
  rw [pow_add,mul_comm] at a b
  exact ⟨a,b,t⟩

theorem pack {n : ℕ} (pos : 0 < n) {S : Finset ℕ} (hi : ∀ x ∈ S, 2^(n+4) ≤ x) :
    ∑ x ∈ S, marked x ≤ 71/100 * allowance n := by
  let L := S.sup Score.rank + 1
  calc
    _ = ∑ j ∈ range L, ∑ x ∈ S, if Score.rank x = n+j then marked x else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x h
      have ge := (band (hi x h)).1
      have le : Score.rank x ≤ S.sup Score.rank := le_sup (f:=Score.rank) h
      rw [sum_eq_single_of_mem (Score.rank x - n) (mem_range.mpr (show Score.rank x-n < L by unfold L; omega))]
      · simp [Nat.add_sub_of_le ge]
      intro j _ ne
      exact ite_eq_right (by omega)
    _ ≤ ∑ j ∈ range L, 71/100 * share (n+j) := sum_le_sum fun j _ => bucket hi j
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (future pos L) (by norm_num)

theorem arc {n t x : ℕ} (pos : 0 < n) (hi : ∀ i < t, 2^(n+4) ≤ walk i x)
    (sp : BandRecord.Simple t x) :
    ∑ i ∈ range t, marked (walk i x) ≤ 71/100 * allowance n := by
  let z := fun i => walk i x
  have un : Set.InjOn z (range t : Finset ℕ) := by
    intro i hi' j hj' e
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim (sp i j a (mem_range.mp hj') e)
    · exact a
    exact False.elim (sp j i a (mem_range.mp hi') e.symm)
  have p : ∀ y ∈ (range t).image z, 2^(n+4) ≤ y := by
    intro y hy
    obtain ⟨i,h,rfl⟩ := mem_image.mp hy
    exact hi i (mem_range.mp h)
  have q := pack pos p
  rw [sum_image un] at q
  exact q

end CollatzAnalysis.ScoreBound
