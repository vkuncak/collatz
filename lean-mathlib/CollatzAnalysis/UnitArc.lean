import CollatzAnalysis.UnitPack

/-!
# One possible odd multiple of three

Every odd input has a successor prime to three. Subsequent
steps preserve this property. A flagged input with nonzero
test length is odd, so at most one can be a multiple of three.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset

theorem after_odd {x : ℕ} (o : x%2 = 1) {d : ℕ} (l : 0 < d) :
    walk d x % 3 ≠ 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [walk,orbit_succ]
    change T (walk d x) % 3 ≠ 0
    by_cases z : d=0
    · rw [z,show walk 0 x=x from rfl,T,ite_eq_right (by omega)]
      omega
    have a := ih (by omega)
    unfold T
    split <;> omega

theorem odd_flag {x : ℕ} (hi : 2^32 ≤ x) (a : flagged x) : x%2=1 := by
  have p := (band (n:=28) hi).1
  have t := a 1 (by omega) (by omega)
  simp only [oddCount] at t
  omega

theorem rare {x t : ℕ} (hi : ∀ i < t, 2^32 ≤ walk i x) {i j : ℕ}
    (l : i < j) (h : j < t) (a : flagged (walk i x)) : walk j x%3 ≠ 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [walk,orbit_add]
  exact after_odd (odd_flag (hi i (by omega)) a) (by omega)

theorem unit_path {x t : ℕ} (hi : ∀ i < t, 2^32 ≤ walk i x)
    (sp : BandRecord.Simple t x) :
    path marked t x ≤ 1/2*allowance 28 + 1/2^32 := by
  let z := fun i => walk i x
  let S := (range t).filter (fun i => flagged (z i))
  let U := S.filter (fun i => z i%3 ≠ 0)
  have un : Set.InjOn z U := by
    have sel {i} (h : i ∈ U) := mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1
    intro i h j k e
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim (sp i j a (sel k) e)
    · exact a
    exact False.elim (sp j i a (sel h) e.symm)
  have known {y : ℕ} (hy : y ∈ U.image z) : 2^(28+4) ≤ y ∧ flagged y ∧ y%3 ≠ 0 := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp hy
    obtain ⟨m,u⟩ := mem_filter.mp h
    obtain ⟨l,a⟩ := mem_filter.mp m
    exact ⟨hi _ (mem_range.mp l),a,u⟩
  have v := unit_pack (n:=28) (S:=U.image z) (by decide)
    (fun _ h => (known h).1) (fun _ h => (known h).2.1) (fun _ h => (known h).2.2)
  rw [sum_image un] at v
  change ∑ i ∈ range t, (if flagged (z i) then weight (z i) else 0) ≤ _
  rw [← sum_filter]
  have sub : U ⊆ S := filter_subset _ _
  rw [← sum_sdiff sub]
  rw [add_comm]
  refine add_le_add v ?_
  by_cases e : (S \ U).Nonempty
  · obtain ⟨i,a⟩ := e
    have key {j} (h : j ∈ S \ U) : j<t ∧ flagged (z j) ∧ z j%3=0 := by
      have jh := (mem_sdiff.mp h).1
      obtain ⟨l,f⟩ := mem_filter.mp jh
      exact ⟨mem_range.mp l,f,by
        by_contra bad
        exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨jh,bad⟩)⟩
    rw [sum_eq_single_of_mem i a]
    · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hi i (key a).1)
    intro j b ne
    have ⟨u,af,r⟩ := key a
    have ⟨w,bf,s⟩ := key b
    rcases lt_or_gt_of_ne ne with p|p
    · exact False.elim (rare hi p u bf r)
    exact False.elim (rare hi p w af s)
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty]
  positivity

end CollatzAnalysis.ScoreBound
