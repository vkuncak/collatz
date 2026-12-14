import CollatzAnalysis.LastStepSets

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# A bound from Pascal's rule and all its equality cases

Use affine residues for the small boundary computations.
The recursion itself counts the actual heights. Once a
strict inequality occurs, it propagates by adding a fall
or by adding a rise.
-/

theorem list_size (d h : ℕ) : (lists d h).card = (h+d).choose d := by
  induction d generalizing h with
  | zero =>
    have e : lists 0 h = {List.replicate h 0} := by
      ext u
      rw [mem_lists,mem_singleton]
      constructor
      · rintro ⟨l,x⟩
        simpa [l] using zero_digits x
      · rintro rfl
        exact ⟨List.length_replicate,repeat_legal le_rfl _⟩
    simp [e]
  | succ d ih =>
    induction h with
    | zero => simp [lists]
    | succ h hi =>
      have e := sum_step (M:=ℕ) (fun _ => 1) d h
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,ih,hi] at e
      rw [e,show h+1+(d+1)=(h+1+d)+1 by omega,Nat.choose_succ_succ,
        show h+1+d=h+(d+1) by omega]

theorem at_zero (d : ℕ) : (heights d 0).card = 1 := by simp [heights,lists]

theorem one_count (h : ℕ) : (heights 1 h).card = h+1 := by
  rw [heights,card_image_of_injOn,list_size,Nat.choose_one_right]
  intro u p v q e
  obtain ⟨l,x⟩ := mem_lists.mp p
  obtain ⟨m,y⟩ := mem_lists.mp q
  exact one_inj x y ((test_output x y (l.trans m.symm)).mpr e)

def ceiling (b h : ℕ) := (h+b).choose (b+1)+1

theorem ceiling_zero (b : ℕ) : ceiling b 0 = 1 := by simp [ceiling]

theorem ceiling_step (b h : ℕ) :
    ceiling (b+1) (h+1) + 1 = ceiling b (h+1) + ceiling (b+1) h := by
  unfold ceiling
  rw [show h+1+(b+1)=(h+1+b)+1 by omega,Nat.choose_succ_succ,
    show h+1+b=h+(b+1) by omega]
  simp only [Nat.succ_eq_add_one]
  omega

theorem last_bound (b h : ℕ) : (heights (b+1) h).card ≤ ceiling b h := by
  induction b generalizing h with
  | zero => simp [one_count,ceiling]
  | succ b ih =>
    induction h with
    | zero => simp [at_zero,ceiling_zero]
    | succ h hi =>
      have := ih (h+1)
      have := count_last (b+1) h
      have := shared_pos b h
      have := ceiling_step b h
      omega

theorem through_three {b : ℕ} (e : b≤2) (h : ℕ) :
    (heights (b+1) h).card = ceiling b h := by
  induction b generalizing h with
  | zero => simp [one_count,ceiling]
  | succ b ih =>
    induction h with
    | zero => simp [at_zero,ceiling_zero]
    | succ h hi =>
      have := ih (by omega) (h+1)
      have := count_last (b+1) h
      have := shared_unique (b:=b) (by omega) h
      have := ceiling_step b h
      omega

theorem residues_card (d h : ℕ) :
    (heights d h).card = ((lists d h).image fun u => Fibers.value u % 3^h).card := by
  apply same_images
  intro u p v q
  obtain ⟨l,x⟩ := mem_lists.mp p
  obtain ⟨m,y⟩ := mem_lists.mp q
  simpa only [l] using output_eq x y (l.trans m.symm)

theorem small_corners :
    (heights 4 2).card = 6 ∧
    (heights 4 3).card = 15 ∧
    (heights 5 2).card = 6 := by
  rw [residues_card,residues_card,residues_card]
  decide +kernel

theorem one_rise_size (d : ℕ) : (heights (d+1) 1).card = 2 := by
  rw [residues_card]
  have e : ((lists (d+1) 1).image fun u => Fibers.value u % 3^1) = {1,2} := by
    ext y
    simp only [mem_image,mem_lists,mem_insert,mem_singleton]
    constructor
    · rintro ⟨u,⟨l,x⟩,rfl⟩
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp l
      simp [Fibers.value]
      clear l x
      induction a with
      | zero => decide
      | succ a ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with e|e <;> rw [e] <;> decide
    · rintro (rfl|rfl)
      · exact ⟨[0],⟨rfl,⟨by omega,trivial⟩⟩,rfl⟩
      · exact ⟨[1],⟨rfl,⟨by omega,trivial⟩⟩,rfl⟩
  rw [e]
  decide

theorem ceiling_back {b h : ℕ}
    (e : (heights (b+2) (h+1)).card = ceiling (b+1) (h+1)) :
    (heights (b+1) (h+1)).card = ceiling b (h+1) ∧
    (heights (b+2) h).card = ceiling (b+1) h := by
  change (heights (b+1+1) (h+1)).card = _ at e
  change _ ∧ (heights (b+1+1) h).card = _
  have := last_bound b (h+1)
  have := last_bound (b+1) h
  have := count_last (b+1) h
  have := shared_pos b h
  have := ceiling_step b h
  omega

theorem ceiling_iff (b h : ℕ) : (heights (b+1) h).card = ceiling b h ↔
    b≤2 ∨ h≤1 ∨ b=3 ∧ h=2 := by
  constructor
  · induction b generalizing h with
    | zero => omega
    | succ b ih =>
      induction h with
      | zero => omega
      | succ h hi =>
        intro e
        obtain ⟨l,r⟩ := ceiling_back e
        have := ih _ l
        have := hi r
        by_cases a : b=2 ∧ h=2
        · obtain ⟨rfl,rfl⟩ := a
          have n : ceiling (2+1) (2+1)=16 := by decide
          have z := small_corners.2.1
          exact False.elim ((show (15:ℕ)≠16 by decide) (z.symm.trans (e.trans n)))
        by_cases c : b=3 ∧ h=1
        · obtain ⟨rfl,rfl⟩ := c
          have n : ceiling (3+1) (1+1)=7 := by decide
          have z := small_corners.2.2
          exact False.elim ((show (6:ℕ)≠7 by decide) (z.symm.trans (e.trans n)))
        omega
  · rintro (q|q|⟨rfl,rfl⟩)
    · exact through_three q h
    · obtain rfl | rfl : h=0 ∨ h=1 := by omega
      · rw [at_zero,ceiling_zero]
      · rw [one_rise_size,ceiling,add_comm 1 b,Nat.choose_self]
    · exact small_corners.1

end

end CollatzAnalysis.Collisions
