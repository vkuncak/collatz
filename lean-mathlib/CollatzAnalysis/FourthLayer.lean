import CollatzAnalysis.IntersectionDegree
import Collatz.FourFalls

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Exactly two shared heights after the second rise

A length-three comparison or longer can end on only two
different residues. Both have explicit witnesses in each
last-step group.
-/

theorem two_shared (n : ℕ) :
    overlap 3 (n+2) =
      {output 4 (lowEnd (n+1)), output 4 (List.replicate (n+3) 2)} := by
  ext y
  simp only [mem_insert,mem_singleton]
  constructor
  · intro r
    obtain ⟨u,p,v,q,e,rfl⟩ := in_overlap.mp r
    obtain ⟨l,x⟩ := mem_lists.mp p
    obtain ⟨k,z⟩ := mem_lists.mp q
    refine (cross_four x z e l k).elim ?_ ?_
    · intro g
      have w : v.length=(List.replicate (n+3) 2).length := by rw [k,List.length_replicate]
      exact Or.inr ((test_output (legal_more z) (repeat_legal (by decide) _) w).mp g)
    · intro g
      have w : v.length=(lowEnd (n+1)).length := by rw [k,low_length]
      exact Or.inl ((test_output (legal_more z) (legal_weaken (low_legal _) (by decide)) w).mp g)
  · rintro (rfl|rfl)
    · exact in_overlap.mpr ⟨otherFour n,mem_lists.mpr ⟨other_length n,legal_more (other_legal n)⟩,
        lowEnd (n+1),mem_lists.mpr ⟨low_length _,legal_more (low_legal _)⟩,other_bridge n,rfl⟩
    · exact shared 2 (n+2)

theorem overlap_four (n : ℕ) : (overlap 3 (n+2)).card = 2 := by
  rw [two_shared]
  have x : legal 4 (lowEnd (n+1)) := legal_weaken (low_legal _) (by decide)
  have y : legal 4 (List.replicate (n+3) 2) := repeat_legal (by decide) _
  have l : (lowEnd (n+1)).length=(List.replicate (n+3) 2).length := by
    rw [low_length,List.length_replicate]
  exact card_pair (fun h => four_distinct (n+1) ((test_output x y l).mpr h))

def deficitCount (d h : ℕ) := ceiling d h - (heights (d+1) h).card

theorem deficit_recurrence (b h : ℕ) :
    deficitCount (b+1) (h+1) + 1 =
    deficitCount (b+1) h + deficitCount b (h+1) + (overlap (b+1) h).card := by
  unfold deficitCount
  have := last_bound b (h+1)
  have := last_bound (b+1) h
  have := last_bound (b+1) (h+1)
  have := ceiling_step b h
  have := count_last (b+1) h
  omega

theorem fourth_shortfall (n : ℕ) : deficitCount 3 (n+2) = n := by
  induction n with
  | zero =>
    rw [deficitCount,small_corners.1]
    decide
  | succ n ih =>
    have e := deficit_recurrence 2 (n+2)
    have z : deficitCount 2 (n+2+1) = 0 := by
      rw [deficitCount,through_three (by decide),Nat.sub_self]
    rw [z,ih,overlap_four] at e
    change deficitCount (2+1) (n+2+1) = n+1
    omega

theorem deficit_add (b h : ℕ) :
    deficitCount (b+1) h + deficitCount b (h+1) ≤ deficitCount (b+1) (h+1) := by
  have := deficit_recurrence b h
  have := shared_pos b h
  omega

theorem shortfall_lower (b n : ℕ) :
    (n+(b+1)).choose (b+1) ≤ deficitCount (b+3) (n+3) := by
  induction b generalizing n with
  | zero =>
    rw [Nat.choose_one_right,show n+3=n+1+2 by omega,fourth_shortfall]
  | succ b ih =>
    change (n+(b+1+1)).choose (b+1+1) ≤ deficitCount (b+3+1) (n+3)
    induction n with
    | zero =>
      have l := (Nat.le_add_left _ (deficitCount (b+3+1) 2)).trans (deficit_add (b+3) 2)
      simpa using (ih 0).trans l
    | succ n hi =>
      rw [show n+1+(b+1+1)=(n+1+(b+1))+1 by omega,Nat.choose_succ_succ]
      have q := ih (n+1)
      rw [show n+1+(b+1)=n+(b+1+1) by omega] at q ⊢
      rw [add_comm ((n+(b+1+1)).choose (b+1))]
      exact (Nat.add_le_add hi q).trans (deficit_add (b+3) (n+3))

end

end CollatzAnalysis.Collisions
