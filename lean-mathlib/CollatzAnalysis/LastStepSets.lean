import CollatzAnalysis.FiberPolynomial
import Collatz.MeetingDigits

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Remove a common final step before comparing heights

A rise takes the leading slot in the list of reversed fall
counts precisely when its digit equals the full fall budget.
All other lists end their parity word in a fall. The two
sets of heights can overlap. Their individual sizes are
the counts in two shorter layers.
-/

theorem same_images {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (e : ∀ a ∈ s, ∀ b ∈ s, f a=f b ↔ g a=g b) :
    (s.image f).card = (s.image g).card := by
  have sel : ∀ b ∈ s.image f, ∃ a ∈ s, f a=b := fun _ p => mem_image.mp p
  choose a ha ea using sel
  refine card_bij (fun b hb => g (a b hb)) (fun b hb => mem_image_of_mem _ (ha b hb)) ?_ ?_
  · intro b hb c hc p
    exact (ea b hb).symm.trans (((e _ (ha b hb) _ (ha c hc)).mpr p).trans (ea c hc))
  · intro c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    have h := mem_image_of_mem f hu
    exact ⟨f u,h,(e _ (ha _ h) _ hu).mp (ea _ h)⟩

def fallSet (d h : ℕ) := (lists d h).image (output (d+1))

def riseSet (d h : ℕ) := (lists d h).image (fun u => output d (d::u))

def overlap (d h : ℕ) := fallSet d (h+1) ∩ riseSet (d+1) h

theorem fall_card (d h : ℕ) : (fallSet d h).card = (heights d h).card := by
  apply same_images
  intro u hu v hv
  obtain ⟨l,x⟩ := mem_lists.mp hu
  obtain ⟨m,y⟩ := mem_lists.mp hv
  have z := l.trans m.symm
  rw [← test_output (legal_more x) (legal_more y) z,← test_output x y z]

theorem rise_card (d h : ℕ) : (riseSet d h).card = (heights d h).card := by
  apply same_images
  intro u hu v hv
  obtain ⟨l,x⟩ := mem_lists.mp hu
  obtain ⟨m,y⟩ := mem_lists.mp hv
  have z := l.trans m.symm
  have a : legal d (d::u) := ⟨le_rfl,x⟩
  have b : legal d (d::v) := ⟨le_rfl,y⟩
  rw [← test_output a b (congrArg Nat.succ z),cancel_head,← test_output x y z]

theorem last_union (d h : ℕ) :
    heights (d+1) (h+1) = fallSet d (h+1) ∪ riseSet (d+1) h := by
  ext y
  simp only [heights,fallSet,riseSet,mem_union,mem_image,mem_lists]
  constructor
  · rintro ⟨u,⟨len,p⟩,rfl⟩
    cases u with
    | nil => simp at len
    | cons a u =>
      rw [legal] at p
      by_cases eq : a=d+1
      · subst a
        exact Or.inr ⟨u,⟨Nat.succ.inj len,p.2⟩,rfl⟩
      · exact Or.inl ⟨a::u,⟨len,by rw [legal]; exact ⟨by omega,p.2⟩⟩,rfl⟩
  · rintro (⟨v,⟨l,p⟩,rfl⟩|⟨u,⟨l,p⟩,rfl⟩)
    · exact ⟨v,⟨l,legal_more p⟩,rfl⟩
    · exact ⟨(d+1)::u,⟨congrArg Nat.succ l,⟨le_rfl,p⟩⟩,rfl⟩

theorem count_last (d h : ℕ) :
    (heights (d+1) (h+1)).card + (overlap d h).card =
      (heights d (h+1)).card + (heights (d+1) h).card := by
  rw [last_union,overlap,card_union_add_card_inter,fall_card,rise_card]

theorem in_overlap {d h y : ℕ} :
    y ∈ overlap d h ↔ ∃ u ∈ lists (d+1) h, ∃ v ∈ lists d (h+1),
      pass ((d+1)::u) v 0 ∧ output (d+1) v = y := by
  rw [overlap,fallSet,riseSet,mem_inter]
  have eq : ∀ u ∈ lists (d+1) h, ∀ v ∈ lists d (h+1),
      pass ((d+1)::u) v 0 ↔ output (d+1) ((d+1)::u) = output (d+1) v := by
    intro u p v q
    obtain ⟨l,x⟩ := mem_lists.mp p
    obtain ⟨m,z⟩ := mem_lists.mp q
    exact test_output ⟨le_rfl,x⟩ (legal_more z) (by simp [l,m])
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨v,q,rfl⟩ := mem_image.mp a
    obtain ⟨u,p,e⟩ := mem_image.mp b
    exact ⟨u,p,v,q,(eq u p v q).mpr e,rfl⟩
  · rintro ⟨u,p,v,q,e,rfl⟩
    exact ⟨mem_image_of_mem _ q,mem_image.mpr ⟨u,p,(eq u p v q).mp e⟩⟩

theorem shared (b h : ℕ) :
    output (b+2) (List.replicate (h+1) b) ∈ overlap (b+1) h := by
  refine in_overlap.mpr ⟨List.replicate h (b+1),?_,_,?_,bridge b h,rfl⟩ <;>
    exact mem_lists.mpr ⟨List.length_replicate,repeat_legal (by omega) _⟩

theorem shared_pos (b h : ℕ) : 0 < (overlap (b+1) h).card :=
  card_pos.mpr ⟨_,shared b h⟩

theorem shared_unique {b : ℕ} (r : b≤1) (h : ℕ) : (overlap (b+1) h).card=1 := by
  apply card_eq_one.mpr
  refine ⟨output (b+2) (List.replicate (h+1) b),?_⟩
  ext y
  rw [mem_singleton]
  refine ⟨?_,fun e => e.symm ▸ shared b h⟩
  intro a
  obtain ⟨u,p,v,q,passage,rfl⟩ := in_overlap.mp a
  obtain ⟨l,z⟩ := mem_lists.mp q
  have t := (mem_lists.mp p).2
  have k : v = List.replicate v.length b := by
    obtain rfl|rfl : b=0 ∨ b=1 := by omega
    · exact (cross_two t z passage).2
    · exact cross_three t z passage
  rw [l] at k
  rw [k]

end

end CollatzAnalysis.Collisions
