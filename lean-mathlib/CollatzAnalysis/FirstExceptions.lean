import CollatzAnalysis.SixExceptions
import Collatz.FirstLoss

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# The three missing positive heights in block zero

Only positive starts are included in the count of three.
If zero is included, it adds precisely one further missing
value, namely zero itself.
-/

def positiveHeights (t : ℕ) := (Ico 1 (2^t)).image (walk t)

def positiveLosses (t : ℕ) := positiveHeights t \ oddHeights 0 t

def initialLayers (t : ℕ) : Finset ℕ := {1,2,thirdLayer t}

theorem first_losses {t : ℕ} (h : 5≤t) :
    positiveLosses t = (initialLayers t).image (fun d => missingResidue d (t-d)) := by
  ext y
  rw [positiveLosses,Finset.mem_sdiff,positiveHeights,mem_image,mem_odd_heights]
  have e : (∃ x, x ∈ Ico 1 (2^t) ∧ walk t x=y) ↔ ∃ x, 0<x ∧ x<2^t ∧ walk t x=y := by
    simp only [mem_Ico,and_assoc]
    rfl
  rw [e,initial_missing_iff h,mem_image]
  simp only [initialLayers,mem_insert,mem_singleton]

theorem initial_size (t : ℕ) : (initialLayers t).card=3 := by
  unfold initialLayers thirdLayer
  split <;> decide

theorem three_exceptions {t : ℕ} (h : 5≤t) : (positiveLosses t).card=3 := by
  have b : ∀ d ∈ initialLayers t, d≤t := by
    intro d m
    simp only [initialLayers,mem_insert,mem_singleton,thirdLayer] at m
    split at m <;> omega
  rw [first_losses h,card_image_of_injOn,initial_size]
  intro a p c q e
  rcases Nat.lt_trichotomy a c with l|l|l
  · exact False.elim ((missing_decreases l (b c q)).ne e.symm)
  · exact l
  · exact False.elim ((missing_decreases l (b a p)).ne e)

theorem removed_initial (t : ℕ) :
    removedHeights 0 t=insert 0 (positiveLosses t) := by
  have z : walk t 0=0 := by
    induction t with
    | zero => rfl
    | succ n ih => exact ih
  have s : blockHeights 0 t=insert 0 (positiveHeights t) := by
    ext y
    rw [mem_block_heights,mem_insert,positiveHeights,mem_image]
    simp only [inBlock,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.zero_le,true_and,mem_Ico]
    constructor
    · rintro ⟨x,p,rfl⟩
      by_cases h : x=0
      · exact Or.inl (h ▸ z)
      · exact Or.inr ⟨x,⟨by omega,p⟩,rfl⟩
    · rintro (rfl|⟨x,⟨_,q⟩,r⟩)
      · exact ⟨0,by positivity,z⟩
      · exact ⟨x,q,r⟩
  have n : 0 ∉ oddHeights 0 t := by
    rw [mem_odd_heights]
    rintro ⟨x,_,h,e⟩
    exact (walk_pos (x:=x) (by omega) t).ne' e
  rw [removedHeights,s,positiveLosses]
  ext y
  rw [Finset.mem_sdiff,mem_insert,mem_insert,Finset.mem_sdiff]
  by_cases a : y=0 <;> simp [a,n]

theorem four_initial {t : ℕ} (h : 5≤t) :
    (removedHeights 0 t).card=4 := by
  have p : 0 ∉ positiveLosses t := by
    rw [positiveLosses,Finset.mem_sdiff,positiveHeights,mem_image]
    rintro ⟨⟨x,m,e⟩,_⟩
    exact (walk_pos (x:=x) (mem_Ico.mp m).1 t).ne' e
  rw [removed_initial,card_insert_of_notMem p,three_exceptions h]

end

end CollatzAnalysis.Collisions
