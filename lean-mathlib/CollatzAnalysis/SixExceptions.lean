import CollatzAnalysis.HighValues
import Collatz.MissingValues

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Deleting every even start costs exactly six values from step six

The core theorem classifies the missing values at every
positive time in every noninitial block. Different fall
counts give different heights. Count the eligible fall
counts and relate the same rule to the top height band.
-/

def blockStarts (j t : ℕ) := Ico (2^t*j) (2^t*(j+1))

def blockHeights (j t : ℕ) := (blockStarts j t).image (walk t)

def oddHeights (j t : ℕ) :=
  ((blockStarts j t).filter fun x => x%2=1).image (walk t)

def removedHeights (j t : ℕ) := blockHeights j t \ oddHeights j t

def removedLayers (t : ℕ) :=
  (range (t+1)).filter fun d => exceptional d (t-d)

theorem mem_starts {j t x : ℕ} : x ∈ blockStarts j t ↔ inBlock j t x := mem_Ico

theorem mem_block_heights {j t y : ℕ} :
    y ∈ blockHeights j t ↔ ∃ x, inBlock j t x ∧ walk t x=y := by
  simp only [blockHeights,mem_image,mem_starts]

theorem mem_odd_heights {j t y : ℕ} :
    y ∈ oddHeights j t ↔ hasOdd j t y := by
  simp only [oddHeights,mem_image,mem_filter,mem_starts,hasOdd,and_assoc]

theorem mem_removed_layers {t d : ℕ} :
    d ∈ removedLayers t ↔ d≤t ∧ exceptional d (t-d) := by
  simp [removedLayers]

theorem removed_heights {j t : ℕ} (p : 0<j) (z : 0<t) :
    removedHeights j t = (removedLayers t).image (missingValue j t) := by
  ext y
  rw [removedHeights,Finset.mem_sdiff,mem_block_heights,mem_odd_heights,missing_iff p z]
  simp only [mem_image,mem_removed_layers,and_assoc]

theorem missing_inj {j : ℕ} (p : 0<j) (t : ℕ) :
    Set.InjOn (missingValue j t) ↑(removedLayers t) := by
  intro d x e y q
  obtain ⟨l,h⟩ := mem_removed_layers.mp x
  obtain ⟨l',h'⟩ := mem_removed_layers.mp y
  obtain ⟨a,u,f,g⟩ := (missing_is_lost p l h).1
  obtain ⟨b,v,i,k⟩ := (missing_is_lost p l' h').1
  exact f.symm.trans ((block_falls p u v (g.trans (q.trans k.symm))).trans i)

theorem removed_layers_size (t : ℕ) : (removedLayers t).card=min t 6 := by
  let f (i : ℕ) := if t≤6 ∨ i<4 then i+1 else t+i-5
  rw [← card_range (min t 6),eq_comm]
  apply card_bij (fun i _ => f i)
  · intro i q
    rw [mem_range] at q
    rw [mem_removed_layers,exceptional]
    unfold f
    split <;> omega
  · intro i p k q e
    rw [mem_range] at p q
    unfold f at e
    split at e <;> split at e <;> omega
  · intro d l
    rw [mem_removed_layers,exceptional] at l
    refine ⟨if t≤6 ∨ d≤4 then d-1 else d+5-t,?_,?_⟩
    · rw [mem_range]
      split <;> omega
    · unfold f
      split <;> split <;> omega

theorem six_exceptions {j t : ℕ} (p : 0<j) (z : 0<t) :
    (removedHeights j t).card=min t 6 := by
  rw [removed_heights p z,card_image_of_injOn (missing_inj p t),removed_layers_size]

theorem in_one {x t : ℕ} : inBlock 1 t x ↔ bits (t+1) x := by
  rw [inBlock,bits,Nat.mul_one,Nat.add_sub_cancel,Nat.pow_succ]

theorem lost_at_top {t d : ℕ} (p : d+2≤t) :
    topValues t d \ oddHeights 1 t = (Icc 1 (min d 4)).image (missingValue 1 t) := by
  ext y
  have pos : 0<1 := Nat.zero_lt_one
  rw [Finset.mem_sdiff,topValues,mem_image,mem_odd_heights,mem_image]
  constructor
  · rintro ⟨⟨x,m,rfl⟩,q⟩
    obtain ⟨a,h⟩ := (Peaks.high_by_budget (by omega : d<t)).mp m
    obtain ⟨b,e⟩ := (missing_row pos (by omega) (in_one.mpr a)).mp q
    unfold exceptional at b
    exact ⟨falls t x,mem_Icc.mpr (by omega),e.symm⟩
  · rintro ⟨i,m,rfl⟩
    rw [mem_Icc] at m
    have l : exceptional i (t-i) := by unfold exceptional; omega
    obtain ⟨⟨x,b,f,u⟩,q⟩ := missing_is_lost pos (by omega) l
    exact ⟨⟨x,(Peaks.high_by_budget (by omega)).mpr ⟨in_one.mp b,by omega⟩,u⟩,q⟩

theorem four_at_top {t d : ℕ} (p : d+2≤t) :
    (topValues t d \ oddHeights 1 t).card=min d 4 := by
  have sub : (↑(Icc 1 (min d 4)) : Set ℕ) ⊆ ↑(removedLayers t) := by
    intro i q
    have m := mem_Icc.mp q
    rw [mem_coe,mem_removed_layers,exceptional]
    omega
  rw [lost_at_top p,card_image_of_injOn ((missing_inj (Nat.zero_lt_one) t).mono sub),
    Nat.card_Icc]
  omega

end

end CollatzAnalysis.Collisions
