import CollatzAnalysis.DigitLists

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Relating the digit count to actual starting numbers

All sets refer to one complete period in the upper band.
The number of shortcut steps is the sum of the two counts.
Every start occurs exactly once in this parametrization.
-/

def bandRows (d h : ℕ) := (Ico (2^(h+d)) (2^(h+d+1))).filter
  fun x => falls (h+d) x=d

def row (d : ℕ) (u : List ℕ) := upperStart (assemble d u)

theorem row_length {d h : ℕ} {u : List ℕ} (p : u ∈ lists d h) :
    (assemble d u).length=h+d := by
  obtain ⟨l,a⟩ := mem_lists.mp p
  rw [← totals,(assembled a).1,(assembled a).2.1,l]

theorem mem_bandRows {d h x : ℕ} :
    x ∈ bandRows d h ↔ bits (h+d+1) x ∧ falls (h+d) x=d := by
  simp only [bandRows,mem_filter,mem_Ico,bits,Nat.add_sub_cancel]

theorem actual_height {d h : ℕ} {u : List ℕ} (p : u ∈ lists d h) :
    walk (h+d) (row d u) = output d u := by
  rw [row,output,(mem_lists.mp p).1]

theorem row_in_band {d h : ℕ} {u : List ℕ} (p : u ∈ lists d h) :
    row d u ∈ bandRows d h := by
  have a := upper_start_size (assemble d u)
  have e := upper_falls (assemble d u)
  obtain ⟨l,b⟩ := mem_lists.mp p
  rw [row_length p,(assembled b).1,l] at e
  rw [row_length p] at a
  exact mem_bandRows.mpr ⟨a,by rw [row,e]; omega⟩

theorem row_unique (d h : ℕ) : Set.InjOn (row d) ↑(lists d h) := by
  intro u p v q e
  have f := upper_start_inj ((row_length p).trans (row_length q).symm) e
  have g := levels_assemble (mem_lists.mp p).2
  rwa [f,levels_assemble (mem_lists.mp q).2,eq_comm] at g

theorem every_row {d h x : ℕ} (p : x ∈ bandRows d h) :
    ∃ u ∈ lists d h, row d u=x := by
  obtain ⟨sz,count⟩ := mem_bandRows.mp p
  obtain ⟨w,l,rfl⟩ := in_upper_band sz
  have f := upper_falls w
  rw [l,count] at f
  have e := totals w
  have hc : ones w=h := by omega
  have dc : w.count false=d := by omega
  have n := normal w
  rw [dc] at n
  exact ⟨levels w,mem_lists.mpr ⟨(levels_length w).trans hc,n.1⟩,
    by rw [row,n.2]⟩

theorem all_heights (d h : ℕ) :
    heights d h = (bandRows d h).image (walk (h+d)) := by
  ext y
  rw [heights,mem_image,mem_image]
  constructor
  · rintro ⟨u,p,rfl⟩
    exact ⟨_,row_in_band p,actual_height p⟩
  · rintro ⟨x,p,rfl⟩
    obtain ⟨u,e,rfl⟩ := every_row p
    exact ⟨_,e,(actual_height e).symm⟩

theorem all_witnesses (d h y : ℕ) :
    mult d h y = ((bandRows d h).filter fun x => walk (h+d) x=y).card := by
  unfold mult
  apply card_bij (fun u _ => row d u)
  · intro u p
    obtain ⟨e,rfl⟩ := mem_filter.mp p
    exact mem_filter.mpr ⟨row_in_band e,actual_height e⟩
  · intro u p v q
    exact row_unique d h (mem_filter.mp p).1 (mem_filter.mp q).1
  · intro x p
    obtain ⟨e,rfl⟩ := mem_filter.mp p
    obtain ⟨u,q,rfl⟩ := every_row e
    exact ⟨u,mem_filter.mpr ⟨q,(actual_height q).symm⟩,rfl⟩

end

end CollatzAnalysis.Collisions
