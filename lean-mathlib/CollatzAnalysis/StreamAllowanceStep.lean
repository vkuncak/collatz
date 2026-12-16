import CollatzAnalysis.StreamVisitPeriod
import Collatz.StreamLastRise

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# Exactly one new slice of the table

Look at the set difference on the finer of the
two periods. The old test gives three copies of
each passing residue. An ordinary winner can be
lost for the first time at $r+1$ only to a rival
with exactly that excess in rises.
-/

def changes (d r : ℕ) :=
  (range (stride d (r+1))).filter fun x => ¬byRises d r x ∧ byRises d (r+1) x

def priorCells (d r : ℕ) := (range (stride d (r+1))).filter fun x => ¬byRises d r x

variable {z : ℝ} {d r x : ℕ}

theorem prior_mass (z : ℝ) (d r : ℕ) :
    measured z d (r+1) (priorCells d r)=quota z d r := by
  rw [measured,priorCells,sum_filter,three_parts,sum_range_add,sum_range_add,
    ← sum_add_distrib,← sum_add_distrib,quota_sum]
  apply sum_congr rfl
  intro x _
  rw [Nat.add_comm (stride d r+_),← Nat.add_assoc,Nat.add_comm (stride d r) x]
  simp only [rise_period,entry]
  split
  · exact ternary_sum z d r x
  simp

theorem charge_mass (z : ℝ) (d r : ℕ) :
    measured z d (r+1) (changes d r)=quota z d r-quota z d (r+1) := by
  have h : cells d (r+1)⊆priorCells d r := by
    intro x hx
    obtain ⟨s,a⟩ := mem_cells.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr s,restrict a le_rfl r.le_succ⟩
  have k : changes d r=priorCells d r \ cells d (r+1) := by
    ext x
    rw [Finset.mem_sdiff]
    simp only [priorCells,mem_cells,changes,mem_filter,mem_range]
    tauto
  rw [k,← prior_mass,eq_sub_iff_add_eq,quota,measured,measured]
  exact sum_sdiff h

abbrev NewItem := Σ _ : ℕ, ℕ

def newBills (d r : ℕ) :=
  (range (capacity (r+1)+1)).sigma fun i => cells (d+i) 0

def quickRead (d : ℕ) (u : NewItem) := recover d (walk (d+u.1) u.2)

def debit (z : ℝ) (d r : ℕ) (u : NewItem) :=
  due z u.1 (r+1) * coin z (d+u.1) 0 u.2

theorem new_entry (p : 0<z) (x : ℕ) (b : x∈changes d r) :
    ∃ u ∈ newBills d r, quickRead d u=x ∧ coin z d (r+1) x≤debit z d r u := by
  simp only [changes,mem_range,mem_filter] at b
  obtain ⟨i,v,h⟩ := full_cost b.1 b.2.1 b.2.2
  have j := pay p h
  rw [Nat.sub_self] at j
  obtain ⟨l,_,e,_,g,k⟩ := h
  rw [Nat.sub_self] at g k
  refine ⟨⟨i,v⟩,?_,?_,j.le⟩
  · simp only [newBills,mem_sigma,mem_range,mem_cells,capacity]
    have := five_eight l
    exact ⟨by omega,g,k⟩
  change recover d (walk (d+i) v)=x
  rw [e,recovers (ordinary b.2.1)]

theorem new_cost (p : 0<z) (d r : ℕ) :
    quota z d r-quota z d (r+1) ≤ ∑ i ∈ range (capacity (r+1)+1),
      due z i (r+1) * wins z (d+i) := by
  have g (u : NewItem) : 0≤debit z d r u := by unfold debit due coin;positivity
  have a := cover_sum (changes d r) (newBills d r) (quickRead d)
    (coin z d (r+1)) (debit z d r) g (new_entry p)
  rw [← charge_mass,measured]
  simpa only [newBills,sum_sigma,debit,← quota_zero,quota,mul_sum] using a

end

end CollatzAnalysis.Extra
