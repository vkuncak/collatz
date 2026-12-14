import CollatzAnalysis.BandFibers

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Counting each height once

A height with m witnesses gets weight f(m). Give each
individual witness the share f(m)/m. For f constant one
this yields the distinct count. Taking f to be the indicator
of a multiplicity gives one column of the histogram.
-/

def score (w : ℕ → ℚ) (d : ℕ) (u : List ℕ) :=
  w (Fibers.multiplicity d u) / (Fibers.multiplicity d u : ℚ)

def total (w : ℕ → ℚ) (d h : ℕ) :=
  ∑ y ∈ heights d h, w (mult d h y)

theorem by_witness (w : ℕ → ℚ) (d h : ℕ) :
    total w d h = ∑ u ∈ lists d h, score w d u := by
  have r : ∀ u ∈ lists d h, output d u ∈ heights d h :=
    fun _ e => mem_image_of_mem _ e
  rw [total,← sum_fiberwise_of_maps_to r]
  apply sum_congr rfl
  intro y hy
  have m : (mult d h y:ℚ)≠0 := by exact_mod_cast (mult_pos hy).ne'
  calc
    _ = ∑ _ ∈ (lists d h).filter (fun u => output d u=y), w (mult d h y)/(mult d h y : ℚ) := by
      rw [sum_const,nsmul_eq_mul]
      change _ = (mult d h y : ℚ) * _
      field_simp
    _ = _ := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨e,z⟩ := mem_filter.mp hu
      rw [score,mult_eq e,z]

def histogram (d k h : ℕ) :=
  ((heights d h).filter fun y => mult d h y=k).card

theorem total_histogram (d k : ℕ) :
    total (fun m => if m=k then 1 else 0) d = fun h => (histogram d k h : ℚ) := by
  funext h
  simp only [total,histogram,sum_boole]

theorem total_distinct (d : ℕ) :
    total (fun _ => 1) d = fun h => ((heights d h).card : ℚ) := by
  funext h
  simp [total]

theorem score_stable {u : List ℕ} {a d n : ℕ} (w : ℕ → ℚ)
    (p : ∀ j ∈ u, j≤d) (ha : a≤d) (big : cap d ≤ n) (v : List ℕ) :
    score w d (u ++ (List.replicate (n+1) a ++ v)) =
      score w d (u ++ (List.replicate n a ++ v)) := by
  rw [score,score,long_digit ha big p v]

end

end CollatzAnalysis.Collisions
