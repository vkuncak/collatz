import CollatzAnalysis.ShiftProducts

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# Which rows account for the limiting products?

The rows already matched at a fixed early time give a
lower bound for the sum on exactly equal pairs. The full
product is an upper bound. The two bounds can be made to
agree in the limit. This argument works from either side
of a pair of shifted starts.
-/

def equalRow (d n x : ℕ) := if Collatz.walk n x = Collatz.walk n (x+d)
  then productHeight d n x else 0

def equalSum (i d n : ℕ) := ∑ x ∈ range (2^n), equalRow d n (x+i)

theorem equal_le (d n x : ℕ) :
    0 ≤ equalRow d n x ∧ equalRow d n x ≤ productHeight d n x := by
  unfold equalRow productHeight
  split <;> constructor <;> first | exact le_rfl | positivity

theorem equal_start (d : ℕ) :
    Tendsto (equalSum 0 d) atTop (𝓝 (rho d * (1/3:ℝ))) := by
  apply tendsto_order.mpr
  constructor
  · intro a h
    have q := (lower_limit d).mul_const (1/3:ℝ)
    obtain ⟨k,hk⟩ := (q.eventually (lt_mem_nhds h)).exists
    filter_upwards [eventually_ge_atTop k,(frozen_limit d k).eventually
      (lt_mem_nhds hk)] with n hn e
    apply lt_of_lt_of_le e
    apply sum_le_sum
    intro x _
    rw [add_zero]
    split
    · next p => simp only [equalRow,productHeight,columnSquare,← (Met.later p hn).1,ite_true,sq,le_refl]
    exact (equal_le ..).1
  intro a h
  filter_upwards [(cross_limit d).eventually (gt_mem_nhds h)] with n hn
  apply lt_of_le_of_lt _ hn
  apply sum_le_sum
  intro x _
  rw [add_zero]
  exact (equal_le ..).2

theorem equal_limit (i d : ℕ) :
    Tendsto (equalSum i d) atTop (𝓝 (rho d * (1/3:ℝ))) :=
  move_limit (g := equalRow d) d i (equal_le d) (equal_start d)

def probe (P : ℕ → ℕ → Prop) (i j n : ℕ) := ∑ x ∈ range (2^n),
  if P (Collatz.walk n (x+i)) (Collatz.walk n (x+j)) then columnSquare n (x+i) else 0

theorem equality_limit (i j : ℕ) :
    Tendsto (probe Eq i j) atTop (𝓝 (rho (gap i j) * (1/3:ℝ))) := by
  refine (equal_limit (min i j) (gap i j)).congr ?_
  intro n
  unfold equalSum probe equalRow productHeight columnSquare
  apply sum_congr rfl
  intro x _
  rcases le_total i j with p|p
  · rw [min_eq_left p, show x+i+gap i j=x+j by unfold gap; omega]
    by_cases e : Collatz.walk n (x+i) = Collatz.walk n (x+j) <;> simp [e,sq]
  rw [min_eq_right p, show x+j+gap i j=x+i by unfold gap; omega]
  by_cases e : Collatz.walk n (x+i) = Collatz.walk n (x+j)
  · simp [e,sq]
  simp [e,Ne.symm e]

end

end CollatzAnalysis.Pairs
