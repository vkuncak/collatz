import CollatzAnalysis.ExceptionMass
import Collatz.OddCylinder

/-!
# Exceptional cylinders for the odd map

At fixed odd depth $h$, group the least positive representatives
of exceptional valuation words by the total number $h+e$ of
divisions. Each has normalized weight $2^{-(h+e)}$ among odd
starts. Every exceptional class is represented exactly once.
This file works with the finite weighted count directly.
-/

namespace CollatzAnalysis.Survival

open Collatz Multiplier InverseTime Filter Topology
open scoped Classical

variable {h e x : ℕ}

noncomputable def oddExceptions (h e : ℕ) :=
  (exceptions h e).filter (fun x => x%2=1 ∧ walk (h+e) x%2=1)

theorem mem_oddExceptions :
    x ∈ oddExceptions h e ↔ OddException h x ∧ totalCost h x=h+e := by
  rw [oddExceptions,Finset.mem_filter,mem_exceptions,exception_iff]

theorem odd_once (p : 0<h) :
    OddException h x ↔ ∃! e, e<h ∧ x ∈ oddExceptions h e := by
  constructor
  · intro q
    obtain ⟨j,k,t⟩ := q.falls p
    refine ⟨j,⟨k,mem_oddExceptions.mpr ⟨q,t⟩⟩,?_⟩
    rintro u ⟨_,d⟩
    have := (mem_oddExceptions.mp d).2
    omega
  rintro ⟨_,⟨_,a⟩,_⟩
  exact (mem_oddExceptions.mp a).1

noncomputable def oddMass (h : ℕ) : ℝ :=
  ∑ e ∈ Finset.range h, (oddExceptions h e).card/(2:ℝ)^(h+e)

theorem odd_mass_le (h : ℕ) : 0≤oddMass h ∧ oddMass h≤exceptionalMass h := by
  refine ⟨Finset.sum_nonneg (fun _ _ => by positivity),Finset.sum_le_sum (fun e _ => ?_)⟩
  have a : oddExceptions h e ⊆ exceptions h e := Finset.filter_subset ..
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card a)) (by positivity)

theorem odd_mass_bound (a : 2≤h) : oddMass h ≤ 160/(2:ℝ)^h :=
  (odd_mass_le h).2.trans (mass_bound a)

theorem odd_mass_decay {j : ℕ} (a : 8*2^(40*j)≤h) :
    2^h*oddMass h ≤ 160/(2:ℝ)^j :=
  (mul_le_mul_of_nonneg_left (odd_mass_le h).2 (by positivity)).trans (mass_decay a)

theorem odd_mass_little :
    Tendsto (fun h : ℕ => 2^h * oddMass h) atTop (𝓝 0) :=
  squeeze_zero (fun h => mul_nonneg (by positivity) (odd_mass_le h).1)
    (fun h => mul_le_mul_of_nonneg_left (odd_mass_le h).2 (by positivity)) mass_little

end CollatzAnalysis.Survival
