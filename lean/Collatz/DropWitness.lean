import Collatz.DropPeak

/-!
# Two examples checked by the kernel

Here are the proposed answers (`DropScan.goal32`). First
trace just two starts, without running the universal test.

* From $2\,788\,008\,987$ the first drop is at 447, to
  $2\,710\,690\,535$ (`DropScan.last32`). This proves a lower
  bound on **any** common deadline.
* From $4\,015\,548\,263$ we reach the proposed $H$ at step
  189 (`DropScan.peak32`). Each of the five listed visits
  ends with these same steps (`DropScan.via_fastest`).

These are short individual computations. To prove sharpness
we still need to rule out a later drop, a larger height or
an earlier visit from **any** of the starting rows.
-/

namespace Collatz.DropScan

def goal32 : Target :=
  ⟨447,3562942561397226080,189,
    [(1410123943,197), (2115185915,196), (2379584155,193),
     (2677032175,190), (4015548263,189)]⟩

theorem tail_false {x f y : Nat} (h : Prefix.tail x f y = false) :
    ∀ i, i ≤ f → x ≤ walk i y := by
  induction f generalizing y with
  | zero =>
    rw [Prefix.tail,Bool.eq_false_iff,ne_eq,Nat.blt_eq,Nat.not_lt] at h
    intro i l
    have := show i = 0 by omega
    subst i
    exact h
  | succ f ih =>
    rw [Prefix.tail,Bool.or_eq_false_iff,Bool.eq_false_iff,ne_eq,Nat.blt_eq,Nat.not_lt,Prefix.fast_eq] at h
    intro i l
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by omega)

set_option maxRecDepth 6000 in
theorem last32 :
    walk 447 2788008987 = 2710690535 ∧
    ∀ i, i < 447 → 2788008987 ≤ walk i 2788008987 := by
  have h : Prefix.tail 2788008987 446 2788008987 = false := by decide +kernel
  exact ⟨by decide +kernel,fun i l => tail_false h i (by omega)⟩

set_option maxRecDepth 3000 in
theorem peak32 : walk 189 4015548263 = 3562942561397226080 := by decide +kernel

theorem via_fastest : ∀ v ∈ goal32.visits,
    189 ≤ v.2 ∧ walk (v.2-189) v.1 = 4015548263 := by decide +kernel

theorem listed32 {z i : Nat} (m : (z,i) ∈ goal32.visits) :
    walk i z = 3562942561397226080 := by
  obtain ⟨l,h⟩ := via_fastest _ m
  change 189 ≤ i at l
  change walk (i-189) z = _ at h
  rw [show i = (i-189)+189 by omega,walk,orbit_add]
  change walk 189 (walk (i-189) z) = _
  rw [h]
  exact peak32

theorem necessary32 {D : Nat} (h : Deadline (2^32) D) : 447 ≤ D := by
  obtain ⟨i,l,v⟩ := h 2788008987 (by decide) (by decide)
  have w := Nat.le_of_not_gt fun g => Nat.not_lt_of_ge (last32.2 i g) v
  omega

end Collatz.DropScan
