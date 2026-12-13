import Collatz.Basic

/-!
# A finite convergence certificate up to 16384

A path that never reaches 1 cannot enter the positive interval through 16384.
From each $x$ in it the certificate (`Sparse.small_reaches_bound`) gives a
visit to 1 within $105x$ shortcut steps. We use the smaller cutoff here
because it already makes the extra $+1$ in an odd step sufficiently small
relative to the current value.

Even inputs drop immediately. Inputs above one congruent to 1 modulo 4
drop in two steps. The kernel checks the remaining 4096 inputs.
-/

namespace Collatz.Sparse

private def drops (x : Nat) : Nat → Nat → Bool
  | 0, y => decide (y < x)
  | n+1, y => if y < x then true else drops x n (T y)

private theorem drops_spec {x n y : Nat} (h : drops x n y = true) :
    ∃ t ≤ n, walk t y < x := by
  induction n generalizing y with
  | zero => exact ⟨0,Nat.le_refl _,of_decide_eq_true h⟩
  | succ n ih =>
    rw [drops] at h
    split at h
    · rename_i lt
      exact ⟨0,Nat.zero_le _,lt⟩
    · obtain ⟨t,le,lt⟩ := ih h
      exact ⟨t+1,Nat.succ_le_succ le,lt⟩

private def check (k : Nat) : Bool := drops (4*k+3) 105 (4*k+3)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2000 in
private theorem checked : ∀ i : Fin 64, ∀ j : Fin 64, check (i.val*64+j.val) = true := by
  decide +kernel

theorem small_descent {x : Nat} (hx : 1 < x) (le : x ≤ 16384) :
    ∃ t ≤ 105, walk t x < x := by
  by_cases even : x % 2 = 0
  · refine ⟨1,by decide,?_⟩
    change T x < x
    rw [T,ite_eq_left even]
    omega
  by_cases one : x % 4 = 1
  · refine ⟨2,by decide,?_⟩
    change T (T x) < x
    have e : T x = (3*x+1)/2 := by rw [T,ite_eq_right even]
    rw [T,e,ite_eq_left (by omega)]
    omega
  have h := checked ⟨x/256,by omega⟩ ⟨x/4%64,by omega⟩
  change check (x/256*64+x/4%64) = true at h
  unfold check at h
  rw [show 4*(x/256*64+x/4%64)+3=x by omega] at h
  exact drops_spec h

theorem small_reaches_bound {x : Nat} (hx : 0 < x) (le : x ≤ 16384) :
    ∃ t ≤ 105*x, walk t x = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x = 1
    · exact ⟨0,Nat.zero_le _,e⟩
    obtain ⟨t,ht,lt⟩ := small_descent (by omega : 1 < x) le
    obtain ⟨i,hi,eq⟩ := ih _ lt (walk_pos hx t) (Nat.le_trans (Nat.le_of_lt lt) le)
    exact ⟨t+i,by omega,by rw [walk,orbit_add]; exact eq⟩

theorem small_reaches {x : Nat} (hx : 0 < x) (le : x ≤ 16384) : Reaches T x 1 := by
  obtain ⟨t,_,e⟩ := small_reaches_bound hx le
  exact ⟨t,e⟩

end Collatz.Sparse
