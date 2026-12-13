import Collatz.Basic

/-!
# Mergers between adjacent lengths of an odd run

## Why shifting by one helps

For an odd input $u$, the added one in the rule disappears in the
coordinate $u+1$. If $u+1=2^r w$, then
$T^r(u)+1=3^r w$. This identity, `odd_run_shift`, powered the preceding
family. When $w$ is odd, $r$ is exactly the number of rises.

A **merger** means that two trajectories contain a common value. They
share their future from then on. The neighbours here are obtained by appending a binary 1 or deleting the final 1.
For $u=7$, compare 3, 7 and 15. After five steps from 7 we are at 20,
as we are after six from 15. In general `adjacent_merger` gives a
choice between the lower and upper neighbour. The upper one is larger,
so the existence of a merger alone does not prove descent.

The points 2^r w − 1 have r initial odd steps when w is odd. Two
steps after the end of the run, one of its two neighbors in r has
the same value. The clocks count shortcut steps.
-/

namespace Collatz

/-- The shifted value after a prescribed initial block of odd steps. -/
theorem odd_run_shift {u r w : Nat} (h : u+1 = 2^r*w) :
    walk r u + 1 = 3^r*w := by
  induction r generalizing u w with
  | zero => simpa [walk,orbit] using h
  | succ r ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at h
    have e : T u+1 = 2^r*(3*w) := by
      rw [Nat.mul_left_comm]
      unfold T
      split <;> omega
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact ih e

private theorem odd_product {w : Nat} (hw : w%2 = 1) (r : Nat) :
    (3^r*w)%2 = 1 := by
  induction r with
  | zero => simpa using hw
  | succ r ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

private theorem merge_pair_iff {a b : Nat} (e : b+1 = 3*(a+1)) (ha : (a+1)%2 = 1) :
    walk 2 a = walk 2 b ↔ (a+1)%4 = 3 := by
  change T (T a) = T (T b) ↔ _
  have ea : T a = a/2 := by rw [T,ite_eq_left (by omega)]
  have eb : T b = b/2 := by rw [T,ite_eq_left (by omega)]
  rw [ea,eb]
  unfold T
  split <;> split <;> omega

/-- Comparison to the longer run, including a possible empty short run. -/
theorem adjacent_upper_iff {u r w : Nat} (h : u+1 = 2^r*w) (hw : w%2 = 1) :
    walk (r+2) u = walk (r+3) (2*u+1) ↔ (3^r*w)%4 = 3 := by
  have e : 2*u+1+1 = 2^(r+1)*w := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
  have a := odd_run_shift h
  have b := odd_run_shift e
  rw [Nat.pow_succ',Nat.mul_assoc,← a] at b
  have ha : (walk r u+1)%2 = 1 := by rw [a]; exact odd_product hw r
  rw [show walk (r+2) u = walk 2 (walk r u) from orbit_add T r 2 u,
      show walk (r+3) (2*u+1) = walk 2 (walk (r+1) (2*u+1)) from orbit_add T (r+1) 2 _,
      merge_pair_iff b ha, a]

/-- Comparison to the shorter run. The hypothesis r > 0 forces u odd. -/
theorem adjacent_lower_iff {u r w : Nat} (h : u+1 = 2^r*w) (hw : w%2 = 1) (hr : 0 < r) :
    walk (r+2) u = walk (r+1) ((u-1)/2) ↔ (3^r*w)%4 = 1 := by
  cases r with
  | zero => omega
  | succ d =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have e : (u-1)/2 + 1 = 2^d*w := by omega
    have pair := adjacent_upper_iff e hw
    rw [show 2*((u-1)/2)+1 = u by omega] at pair
    rw [eq_comm,pair,Nat.pow_succ',Nat.mul_assoc]
    omega

/-- At the two-step clock after the run, exactly one adjacent run agrees. -/
theorem adjacent_merger {u r w : Nat} (h : u+1 = 2^r*w) (hw : w%2 = 1) (hr : 0 < r) :
    walk (r+2) u = walk (r+1) ((u-1)/2) ∨
    walk (r+2) u = walk (r+3) (2*u+1) := by
  rw [adjacent_lower_iff h hw hr,adjacent_upper_iff h hw]
  have := odd_product hw r
  omega

theorem split_twos_odd {x : Nat} (hx : 0 < x) :
    ∃ r w, x = 2^r*w ∧ w%2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases odd : x%2 = 1
    · exact ⟨0,x,by simp,odd⟩
    obtain ⟨r,w,e,hw⟩ := ih (x/2) (by omega) (by omega)
    exact ⟨r+1,w,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,hw⟩

/-- Passing through the trivial cycle cannot invalidate convergence. -/
theorem reaches_one_after {x : Nat} (h : Reaches T x 1) (n : Nat) :
    Reaches T (walk n x) 1 := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    apply ih (x := T x)
    obtain ⟨i,e⟩ := h
    cases i with
    | zero =>
      change x = 1 at e
      subst x
      exact ⟨1,rfl⟩
    | succ i => exact ⟨i,e⟩

theorem reaches_one_of_merger {x y i j : Nat} (e : walk i x = walk j y)
    (h : Reaches T y 1) : Reaches T x 1 :=
  Reaches.trans ⟨i,e⟩ (reaches_one_after h j)

/-- For an odd start above one, it suffices to establish convergence of the
two adjacent starts, even when their merge times are unknown. -/
theorem adjacent_eventually {u : Nat} (hu : 1 < u) (odd : u%2 = 1)
    (lower : Reaches T ((u-1)/2) 1) (upper : Reaches T (2*u+1) 1) :
    Reaches T u 1 := by
  obtain ⟨r,w,e,hw⟩ := split_twos_odd (x := (u+1)/2) (by omega)
  have h : u+1 = 2^(r+1)*w := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
  rcases adjacent_merger h hw (Nat.succ_pos _) with eq | eq
  · exact reaches_one_of_merger eq lower
  · exact reaches_one_of_merger eq upper

end Collatz
