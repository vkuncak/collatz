import Collatz.Basic

/-!
# A certified initial interval for the original shortcut map

## Certifying a binary progression

Recomputing a whole walk for every test in `dropTime?` is convenient
for a lesson. To verify millions of starts, share work. Represent a
family by the original values $x+dj$ and their current images $y+sj$
for natural $j$ in a finite interval. If $y<x$ and $s\le d$, every
image is smaller than its source and the entire family is finished.

Otherwise split $j$ into $2i$ and $2i+1$. In the first half the new
source begins at $x$, in the second at $x+d$. The current values in
each half have fixed parity. Applying $T$ changes their stride $2s$
to either $s$ or $3s$. This explains the parameters of `tree`.

For instance $x=4j+1$ goes to $6j+2$ and then $3j+1$, smaller when
$j>0$. The exceptional start 1 is already solved.

This is a finite computation. The proof checks whole binary progressions
until their affine images are smaller than their sources. At singleton
leaves, two inverse branches and a bounded continuation suffice.
-/

namespace Collatz.Prefix

/-- Branch-free formula used during kernel reduction. -/
def fast (y : Nat) : Nat := y / 2 + y%2*(y+1)
/-!
## Why skip a number?

A smaller **predecessor** is also a certificate. If $x=3m+2$, then
$T(2m+1)=x$. If $x=9m+4$, use the smaller
start $8m+3$. Its next three values are $12m+5$, $18m+8$ and $9m+4$.
A trajectory known to reach 1 also reaches 1 again from any later
point, because the familiar loop repeats.

The proof of `Prefix.through` uses strong induction. For a singleton that
neither shortcut handles, `tail` checks a bounded continuation. A true
answer certifies the interval. Failure of the chosen budget leaves the
interval undecided.
-/

/-- The two congruence classes have explicit smaller predecessors. -/
def omitted (x : Nat) : Bool :=
  (x%3 == 2) || (x%9 == 4)

/-- Test whether the current value $y$, or one of its next few iterates, is below
the original $x$. -/
def tail (x : Nat) : Nat → Nat → Bool
  | 0, y => Nat.blt y x
  | t+1, y => Nat.blt y x || tail x t (fast y)

/-- Update the numerator of the slope by a factor of 3 on an odd branch and 1 on an even branch. -/
def slope (y s : Nat) : Nat := (1+2*(y%2))*s

/-- Split only while the whole progression has no descent certificate.
At a singleton, check inverse exceptions before the bounded tail. -/
def tree (fuel : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, x, _, y, _ => omitted x || tail x fuel y
  | k+1, x, d, y, s =>
    (Nat.blt y x && Nat.ble s d) ||
    (tree fuel k x (2*d) (fast y) (slope y s) &&
     tree fuel k (x+d) (2*d) (fast (y+s)) (slope (y+s) s))

theorem fast_eq (y : Nat) : fast y = T y := by
  unfold fast T
  split
  · rename_i e; rw [e]; omega
  · rw [show y%2 = 1 by omega]; omega

theorem push (y s m : Nat) :
    T (y + 2*s*m) = fast y + slope y s*m := by
  rw [fast_eq]
  unfold T slope
  have e : (y+2*s*m)%2 = y%2 := by rw [Nat.mul_assoc]; omega
  rw [e]
  split
  · rename_i h; rw [h]; simp; rw [Nat.mul_assoc]; omega
  · rw [show y%2=1 by omega]
    change (3*(y+2*s*m)+1)/2 = (3*y+1)/2 + 3*s*m
    rw [Nat.mul_assoc 2,Nat.mul_assoc 3 s]; omega

theorem tail_sound {x f y : Nat} (ok : tail x f y = true) :
    ∃ j, walk j y < x := by
  induction f generalizing y with
  | zero =>
    rw [tail,Nat.blt_eq] at ok
    exact ⟨0,ok⟩
  | succ f ih =>
    rw [tail,Bool.or_eq_true,Nat.blt_eq,fast_eq] at ok
    rcases ok with h | h
    · exact ⟨0,h⟩
    obtain ⟨j,lt⟩ := ih h
    exact ⟨j+1,lt⟩

/-- A node describes the source x+d*m and the current orbit value y+s*m
for 0 ≤ m < 2^k. The low and high children take one genuine shortcut step. -/
theorem tree_sound {fuel k x d y s : Nat} (ok : tree fuel k x d y s = true)
    (m : Nat) (lt : m < 2^k) (keep : omitted (x+d*m) ≠ true) :
    ∃ j, walk j (y+s*m) < x+d*m := by
  induction k generalizing x d y s m with
  | zero =>
    have e : m = 0 := by simp at lt; omega
    subst m
    simp only [Nat.mul_zero,Nat.add_zero] at *
    rw [tree,Bool.or_eq_true] at ok
    exact tail_sound (ok.resolve_left keep)
  | succ k ih =>
    rw [tree,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,
        Bool.and_eq_true] at ok
    rcases ok with ⟨h,l⟩ | ⟨even,odd⟩
    · exact ⟨0,Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_right _ l)⟩
    rw [Nat.pow_succ'] at lt
    have q : m/2 < 2^k := by omega
    rcases (show m%2=0 ∨ m%2=1 by omega) with h | h
    · have e (a b : Nat) : a + b*m = a + 2*b*(m/2) := by
        conv => lhs; rw [show m = 2*(m/2) by omega, Nat.mul_left_comm b 2,
          ← Nat.mul_assoc 2 b]
      rw [e x d] at keep ⊢
      rw [e y s]
      obtain ⟨j,hj⟩ := ih even _ q keep
      exact ⟨j+1,by change walk j (T _) < _; rw [push]; exact hj⟩
    · have e (a b : Nat) : a+b*m = a+b+2*b*(m/2) := by
        conv => lhs; rw [show m = 1 + 2*(m/2) by omega, Nat.mul_add, Nat.mul_one,
          Nat.mul_left_comm b 2, ← Nat.mul_assoc 2 b]
        omega
      rw [e x d] at keep ⊢
      rw [e y s]
      obtain ⟨j,hj⟩ := ih odd _ q keep
      exact ⟨j+1,by change walk j (T _) < _; rw [push]; exact hj⟩

theorem smaller_parent {x : Nat} (hx : 1 < x) (h : omitted x = true) :
    ∃ p, 0 < p ∧ p < x ∧ Reaches T p x := by
  simp [omitted] at h
  rcases (show x%3 = 2 ∨ x%9 = 4 by omega) with h | h
  · refine ⟨2*(x/3)+1,by omega,by omega,1,?_⟩
    change T _ = x
    unfold T; split <;> omega
  · refine ⟨8*(x/9)+3,by omega,by omega,3,?_⟩
    change T (T (T _)) = x
    have a : T (8*(x/9)+3) = 12*(x/9)+5 := by unfold T; split <;> omega
    have b : T (12*(x/9)+5) = 18*(x/9)+8 := by unfold T; split <;> omega
    rw [a,b]; unfold T; split <;> omega

/-- Convergence transfers forward even if the meeting occurs after
the earlier orbit has already reached the 1, 2 cycle. -/
theorem from_smaller {x p : Nat} (h : Reaches T p x) (r : Reaches T p 1) :
    Reaches T x 1 := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := r
  by_cases le : i ≤ j
  · refine ⟨j-i,?_⟩
    rw [← hi,← orbit_add,Nat.add_sub_of_le le,hj]
  · have endpt : orbit T (i-j) 1 = x := by
      rw [← hj,← orbit_add,Nat.add_sub_of_le (by omega),hi]
    refine ⟨i-j,?_⟩
    rw [← endpt,← orbit_add, ← Nat.two_mul]
    generalize i-j = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,orbit_add,ih]
      rfl

/-- Start at 2 so the base case 1 does not keep a whole branch open.
The initial progression actually covers 2 through 2^k+1. -/
theorem through {fuel k : Nat} (ok : tree fuel k 2 1 2 1 = true) :
    ∀ x, 0 < x → x ≤ 2^k+1 → Reaches T x 1 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx le
    by_cases one : x = 1
    · exact ⟨0,one⟩
    by_cases h : omitted x = true
    · obtain ⟨p,hp,lt,r⟩ := smaller_parent (by omega) h
      exact from_smaller r (ih p lt hp (by omega))
    have e : 2+1*(x-2) = x := by omega
    have cert := tree_sound ok (x-2) (by omega) (by rw [e]; exact h)
    rw [e] at cert
    obtain ⟨j,lt⟩ := cert
    exact Reaches.trans (show Reaches T x (walk j x) from ⟨j,rfl⟩)
      (ih _ lt (walk_pos hx _) (by omega))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4000 in
theorem checked20 : tree 163 20 2 1 2 1 = true := by decide +kernel

/-- Every positive start up to and including 1,048,576 reaches 1. -/
theorem reaches20 (x : Nat) (hx : 0 < x) (le : x ≤ 2^20) : Reaches T x 1 :=
  through checked20 x hx (Nat.le.step le)

theorem ordinary20 (x : Nat) (hx : 0 < x) (le : x ≤ 2^20) : Reaches ordinary x 1 :=
  (reaches_one_iff x).mpr (reaches20 x hx le)

end Collatz.Prefix
