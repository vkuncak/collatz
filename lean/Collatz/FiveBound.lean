import Collatz.FiveSearch

/-!
# Why an arrival at a tiny state rules out a large climb

During the first 200 steps the shifted value grows
by a factor at most
$$
                   (3/2)^{200}<2^{117}
$$
(`Five.short`). Thus gain greater than $2^{128}$
(`Five.large`) requires more than 200 steps.

Once a tiny state is reached, the remainder
stays at most two (`Five.tiny`) and follows the
exact shortcut. The original path has the same
parities while bit $b$ stays zero. Comparing
shifted ratios as in [Chapter 58](Chapter58.html)
bounds the remaining gain in the shifted value
by three (`Five.slow`). This also covers remainder
zero. Since $x+1\le2x$, such an arrival within
140 steps is incompatible with the specified
gain (`Five.never_low`).
-/

namespace Collatz.Five

open Digit Wrap Overflow

def large (t x : Nat) := 2^128*x < walk t x

variable {b r x n t : Nat}

theorem short (l : n≤200) (x : Nat) : walk n x+1≤2^117*(x+1) := by
  have h (k : Nat) (a : k≤200) : 3^k≤2^k*2^117 := by
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le a
    have h := Nat.le_trans (Nat.mul_le_mul_left (3^k) (Nat.pow_le_pow_left
      (by decide : 2≤3) m)) (by rw [← Nat.pow_add,← e];decide +kernel :
      3^k*3^m≤2^200*2^117)
    rw [e,Nat.pow_add,Nat.mul_right_comm] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos m)
  have e := Nat.le_trans (TwoSided.forward n x) (Nat.mul_le_mul_right _ (h _ l))
  rw [Nat.mul_assoc] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.two_pow_pos _)

theorem late (p : 0<x) (h : large t x) : 200<t := by
  apply Nat.lt_of_not_ge
  intro l
  have v := short l x
  unfold large at h
  omega

theorem tiny (l : low b r) (i : Nat) : walk i r<2^b ∧ walk i r≤2 := by
  rcases l with h|⟨g,s⟩
  · subst r
    have v : walk i 0=0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [walk,orbit_succ]
        rw [walk] at ih
        rw [ih]
        rfl
    rw [v]
    exact ⟨Nat.two_pow_pos _,by decide⟩
  have f := Overflow.low s i
  have q := Nat.pow_le_pow_right (by decide : 0<2) g
  exact ⟨by omega,f⟩

theorem slow (z : ZeroRun b t x) (l : low b (x%2^(b+1))) :
    walk t x+1≤3*(x+1) := by
  let r := x%2^(b+1)
  have h (k : Nat) (q : k<t) : walk k x%2=walk k r%2 := by
    have a := safe (w:=b+1) (x:=r) (fun i => (tiny l i).1) k
    rw [← a]
    unfold r
    rw [← z.trace k (by omega),parity (by omega)]
  have v : r+1≤x+1 := Nat.succ_le_succ (Nat.mod_le _ _)
  have m := Quiet.ratio (s:=1) (by decide) v h (Nat.le_of_eq (Nat.mul_comm _ _))
  rw [Nat.mul_comm (x+1)] at m
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
    (Nat.le_trans m (Nat.mul_le_mul_right _ (Nat.succ_le_succ (tiny l t).2)))

theorem never_low (p : 0<x) (h : large t x) (z : ZeroRun b t x) (l : n≤140) :
    ¬low b (walk n x%2^(b+1)) := by
  intro a
  have d := late p h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤t)
  have q : ZeroRun b k (walk n x) := by
    intro i u
    rw [walk,← orbit_add]
    exact z _ (by omega)
  have v := Nat.le_trans (slow q a) (Nat.mul_le_mul_left _ (short (by omega : n≤200) x))
  rw [walk,← orbit_add] at v
  unfold large walk at h
  omega

end Collatz.Five
