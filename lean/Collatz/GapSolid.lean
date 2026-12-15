import Collatz.GapSmall

/-!
# Why the last value matters

Suppose the final low part is at least $L$.
Then **every earlier one** was also at least $L$.
Indeed a step from below $L$ cannot reach $2L$.
If it reaches $L$ at all it sets bit $b$
(`Gap.low_step`). This shows a path ending high
would have been in the band throughout (`Gap.still`).

At the deadline this contradicts the finite test.
Hence the final remainder is below $L$
(`Gap.exact_low`). In ordinary binary notation
all the intervening digits are zero (`Gap.fill`).
The conclusion persists while both outside bits
remain clear.
-/

namespace Collatz.Gap

open Wrap Digit

def Clear (b j n x : Nat) : Prop :=
  ∀ i≤n, bit b (orbit (step (b+j+1)) i x)=0

variable {b j x n i k : Nat}

theorem low_step {w : Nat} (l : x<2^b) (z : bit b (step w x)=0) :
    step w x<2^b := by
  have h : step w x<2^(b+1) := by
    refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    rw [Nat.pow_succ,T]
    split <;> omega
  have e := erase z
  rw [Nat.mod_eq_of_lt h] at e
  exact e.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos b)

theorem low_after (a : Clear b j n x) (l : x<2^b) : orbit (step (b+j+1)) n x < 2^b := by
  induction n with
  | zero => exact l
  | succ n ih =>
    have u := a (n+1) (Nat.le_refl _)
    rw [orbit_succ] at u ⊢
    exact low_step (ih (fun _ h => a _ (by omega))) u

theorem still (size : x<2^(b+j)) (h : Clear b j n x)
    (high : 2^b ≤ orbit (step (b+j+1)) n x) : run b j n x := by
  intro i m
  refine ⟨?_,?_,h i m⟩
  · apply Nat.le_of_not_gt
    intro small
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le m
    rw [orbit_add] at high
    apply Nat.not_lt_of_ge high (low_after ?_ small)
    intro t v
    rw [← orbit_add]
    exact h _ (by omega)
  cases i with
  | zero => exact size
  | succ i => rw [orbit_succ]; exact lower

theorem settle (ok : pass=true) (gap : 0<j) (limit : j≤11) (size : x<2^(b+j))
    (l : delay b j≤n) (h : Clear b j n x) : orbit (step (b+j+1)) n x < 2^b := by
  apply Nat.lt_of_not_ge
  intro high
  have r := still size h high
  exact deadline (b:=b) (x:=x) ok gap limit fun i d => r i (Nat.le_trans d l)

theorem bit_mod {a : Nat} (l : b<a) (x : Nat) : bit b (x%2^a)=bit b x := by
  have e := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 l)
  have q := congrArg (·/2^b) e
  rw [Nat.pow_succ,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at q
  exact q

theorem exact_low (ok : pass=true) (gap : 0<j) (limit : j≤11)
    (l : delay b j≤n) (z : ZeroRun b n x) (w : ZeroRun (b+j) n x) :
    walk n x%2^(b+j+1)<2^b := by
  have s : x%2^(b+j+1)<2^(b+j) := by
    rw [erase (x:=x) (w 0 (by omega))]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [w.trace n (Nat.le_refl _)]
  apply settle ok gap limit s l
  intro i u
  rw [← w.trace i u,bit_mod (by omega)]
  exact z i u

theorem fill (ok : pass=true) (gap : 0<j) (limit : j≤11)
    (l : delay b j≤n) (z : ZeroRun b n x) (w : ZeroRun (b+j) n x)
    (lo : b≤k) (hi : k≤b+j) : bit k (walk n x)=0 := by
  have q := Nat.lt_of_lt_of_le (exact_low ok gap limit l z w)
    (Nat.pow_le_pow_right (by decide) lo)
  rw [← bit_mod (a:=b+j+1) (by omega),bit,Nat.div_eq_of_lt q]

end Collatz.Gap
