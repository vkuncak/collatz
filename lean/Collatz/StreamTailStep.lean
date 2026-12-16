import Collatz.StreamPhaseRows

/-!
# Chapter overview

If we inspect only on selected dates, a late inspection
can see a repeat visit to 1. Suppose we insist that the
**first** visit occur on one of the permitted dates (`Basin.FirstOn`).
Which sets of dates give a regular language?

We will prove a sharp answer for any set $A$ of dates.
A finite set always works. Otherwise regularity requires
both that $A$ omit only finitely many dates and that
Collatz hold. In particular the language for a first visit
at a **square** date is unconditionally nonregular, even
though [sampling at squares](Chapter82.html) would find
every converging start.

We first prove a more general fact. A regular binary
question unchanged by $m>0$ steps for all sufficiently
large starts (`Basin.TailStep`) is eventually constant
on the numbers prime to three. This leaves room for
exceptional starts such as three times powers of two.
-/

/-!
# Allowing exceptions near the origin

Suppose $S(T^m x)=S(x)$ for $x\ge L$. When we inspect a
binary residual at high value $q\ge L$, all values up to
the end of the prefix are still at least $q$. Indeed,
$x+2^d q$ can lose at most a factor of two per step.

Thus at depths divisible by $m$ we can still use the
[ternary columns](Chapter79.html). The answers for the
smaller $q$ can be handled separately.
-/

namespace Collatz.Basin

structure TailStep (S : Question) (m L : Nat) : Prop where
  positive : 0<m
  step : ∀ x, L≤x → (S (walk m x) ↔ S x)

variable {S : Question} {m L d x y q : Nat}

theorem before_cut (l : 2^d*q≤x) : q≤walk d x := by
  have u := TwoSided.backward d x
  have b := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0<3) (n:=oddCount d x))
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans l (Nat.le_trans b u)) (Nat.two_pow_pos _)

theorem TailStep.repeat (a : TailStep S m L) (i x : Nat) (l : 2^(i*m)*L≤x) :
    S (walk (i*m) x) ↔ S x := by
  induction i with
  | zero => simp [walk,orbit]
  | succ i ih =>
    have b : L≤walk (i*m) x := by
      apply before_cut
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.le_succ i)))) l
    rw [Nat.succ_mul,show walk (i*m+m) x=walk m (walk (i*m) x) from orbit_add ..,a.step _ b]
    exact ih (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_succ i)))) l)

theorem TailStep.merge (a : TailStep S m L) (u : L≤x) (v : L≤y) (e : T x=T y) :
    S x ↔ S y := by
  rw [← a.step x u,← a.step y v]
  have k := a.positive
  rw [show m=(m-1)+1 by omega,walk,orbit,orbit,e]

theorem TailStep.odd (a : TailStep S m L) (u : L≤x) (p : x%2≠0) :
    S x ↔ S (3*x+1) := by
  apply a.merge u (by omega)
  unfold T
  split <;> split <;> omega

theorem TailStep.twice (a : TailStep S m L) : TailStep (Basin.twice S) m (2^m*L) := by
  refine ⟨a.positive,fun x l => ?_⟩
  have b : L≤2*x := by
    have v := Nat.le_mul_of_pos_left L (Nat.two_pow_pos m)
    omega
  change S (2*walk m x) ↔ S (2*x)
  refine (a.merge (y:=walk m (2*x)) ?_ (before_cut (by omega)) ?_).trans (a.step _ b)
  · have v := before_cut l
    omega
  have r (y : Nat) : T (2*y)=y := by simp [T]
  rw [r,walk,← orbit_succ (f:=T),orbit,r]

end Collatz.Basin
