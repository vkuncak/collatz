import Collatz.StreamExtraFalls

/-!
# One node for infinitely many targets

A string of $a$ low ternary digits specifies a remainder
$e<3^a$. Look for an ordinary winner from $b$ to $e$ with
$a$ rises. If one exists, it is unique including its date
$s$, and $b<2^s$. At every target $y=e+3^a u$ its source
becomes $b+2^s u$. This is a formula for an entire part of
the inverse relation. Restricting to winners discards other
inverse paths, a distinction we will need when querying
the tree.

Conversely, every winning path at $y$ with $a$ rises comes
from this formula, so an empty node also has meaning.
Use this on the path of ternary digits of $T^d(x)$ to
decide our meeting question. We need at most one label
at each depth and share the labels across all queries.
-/

namespace Collatz.Credit

open Multiplier

variable {a d x y z : Nat}

theorem Visit.small (p : Visit y a d x) (b : y<3^a) : x<2^d := by
  have h := TwoSided.backward d x
  rw [p.1,p.2.1] at h
  have g := Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left b (Nat.two_pow_pos d))
  rw [Nat.mul_comm (2^d)] at g
  exact Nat.lt_of_mul_lt_mul_left g

theorem Visit.extend (p : Visit y a d x) (u : Nat) :
    Visit (y+3^a*u) a d (x+2^d*u) := by
  obtain ⟨l,k⟩ := walk_lift d x u
  rw [p.1,p.2.1] at l
  exact ⟨l,k.trans p.2.1,fun b => p.2.2 ((loss_shift ..).mp b)⟩

theorem Visit.reduce (p : Visit y a d x) :
    Visit (y%3^a) a d (x%2^d) ∧ x=x%2^d+2^d*(y/3^a) := by
  have h : x%2^d<2^d*1 := by rw [Nat.mul_one];exact Nat.mod_lt _ (Nat.two_pow_pos d)
  obtain ⟨l,k⟩ := walk_lift d (x%2^d) (x/2^d)
  rw [Nat.mod_add_div,p.1] at l
  rw [Nat.mod_add_div,p.2.1] at k
  rw [← k] at l
  have f := block_ceiling h
  rw [Nat.mul_one,← k] at f
  have z : y%3^a=walk d (x%2^d) := by
    rw [l,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt f]
  have q := Nat.mod_add_div y (3^a)
  rw [z] at q
  have u : y/3^a=x/2^d :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (Nat.add_left_cancel (q.trans l))
  exact ⟨⟨z.symm,k.symm,fun b => p.2.2 ((loss_word ..).mpr b)⟩,
    by rw [u,Nat.mod_add_div]⟩

theorem at_trit (p : Visit (y%3^a) a d x) :
    Visit y a d (x+2^d*(y/3^a)) := by
  have w := p.extend (y/3^a)
  rwa [Nat.mod_add_div] at w

theorem marked_mod (y a : Nat) : Marked y a ↔ Marked (y%3^a) a := by
  constructor
  · rintro ⟨d,x,p⟩
    exact ⟨d,_,p.reduce.1⟩
  rintro ⟨d,x,p⟩
  exact ⟨d,_,at_trit p⟩

theorem marked_same (b : y%3^a=z%3^a) : Marked y a ↔ Marked z a := by
  rw [marked_mod y,marked_mod z,b]

theorem Visit.limit (p : Visit y a d x) : d≤2*a := by
  have f := test_bound p.2.2
  rw [p.2.1] at f
  have z := Nat.le_trans f (Nat.pow_le_pow_left (show 3≤2^2 by decide) a)
  rw [← Nat.pow_mul] at z
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp z

end Collatz.Credit
