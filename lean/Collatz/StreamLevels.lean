import Collatz.StreamQuotient

/-!
# A choice of ternary levels

Group the cuts according to the exact power of three dividing them
(`Cuts.Layer`). The doubling orbit never changes the level. It
also visits **every** cut with that level. So mark a level if
the observation changes at any cut of the level. A pair of
carries must be separated exactly when a marked level occurs
somewhere between them (`Cuts.classify`).

For a concrete example take $q=27$. A threshold at 9 needs
three states. A threshold at 3 needs seven. A threshold at 1
needs nineteen. Asking for the low bit distinguishes all 27.
Even a yes/no question can have the full state cost.
-/

namespace Collatz.Cuts

def Layer (j a : Nat) := ∃ u, a=3^j*u ∧ u%3≠0

theorem layer_exists {a h : Nat} (p : 0<a) (l : a<3^h) : ∃ j<h, Layer j a := by
  induction h generalizing a with
  | zero => simp at l; omega
  | succ h ih =>
    by_cases m : a%3=0
    · rw [Nat.pow_succ] at l
      obtain ⟨j,lt,u,e,v⟩ := ih (a:=a/3) (by omega) (by omega)
      refine ⟨j+1,by omega,u,?_,v⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← e]
      omega
    · exact ⟨0,Nat.succ_pos _,a,by simp,m⟩

theorem layer_of_mod {a h j : Nat} (l : j<h) (p : Layer j a) (n : Nat) :
    Layer j ((2^n*a)%3^h) := by
  obtain ⟨u,rfl,v⟩ := p
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le l
  rw [show h=j+(d+1) by omega,Nat.pow_add 3,Nat.mul_left_comm (2^n),
    Nat.mul_mod_mul_left]
  refine ⟨_,rfl,?_⟩
  rw [show 3^(d+1)=3*3^d from Nat.pow_succ',Nat.mod_mul_right_mod]
  exact unit_mul (binary_unit _) v

theorem classify {α : Type} {x y h : Nat} {P : Nat → α} (le : x≤y) (l : y<3^h) :
    Distinct (3^h) P x y ↔
      ∃ j<h, (∃ a, Change (3^h) P a ∧ Layer j a) ∧ ∃ b, x<b ∧ b≤y ∧ Layer j b := by
  rw [arbitrary_observer le l]
  constructor
  · rintro ⟨a,n,hc,p,q⟩
    obtain ⟨j,lt,s⟩ := layer_exists hc.1 hc.2.1
    exact ⟨j,lt,⟨a,hc,s⟩,_,p,q,layer_of_mod lt s n⟩
  · rintro ⟨j,lt,⟨a,hc,u,rfl,pa⟩,b,p,q,w,rfl,pb⟩
    obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le lt
    have e : h=j+(d+1) := by omega
    clear eq
    subst h
    obtain ⟨n,_,eqn⟩ := same_level pa pb d j 0 (Nat.lt_of_le_of_lt q l)
    exact ⟨_,n,hc,by rw [eqn]; assumption,by rw [eqn]; assumption⟩

/-!
# Dropping low trits without any approximation error

Suppose a question uses just the leading $i$ ternary digits of
a carry with $i+j$ trits. Divide by $3^j$ and run the smaller
machine, including on future input words. This is exact. By
contrast, if we must predict every emitted bit, the next bit
on input zero already observes parity. All levels matter.
-/

theorem truncate (i j n v c : Nat) :
    advance (3^(i+j)) n v c / 3^j = advance (3^i) n v (c/3^j) := by
  rw [advance,advance,Nat.div_div_eq_div_mul,Nat.mul_comm (2^n),
    ← Nat.div_div_eq_div_mul,Nat.add_comm i,Nat.pow_add,Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]

/-!
## Exercise 69.1

**Statement.** In the bank with 27 carries, suppose we only want
to distinguish the three possible remainders modulo three of
the final carry. Can we run the bank with three carries?

<details class="proof" markdown="1">
<summary>Solution</summary>

No. This observation changes at every cut. Taking the leading
ternary digit is a different question from taking the low one.
The leading digit needs just three states. The low digit needs all 27.

</details>

The [count of quotients](results.html#r-observation-count) and
the precise number of bounded-lookahead refinements are written
consequences [NoLean].
-/

end Collatz.Cuts
