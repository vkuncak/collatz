import Collatz.StreamBasin

/-!
# Which words should the union contain?

Bits in `Basin.value` arrive low end first. In a list
$[b_0,b_1,\ldots]$, bit $b_i$ contributes $2^i b_i$.
For instance $[1,1,0,1]$ represents 11. Appending any number
of zeros changes nothing. The empty list and the all-zero
lists represent 0, which can never reach 1.

The union (`Basin.limit`) of all cumulative levels is also
the union of all exact levels. It consists precisely of the
representations of those numbers that reach 1. So saying
that this union is the set of words containing at least one
1 is **equivalent to the Collatz conjecture**. We prove this
equivalence without assuming either side.

Each finite level has a largest value $2^n$. Thus no one
level suffices. Even if every integer eventually appears,
no stage of this iteration will be the final answer.
-/

namespace Collatz.Basin

abbrev Bits := List Bool

def value : Bits → Nat
  | [] => 0
  | b::w => b.toNat+2*value w

def accepts (n : Nat) (w : Bits) := Within n (value w)

def limit (w : Bits) := ∃ n, accepts n w

variable {x n : Nat}

theorem size (w : Bits) : value w<2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

theorem represent (small : x<2^n) : ∃ w : Bits, w.length=n ∧ value w=x := by
  induction n generalizing x with
  | zero =>
    simp at small
    exact ⟨[],rfl,by simp [value,small]⟩
  | succ n ih =>
    rw [Nat.pow_succ] at small
    obtain ⟨w,e,a⟩ := ih (x:=x/2) (by omega)
    refine ⟨decide (x%2=1)::w,by simp [e],?_⟩
    rw [value,a]
    by_cases p : x%2=1 <;> simp [p] <;> omega

theorem append (u v : Bits) : value (u++v)=value u+2^u.length*value v := by
  induction u with
  | nil => simp [value]
  | cons b w ih =>
    rw [List.cons_append,value,value,ih,List.length_cons,Nat.pow_succ',Nat.mul_assoc,Nat.mul_add]
    omega

theorem padding (w : Bits) (n : Nat) : value (w++List.replicate n false)=value w := by
  have e : value (List.replicate n false)=0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,value,ih]
  simp [append,e]

theorem contains (w : Bits) : 0<value w ↔ true∈w := by
  induction w with
  | nil => simp [value]
  | cons b w ih =>
    cases b <;> simp [value] <;> omega

theorem union (w : Bits) : limit w ↔ Reaches T (value w) 1 := by
  constructor
  · rintro ⟨_,i,_,e⟩
    exact ⟨i,e⟩
  · rintro ⟨n,e⟩
    exact ⟨n,n,Nat.le_refl _,e⟩

theorem nonzero (e : Reaches T x 1) : 0<x := by
  obtain ⟨i,h⟩ := e
  cases x with
  | zero =>
    have z : orbit T i 0=0 := by
      clear h
      induction i with
      | zero => rfl
      | succ i ih => exact ih
    exact False.elim (by rw [z] at h; contradiction)
  | succ => omega

theorem goal : (∀ w : Bits, limit w ↔ true∈w) ↔ CollatzConjecture := by
  rw [conjecture_iff]
  constructor
  · intro all x p
    obtain ⟨w,_,e⟩ := represent (x:=x) Nat.lt_two_pow_self
    rw [← e] at p ⊢
    exact (union w).mp ((all w).mpr ((contains w).mp p))
  · intro all w
    rw [union,← contains]
    exact ⟨nonzero,all _⟩

theorem largest (e : Within n x) : x≤2^n := by
  obtain ⟨i,l,a⟩ := e
  have b := TwoSided.backward i x
  unfold Exact at a
  rw [a,Nat.mul_one] at b
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    (Nat.le_trans b (Nat.pow_le_pow_right (by decide) l))

theorem attained (n : Nat) : Exact n (2^n) := by
  simpa [Exact,Stream.rule] using Stream.even_run false n 1

theorem strictly (n : Nat) : Within (n+1) (2^(n+1)) ∧ ¬Within n (2^(n+1)) := by
  exact ⟨⟨_,Nat.le_refl _,attained _⟩,
    fun e => Nat.not_lt_of_ge (largest e)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))⟩

end Collatz.Basin
