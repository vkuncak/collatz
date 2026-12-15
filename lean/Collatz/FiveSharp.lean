import Collatz.FiveColumns

/-!
# Examples with arbitrarily large gains

Use the starts from [Chapter 61](Chapter61.html).
Prescribe $7k$ steps and require the digit formulas
through position 62 for the entire window. Each
group of seven steps gains at least a factor of
four on the exact trajectory (`Five.seven_gain`).

For $k\ge65$ we have $4^k>2^{128}$. The five
positions stay clear by construction, so our upper
bound says that **every other** position below 64
is seen (`Five.sharp`). We get one example for
each requested size of gain, with a start that
can depend on the request.

## Exercise 62.1

**Statement.** How large must the parameter $j$ of
$64(2^{25j}-1)/601-1$ be for this argument with
$k=65$?

<details class="proof" markdown="1">
<summary>Solution</summary>

We need $62+7\cdot65<25j+6$, so $j=21$ suffices.
In the first 455 steps the exact trajectory gains
at least $2^{130}$, and the OR over the 456 values
misses precisely the five stated positions among
the low 64.

</details>
-/

namespace Collatz.Five

open Width Digit Wrap

variable {k n t x : Nat}

theorem at_most (p : 0<x) (h : large t x) : (holes t x).length≤5 := by
  by_cases v : 5≤(holes t x).length
  · rw [pattern_of p h v]
    decide
  omega

theorem seven_gain (h : 729^(7*k)*x^7 ≤ 128^(7*k)*(walk (7*k) x)^7) :
    4^k*x≤walk (7*k) x := by
  have j : 128^(7*k)*(4^k*x)^7≤729^(7*k)*x^7 := by
    rw [Nat.mul_pow (4^k),← Nat.pow_mul,Nat.mul_comm k,← Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  exact (Nat.pow_le_pow_iff_left (by decide : 7≠0)).mp
    (Nat.le_of_mul_le_mul_left (Nat.le_trans j h) (Nat.pow_pos (by decide : 0<128)))

theorem realize (p : 0<x) (h : large t x)
    (v : ∀ b, 0<b → b≤62 → special b → ZeroRun b t x) : holes t x=pattern := by
  have s : pattern⊆holes t x := by
    intro b g
    simp [pattern] at g
    exact mem.mpr ⟨by omega, v _ (by omega) (by omega) (by unfold special;omega)⟩
  have n : pattern.Nodup := by decide
  exact pattern_of p h (n.length_le_of_subset s)

theorem sharp (l : 65≤k) :
    ∃ x>0, 4^k*x≤walk (7*k) x ∧ large (7*k) x ∧ holes (7*k) x=pattern := by
  obtain ⟨x,p,v,h⟩ := many 62 (7*k)
  have g := seven_gain (h _ (Nat.le_refl _))
  have m := Nat.lt_of_lt_of_le (by decide : 2^128<4^65)
    (Nat.pow_le_pow_right (by decide) l)
  have q : large (7*k) x := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right m p) g
  exact ⟨x,p,g,q,realize p q v⟩

theorem unbounded (K : Nat) :
    ∃ x>0, ∃ t, K*x<walk t x ∧ holes t x=pattern := by
  obtain ⟨x,p,h,_,r⟩ := sharp (by omega : 65≤65+K)
  have l := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=K))
    (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤4) _)
      (Nat.pow_le_pow_right (by decide) (by omega : K≤65+K)))
  exact ⟨x,p,_,Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l p) h,r⟩

end Collatz.Five
