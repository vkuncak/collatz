import Std

/-!
# A low point before a large increase

Here is a lemma about general sequences (`Valley.extract`). Suppose
$a_{i+1}\le2a_i$, $a_0\le B$ and $a_t>2B\cdot2^L$. After the last time at or
below $B$, take the minimum through time $t$, choosing its last occurrence
$i$. Then $B<a_i\le2B$, and all later values through $t$ are strictly larger.

Even repeated doubling would require more than $L$ steps from this minimum to
reach $a_t$. This supplies a stretch with a known lower bound without imposing
that bound on the whole walk.
-/

namespace Collatz.Valley

/-- Choose the rightmost minimum in the last run above B. -/
theorem last_minimum (a : Nat → Nat) (step : ∀ i, a (i+1) ≤ 2*a i)
    {t B : Nat} (lo : a 0 ≤ B) (hi : B < a t) :
    ∃ i, i ≤ t ∧ B < a i ∧ a i ≤ 2*B ∧ ∀ j, i < j → j ≤ t → a i < a j := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases small : a t ≤ B
    · exact ⟨t+1, Nat.le_refl _, hi, Nat.le_trans (step t)
        (Nat.mul_le_mul_left 2 small), fun j left right => by omega⟩
    obtain ⟨i, it, low, top, later⟩ := ih (by omega)
    by_cases fresh : a (t+1) ≤ a i
    · exact ⟨t+1, Nat.le_refl _, hi, Nat.le_trans fresh top,
        fun j left right => by omega⟩
    refine ⟨i, by omega, low, top, ?_⟩
    intro j left right
    by_cases eq : j = t+1
    · rw [eq]
      exact Nat.lt_of_not_ge fresh
    exact later j left (by omega)

/-- The doubling assumption bounds the gain over every interval. -/
theorem growth (a : Nat → Nat) (step : ∀ i, a (i+1) ≤ 2*a i) (i d : Nat) :
    a (i+d) ≤ a i * 2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    exact Nat.le_trans (step (i+d)) (Nat.mul_le_mul_left 2 ih)

/-- A point in (B,2B] followed by more than L strictly higher terms. -/
theorem extract (a : Nat → Nat) (step : ∀ i, a (i+1) ≤ 2*a i)
    {t B L : Nat} (lo : a 0 ≤ B) (hi : 2*B * 2^L < a t) :
    ∃ i, i+L < t ∧ B < a i ∧ a i ≤ 2*B ∧ ∀ j, i < j → j ≤ t → a i < a j := by
  have one := Nat.le_mul_of_pos_right (2*B) (Nat.pow_pos (by decide) : 0 < 2^L)
  obtain ⟨i, it, low, top, later⟩ := last_minimum a step lo (show B < a t by omega)
  refine ⟨i, ?_, low, top, later⟩
  apply Nat.lt_of_not_ge
  intro short
  have bound := growth a step i (t-i)
  rw [Nat.add_sub_of_le it] at bound
  exact Nat.not_le_of_lt hi (Nat.le_trans bound
    (Nat.mul_le_mul top (Nat.pow_le_pow_right (by decide) (by omega))))

end Collatz.Valley
