import Std

/-!
# A finite bound for lexicographic descent

Lexicographic comparison (`TupleBound.Lex`) uses the first coordinate that
differs. Thus $(1,1000)<(2,0)$. Tuples of length $k$ in this order represent
ordinals below $\omega^k$.

A finite bound on the number of decreases needs access to the label sequence.
If the first coordinate begins at $c$, it can strictly decrease at most $c$
times. In each intervening block the remaining coordinates must descend. Bound
their duration recursively, allowing the later coordinates to start afresh
each time (`TupleBound.stop`). This bounds any run of strict decreases
(`TupleBound.length_bound`).

## Exercise 10.1

**Statement.** Can a descending sequence of pairs starting at $(1,0)$
have arbitrarily many terms? Can one such sequence continue forever?

<details class="proof" markdown="1">
<summary>Solution</summary>

Choose an arbitrary $N$ for the next pair $(0,N)$, then count down to
$(0,0)$. This gives $N+2$ terms. Once the first coordinate has fallen,
only finitely many decreases of the second are possible. A bound
depending solely on the initial pair would miss the choice of $N$.

</details>

The label sequence can be arbitrary. At a fixed dimension the bound
uses ordinary primitive recursion if the coordinate sequences are
primitive recursive. This qualification concerns each fixed dimension
separately. We do not assert a single primitive recursive evaluator
with dimension as an input.
-/

namespace Collatz.TupleBound

/-- A list of exactly $k$ natural numbers represented by nested pairs, compared
from the first coordinate. -/
def Tuple : Nat → Type
  | 0 => Unit
  | k+1 => Nat × Tuple k

/-- The first coordinate has highest priority. -/
def Lex : {k : Nat} → Tuple k → Tuple k → Prop
  | 0, _, _ => False
  | k+1, y, x => y.1 < x.1 ∨ (y.1 = x.1 ∧ Lex (k := k) y.2 x.2)

/-- Apply the function $g$ repeatedly, starting at $s$. Zero iterations return $s$. -/
def iterate (g : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => g (iterate g s n)

/-- An exclusive upper bound on the index of a step that fails to descend.
Each block ends at the lower-dimensional bound for its own start. -/
def stop : (k : Nat) → (Nat → Tuple k) → Nat → Nat
  | 0, _, s => s+1
  | k+1, a, s =>
    iterate (stop k (fun i => (a i).2)) s ((a s).1 + 1)

private theorem blocks (P : Nat → Prop) (r g : Nat → Nat)
    (next : ∀ t, t < g t)
    (drop : ∀ t, (∀ i, t ≤ i → i < g t → P i) → r (g t) < r t)
    (s : Nat) : ∃ i, s ≤ i ∧ i < iterate g s (r s+1) ∧ ¬ P i := by
  have aux (m : Nat) :
      (∃ i, s ≤ i ∧ i < iterate g s m ∧ ¬ P i) ∨
      (s ≤ iterate g s m ∧ r (iterate g s m) + m ≤ r s) := by
    induction m with
    | zero => exact .inr ⟨Nat.le_refl _, Nat.le_refl _⟩
    | succ m ih =>
      rw [iterate]
      have lt := next (iterate g s m)
      rcases ih with ⟨i, lo, hi, bad⟩ | ⟨lo, le⟩
      · exact .inl ⟨i, lo, Nat.lt_trans hi lt, bad⟩
      by_cases h : ∃ i, s ≤ i ∧ i < g (iterate g s m) ∧ ¬ P i
      · exact .inl h
      have d := drop (iterate g s m) (by
        intro i a b
        exact Classical.byContradiction fun bad => h ⟨i, Nat.le_trans lo a, b, bad⟩)
      exact .inr ⟨by omega, by omega⟩
  exact (aux (r s+1)).resolve_right (by rintro ⟨_, le⟩; omega)

/-- If all labels descend but the tails fail to descend somewhere,
the first coordinate has strictly decreased over that block. -/
private theorem head_drop {k s t : Nat} (a : Nat → Tuple (k+1))
    (desc : ∀ i, s ≤ i → i < t → Lex (a (i+1)) (a i))
    (bad : ∃ i, s ≤ i ∧ i < t ∧ ¬ Lex (a (i+1)).2 (a i).2) :
    (a t).1 < (a s).1 := by
  have mono (i j : Nat) (si : s ≤ i) (ij : i ≤ j) (jt : j ≤ t) :
      (a j).1 ≤ (a i).1 := by
    induction ij with
    | refl => exact Nat.le_refl _
    | @step j ij ih =>
      have h := desc j (Nat.le_trans si ij) jt
      rw [Lex] at h
      exact Nat.le_trans (h.elim Nat.le_of_lt (fun eq => Nat.le_of_eq eq.1)) (ih (by omega))
  obtain ⟨i, si, it, fail⟩ := bad
  have h := desc i si it
  rw [Lex] at h
  have h₁ := mono s i (by omega) si (by omega)
  have h₂ := mono (i+1) t (by omega) it (by omega)
  exact Nat.lt_of_le_of_lt h₂ (Nat.lt_of_lt_of_le
    (h.resolve_right (fun eq => fail eq.2)) h₁)

/-- No upper bound on the growth of later coordinates is assumed. -/
theorem failure_before (k : Nat) (a : Nat → Tuple k) (s : Nat) :
    ∃ i, s ≤ i ∧ i < stop k a s ∧ ¬ Lex (a (i+1)) (a i) := by
  induction k generalizing s with
  | zero => exact ⟨s, Nat.le_refl _, Nat.lt_succ_self _, by simp [Lex]⟩
  | succ k ih =>
    let tail : Nat → Tuple k := fun i => (a i).2
    refine blocks (fun i => Lex (a (i+1)) (a i)) (fun i => (a i).1)
      (stop k tail) ?_ ?_ s
    · intro t
      obtain ⟨i, lo, hi, _⟩ := ih tail t
      exact Nat.lt_of_le_of_lt lo hi
    · intro t desc
      exact head_drop a desc (ih tail t)

/-- A prefix of strictly descending steps has length less than the
computed bound from its own starting index. -/
theorem length_bound {k s n : Nat} (a : Nat → Tuple k)
    (desc : ∀ i, s ≤ i → i < s+n → Lex (a (i+1)) (a i)) :
    n < stop k a s - s := by
  obtain ⟨i, lo, hi, bad⟩ := failure_before k a s
  have : ¬ i < s+n := fun lt => bad (desc i lo lt)
  omega

/-- At fixed k, primitive recursive dynamics and coordinate functions
give a primitive recursive bound as a function of the starting state.
Indeed, the orbit is computed by primitive recursion. At dimension
zero add one. At each fixed next dimension the block map is already
available from the preceding dimension, with the original state
retained as a parameter. Iterate it by primitive recursion for one
more than the current first coordinate. This is a description of the
construction, with no formal coding of primitive recursive functions. -/
def deadline {k : Nat} (f : Nat → Nat) (label : Nat → Tuple k) (x : Nat) : Nat :=
  stop k (fun i => label (iterate f x i)) 0

theorem reaches_before {k : Nat} (f : Nat → Nat) (label : Nat → Tuple k)
    (done : Nat → Prop) (desc : ∀ y, ¬ done y → Lex (label (f y)) (label y))
    (x : Nat) : ∃ i, i < deadline f label x ∧ done (iterate f x i) := by
  obtain ⟨i, _, hi, bad⟩ := failure_before k (fun i => label (iterate f x i)) 0
  exact ⟨i, hi, Classical.byContradiction fun ongoing => bad (desc _ ongoing)⟩

end Collatz.TupleBound
