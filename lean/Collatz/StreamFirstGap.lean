import Collatz.StreamTrim

/-!
# How many initial numbers have appeared?

Let the **first gap** (`Basin.FirstGap`) be the least positive
integer outside the current set. It is a useful second measure
of progress because a large number of ancestors can leave a
small gap. At step 64 the search has found 266,121,949 distinct
positive integers [NoLean]. It is still missing 27.

| Steps | First missing from the cumulative set |
|---:|---:|
| 0 | 2 |
| 4 | 3 |
| 8 | 7 |
| 16 through 69 | 27 |
| 70 | 54 |
| 71 | 73 |

The table of gaps is kernel checked. Monotonicity fills in the
long interval. If every positive integer eventually appears,
then for any finite initial interval we can take the maximum
of its individual arrival times. The first gap must eventually
pass that whole interval. Conversely, if the first gap tends to
infinity, every positive integer appears.

**Open question.** Do these first gaps grow without bound?
A positive answer would prove the conjecture.
-/

namespace Collatz.Basin

instance (n x : Nat) : Decidable (Exact n x) := inferInstanceAs (Decidable (walk n x=1))

instance (n x : Nat) : Decidable (Within n x) := by
  cases n with
  | zero => exact decidable_of_iff (x=1) (by simp [Within,Exact,walk,orbit])
  | succ n => exact decidable_of_iff _ (adjacent n x).symm

def Full (n k : Nat) := ∀ x, x<k → 0<x → Within n x

def FirstGap (n k : Nat) := 0<k ∧ Full n k ∧ ¬Within n k

instance (n k : Nat) : Decidable (Full n k) := by unfold Full;infer_instance
instance (n k : Nat) : Decidable (FirstGap n k) := by unfold FirstGap;infer_instance

theorem complete : (∀ k, ∃ n, Full n k) ↔ CollatzConjecture := by
  rw [conjecture_iff]
  constructor
  · intro all x p
    obtain ⟨n,h⟩ := all (x+1)
    obtain ⟨t,_,e⟩ := h x (by omega) p
    exact ⟨t,e⟩
  · intro all k
    induction k with
    | zero => exact ⟨0,fun _ h _ => False.elim (by omega)⟩
    | succ k ih =>
      obtain ⟨n,a⟩ := ih
      by_cases p : 0<k
      · obtain ⟨m,b⟩ := all k p
        refine ⟨n+m,fun x l z => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with le|rfl
        · exact extend_time (a x le z) (by omega)
        · exact ⟨m,by omega,b⟩
      · exact ⟨n,fun _ h z => False.elim (by omega)⟩

theorem sample : FirstGap 0 2 ∧ FirstGap 4 3 ∧ FirstGap 8 7 := by decide +kernel

theorem before : FirstGap 16 27 ∧ ¬Within 69 27 := by decide +kernel

theorem plateau {n : Nat} (l : 16≤n) (m : n≤69) : FirstGap n 27 :=
  ⟨by decide,fun x a b => extend_time (before.1.2.1 x a b) l,
    fun e => before.2 (extend_time e m)⟩

theorem after : FirstGap 70 54 ∧ FirstGap 71 73 := by decide +kernel

/-!
## Exercise 78.1

**Statement.** Why does a gap at $x$ at time $n$ force a gap
at $2x$ at time $n+1$? Must $2x$ be the first such gap?

<details class="proof" markdown="1">
<summary>Solution</summary>

The 0 edge of the new graph goes to the old root. Equivalently
`Basin.double` gives $2x\in B_{n+1}$ exactly when $x\in B_n$.
An odd gap can come first. At time 70 the first gap is 54.
At time 71 the number 108 is missing, but 73 is missing too.

</details>
-/

end Collatz.Basin
