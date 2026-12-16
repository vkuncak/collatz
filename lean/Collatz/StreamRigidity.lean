import Collatz.StreamConstant

/-!
# Regularity would suffice

The question of ever visiting 1 is true at 1. It is invariant
under $T$, so regularity would force the answer to be true
everywhere on the positive integers. This is exactly the
conjecture. Conversely if the conjecture holds, the two
questions to keep are simply

* does the unread part contain a 1?
* we have already seen a 1, so accept every continuation.

They are different even on the empty suffix. Thus a finite
automaton for the entire language, if it exists, can always
be reduced to **exactly two states**. The argument allows
an arbitrary number of zero bits at the high end. Reversing
the bit order leaves the two-state test unchanged.

**Open question.** Is the union regular? It is not enough
that each individual level is regular. Conversely the
exponential lower bound at each finite deadline does not
preclude a two-state limit. The limit can forget **when**
a start arrived. The Lean statement is (`Basin.EventualArrivalRegular`).
-/

namespace Collatz.Basin

theorem positive_budget : Budget (fun x => 0<x) 2 := by
  refine minimal.mpr ⟨[fun x => 0<x,fun _ => True],?_,by decide⟩
  intro d x _
  cases x with
  | zero =>
    have e : sectionAt (fun x => 0<x) 2 d 0=(fun x => 0<x) := by
      funext q
      simp only [sectionAt,Nat.zero_add]
      exact propext ⟨fun l => Nat.pos_of_mul_pos_left l,fun p => Nat.mul_pos (Nat.two_pow_pos d) p⟩
    exact List.mem_cons.mpr (.inl e)
  | succ x =>
    have e : sectionAt (fun x => 0<x) 2 d (x+1)=(fun _ => True) := by
      funext q
      simp only [sectionAt]
      exact propext (iff_true_intro (by omega))
    exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr e))

theorem two_states (conj : CollatzConjecture) : Budget reaches 2 := by
  have e : reaches=(fun x => 0<x) := by
    funext x
    exact propext ⟨nonzero,conjecture_iff.mp conj x⟩
  rw [e]
  exact positive_budget

/-- The padded binary language of starts that ever reach one is regular. -/
def EventualArrivalRegular : Prop := Regular reaches

theorem union_regular : Regular reaches ↔ CollatzConjecture := by
  constructor
  · intro machine
    apply conjecture_iff.mpr
    exact fun x pos => (TwoBases.rigidity reaches_invariant machine x pos).mpr ⟨0,rfl⟩
  · exact fun conj => ⟨2,two_states conj⟩

theorem least {n : Nat} : Budget reaches n ↔ CollatzConjecture ∧ 2≤n := by
  constructor
  · intro ok
    refine ⟨union_regular.mp ⟨n,ok⟩,?_⟩
    obtain ⟨fs,h,l⟩ := minimal.mp ok
    have k := h 0 0 (by decide)
    have v := h 1 1 (by decide)
    rw [initial] at k
    have ne : reaches≠sectionAt reaches 2 1 1 := by
      intro e
      have yes : reaches 0 := by rw [e];exact ⟨0,rfl⟩
      exact Nat.lt_irrefl 0 (nonzero yes)
    have nd : [reaches,sectionAt reaches 2 1 1].Nodup := by simp [ne]
    have s : [reaches,sectionAt reaches 2 1 1] ⊆ fs := by
      intro f a
      rcases List.mem_cons.mp a with rfl|b
      · exact k
      · rwa [List.mem_singleton.mp b]
    exact Nat.le_trans (nd.length_le_of_subset s) l
  · rintro ⟨conj,l⟩
    obtain ⟨fs,h,c⟩ := minimal.mp (two_states conj)
    exact minimal.mpr ⟨fs,h,Nat.le_trans c l⟩

/-!
## Exercise 80.1

**Statement.** Suppose a finite automaton recognizes the
padded binary representations of numbers whose shortcut
orbit is unbounded. What would this imply?

<details class="proof" markdown="1">
<summary>Solution</summary>

Omitting a single initial value does not change unboundedness.
The question is therefore invariant under $T$ and false at 1.
By `TwoBases.rigidity` it would be false at every positive
integer. The statement about bounded orbits alone leaves the
question of nontrivial cycles.

</details>
-/

end Collatz.Basin
