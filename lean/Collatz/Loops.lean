import Collatz.Return

/-!
# The optional evaluator detects exactly the return loops on S

`jumps i x` attempts $i$ successful returns in succession. Zero jumps
just report the input. One failed return propagates `none`. Starting
in $S$, the equation `jumps i x = some x` with $i>0$ detects precisely
a return loop.

<details class="proof" markdown="1">
<summary>Proof</summary>

Expand a loop of successful jumps into its positive-length shortcut
segments. Conversely choose a visit to $S$ on the supposed cycle,
travel one full lap and list every visit in order. Consecutive entries
are first returns, including the final move back to the chosen start.
This proves `exists_cycle_iff` without imposing any bound on $i$.

</details>
-/

namespace Collatz

theorem none_iff_no_return {x : Nat} (hx : InS x) :
    next? x = none ↔ ¬ ∃ t, 0 < t ∧ InS (walk t x) := by
  have pos : 0 < x := by unfold InS at hx; omega
  rw [next_none_iff hx]
  constructor
  · rintro ended ⟨t,ht,hs⟩
    have le := gap_le pos ht hs
    have e : walk (t-gap x) 1 = walk t x := by
      rw [← show walk (gap x) x = 1 from ended]
      exact (orbit_add T (gap x) (t-gap x) x).symm.trans
        (by rw [Nat.add_sub_of_le le])
    rw [← e] at hs
    rcases trivial_walk (t-gap x) with h | h <;> rw [h] at hs <;> revert hs <;> decide
  · intro hn
    exact (gap_spec pos).2.2.1.resolve_right
      (fun h => hn ⟨gap x,(gap_spec pos).1,h⟩)

/-- A finite return-loop tester. There is no assumed bound on a period. -/
def jumps : Nat → Nat → Option Nat
  | 0, x => some x
  | i+1, x => (next? x).bind (jumps i)

theorem jumps_sound {i x y : Nat} (h : jumps i x = some y) :
    ∃ t, i ≤ t ∧ walk t x = y := by
  induction i generalizing x with
  | zero =>
    simp [jumps] at h
    exact ⟨0,Nat.le_refl _,h⟩
  | succ i ih =>
    cases e : next? x with
    | none => simp [jumps,e] at h
    | some z =>
      have l := (next_some_iff.mp e).2.2
      obtain ⟨t,le,ht⟩ := ih (x:=z) (by simpa [jumps,e] using h)
      have hg : 0 < gap x := Nat.succ_pos _
      refine ⟨gap x + t,by omega,?_⟩
      rw [← l] at ht
      exact (orbit_add T (gap x) t x).trans ht

theorem jumps_cycle (i : Nat) (x : CycleVisit) :
    jumps i x.val = some (returns i x).val := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [jumps,cycleStep_eval,returns]
    exact ih (cycleStep x)

/-- No spurious or lost cycles. The implication from right to left uses
a positive shortcut time even for a one-visit cycle. -/
theorem cycle_iff_return_loop {x : Nat} (hx : InS x) :
    Periodic T x ↔ ∃ i, 0 < i ∧ jumps i x = some x := by
  constructor
  · intro h
    have nontrivial : NontrivialCycle x := by
      unfold InS at hx
      exact ⟨by omega,h,by omega,by omega⟩
    let v : CycleVisit := ⟨x,nontrivial,hx⟩
    obtain ⟨p,hp,loop⟩ := h
    obtain ⟨i,hi,_,e⟩ := returns_periodic v hp loop
    have eq := jumps_cycle i v
    rw [e] at eq
    exact ⟨i,hi,eq⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨t,le,e⟩ := jumps_sound h
    exact ⟨t,by omega,e⟩

/-- A global nontrivial cycle exists exactly when the evaluator has a
positive finite loop on the one residue class. -/
theorem exists_cycle_iff :
    (∃ x, NontrivialCycle x) ↔ ∃ x, InS x ∧ ∃ i, 0 < i ∧ jumps i x = some x := by
  constructor
  · rintro ⟨x,h⟩
    let v := enter x h
    exact ⟨v.val,v.property.2,(cycle_iff_return_loop v.property.2).mp v.property.1.2.1⟩
  · rintro ⟨x,hx,h⟩
    have period := (cycle_iff_return_loop hx).mpr h
    unfold InS at hx
    exact ⟨x,by omega,period,by omega,by omega⟩

end Collatz
