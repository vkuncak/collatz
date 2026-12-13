import Collatz.Rank

/-!
# Certified bounded search and cycle sufficiency

## Turning a proof into an algorithm

`Stop` accepts 1 or any member of $S$. Test the current value first.
On failure, spend one unit of fuel and continue at $T(x)$. The recursion
terminates for any fuel, but a reliable answer requires enough fuel.
Each failure lowers the rank by at least one, so the initial rank suffices.

The contract `FirstHit` contains three facts. The reported time is at
most the initial rank, the value then passes the test, and all earlier
values fail. Thus `hitTime 7` is 5, whereas `hitTime 20` is zero. A
timeout with an arbitrary smaller budget carries no such guarantee.
The section theorem used here is due to Monks, Monks, Monks and Monks
([Theorem 6.4](https://arxiv.org/abs/1204.3904)).
-/

namespace Collatz

/-- The search has reached 1 or a number congruent to 20 modulo 27. -/
def Stop (x : Nat) : Prop := x = 1 ∨ InS x

instance (x : Nat) : Decidable (Stop x) :=
  inferInstanceAs (Decidable (x = 1 ∨ InS x))

/-- A bounded search in shortcut time. Below we prove that rank supplies
enough fuel for every positive starting integer. -/
def search : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, x => if Stop x then 0 else search fuel (T x) + 1

/-- How many steps until the first stop, counting the start itself as time zero.
The rank bounds the search. -/
def hitTime (x : Nat) : Nat := search (rank x) x

/-- The path from $x$ stops at time $t$ within the search bound and has no earlier stop. -/
def FirstHit (x t : Nat) : Prop :=
  t ≤ rank x ∧ Stop (walk t x) ∧ ∀ j, j < t → ¬ Stop (walk j x)

theorem search_spec (fuel x : Nat) (hx : 0 < x) (h : rank x ≤ fuel) :
    FirstHit x (search fuel x) := by
  induction fuel generalizing x with
  | zero =>
    have stop : Stop x := by
      by_cases hn : Stop x
      · exact hn
      have drop := rank_drop hx (fun e => hn (.inl e)) (fun e => hn (.inr e))
      omega
    exact ⟨Nat.zero_le _,stop,fun _ hj => by change _ < 0 at hj; omega⟩
  | succ fuel ih =>
    rw [search]
    split
    · rename_i stop
      exact ⟨Nat.zero_le _,stop,fun _ hj => by omega⟩
    · rename_i hn
      have drop := rank_drop hx (fun e => hn (.inl e)) (fun e => hn (.inr e))
      obtain ⟨le,stop,minimal⟩ := ih (T x) (T_pos hx) (by omega)
      refine ⟨by omega,stop,?_⟩
      intro j hj
      cases j with
      | zero => exact hn
      | succ j => exact minimal j (by omega)

theorem first_hit {x : Nat} (hx : 0 < x) : FirstHit x (hitTime x) :=
  search_spec (rank x) x hx (Nat.le_refl _)

/-- Every positive start reaches one or the target residue in bounded time. -/
theorem one_or_twenty {x : Nat} (hx : 0 < x) :
    ∃ t ≤ rank x, walk t x = 1 ∨ walk t x % 27 = 20 :=
  ⟨hitTime x, (first_hit hx).1, (first_hit hx).2.1⟩

theorem nonconvergent_hits {x : Nat} (hx : 0 < x) (hn : ¬ Reaches T x 1) :
    InS (walk (hitTime x) x) :=
  (first_hit hx).2.1.resolve_left (fun e => hn ⟨hitTime x,e⟩)

theorem trivial_walk (i : Nat) : walk i 1 = 1 ∨ walk i 1 = 2 := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    change orbit T (i+1) 1 = 1 ∨ orbit T (i+1) 1 = 2
    rw [orbit_succ]
    rcases ih with h | h
    · rw [show orbit T i 1 = 1 from h]
      exact .inr rfl
    · rw [show orbit T i 1 = 2 from h]
      exact .inl rfl

theorem trivial_ordinary (i : Nat) :
    orbit ordinary i 1 = 1 ∨ orbit ordinary i 1 = 2 ∨ orbit ordinary i 1 = 4 := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [orbit_succ]
    rcases ih with h | h | h
    · rw [h]; exact .inr (.inr rfl)
    · rw [h]; exact .inl rfl
    · rw [h]; exact .inr (.inl rfl)

theorem NontrivialCycle.avoids_one {x : Nat} (h : NontrivialCycle x) :
    ¬ Reaches T x 1 := by
  rintro ⟨t,ht⟩
  have back := h.2.1.back t
  rw [ht] at back
  obtain ⟨i,rfl⟩ := back
  exact (trivial_walk i).elim h.2.2.1 h.2.2.2

theorem NontrivialOrdinaryCycle.avoids_one {x : Nat} (h : NontrivialOrdinaryCycle x) :
    ¬ Reaches ordinary x 1 := by
  rintro ⟨t,ht⟩
  have back := h.2.1.back t
  rw [ht] at back
  obtain ⟨i,rfl⟩ := back
  rcases trivial_ordinary i with e | e | e
  · exact h.2.2.1 e
  · exact h.2.2.2.1 e
  · exact h.2.2.2.2 e

theorem NontrivialCycle.forward {x : Nat} (h : NontrivialCycle x) (t : Nat) :
    NontrivialCycle (walk t x) := by
  refine ⟨walk_pos h.1 t, h.2.1.forward t, ?_, ?_⟩
  · exact fun e => h.avoids_one ⟨t,e⟩
  · intro e
    apply h.avoids_one
    refine ⟨t+1,?_⟩
    rw [orbit_succ,show orbit T t x = 2 from e]
    rfl

/-- Every nontrivial positive shortcut cycle contains a point 20 modulo 27. -/
theorem cycle_hits_20 {x : Nat} (h : NontrivialCycle x) :
    ∃ t ≤ rank x, walk t x % 27 = 20 :=
  ⟨hitTime x,(first_hit h.1).1,nonconvergent_hits h.1 h.avoids_one⟩

/-- The ordinary (uncompressed) orbit also visits this residue. -/
theorem ordinary_cycle_hits_20 {x : Nat} (h : NontrivialOrdinaryCycle x) :
    ∃ t, orbit ordinary t x % 27 = 20 := by
  have hn : ¬ Reaches T x 1 := fun e => h.avoids_one ((reaches_one_iff x).mpr e)
  have hit := nonconvergent_hits h.1 hn
  obtain ⟨t,ht⟩ := shortcut_simulation x (hitTime x)
  exact ⟨t,by rw [ht]; exact hit⟩

/-- The same bounded search shows why convergence on S suffices globally. -/
theorem sufficient : CollatzConjecture ↔ ∀ x, InS x → Reaches T x 1 := by
  rw [conjecture_iff]
  constructor
  · intro h x hs
    unfold InS at hs
    exact h x (by omega)
  · intro h x hx
    rcases (first_hit hx).2.1 with hit | hit
    · exact ⟨hitTime x,hit⟩
    · exact Reaches.trans ⟨hitTime x,rfl⟩ (h _ hit)

end Collatz
