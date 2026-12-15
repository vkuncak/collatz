import Collatz.GapSolid
import Collatz.ExactCharges
import Collatz.OverflowSign

/-!
# At distance twelve the implication fails

A 38-bit word starting at $49395697087$ returns
after seven steps, with an overflow. Every value
in the lap is at least $2^{25}$, but bit 25 stays
zero (`Gap.seven_steps`). The top bit 37 is zero
by construction.

Read as many laps as desired, ending at the
displayed start. Lift this finite path to an exact
trajectory. For **every** $n$ there is a positive
start missing bits 25 and 37 through time $n$
with bit 35 set at that time (`Gap.separated`).
The start may depend on $n$.
-/

namespace Collatz.Gap

open Digit Overflow

abbrev start38 := 49395697087

theorem seven_steps :
    orbit (machine 37) 7 start38=start38 ∧ 0<Overflow.count 37 7 start38 ∧
    ∀ i<7, 2^25≤orbit (machine 37) i start38 ∧ bit 25 (orbit (machine 37) i start38)=0 := by
  decide +kernel

theorem always (i : Nat) :
    2^25≤orbit (machine 37) i start38 ∧ bit 25 (orbit (machine 37) i start38)=0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<7
    · exact seven_steps.2.2 i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [orbit_add,seven_steps.1]
    exact ih _ (by omega)

theorem twelve (n : Nat) :
    ∃ x>0, ZeroRun 25 n x ∧ ZeroRun 37 n x ∧
      ∀ i≤n, 2^25≤walk i x%2^38 := by
  let x := seed 37 start38 n + 2^(38+n)*1
  have v : shadow (37+1) n start38 x := realize (by decide : start38<2^(37+1)) n 1
  refine ⟨x,Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)),
    ?_,quiet (by decide) v,?_⟩
  · intro i u
    rw [← bit_mod (a:=37+1) (by decide),v i u]
    exact (always _).2
  intro i u
  rw [v i u]
  exact (always _).1

theorem separated (n : Nat) :
    ∃ x>0, ZeroRun 25 n x ∧ ZeroRun 37 n x ∧ bit 35 (walk n x)=1 := by
  have p : Periodic (machine 37) start38 := ⟨7,by decide,seven_steps.1⟩
  obtain ⟨m,r⟩ := p.back n
  let y := orbit (machine 37) m start38
  have l : y<2^37 := by
    unfold y
    cases m with
    | zero => decide
    | succ m => rw [orbit_succ];exact Wrap.lower
  let x := seed 37 y n + 2^(38+n)*1
  have v : shadow (37+1) n y x := realize
    (Nat.lt_of_lt_of_le l (by decide : 2^37≤2^(37+1))) n 1
  refine ⟨x,Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)),
    ?_,quiet l v,?_⟩
  · intro i u
    rw [← bit_mod (a:=37+1) (by decide),v i u]
    change bit 25 (orbit (machine 37) i (orbit (machine 37) m start38))=0
    rw [← orbit_add]
    exact (always _).2
  rw [← bit_mod (a:=37+1) (by decide),v n (Nat.le_refl _)]
  change bit 35 (orbit (machine 37) n (orbit (machine 37) m start38))=1
  rw [orbit_comm,r]
  decide

end Collatz.Gap
