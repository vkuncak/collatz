import Collatz.BandRecords
import Collatz.BandNative

/-!
# Exactly how long the machine can stay high

**Theorem for 64-bit unsigned arithmetic.** On
$[2^{61},2^{63})$ the sharp deadlines are 87 for a
strict drop and 95 for a visit below $2^{61}$
(`Band.sharp87`, `Band.sharp95`). Each record
holder is unique (`Band.unique_drop`, `Band.unique_exit`).

An initial word may still have its top bit set.
The first step clears that bit, so at most **96**
steps suffice from any word. Doubling the 95-step
witness attains this larger bound (`Band.sharp96`).

Every block of 96 successive **outputs** contains
a value below $2^{61}$ (`Band.recurrent`). Hence
checking termination below $2^{61}$ would settle
all words (`Band.reduction`). A cycle could leave
the interval and come back.

See [Chapter 53](Chapter53.html) for an application
to three bits on **exact** orbits of any size.
-/

namespace Collatz.Band

open Wrap

variable {x i t : Nat}

theorem deadlines (h : High x) :
    (∃ i ≤ 87, orbit (step 64) i x < x) ∧
      (∃ i ≤ 95, orbit (step 64) i x < H) :=
  upper_interval checked h

theorem unique_drop (a : High x) :
    (∀ i < 87, x ≤ orbit (step 64) i x) ↔ x=lateDrop := by
  constructor
  · intro h
    exact (records checked a).1.resolve_right fun ⟨i,t,p⟩ => Nat.not_lt_of_ge (h i (by omega)) p
  rintro rfl
  exact drop_example.2.2

theorem unique_exit :
    Tall 94 x ↔ x=lateExit := by
  constructor
  · intro h
    exact (records checked h.start).2.resolve_right
      fun ⟨i,t,p⟩ => Nat.not_lt_of_ge (h i t).1 p
  rintro rfl i l
  refine ⟨exit_example.2.2 _ (by omega),?_⟩
  cases i with
  | zero => exact exit_example.1.2
  | succ i => rw [orbit_succ];exact lower

theorem visits (x : Nat) (s : x<L) :
    ∃ i ≤ 95, orbit (step 64) i x < H := by
  by_cases b : x < H
  · exact ⟨0,by decide,b⟩
  exact (deadlines ⟨Nat.le_of_not_lt b,s⟩).2

theorem recurrent (x t : Nat) :
    ∃ i, t<i ∧ i≤t+96 ∧ orbit (step 64) i x < H := by
  obtain ⟨i,h,l⟩ := visits (step 64 (orbit (step 64) t x)) lower
  exact ⟨t+1+i,by omega,by omega,by rwa [orbit_add,orbit_succ]⟩

theorem sharp87 :
    (∀ x, High x → ∃ i ≤ t, orbit (step 64) i x < x) ↔ 87 ≤ t := by
  constructor
  · intro g
    obtain ⟨i,h,l⟩ := g _ drop_example.1
    have k := Nat.le_of_not_gt (fun p => Nat.not_le_of_lt l (drop_example.2.2 _ p))
    omega
  intro a x r
  obtain ⟨i,h,l⟩ := (deadlines r).1
  exact ⟨i,by omega,l⟩

theorem sharp95 :
    (∀ x, High x → ∃ i ≤ t, orbit (step 64) i x < H) ↔ 95 ≤ t := by
  constructor
  · intro g
    obtain ⟨i,h,l⟩ := g _ exit_example.1
    have k := Nat.le_of_not_gt (fun p => Nat.not_le_of_lt l (exit_example.2.2 _ p))
    omega
  intro a x r
  obtain ⟨i,h,l⟩ := (deadlines r).2
  exact ⟨i,by omega,l⟩

theorem sharp96 :
    (∀ x < 2^64, ∃ i ≤ t, orbit (step 64) i x < H) ↔ 96 ≤ t := by
  constructor
  · intro g
    obtain ⟨i,h,l⟩ := g (2*lateExit) (by decide)
    cases i with
    | zero => exact False.elim (Nat.not_lt_of_ge (by decide : H≤2*lateExit) l)
    | succ i =>
      rw [orbit,show step 64 (2*lateExit) = lateExit by decide] at l
      have k := Nat.le_of_not_gt (fun p => Nat.not_le_of_lt l (exit_example.2.2 _ p))
      omega
  intro a x _
  obtain ⟨i,_,h,l⟩ := recurrent x 0
  exact ⟨i,by omega,l⟩

theorem reduction :
    (∀ x < 2^64, Stops 64 x) ↔ ∀ x < H, Stops 64 x := by
  refine ⟨fun g x h => g x (Nat.lt_trans h (by decide)),fun g x _ => ?_⟩
  obtain ⟨i,_,_,h⟩ := recurrent x 0
  obtain ⟨u,b⟩ := g _ h
  exact ⟨i+u,by rwa [orbit_add]⟩

end Collatz.Band
