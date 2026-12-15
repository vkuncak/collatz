import BandScan
import Collatz.Wrapped

/-!
# Where a missed start would go

Say a trajectory is high for $t$ steps if all $t+1$
values from time 0 through time $t$ lie in
$[H,L)$ (`Band.Tall`). A failure of our test
(`Band.both`) could be an unexpected record or
a violation of one of the deadlines.

Every such start must remain high through step 86.
A single visit below $H$ through that time would
also be a drop from the initial value. If the start
was even it dropped at once and only a missed exit
could matter. Either way we obtain a first odd
value with at least 86 further steps in the interval
(`Band.initial`). In the even case we must remember
to test twice that odd value as a possible start.
-/

namespace Collatz.Band

open Wrap

def High (x : Nat) : Prop := H ≤ x ∧ x < L
def Tall (t x : Nat) : Prop := ∀ i ≤ t, High (orbit (step 64) i x)

variable {x y z v h i j t : Nat}

theorem advance_eq (l : x<L) : advance x = step 64 x := by
  unfold advance step T
  change x < 9223372036854775808 at l
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem below_iff (h t : Nat) (l : x<L) :
    below h x t = true ↔ ∃ i ≤ t, orbit (step 64) i x < h := by
  induction t generalizing x with
  | zero => simp [below,orbit]
  | succ t ih =>
    rw [below]
    split
    · exact iff_of_true rfl ⟨0,Nat.zero_le _,by assumption⟩
    rw [advance_eq l, ih lower]
    constructor
    · rintro ⟨i,b,u⟩
      exact ⟨i+1,by omega,u⟩
    rintro ⟨i,b,u⟩
    cases i with
    | zero => contradiction
    | succ i => exact ⟨i,by omega,u⟩

theorem below_false (a : Tall i x) : below H x i = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨j,b,h⟩ := (below_iff H i (x:=x) (a 0 (by omega)).2).mp e
  exact Nat.not_lt_of_ge (a j b).1 h

theorem Tall.start (a : Tall t x) : High x := a 0 (by omega)

theorem Tall.take (a : Tall t x) (r : i ≤ t) : Tall i x :=
  fun j b => a j (Nat.le_trans b r)

theorem Tall.next (a : Tall t x) (r : i+1 ≤ t) : Tall i (step 64 x) :=
  fun j b => a (j+1) (by omega)

theorem high_of_bad (a : High x) (e : both x = false) : Tall 86 x := by
  intro j b
  have l : orbit (step 64) j x < L := by
    cases j with
    | zero => exact a.2
    | succ j => rw [orbit_succ];exact lower
  refine ⟨Nat.le_of_not_gt fun r => ?_,l⟩
  have u := (below_iff H 94 a.2).mpr ⟨j,by omega,r⟩
  have v := (below_iff x 86 a.2).mpr ⟨j,b,Nat.lt_of_lt_of_le r a.1⟩
  simp [both,u,v] at e

theorem halve (b : x<L) (e : x%2=0) : step 64 x = x/2 := by
  rw [← advance_eq b]
  simp [advance,e]

theorem odd_after_even (a : Tall t x) (r : 2≤t) (p : x%2=0) :
    step 64 x % 2 = 1 := by
  have u := a.start.2
  have b := (a.next (i:=1) r).start.2
  have v := (a.next (i:=1) r 1 (Nat.le_refl _)).1
  change H ≤ step 64 (step 64 x) at v
  by_cases k : step 64 x % 2 = 0
  · rw [halve b k,halve u p] at v
    unfold L at u
    unfold H at v
    omega
  omega

theorem initial (a : High x) (e : both x=false) :
    ∃ z, z%2=1 ∧ Tall 86 z ∧ back 0 z=false := by
  have h := high_of_bad a e
  by_cases p : x%2=0
  · have h' : Tall 87 x := by
      have g := a.1
      have q := halve a.2 p
      have d := (below_iff x 86 a.2).mpr ⟨1,by decide,show step 64 x < x by unfold H at g;omega⟩
      intro j b
      cases j with
      | zero => exact a
      | succ j =>
        refine ⟨Nat.le_of_not_gt (fun f => ?_),by rw [orbit_succ];exact lower⟩
        have v := (below_iff H 94 a.2).mpr ⟨j+1,by omega,f⟩
        simp [both,d,v] at e
    refine ⟨step 64 x,odd_after_even h (by decide) p,h'.next (by decide),?_⟩
    have r := a.2
    have k := halve r p
    have m : step 64 x<L/2 := by unfold L at r ⊢;omega
    have n : 2*(step 64 x) = x := by omega
    simp [back, Nat.not_le_of_lt m,n,e]
  exact ⟨x,by omega,h,by simp [back,e]⟩

end Collatz.Band
