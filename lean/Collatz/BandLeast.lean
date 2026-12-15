import Collatz.BandSharp
import Collatz.MachineExtra

/-!
# Where could a first failure hide?

Suppose the loop fails to stop for some word.
Its least failing start $x$ might take several
steps to enter a cycle. The earlier results
combine to force all of the following
(`Band.need`).

* $2^{32}<x<2^{61}$.
* $x$ leaves remainder 3 modulo 4.
* Its remainder modulo 3 cannot be 2.
* Its remainder modulo 9 cannot be 4.
* Its remainder modulo 81 cannot be 10.

The upper bound follows from the 95-step visit.
An even input drops immediately, and $1\bmod4$
drops within two steps. Since $4x<2^{63}$,
the four-odd-step inverse table fits. Testing its
zero entries gives the three ternary conditions
(`Band.four`). These leave 44 classes modulo 324.
Checking the remaining inputs would suffice
(`Band.candidate_reduction`).

**Open question.** Does every unsigned 64-bit input
stop? A proof of the exact Collatz conjecture
would still have to be related to the altered
arrows to answer this question.
-/

namespace Collatz.Band

open Wrap Competitor

variable {x : Nat}

theorem four (x : Nat) :
    reward 4 x = 0 ↔ x%3≠2 ∧ x%9≠4 ∧ x%81≠10 := by
  have tbl : ∀ r : Fin 81, reward 4 r.val = 0 ↔
      r.val%3≠2 ∧ r.val%9≠4 ∧ r.val≠10 := by decide +kernel
  have h := tbl ⟨x%81,Nat.mod_lt _ (by decide)⟩
  have p : reward 4 x=reward 4 (x%81) := periodic (Eq.symm (Nat.mod_mod x 81))
  change reward 4 (x%81)=0 ↔ (x%81)%3≠2 ∧ (x%81)%9≠4 ∧ x%81≠10 at h
  rwa [← p,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81),
    Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81)] at h

theorem least_low (m : Least x) : x<H := by
  obtain ⟨i,_,b⟩ := visits x m.size
  exact Nat.lt_of_le_of_lt (m.first i) b

theorem least_shape (m : Least x) : x%4=3 := by
  have b : 2^32<x := lower_limit m.1 0
  have l := least_low m
  have d := m.first 1
  have q := m.first 2
  change x ≤ step 64 x at d
  change x ≤ step 64 (step 64 x) at q
  rw [← advance_eq m.size] at d
  rw [← advance_eq (x:=step 64 x) lower,← advance_eq m.size] at q
  unfold H at l
  unfold advance at d q
  split at d
  · omega
  rename_i odd
  split at d
  · simp only [odd,show x<6148914691236517205 by omega,↓reduceIte] at q
    by_cases r : (x+x/2+1)%2=0
    · simp only [r,↓reduceIte] at q
      omega
    omega
  omega

def possible (x : Nat) : Prop :=
  2^32<x ∧ x<H ∧ x%4=3 ∧ x%3≠2 ∧ x%9≠4 ∧ x%81≠10

theorem need (m : Least x) : possible x := by
  have l := least_low m
  have f : room 4 x := by unfold H at l;unfold room;omega
  exact ⟨lower_limit m.1 0,l,least_shape m,(four x).mp (m.initial (by decide) f)⟩

theorem candidate_reduction :
    (∀ x < 2^64, Stops 64 x) ↔ (∀ x, possible x → Stops 64 x) := by
  constructor
  · exact fun h x c => h x (Nat.lt_trans c.2.1 (by decide))
  intro h x _
  apply Classical.byContradiction
  intro u
  obtain ⟨v,_,m⟩ := exists_least u
  exact m.1 (h v (need m))

end Collatz.Band
