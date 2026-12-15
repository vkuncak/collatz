import Collatz.BandStay
import Collatz.BandExactNative

/-!
# Three different questions about the same interval

**Theorem for exact values.** At most 82 consecutive
values of $T$ can lie in $[2^{61},2^{63})$
(`Band.exact_deadline`). There is a unique start
lasting that long, 7770996043100124786
(`Band.exact_unique`). At time 82 it exits upwards
to 10382986486989656135 (`Band.exact_example`).
The witness is checked in the kernel. The universal
bound uses the second compiled equality alone.

| What has to stay in the interval? | Maximum number of consecutive values |
| --- | ---: |
| The exact integer | 82 |
| The low 64 bits of the exact integer | 95 |
| The state of the unsigned 64-bit loop | 95 |

The last two numbers agree by path lifting. Their
witnesses differ. The first question includes every
upper bit in the size test, so crossing $2^{63}$
ends the run. None of these deadlines bounds the
time to reach 1.
-/

namespace Collatz.Band

variable {x t : Nat}

set_option maxRecDepth 4000 in
theorem exact_example : Stays 81 lateExact ∧
    walk 82 lateExact = 10382986486989656135 := by
  refine ⟨(leaves_iff (by unfold High;decide)).mp ?_,?_⟩ <;> decide +kernel

theorem exact_record (ok : exactScan 81 H H 1 1 (L-H)=true) (a : Stays 81 x) :
    x = lateExact := by
  have r : High x := a 0 (by decide)
  have b : H+1*(x-H)=x := by rw [Nat.one_mul,Nat.add_sub_of_le r.1]
  have l : x-H<L-H := by unfold High at r;omega
  have t := exact_complete 81 (by decide : 0<1) l (by rwa [b]) ok
  rwa [b] at t

theorem exact_unique : Stays 81 x ↔ x=lateExact :=
  ⟨exact_record checkedExact,fun h => h.symm ▸ exact_example.1⟩

theorem exact_leaves (x : Nat) :
    ∃ i ≤ 82, walk i x < H ∨ L ≤ walk i x := by
  apply Classical.byContradiction
  intro bad
  have all (i : Nat) (b : i≤82) : High (walk i x) :=
    ⟨Nat.le_of_not_gt fun h => bad ⟨i,b,.inl h⟩, Nat.lt_of_not_ge fun h => bad ⟨i,b,.inr h⟩⟩
  have u := (exact_unique (x:=x)).mp (fun i h => all i (by omega))
  have l := (all 82 (by decide)).2
  rw [u,exact_example.2] at l
  exact Nat.not_lt_of_ge (by decide) l

theorem exact_deadline :
    (∀ x, High x → ∃ i ≤ t, walk i x < H ∨ L ≤ walk i x) ↔ 82 ≤ t := by
  constructor
  · intro g
    obtain ⟨i,h,l⟩ := g lateExact (exact_example.1 0 (by decide))
    apply Nat.le_of_not_gt
    intro b
    have u := exact_example.1 i (by omega)
    unfold High at u
    omega
  intro a x _
  obtain ⟨i,h,l⟩ := exact_leaves x
  exact ⟨i,by omega,l⟩

end Collatz.Band
