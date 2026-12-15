import Collatz.SplitScreen

/-!
# From a cyclic table to convergence

Take $r<2^a$ and check $0\le m<2^c$.
The resulting starts are exactly $0\le x<2^{a+c}$.
The extra endpoint $2^{a+c}$ drops immediately.
For any budget $D\ge a+b$, the only remaining
obligation is to find a drop by $D$ for each
start whose bit was set, with a growing prefix
(`DropScan.deadline_iff`). This is necessary and
sufficient for a uniform first-drop deadline.
[Strong induction](Chapter44.html) then proves
convergence.

## Exercise 49.1

**Statement.** Consider $11+16m$ for $0\le m<8$.
After four steps the state is $20+27m$. Which
six-bit table entries are needed for a ten-step
test? Which starts still need work?

<details class="proof" markdown="1">
<summary>Solution</summary>

Since $27\cdot60\equiv20\bmod64$, read entries
60, 61, 62, 63, 0, 1, 2 and 3. Only 61 and 1
are set. These are $m=1,5$, so 27 and 91 survive.
The kernel computes this example (`DropScan.small_rotation`).

</details>

**Open question.** How much work can be shared when
the interval has many more than 64 lifts and we need
information far beyond the known binary digits? A
count would already help us choose the split. To
finish a verification we need a proof for every
remaining start.
-/

namespace Collatz.DropScan

open WordGrowth BandRecord

variable {a b c D x m : Nat}

def Remaining (a b x m : Nat) :=
  Growing a x ∧ screen a (oddCount a x) b ((phase (oddCount a x) b (walk a x)+m)%2^b)=true

instance (a b x m : Nat) : Decidable (Remaining a b x m) := by
  unfold Remaining
  infer_instance

theorem rem_iff (p : 2≤a+b) (l : a+b≤447) (x m : Nat) :
    Remaining a b x m ↔ Waiting (a+b) (x+2^a*m) := (actual_screen p l x m).symm

theorem rectangle (r : x<2^a) (z : m<2^c) : x+2^a*m<2^(a+c) := by
  have h := Nat.mul_le_mul_left (2^a) z
  rw [Nat.mul_succ,← Nat.pow_add] at h
  omega

theorem deadline_iff (p : 2≤a+b) (l : a+b≤447) (u : a+b≤D) :
    Deadline (2^(a+c)) D ↔ ∀ x<2^a, ∀ m<2^c, Remaining a b x m →
      ∃ j≤D, walk j (x+2^a*m)<x+2^a*m := by
  constructor
  · intro q x r m z e
    exact q _ ((rem_iff p l _ _).mp e).1 (Nat.le_of_lt (rectangle r z))
  intro q y h f
  rcases Nat.lt_or_eq_of_le f with i|i
  · apply Classical.byContradiction
    intro t
    have w : Waiting (a+b) y := by
      refine ⟨h,?_⟩
      exact fun j k => Nat.le_of_not_gt fun v => t ⟨j,by omega,v⟩
    have r := Nat.mod_lt y (Nat.two_pow_pos a)
    have z : y/2^a<2^c := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm,← Nat.pow_add]
      exact i
    have e := q _ r _ z ((rem_iff p l _ _).mpr (by rwa [Nat.mod_add_div]))
    rw [Nat.mod_add_div] at e
    exact t e
  have pos : 0<a+c := by
    by_cases z : a+c=0
    · rw [z] at i
      omega
    omega
  have even : y%2=0 := Nat.mod_eq_zero_of_dvd (i.symm ▸ Nat.pow_dvd_pow 2 pos)
  refine ⟨1,by omega,?_⟩
  change T y<y
  rw [T,ite_eq_left even]
  omega

def survivors (a b x c : Nat) := (List.range (2^c)).filter (fun m => decide (Remaining a b x m))

theorem small_rotation : walk 4 11=20 ∧ oddCount 4 11=3 ∧
    phase 3 6 20=60 ∧ survivors 4 6 11 3=[1,5] := by decide +kernel

end Collatz.DropScan
