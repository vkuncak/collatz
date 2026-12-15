import Collatz.BandSharp
import Collatz.DigitStream

/-!
# An exact record with three bits

Read the bits in positions 63, 62 and 61, in that
order, numbering from zero at the right. Equivalently,
compute
$$
                  d(x)=\lfloor x/2^{61}\rfloor\bmod 8
$$
(`Band.tag`). How long can all the readings belong to
$\{1,2,3\}$? These are the patterns **001, 010, 011**.
Higher bits are completely unrestricted. We use the
full integer at each step.

**Theorem.** The longest run has 95 values
(`Band.sharp`). Every block of 96 consecutive
values on **every** exact orbit has a reading
equal to 0 or at least 4 (`Band.gap`).
Moreover, 95 good readings starting at $x$ occur
**if and only if** $x$ belongs to a single class
modulo $2^{158}$ (`Band.longest`). The least member is

`231353415273427061509801283936516643666511344031`.

Here is how the record travels from one problem
to the other. A good reading means that the low
64 bits represent a number in $[2^{61},2^{63})$.
In particular bit 63 is clear. During a run the
low words therefore follow exactly the unsigned
path from [Chapter 1A](Chapter01A.html) (`Band.path`).
Only one initial word lasts for 95 values. The
[finite lifting rule](related-work.html#lit-machine)
then fixes $64+94=158$ bits of the original integer.
There are 94 transitions between the 95 readings.

The unique machine record uses one compiled check.
The calculation of the displayed representative from
that word (`Band.seed_eq`) is a kernel computation.
We can add **any** nonnegative multiple of $2^{158}$
without losing the run.

## Exercise 53.2

**Statement.** Why is the exact starting value of the
95-value record so large? Why can't we just start with
the machine word 5140273982168969631?

<details class="proof" markdown="1">
<summary>Solution</summary>

The first step gives 7710410973253454447. The
second exact value is 11565616459880181671,
whose reading is 5. The machine discards $2^{63}$
and gives 2342244423025405863, whose reading is 1.
The extra digits of the exact representative arrange
for the second and all the subsequent low words of
the run to follow the machine. Uniqueness modulo
$2^{158}$ proves that every smaller start fails.

</details>
-/

namespace Collatz.Band

def tag (x : Nat) := x / 2^61 % 8

def consecutive (n x : Nat) : Prop :=
  ∀ i < n, 1 ≤ tag (walk i x) ∧ tag (walk i x) ≤ 3

abbrev seed95 : Nat := 231353415273427061509801283936516643666511344031

variable {x t : Nat}

theorem tag_iff (v : Nat) : 1 ≤ tag v ∧ tag v ≤ 3 ↔ High (v%2^64) := by
  have e : tag v=(v%2^64)/2^61 := (Nat.mod_mul_right_div_self v (2^61) 8).symm
  rw [e]
  unfold High H L
  omega

theorem path :
    consecutive (t+1) x ↔
    Tall t (x%2^64) ∧ Digit.shadow 64 t (x%2^64) x := by
  have q : consecutive (t+1) x ↔ ∀ i ≤ t, High (walk i x%2^64) := by
    simp only [consecutive,Nat.lt_succ_iff,tag_iff]
  rw [q]
  constructor
  · intro h
    have s : Digit.shadow 64 t (x%2^64) x := by
      apply (Digit.shadow_iff (b:=63) t x).mpr
      refine ⟨rfl,fun i _ l => ?_⟩
      have u : walk i x%2^(63+1)<2^63 := (h i l).2
      have r := Nat.div_eq_of_lt u
      rw [Nat.pow_succ,Nat.mod_mul_right_div_self] at r
      exact r
    exact ⟨fun i b => by rw [← s i b];exact h i b,s⟩
  rintro ⟨h,s⟩ i b
  rw [s i b]
  exact h i b

set_option maxRecDepth 5000 in
theorem seed_eq : Digit.seed 63 lateExit 94 = seed95 := by
  rw [Digit.seed,← (Digit.stream_ok ..).1]
  decide +kernel

theorem longest :
    consecutive 95 x ↔ x%2^158=seed95 := by
  have e := Digit.class_iff (b:=63) (r:=lateExit) (by decide) 94 x
  rw [seed_eq] at e
  rw [e,path (t:=94),unique_exit]
  constructor
  · rintro ⟨s,h⟩
    rwa [s] at h
  intro s
  have g : x%2^64=lateExit := s 0 (by decide)
  exact ⟨g,by rwa [g]⟩

theorem gap (x t : Nat) :
    ∃ i < 96, tag (walk (t+i) x)=0 ∨ 4 ≤ tag (walk (t+i) x) := by
  apply Classical.byContradiction
  intro h
  have u : consecutive 96 (walk t x) := by
    intro i l
    have p : ¬(tag (walk (t+i) x)=0 ∨ 4 ≤ tag (walk (t+i) x)) := fun p => h ⟨i,l,p⟩
    rw [walk,orbit_add] at p
    unfold walk
    omega
  have z := (path (t:=95)).mp u
  obtain ⟨i,b,r⟩ := (deadlines z.1.start).2
  exact Nat.not_lt_of_ge (z.1 i b).1 r

theorem sharp (n : Nat) : (∃ x>0, consecutive n x) ↔ n≤95 := by
  constructor
  · rintro ⟨x,_,h⟩
    obtain ⟨i,b,p⟩ := gap x 0
    rw [Nat.zero_add] at p
    exact Nat.le_of_not_gt fun r => by have := h i (by omega);omega
  intro b
  exact ⟨seed95,by decide,fun i l => (longest (x:=seed95)).mpr (by decide) i (by omega)⟩

end Collatz.Band
