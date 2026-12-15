import Collatz.FiveColumns

/-!
# Before overflow the low positions must appear

Return to the **64-bit program**. Start below
$2^{63}$. Suppose that at time 200 the next
numerator overflows. Consider the 201 values
ending at this input, just before overflow.

Lift the finite path to ordinary integers
(`Digit.realize`). Bit 63 stays zero. If a bit
$b<16$ is also absent, the five-row table rules
out every listed state, since 63 is absent too.
The remaining possibility is a tiny state by
time 140 (`Five.little`).

This leaves no two consecutive odd inputs in the
rest of the window (`Five.isolated`). Any two such
steps send $y$ to a value at most $(3y+2)/4$.
Apply this three times to the last six steps.
From below $2^{63}$ the output is below $2^{62}$,
too small to overflow.

**Conclusion.** Each of the low sixteen positions
must be set somewhere in the window (`Five.before`).
This applies even if the program later terminates.
-/

namespace Collatz.Five

open Digit Wrap Overflow

variable {b x y t : Nat}

theorem little (u : b<16) (z : ZeroRun b 200 x) (top : ZeroRun 63 200 x) :
    ∃ i≤140, low b (walk i x%2^(b+1)) := by
  obtain ⟨i,g,q⟩ := arrives checked u (Quiet.quiet_low z)
  rw [← z.trace i (by omega)] at q
  rcases q with h|⟨k,h⟩
  · exact ⟨i,g,h⟩
  have tail (B : Nat) (f : ZeroRun B 200 x) : ZeroRun B 90 (walk i x) := by
    intro j l
    rw [walk,← orbit_add]
    exact f _ (by omega)
  have a := hit h (tail _ z) (tail _ top) (by decide)
  unfold selected at a
  omega

theorem isolated (u : b<16) (z : ZeroRun b 200 x) (top : ZeroRun 63 200 x)
    (l : 140≤t) (r : t<200) :
    walk t x%2=0 ∨ walk (t+1) x%2=0 := by
  obtain ⟨i,g,h⟩ := little u z top
  let y := walk i x%2^(b+1)
  have a (n : Nat) (c : i+n≤200) : walk (i+n) x%2=walk n y%2 := by
    have e : orbit (step (b+1)) n y=walk n y :=
      safe (w:=b+1) (x:=y) (fun k => (tiny h k).1) n
    rw [← e]
    unfold y
    rw [z.trace i (by omega),← orbit_add,← z.trace _ c,parity (by omega)]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i≤t)
  rw [a n (by omega),Nat.add_assoc,a (n+1) (by omega)]
  have m : walk n y≤2 := (tiny h n).2
  by_cases p : walk n y%2=0
  · exact .inl p
  have e : walk n y=1 := by omega
  right
  rw [walk,orbit_succ,show orbit T n y=1 from e]
  rfl

theorem two (h : x%2=0 ∨ step 64 x%2=0) :
    4*step 64 (step 64 x)≤3*x+2 := by
  have e : step 64 x≤T x := Nat.mod_le _ _
  have f : step 64 (step 64 x)≤T (step 64 x) := Nat.mod_le _ _
  unfold T at e f
  split at e <;> split at f <;> omega

theorem before (u : b<16) (s : x<2^63)
    (cross : 2^63≤T (orbit (step 64) 200 x)) :
    ∃ i≤200, bit b (orbit (step 64) i x)=1 := by
  let y := seed 63 x 200
  have a : shadow (63+1) 200 x y := by
    simpa only [y,Nat.mul_zero,Nat.add_zero] using Digit.realize (Nat.lt_of_lt_of_le s (by decide : 2^63≤2^(63+1))) 200 0
  apply Classical.byContradiction
  intro miss
  have z : ZeroRun b 200 y := by
    intro i j
    rw [← Gap.bit_mod (a:=63+1) (by omega),a _ j]
    have n : bit b (orbit (step 64) i x)≠1 := fun k => miss ⟨i,j,k⟩
    change bit b (orbit (step 64) i x)=0
    unfold bit at *
    omega
  have pair (i : Nat) (g : 140≤i) (q : i<200) :
      4*orbit (step 64) (i+2) x≤3*orbit (step 64) i x+2 := by
    rw [orbit_succ,orbit_succ]
    apply two
    have k := isolated u z (quiet s a) g q
    rw [← parity (b:=64) (by decide) (walk i y),← parity (b:=64) (by decide)
        (walk (i+1) y),a i (by omega),a _ q,orbit_succ] at k
    exact k
  have init : orbit (step 64) 194 x<2^63 := by rw [orbit_succ];exact Wrap.lower
  have p : 4*orbit (step 64) 196 x≤3*orbit (step 64) 194 x+2 :=
    pair 194 (by decide) (by decide)
  have q : 4*orbit (step 64) 198 x≤3*orbit (step 64) 196 x+2 :=
    pair 196 (by decide) (by decide)
  have r : 4*orbit (step 64) 200 x≤3*orbit (step 64) 198 x+2 :=
    pair 198 (by decide) (by decide)
  unfold T at cross
  split at cross <;> omega

end Collatz.Five
