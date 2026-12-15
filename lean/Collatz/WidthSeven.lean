import Collatz.WidthTable
import Collatz.WrapFamily

/-!
# Six odd inputs and one even input

For $1111110$, $d=729-128=601$, and the seven
corrections are
$$
    665,\ 697,\ 745,\ 817,\ 925,\ 1087,\ 1330.
$$
We have $2^{25}\equiv1\pmod{601}$. The width
test repeats from $b=12$ onward. A kernel check
of $1\le b\le36$ handles the initial positions
and one full period (`Width.small_seven`).

The accepted **bit positions** $b$ are
$12,25,37,50,62,75,\ldots$. The accepted
**widths** $w=b+1$ are $13,26,38,51,63,76,\ldots$
(`Width.widths`). At each such width the program
really can run forever (`Width.fails`).

At 13 bits the lap starts at 1471 and goes through
2207, 3311, 871, 1307, 1961, 2942, then 1471 again.
The [family in Chapter 1A](Chapter01A.html) gave
the widths 26, 51, 76 and so on. Now we see a
second progression and know these exhaust the
possibilities **for this word**.
-/

namespace Collatz.Width

open Wrap ResidueProduct Digit

def seven : Word := [true,true,true,true,true,true,false]

def special (b : Nat) : Prop := b%25=0 ∨ b%25=12

instance (b : Nat) : Decidable (special b) := by unfold special;infer_instance

theorem data : distance seven=601 ∧
    costs seven=[665,697,745,817,925,1087,1330] := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem small_seven : ∀ b<37, 0<b → (test seven b=true ↔ special b) := by
  decide +kernel

theorem accepted {b : Nat} (p : 0<b) : Lap b seven ↔ special b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases s : b<37
    · rw [works (by decide),small_seven b s p]
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (by omega : 25≤b)
    have l : 3^seven.length≤2^k :=
      Nat.le_trans (by decide : 3^seven.length≤2^12)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have r := repeats (by decide : 0<seven.length)
      (by decide : 2^25%distance seven=1%distance seven) l
    have h := ih k (by omega) (by omega)
    rw [e,Nat.add_comm 25,r,h]
    unfold special
    omega

theorem widths {w : Nat} (p : 2≤w) : Lap (w-1) seven ↔ w%25=1 ∨ w%25=13 := by
  rw [accepted (by omega)]
  unfold special
  omega

theorem boundary : Lap 62 seven ∧ ¬ Lap 63 seven ∧ Lap 75 seven := by
  rw [accepted (by decide),accepted (by decide),accepted (by decide)]
  decide

theorem seven_above {b x : Nat} (e : orbit (step (b+1)) 7 x=x)
    (h : parities (b+1) 7 x=seven) : ¬ Stops (b+1) x := by
  have pos : 1<x := by
    rw [parities,parities,seven] at h
    have f : (x%2==1)=true := (List.cons.inj h).1
    have g := (List.cons.inj (List.cons.inj h).2).1
    have a : x%2=1 := beq_iff_eq.mp f
    have t : step (b+1) x%2=1 := beq_iff_eq.mp g
    by_cases z : x=1
    · rw [z,step] at t
      change 2%2^b%2=1 at t
      cases b with
      | zero => contradiction
      | succ b => rw [parity (by omega)] at t;contradiction
    omega
  rintro ⟨i,l⟩
  have pair : Periodic (step (b+1)) x := ⟨7,by decide,e⟩
  obtain ⟨k,u⟩ := pair.back i
  have le : ∀ y≤2, step (b+1) y≤2 := by
    intro y m
    apply Nat.le_trans (Nat.mod_le _ _)
    unfold T
    split <;> omega
  have lift (t : Nat) : orbit (step (b+1)) t (orbit (step (b+1)) i x)≤2 := by
    induction t with
    | zero => rw [orbit]; omega
    | succ t ih => rw [orbit_succ];exact le _ ih
  have q := lift k
  rw [u] at q
  rw [parities,seven] at h
  have a := beq_iff_eq.mp (List.cons.inj h).1
  omega

theorem fails {w : Nat} (p : 2≤w) (h : w%25=1 ∨ w%25=13) :
    ∃ x<2^w, orbit (step w) 7 x=x ∧ ¬Stops w x := by
  obtain ⟨x,e,t⟩ := (widths p).mpr h
  have bad := seven_above e t
  rw [Nat.sub_add_cancel (by omega : 1≤w)] at e bad
  change orbit (step w) 7 x=x at e
  have l : x<2^(w-1) := by rw [← e,orbit_succ];exact Wrap.lower
  exact ⟨x,Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega)),e,bad⟩

end Collatz.Width
