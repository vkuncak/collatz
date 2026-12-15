import Collatz.GapWindow
import Collatz.ExactCharges

/-!
# Building paths near those same fractions

To stay close for many steps it will help to
start with many odd steps. We will choose $y+1$
divisible by a large power of two and slightly
above $8K/19$.

At a point with $0\le19(y+1)-cK\le L$ and
$c=8,12,18$ the quotient $\lfloor y/L\rfloor$
is respectively 26, 40 or 60 (`Gap.Near.band`).
All three are even, with bit 3 set. Thus bit $b$
stays zero and bit $b+3$ stays **one**. An odd
step takes us to the next fraction with the error
multiplied by $3/2$ (`Gap.Near.next`).

To obtain $n$ steps we budget $2^nL/3^n$ initial
error and require $2^n\mid y+1$. This suffices
for the entire unsigned path (`Gap.six_run`).
-/

namespace Collatz.Gap

open Digit Wrap

def Near (b u e x : Nat) : Prop :=
  (u=8 ∨ u=12 ∨ u=18) ∧
  u*(64*2^b) ≤ 19*(x+1) ∧ 19*(x+1) ≤ u*(64*2^b)+e

variable {b u e x n j : Nat}

theorem Near.band (h : Near b u e x) (small : e≤2^b) :
    x/2^b=26 ∨ x/2^b=40 ∨ x/2^b=60 := by
  have p := Nat.two_pow_pos b
  have clos (k : Nat) (a : k*2^b≤x) (c : x<(k+1)*2^b) : x/2^b=k := by
    have l := (Nat.le_div_iff_mul_le p).mpr a
    have r := (Nat.div_lt_iff_lt_mul p).mpr c
    omega
  rcases h with ⟨rfl|rfl|rfl,l,f⟩
  · exact .inl (clos 26 (by omega) (by omega))
  · exact .inr (.inl (clos 40 (by omega) (by omega)))
  exact .inr (.inr (clos 60 (by omega) (by omega)))

theorem Near.bits (h : Near b u e x) (small : e≤2^b) :
    x<2^(b+6) ∧ bit b x=0 ∧ bit (b+3) x=1 := by
  have p := Nat.two_pow_pos b
  have s := h.band small
  rw [Nat.pow_add,Nat.mul_comm,← Nat.div_lt_iff_lt_mul p,bit,bit,
    Nat.pow_add,← Nat.div_div_eq_div_mul]
  omega

theorem Near.next (h : Near b u e x) (small : e≤2^b) (odd : x%2≠0) :
    ∃ v, Near b v (3*e/2) (step (b+6+1) x) := by
  have a := (h.bits small).1
  let L := 2^(b+6)
  have w : L=64*2^b := by unfold L; rw [Nat.pow_add,Nat.mul_comm]
  have s : T x<2*L := by unfold T L;split <;> omega
  have r : 2*(T x+1)=3*(x+1) := by unfold T; split <;> omega
  change ∃ v, Near b v (3*e/2) (T x%L)
  rcases h with ⟨rfl|rfl|rfl,l,f⟩
  · rw [Nat.mod_eq_of_lt (by omega : T x<L)]
    exact ⟨12,.inr (.inl rfl),by omega,by omega⟩
  · rw [Nat.mod_eq_of_lt (by omega : T x<L)]
    exact ⟨18,.inr (.inr rfl),by omega,by omega⟩
  rw [Nat.mod_eq_sub_mod (by omega : L≤T x), Nat.mod_eq_of_lt (by omega)]
  exact ⟨8,.inl rfl,by omega,by omega⟩

theorem odd_move (l : n≤b) (d : 2^(n+1)∣x+1) :
    x%2≠0 ∧ 2^n∣step (b+6+1) x+1 := by
  have v : 2∣x+1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1≤n+1)) d
  have odd : x%2≠0 := by omega
  have h : 2*(T x+1)=3*(x+1) := by unfold T;split <;>omega
  have c : 2*2^n∣2*(T x+1) := by
    rw [← Nat.pow_succ', h]
    exact Nat.dvd_mul_left_of_dvd d _
  have m : 2^n∣T x+1 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) c
  refine ⟨odd,?_⟩
  have g := Nat.pow_dvd_pow 2 (by omega : n≤b+6)
  change 2^n∣T x%2^(b+6)+1
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_mod_of_dvd _ g,← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd m

theorem small_error (lim : 3^n*e≤2^n*2^b) : e≤2^b :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) n)) lim)
    (Nat.two_pow_pos n)

theorem shrink (lim : 3^(n+1)*e≤2^(n+1)*2^b) : 3^n*(3*e/2)≤2^n*2^b := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  rw [Nat.pow_succ 3,Nat.pow_succ' (m:=2),Nat.mul_assoc,Nat.mul_assoc] at lim
  rw [Nat.mul_left_comm 2]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : 2*(3*e/2) ≤ 3*e)) lim

theorem six_run (a : Near b u e x) (l : n≤b) (d : 2^n∣x+1) (lim : 3^n*e≤2^n*2^b) :
    ∀ i≤n, let y := orbit (step (b+6+1)) i x
           y<2^(b+6) ∧ bit b y=0 ∧ bit (b+3) y=1 := by
  induction n generalizing e u x with
  | zero =>
    intro i h
    rw [show i=0 by omega]
    exact a.bits (by simpa using lim)
  | succ n ih =>
    have small := small_error lim
    obtain ⟨o,v⟩ := odd_move (b:=b) (by omega) d
    obtain ⟨j,f⟩ := a.next small o
    rintro (_|i) h
    · exact a.bits small
    exact ih f (by omega) v (shrink lim) _ (by omega)

end Collatz.Gap
