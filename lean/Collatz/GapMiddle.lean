import Collatz.GapSix
import Collatz.GapSolid
import Collatz.Adjacent

/-!
# Exact paths attaining the fastest possible growth

Choose $y+1$ to be the first multiple of $2^n$
strictly above $8K/19$ (`Gap.initial`). Its error
is at most $19\cdot2^n$. It fits the budget when
$19\cdot3^n\le2^b$.

Now lift the unsigned path as in
[Chapter 53](Chapter53.html). This chooses higher
bits of a positive **exact** start $x$ so that
its low digits copy the path, including every wrap.
The $n$ odd inputs give, for all $0\le i\le n$,
$$
             T^i(x)+1=(3/2)^i(x+1).
$$
Thus the general [growth bound](Chapter01.html)
is attained while bits $b$ and $b+6$ stay clear
and bit $b+3$ stays set (`Gap.six`).
-/

namespace Collatz.Gap

open Digit Wrap

theorem initial (b n : Nat) :
    ∃ y, 2^n∣y+1 ∧ Near b 8 (19*2^n) y := by
  let t := 8*(64*2^b)
  let m := 19*2^n
  let k := t/m+1
  have h : t≤m*k ∧ m*k≤t+m := by
    have e := Nat.mod_add_div t m
    have v := Nat.mod_lt t (show 0<m from Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    unfold k
    rw [Nat.mul_succ]
    omega
  have v := Nat.mul_pos (Nat.two_pow_pos n) (show 0<k from Nat.succ_pos _)
  have s : 2^n*k-1+1=2^n*k := by omega
  refine ⟨2^n*k-1,⟨k,s⟩,.inl rfl,?_⟩
  rw [s,← Nat.mul_assoc 19 (2^n) k]
  exact h

theorem six {b n : Nat} (size : 19*3^n≤2^b) :
    ∃ x>0, ZeroRun b n x ∧ ZeroRun (b+6) n x ∧
      (∀ i≤n, bit (b+3) (walk i x)=1) ∧
      (∀ i≤n, 2^i*(walk i x+1)=3^i*(x+1)) := by
  have nb : n≤b := by
    have d := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) n)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<19)) size)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp d
  have lim : 3^n*(19*2^n) ≤ 2^n*2^b := by
    rw [Nat.mul_comm 19,Nat.mul_left_comm,Nat.mul_comm _ 19]
    exact Nat.mul_le_mul_left _ size
  obtain ⟨y,q,p⟩ := initial b n
  have run := six_run (b:=b) p (by omega) q lim
  have l : y<2^(b+6) := (run 0 (by omega)).1
  let x := seed (b+6) y n + 2^(b+6+1+n)*1
  have v : shadow (b+6+1) n y x := realize (Nat.lt_of_lt_of_le l
    (Nat.pow_le_pow_right (by decide) (by omega))) n 1
  refine ⟨x,Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)),
    ?_,quiet l v,?_,?_⟩
  · intro i u
    rw [← bit_mod (a:=b+6+1) (by omega),v i u]
    exact (run i u).2.1
  · intro i u
    rw [← bit_mod (a:=b+6+1) (by omega),v i u]
    exact (run i u).2.2
  intro i u
  have dv : 2^i∣x+1 := by
    have c : x%2^(b+6+1)=y := v 0 (by omega)
    have a := Nat.pow_dvd_pow 2 (show i≤b+6+1 by omega)
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,← Nat.mod_mod_of_dvd x a,c,← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow _ u) q)
  obtain ⟨k,h⟩ := dv
  rw [odd_run_shift h,h,Nat.mul_left_comm]

end Collatz.Gap
