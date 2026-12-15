import ResidueScan
import Collatz.Basic

/-!
# Certifying the part before one

For a path of length $t$ we charge the inputs at times
$0,\ldots,t-1$. We keep the endpoint out of the sum.
The condition `ResidueBound.Before` means that each
such input exceeds 1. If the checker succeeds, every
prefix before the first 1 fits the budget
(`ResidueBound.paid`).

The starting value 993 passes with 723388 units and
fails with one unit less (`ResidueBound.last_unit`).
This is a statement about the rounded sum. The
[residue conjecture](related-work.html#lit-growth)
concerns the true product over arbitrarily large starts.
-/

namespace Collatz.ResidueBound

def bill : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => ticks x + bill n (T x)

def Before (t x : Nat) := ∀ i < t, 1 < walk i x

theorem pass {t x : Nat} (a : Before (t+1) x) : Before t (T x) :=
  fun i l => a (i+1) (by omega)

theorem paid {x c n : Nat} (p : pays x c n = true) {t : Nat}
    (stay : Before t x) : t ≤ n ∧ bill t x ≤ c := by
  induction n generalizing x c t with
  | zero =>
    simp [pays] at p
    cases t with
    | zero => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
    | succ t =>
      have h : 1 < x := stay 0 (by omega)
      omega
  | succ n ih =>
    cases t with
    | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | succ t =>
      have h : 1 < x := stay 0 (by omega)
      rw [pays,ite_eq_right (by omega)] at p
      rw [bill]
      by_cases even : x%2=0
      · rw [ite_eq_left even] at p
        have q : pays (T x) c n = true := by rwa [T,ite_eq_left even]
        have b := ih q (pass stay)
        rw [ticks,ite_eq_left even]
        omega
      rw [ite_eq_right even] at p
      dsimp only at p
      split at p
      · have q : pays (T x) (c-(1+1048575/x)) n = true := by
          rwa [T,ite_eq_right even]
        have := ih q (pass stay)
        rw [ticks,ite_eq_right even]
        omega
      contradiction

theorem test_out {x n : Nat} (p : test n = true) (pos : 0 < x) (size : x ≤ n) :
    pays x 723388 329 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [test] at p
    split at p
    · by_cases a : x=n+1
      · subst x; assumption
      exact ih p (by omega)
    contradiction

theorem last_unit :
    pays 993 723388 329 = true ∧ pays 993 723387 329 = false := by
  decide +kernel

end Collatz.ResidueBound
