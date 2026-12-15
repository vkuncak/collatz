import CollatzAnalysis.FiniteMargin
import Collatz.CostLevels

/-!
# How many extra rows suffice at an arbitrary cutoff?

The core proof gives a binary period in the cutoff once it reaches
$3^n$. The binary minimum theorem improves the starting threshold
to $2^n$ and identifies the effect of the very first shift. This is
a statement about covering the original table at every date up to
$n$. It allows other heights in the enlarged table.
-/

namespace CollatzAnalysis.Survival

open Collatz Collatz.Multiplier Collatz.FirstRows

variable {n N b : ℕ}

theorem cover_winners (l : 2^n≤N) :
    extraRows N n≤b ↔ CoversWinners N n b :=
  winners_enough above_period l

theorem after_first_shift (N n b : ℕ) :
    extraRows (N+2^n) n≤b ↔ CoversWinners N n b :=
  second_cutoff above_period

theorem cutoff_decreases (N n : ℕ) :
    extraRows (N+2^n) n≤extraRows N n :=
  cost_drops above_period N n

theorem cutoff_period (l : 2^n≤N) : extraRows (N+2^n) n=extraRows N n :=
  cost_period above_period l

theorem any_large_cutoff (l : 2^n≤N) (j : ℕ) :
    extraRows (N+2^n*j) n=extraRows N n :=
  cost_blocks above_period l j

theorem first_block_cost (n N : ℕ) :
    extraRows (N+2^n) n=extraRows (N%2^n+2^n) n := by
  have g := any_large_cutoff (Nat.le_add_left (2^n) (N%2^n)) (N/2^n)
  rwa [Nat.add_right_comm, Nat.mod_add_div] at g

theorem second_block (h : 2^n≤N) :
    b<extraRows N n → OftenOver n b := by
  intro u B
  have := Nat.le_mul_of_pos_left B (Nat.two_pow_pos n)
  exact ⟨N+2^n*B,by omega,by rwa [any_large_cutoff h]⟩

theorem finite_level (n b : ℕ) :
    OftenOver n b ↔ ∃ N, 2^n≤N ∧ N<2^(n+1) ∧ b<extraRows N n := by
  constructor
  · intro h
    obtain ⟨N,a,u⟩ := h (2^n)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [Nat.add_comm (2^n),first_block_cost] at u
    have := Nat.mod_lt v (Nat.two_pow_pos n)
    rw [Nat.pow_succ]
    exact ⟨_,by omega,by omega,u⟩
  rintro ⟨N,l,_,h⟩
  exact second_block l h

theorem zero_shift (h : ∀ t≤n, ∀ x, OwnRow x t → ¬Loss x t) (N : ℕ) :
    extraRows (N+2^n) n=extraRows N n :=
  period_from_start above_period h N

end CollatzAnalysis.Survival
