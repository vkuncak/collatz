import CollatzAnalysis.NeighborExamples

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# The correction in units of the start

For parity weights proportional to nine to the number of rises,
the first and second moments of the scaled correction stay
bounded uniformly in the length. Reading the first letter
gives a triangular pair of exact recurrences.
-/

open Collatz.Coordinated

def room (w : Word) := (Coordinated.correction w:ℝ)/3^ones w

theorem room_empty : room [] = 0 := by simp [room,Coordinated.correction]

theorem room_nonneg (w : Word) : 0 ≤ room w := by unfold room; positivity

theorem room_fall (w : Word) : room (false::w) = 2 * room w + 1 := by
  rw [room,Coordinated.correction,ones_fall,count_rises,room]
  push_cast
  field_simp

theorem room_rise (w : Word) : room (true::w) = (2/3) * room w := by
  rw [room,Coordinated.correction,ones_rise,pow_succ,room]
  push_cast
  field_simp

def first (n : ℕ) := (draw nine n).mean room

def second (n : ℕ) := (draw nine n).mean (fun w => room w ^ 2)

theorem first_step (n : ℕ) : first (n+1) = 1/10 + (4/5) * first n := by
  rw [first,draw_step]
  simp only [room_fall,room_rise]
  rw [Law.add,Law.lmul,Law.const,Law.lmul,first]
  ring

theorem second_step (n : ℕ) :
    second (n+1) = 1/10 + (2/5) * first n + (4/5) * second n := by
  rw [second,draw_step]
  have e (w : Word) : room (false::w)^2 = 1 + 4 * room w + 4 * room w ^ 2 := by
    rw [room_fall]
    ring
  simp only [e,room_rise,mul_pow]
  rw [Law.add,Law.add,Law.const,Law.lmul,Law.lmul,Law.lmul,first,second]
  ring

theorem first_bound (n : ℕ) : first n ≤ 1/2 := by
  induction n with
  | zero => rw [first,draw_zero,room_empty]; norm_num
  | succ n ih => rw [first_step]; linarith

theorem second_bound (n : ℕ) : second n ≤ 3/2 := by
  induction n with
  | zero => rw [second,draw_zero,room_empty]; norm_num
  | succ n ih => rw [second_step]; linarith [first_bound n]

end

end CollatzAnalysis.Pairs
