import Collatz.FiniteRank

/-!
# How often must a fixed tuple fail to decrease?

Count a **miss** whenever the next tuple does not strictly decrease, including
equality (`TupleBound.misses`). Each finite block determined by the tuple
bound forces at least one miss (`TupleBound.forced`). If at most $r$ misses
can occur while the path stays marked (`Thin.Within`), then it must leave the
marks by the end of $r+1$ such blocks.

The converted deadline (`Thin.reset_bound`) uses the actual shortcut cost of
the blocks and 100 further steps for the base. The bound $r$ is an assumption
on the chosen label and start.
-/

namespace Collatz.TupleBound

instance decLex {k : Nat} (x y : Tuple k) : Decidable (Lex x y) := by
  induction k with
  | zero => unfold Lex; infer_instance
  | succ k ih =>
    rw [Lex]
    have dec := ih x.2 y.2
    infer_instance

/-- Count the transitions on which a tuple fails to become strictly smaller.
Equality counts as a miss. -/
def misses {k : Nat} (a : Nat → Tuple k) : Nat → Nat
  | 0 => 0
  | i+1 => misses a i + if Lex (a (i+1)) (a i) then 0 else 1

theorem misses_mono {k : Nat} (a : Nat → Tuple k) {i j : Nat} (h : i ≤ j) :
    misses a i ≤ misses a j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [misses]; omega

theorem forced {k : Nat} (a : Nat → Tuple k) (r : Nat) :
    r ≤ misses a (iterate (stop k a) 0 r) := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [iterate]
    obtain ⟨i,lo,hi,bad⟩ := failure_before k a (iterate (stop k a) 0 r)
    have b := misses_mono a lo
    have c := misses_mono a (Nat.succ_le_of_lt hi)
    rw [misses,ite_eq_right bad] at c
    omega

end Collatz.TupleBound

namespace Collatz.Thin

open Gap TupleBound Excursion

/-- Number of jumps needed to force at least r missed decreases
unless we have reached the base. -/
def blocksUntil {k : Nat} (label : Nat → Tuple k) (x r : Nat) : Nat :=
  iterate (stop k (fun i => label (atJump x i))) 0 r

/-- Every marked prefix from $x$ has at most $r$ failures of strict decrease. -/
def Within {k : Nat} (label : Nat → Tuple k) (x r : Nat) : Prop :=
  ∀ t, (∀ j, j ≤ t → Exceptional (atJump x j)) →
    misses (fun i => label (atJump x i)) t ≤ r

theorem reset_bound {k x r : Nat} {label : Nat → Tuple k} (start : Exceptional x)
    (within : Within label x r) :
    Done x (cost x (blocksUntil label x (r+1)) + 100) := by
  apply done_of_exit start
  apply Classical.byContradiction
  intro bad
  have bound := within (blocksUntil label x (r+1))
    (fun j le => Classical.byContradiction (fun h => bad ⟨j,le,h⟩))
  exact Nat.not_succ_le_self r (Nat.le_trans (forced _ (r+1)) bound)

theorem from_resets {G L : Nat → Nat} {k : Nat} (label : Nat → Tuple k)
    (r : Nat → Nat) (nc : Capped.NoCycles)
    (bound : ∀ y, Chosen G L y → Within label y (r y)) :
    ∀ x, 0 < x → Done x
      (global G L (fun y => cost y (blocksUntil label y (r y+1)) + 100) x) :=
  global_bound nc (fun y hy => reset_bound (marked hy) (bound y hy))

end Collatz.Thin
