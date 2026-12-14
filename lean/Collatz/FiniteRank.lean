import Collatz.TupleBound
import Collatz.ThinReturn
import Collatz.ExcursionReturn

/-!
# A fixed tuple on just the selected trajectories

Choose one starting mark and evaluate a fixed tuple of natural numbers at
successive jumps. Require descent while the entire initial sequence of visits
remains marked (`Thin.Along`). The tuple bound gives a deadline in jumps. To
convert to shortcut steps, sum their actual costs (`Thin.cost`) and add 100
steps to finish from the verified base.

This allowance (`Thin.allowance`) is a bound on time to 1 whenever the chosen
path satisfies the descent condition (`Thin.rank_bound`). There is no
requirement to prove it for unrelated starts.
-/

namespace Collatz.Thin

open Gap TupleBound Excursion

/-- The value after $i$ applications of the marked jump from $x$. -/
def atJump (x i : Nat) := iterate jump x i

/-- Add the shortcut search allowances of the first $i$ marked jumps. -/
def cost (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cost x i + (1 + budget (T (atJump x i)))

theorem cost_mono (x : Nat) {i j : Nat} (h : i ≤ j) : cost x i ≤ cost x j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step le ih => rw [cost]; omega

theorem arrive (x i : Nat) (pre : ∀ j, j < i → Exceptional (atJump x j)) :
    ∃ t ≤ cost x i, walk t x = atJump x i := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ i ih =>
    obtain ⟨t,le,e⟩ := ih (fun j l => pre j (by omega))
    obtain ⟨s,_,ls,eq,_⟩ := jump_spec (pre i (by omega))
    refine ⟨t+s,Nat.add_le_add le ls,?_⟩
    rw [show walk (t+s) x = walk s (walk t x) from orbit_add T _ _ _, e]
    exact eq

/-- For as long as all successive values remain marked, each jump strictly lowers
the tuple in lexicographic order. -/
def Along {k : Nat} (label : Nat → Tuple k) (x : Nat) : Prop :=
  ∀ i, (∀ j, j ≤ i+1 → Exceptional (atJump x j)) →
    Lex (label (atJump x (i+1))) (label (atJump x i))

/-- A time allowance for the ranked jumps plus 100 steps to finish once the base is reached. -/
def allowance {k : Nat} (label : Nat → Tuple k) (x : Nat) : Nat :=
  cost x (TupleBound.deadline jump label x) + 100

/-- A finite base case shared with the convergence test on the fall clock. -/
theorem small_finishes : ∀ x < 33, 0 < x → ∃ i < 101, walk i x = 1 := by
  decide +kernel

theorem done_of_exit {x d : Nat} (start : Exceptional x)
    (stop : ∃ j, j ≤ d ∧ ¬ Exceptional (atJump x j)) : Done x (cost x d + 100) := by
  obtain ⟨j,⟨bound,done⟩,prior⟩ := least_time stop
  have pre (s : Nat) (lt : s < j) : Exceptional (atJump x s) :=
    Classical.byContradiction (fun h => prior s lt ⟨by omega,h⟩)
  have small : atJump x j ≤ 32 := by
    cases j with
    | zero => exact False.elim (done start)
    | succ j =>
      obtain ⟨_,_,_,_,h,_⟩ := jump_spec (pre j (by omega))
      exact h.resolve_right done
  obtain ⟨t,lt,e⟩ := arrive x j pre
  have pos : 0 < x := Nat.lt_trans (by decide) start.1
  have p : 0 < atJump x j := e ▸ walk_pos pos t
  obtain ⟨s,ls,last⟩ := small_finishes _ (by omega) p
  refine ⟨t+s,Nat.add_le_add (Nat.le_trans lt (cost_mono x bound)) (by omega),?_⟩
  rw [show walk (t+s) x = walk s (walk t x) from orbit_add T _ _ _, e,last]

theorem rank_bound {k x : Nat} {label : Nat → Tuple k} (start : Exceptional x)
    (drop : Along label x) : Done x (allowance label x) := by
  obtain ⟨i,_,le,bad⟩ := failure_before k (fun j => label (atJump x j)) 0
  have stop : ∃ j, j ≤ i+1 ∧ ¬ Exceptional (atJump x j) := by
    apply Classical.byContradiction
    intro no
    exact bad (drop i (fun j lj => Classical.byContradiction (fun h => no ⟨j,lj,h⟩)))
  exact done_of_exit start (by
    obtain ⟨j,b,h⟩ := stop
    exact ⟨j,Nat.le_trans b le,h⟩)

/-- The only additional global hypothesis is absence of a nontrivial cycle. -/
theorem from_selected {G L : Nat → Nat} {k : Nat} (label : Nat → Tuple k)
    (nc : Capped.NoCycles) (drop : ∀ y, Chosen G L y → Along label y) :
    ∀ x, 0 < x → Done x (global G L (allowance label) x) :=
  global_bound nc (fun y hy => rank_bound (marked hy) (drop y hy))

end Collatz.Thin
