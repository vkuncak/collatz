import Collatz.ExcursionGain

/-!
# Chapter overview

One way to prove convergence would be to label each positive
integer by a quantity that strictly decreases on the way to 1
and cannot decrease for ever. Such a label is a **rank**.
The value of the integer itself fails this test at every odd
input above 1. Instead we can mark troublesome states and
ask for a decrease only between successive marks.

We first mark states with too many odd inputs in every short
initial stretch (`Excursion.Exceptional`). We can bound the
time away from these states and compute a jump to the next
one or to the already checked range (`Excursion.jump`).
Later we change the test. A state above 32 is **hard**
(`FloorRank.Hard`) if a specified number of steps fails to
show a value below the start.

A list of natural numbers (`TupleBound.Tuple`) gives a more
flexible rank. Compare the first position that differs
(`TupleBound.Lex`). A decrease there permits later entries to
increase. What matters is how these labels can be computed
from the current state. A bound on the time between marks
still leaves us the task of proving a decrease at the marks.
-/

/-!
# Time spent before reaching the verified base

## Ranking only the difficult steps

A **mark** is an integer $x>32$ for which **every** nonempty prefix
of length $j\le\lfloor\log_2 x\rfloor$ has more than $3j/5$ odd
inputs. Lean calls this predicate `Exceptional`. We have switched from
the earlier test for a first decrease to an ordered test on parities.

For example the inputs starting at 47 are odd, odd, odd, odd, even.
All five prefixes pass. By contrast, a single even first step already
rules out a mark. The theorem `time_bound` says that a segment of $t$
steps above 32 with $v$ marks satisfies
$t\le\lfloor\log_2(x^{32})\rfloor+33v$. Thus the long segments must
spend time at marks.

An exceptional start has more than 3/5 odd inputs in every prefix
through its floor binary logarithm. We count visits with multiplicity.
-/

namespace Collatz.Excursion

/-- Mark $x>32$ when more than three fifths of the inputs are odd in every
nonempty prefix through $\lfloor\log_2 x\rfloor$. -/
def Exceptional (x : Nat) : Prop :=
  32 < x ∧ ¬ ∃ j < x.log2+1, 0 < j ∧ 5 * oddCount j x ≤ 3 * j

instance (x : Nat) : Decidable (Exceptional x) := by
  unfold Exceptional
  infer_instance

/-- Count marked inputs among the next $t$ steps, including the start and
excluding the final output. -/
def visits : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => (if Exceptional x then 1 else 0) + visits t (T x)

/-- The integer $\lfloor 32\log_2 x\rfloor$ for positive $x$. It bounds a stretch
without marks above the base. -/
def budget (x : Nat) : Nat := (x^32).log2

theorem visits_add (s t x : Nat) :
    visits (s+t) x = visits s x + visits t (walk s x) := by
  induction s generalizing x with
  | zero => simp [visits,walk,orbit]
  | succ s ih =>
    rw [Nat.succ_add,visits,visits,ih,Nat.add_assoc]
    rfl

private theorem log_cost {x y t : Nat} (hx : 0 < x) (hy : 0 < y)
    (h : 2^t * y^32 ≤ x^32) : t + budget y ≤ budget x := by
  apply (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos hx))).mpr
  rw [Nat.pow_add]
  have b : 2^budget y ≤ y^32 :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos hy))).mp (Nat.le_refl _)
  exact Nat.le_trans (Nat.mul_le_mul_left _ b) h

private theorem one_cost {x : Nat} (hx : 0 < x) :
    budget (T x) ≤ 32 + budget x := by
  have h : T x ≤ 2*x := by unfold T; split <;> omega
  have step := Nat.pow_le_pow_left h 32
  rw [Nat.mul_pow] at step
  have high : x^32 < 2^(budget x+1) :=
    (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos hx))).mp (Nat.lt_succ_self _)
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (T_pos hx)))).mpr
  rw [Nat.succ_eq_add_one,Nat.add_assoc,Nat.pow_add]
  exact Nat.lt_of_le_of_lt step (Nat.mul_lt_mul_of_pos_left high (Nat.pow_pos (by decide)))

/-- Every prefix up to the first visit to [1,32] costs at most
one initial budget plus 33 times its number of exceptional inputs. -/
theorem time_bound {x t : Nat} (hx : 0 < x) (above : ∀ i, i < t → 32 < walk i x) :
    t ≤ budget x + 33 * visits t x := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    cases t with
    | zero => omega
    | succ s =>
      have big : 32 < x := above 0 (Nat.succ_pos _)
      by_cases ex : Exceptional x
      · have cost := one_cost hx
        have tail := ih s (Nat.lt_succ_self s) (T_pos hx)
          (fun i hi => above (i+1) (Nat.succ_lt_succ hi))
        rw [visits,ite_eq_left ex]
        omega
      obtain ⟨j,le,pos,few⟩ := Classical.byContradiction fun h => ex ⟨big,h⟩
      by_cases fit : j ≤ s+1
      · have b := log_cost hx (walk_pos hx j)
          (contract (fun i hi => above i (Nat.lt_of_lt_of_le hi fit)) few)
        have tail := ih (s+1-j) (by omega) (walk_pos hx j) (fun i hi => by
          rw [show walk i (walk j x) = walk (j+i) x from (orbit_add T j i x).symm]
          exact above _ (by omega))
        have v := visits_add j (s+1-j) x
        rw [Nat.add_sub_of_le fit] at v
        omega
      · have b : x.log2 ≤ budget x :=
          (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos hx))).mpr
            (Nat.le_trans ((Nat.le_log2 (Nat.ne_of_gt hx)).mp (Nat.le_refl _))
              (Nat.le_self_pow (by decide : 32 ≠ 0) x))
        omega

theorem visits_zero {x t : Nat} (h : ∀ i, i < t → ¬ Exceptional (walk i x)) :
    visits t x = 0 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have ne : ¬ Exceptional x := h 0 (Nat.succ_pos _)
    rw [visits,ite_eq_right ne,ih (x := T x) (fun i hi => h (i+1) (Nat.succ_lt_succ hi)),Nat.zero_add]

/-- A bounded search from every positive start, even if Collatz fails. -/
theorem deadline {x : Nat} (hx : 0 < x) :
    ∃ t ≤ budget x, walk t x ≤ 32 ∨ Exceptional (walk t x) := by
  apply Classical.byContradiction
  intro bad
  have above : ∀ i, i < budget x+1 → 32 < walk i x :=
    fun i hi => Nat.lt_of_not_le (fun le => bad ⟨i,by omega,Or.inl le⟩)
  have none : ∀ i, i < budget x+1 → ¬ Exceptional (walk i x) :=
    fun i hi ex => bad ⟨i,by omega,Or.inr ex⟩
  have h := time_bound hx above
  rw [visits_zero none] at h
  omega

end Collatz.Excursion
