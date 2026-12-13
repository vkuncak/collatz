import Collatz.StripOne
import Collatz.Adjacent

/-!
# Chapter overview

Keep $9n-1$ as the starting coordinate (`Nine.point`). After
any number of shortcut steps, write down the endpoint and the
balance, the number of odd inputs minus the number of even
inputs (`Record.excess`). Two paths **match** (`Optimum.Matches`)
when both entries agree. They need not arrive at a record.

Among paths from positive indices, choose the one taking the
fewest steps. Break ties by the smaller starting index
(`Optimum.Best`). A shorter path starting higher can win this
comparison. This differs from minimizing the source at a
prescribed record in Chapter 8.

A **prefix** is an initial stretch of a path. If a prefix could
be beaten, the winning rival could follow exactly the same
remaining steps and beat the whole path. This gives tests at
every earlier time. We ask how long an optimal path can pass
them, and which extra assumptions let us turn this into a
finite search (`Optimum.Pass`).
-/

/-!
## Two ways to compare histories

Here are two paths to the same endpoint.

$$
\begin{aligned}
35&\to53\to80\to40\to20,\\
26&\to13\to20.
\end{aligned}
$$

Both have balance zero. One uses two odd inputs and two even ones.
The other uses one of each. Thus index 3 matches index 4 in two
steps instead of four (`Optimum.Matches`). This rules out optimality
of the longer path (`Optimum.Best`).

The comparison allows a faster rival even from a larger index.
For instance, continue from 8 for eleven steps and from 17 for nine.
Both finish at 1 with balance $-3$ (`Optimum.comparison_examples`).
The path from 8 first reached 1 after just three steps. The extra
turns around $1\to2\to1$ leave balance unchanged. This example
explains the definition and says nothing about such a rival on a
path avoiding 1.

Every prefix of an optimal path is optimal (`Optimum.Best.prefix`). Otherwise
append the unchanged suffix to the better rival. The two suffixes start at the
same value and the balances add, so the new path beats the original one.
-/

namespace Collatz.Optimum

open Record

/-- Reach the same physical value with the same excess. -/
def Matches (n t m u : Nat) : Prop :=
  walk u (Nine.point m) = walk t (Nine.point n) ∧
  excess u (Nine.point m) = excess t (Nine.point n)

instance (n t m u : Nat) : Decidable (Matches n t m u) := by
  unfold Matches
  infer_instance

/-- At equal balance minimizing time is equivalent to minimizing the odd count. -/
def Best (n t : Nat) : Prop :=
  0 < n ∧ ∀ m u, 0 < m → Matches n t m u →
    t ≤ u ∧ (t = u → n ≤ m)

/-- Two matches at unequal times. The larger rival in the second pair
uses the fact that a path may continue after a visit to 1. -/
theorem comparison_examples :
    Matches 4 4 3 2 ∧ ¬ Best 4 4 ∧ Matches 1 11 2 9 ∧ ¬ Best 1 11 := by
  have a : Matches 4 4 3 2 := by decide
  have b : Matches 1 11 2 9 := by decide
  refine ⟨a, fun h => ?_, b, fun h => ?_⟩
  · exact (by decide : ¬ 4 ≤ 2) (h.2 3 2 (by decide) a).1
  · exact (by decide : ¬ 11 ≤ 9) (h.2 2 9 (by decide) b).1

theorem Matches.time_iff {n t m u : Nat} (p : Matches n t m u) :
    t ≤ u ↔ oddCount t (Nine.point n) ≤ oddCount u (Nine.point m) := by
  have eq := p.2
  unfold excess at eq
  omega

/-- Append the entire suffix, even if either prefix has overshot its final balance. -/
theorem Matches.extend {n t m u : Nat} (p : Matches n t m u) (d : Nat) :
    Matches n (t+d) m (u+d) := by
  obtain ⟨eq,bal⟩ := p
  constructor
  · unfold walk at eq ⊢
    rw [orbit_add, orbit_add T t,eq]
  · rw [excess_add,excess_add t,eq,bal]

theorem Best.prefix {n t i : Nat} (b : Best n t) (le : i ≤ t) : Best n i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨b.1,fun m u pos a => ?_⟩
  obtain ⟨l,e⟩ := b.2 m (u+d) pos (a.extend d)
  exact ⟨by omega, fun h => e (by omega)⟩

private theorem leastNat (p : Nat → Prop) {a : Nat} (pa : p a) :
    ∃ b, p b ∧ ∀ c, p c → b ≤ c := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases smaller : ∃ b, b < a ∧ p b
    · obtain ⟨b,h,e⟩ := smaller
      exact ih b h e
    · exact ⟨a,pa,fun c hc => Nat.le_of_not_lt fun lt => smaller ⟨c,lt,hc⟩⟩

theorem winner {n : Nat} (hn : 0 < n) (t : Nat) :
    ∃ m u, Matches n t m u ∧ u ≤ t ∧ Best m u := by
  have init : ∃ m, 0 < m ∧ Matches n t m t := ⟨n,hn,rfl,rfl⟩
  obtain ⟨u,⟨a,ha,h⟩,minT⟩ := leastNat
    (fun u => ∃ m, 0 < m ∧ Matches n t m u) init
  obtain ⟨m,⟨hm,p⟩,minN⟩ := leastNat (fun m => 0 < m ∧ Matches n t m u)
    (a := a) ⟨ha,h⟩
  refine ⟨m,u,p,minT t init,hm,fun j v hj e => ?_⟩
  have q : Matches n t j v := ⟨e.1.trans p.1,e.2.trans p.2⟩
  exact ⟨minT v ⟨j,hj,q⟩,fun eq => minN j ⟨hj,eq.symm ▸ q⟩⟩

/-- An intentionally elementary bound on the source for a bounded search. -/
private theorem back_bound (x t : Nat) : x ≤ 2^t * walk t x := by
  induction t generalizing x with
  | zero => simp [walk,orbit]
  | succ t ih =>
    have h : x ≤ 2*T x := by unfold T; split <;> omega
    rw [Nat.pow_succ',Nat.mul_assoc,show walk (t+1) x = walk t (T x) from rfl]
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (ih (T x)))

theorem finite_iff (n t : Nat) : Best n t ↔
    0 < n ∧ ∀ m < 2^t * walk t (Nine.point n) + 1, ∀ u < t+1,
    0 < m → Matches n t m u → t ≤ u ∧ (t = u → n ≤ m) := by
  constructor
  · exact fun h => ⟨h.1, fun m _ u _ => h.2 m u⟩
  · rintro ⟨pos,h⟩
    refine ⟨pos,fun m u hm a => ?_⟩
    by_cases le : u ≤ t
    · have b := back_bound (Nine.point m) u
      rw [a.1] at b
      have e := Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))
      have := Nine.point_eq hm
      exact h m (by omega) u (by omega) hm a
    · omega

instance (n t : Nat) : Decidable (Best n t) := by
  refine @decidable_of_iff _ _ (finite_iff n t).symm ?_
  refine @instDecidableAnd _ _ inferInstance ?_
  refine @Nat.decidableBallLT _ _ (fun m _ => ?_)
  refine @Nat.decidableBallLT _ _ (fun u _ => ?_)
  infer_instance

theorem Matches.failure {n t m u : Nat} (p : Matches n t m u)
    (bad : ¬ Reaches T (Nine.point n) 1) : ¬ Reaches T (Nine.point m) 1 := by
  exact fun h => bad (reaches_one_of_merger p.1.symm h)

end Collatz.Optimum
