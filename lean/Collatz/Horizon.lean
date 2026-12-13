import Collatz.Optimum
import Collatz.Inflation
import Collatz.Gain
import Collatz.PrefixMerge

/-!
# A finite horizon for equal-balance comparisons

For a positive section index $n$, passing the test (`Optimum.Pass`)
means reaching 1 by the deadline or losing optimality at the deadline.
Set the deadline to $2^{22}(\lfloor\log_2 n\rfloor+1)$. The finite
prefix checked in Chapter 4 supplies the constant.

**Open question** Does every positive index pass this test?

**Proved implication.** If the answer is yes, Collatz follows
(`Optimum.criterion22`). At the specified horizon a shorter match
is allowed to start higher.
The argument selects a shortest path to a distant record of a hypothetical
failure. Its own starting height controls its required horizon.
-/

namespace Collatz.Optimum
open Record

private theorem odds_le (t x : Nat) : oddCount t x ≤ t := by
  induction t generalizing x with
  | zero => simp [oddCount]
  | succ t ih =>
    rw [oddCount]
    have := ih (T x)
    omega

/-- Logarithmic cost of changing sources. No simplicity hypothesis. -/
theorem Matches.bits {N n m t u : Nat} (p : Matches n t m u) (pos : 0 < N)
    (big : ∀ i, N ≤ walk i (Nine.point n)) (le : u ≤ t) (hm : 0 < m) :
    m.log2 + 1 ≤ u/N + 1 + ((Nine.point n).log2 + 1) := by
  let a := oddCount u (Nine.point m)
  let k := u/N + 1
  have ak : a ≤ N*k := by
    apply Nat.le_trans (odds_le _ _)
    have := Nat.div_add_mod u N
    have := Nat.mod_lt u pos
    unfold k
    rw [Nat.mul_succ]
    omega
  have one := gain pos big p.1 p.2 le
  have two := Nat.mul_le_mul_right (Nine.point n) (inflation pos ak)
  have three : Nine.point m ≤ 2^k * Nine.point n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (3*N)^a from Nat.pow_pos (by omega))
    rw [Nat.mul_left_comm,← Nat.mul_assoc]
    exact Nat.le_trans one two
  have small : m ≤ Nine.point m := by have := Nine.point_eq hm; omega
  have b := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := Nine.point n))
    (Nat.pow_pos (a := 2) (n := k) (by decide))
  apply Nat.succ_le_of_lt
  apply (Nat.log2_lt (by omega : m ≠ 0)).mpr
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.le_trans small three) b

/-- For a failure, find arbitrarily long winning paths. The initial
source may change. Every prefix wins, including a prescribed time per bit. -/
theorem distant {N n : Nat} (pos : 0 < N) (hn : 0 < n)
    (bad : ¬ Reaches T (Nine.point n) 1) (big : ∀ i, N ≤ walk i (Nine.point n))
    (B : Nat) :
    ∃ m u, B ≤ u ∧ (N-1)*(m.log2+1) ≤ u ∧ Best m u ∧
      ¬ Reaches T (Nine.point m) 1 := by
  let c := 1 + ((Nine.point n).log2 + 1)
  let k := B + N*((N-1)*c)
  have live : 0 < orbit step k n := Nat.pos_of_ne_zero fun eq =>
    bad ((step_reaches_iff n).mp ⟨k,eq⟩)
  let t := clock (Nine.point n) k
  have target : excess t (Nine.point n) = k := (positive_clock hn live).1
  obtain ⟨m,u,p,le,best⟩ := winner hn t
  have ku : k ≤ u := by
    have ev := p.2.trans target
    have := odds_le u (Nine.point m)
    unfold excess at ev
    omega
  have large : (N-1)*c ≤ u/N :=
    (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; unfold k at ku; omega)
  have bound : m.log2+1 ≤ u/N+c := by
    have := p.bits pos big le best.1
    unfold c
    omega
  refine ⟨m,u,by unfold k at ku; omega,?_,best,p.failure bad⟩
  calc
    _ ≤ (N-1)*(u/N+c) := Nat.mul_le_mul_left _ bound
    _ = (N-1)*(u/N)+(N-1)*c := Nat.mul_add _ _ _
    _ ≤ (N-1)*(u/N)+u/N := Nat.add_le_add_left large _
    _ = N*(u/N) := by rw [← Nat.succ_mul, show (N-1).succ = N by omega]
    _ ≤ u := Nat.mul_div_le _ _

/-- A finite local test. Earlier arrival at one is accepted. -/
def Pass (n t : Nat) : Prop :=
  (∃ i < t+1, walk i (Nine.point n) = 1) ∨ ¬ Best n t

instance (n t : Nat) : Decidable (Pass n t) := by
  unfold Pass
  infer_instance

/-- Any proved lower floor for hypothetical failures yields a linear
number of steps in the bit length of the tested index. -/
theorem criterion {N : Nat} (pos : 0 < N)
    (small : ∀ x, 0 < x → x < N → Reaches T x 1)
    (all : ∀ n, 0 < n → Pass n ((N-1)*(n.log2+1))) : CollatzConjecture := by
  apply step_conjecture_iff.mp
  intro n
  by_cases hn : 0 < n
  · apply (step_reaches_iff n).mpr
    apply Classical.byContradiction
    intro bad
    have big (i : Nat) : N ≤ walk i (Nine.point n) :=
      Nat.le_of_not_lt fun lt =>
        bad (Reaches.trans ⟨i,rfl⟩ (small _ (walk_pos (Nine.point_pos n) i) lt))
    obtain ⟨m,u,_,le,b,f⟩ := distant pos hn bad big 0
    rcases all m b.1 with ⟨i,_,eq⟩ | defeat
    · exact f ⟨i,eq⟩
    · exact defeat (b.prefix le)
  · exact ⟨0,show n = 0 by omega⟩

/-- The only numerical input is the previously checked interval. -/
theorem criterion22
    (all : ∀ n, 0 < n → Pass n (2^22*(n.log2+1))) : CollatzConjecture :=
  criterion (N := 2^22+1) (Nat.succ_pos _)
    (fun x hx h => Prefix.reaches22 x hx (Nat.le_of_lt_succ h)) all

end Collatz.Optimum
