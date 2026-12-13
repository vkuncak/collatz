import Collatz.Branches
import Collatz.Compression

/-!
# Lifting branches of the landing map

Knowing the first $t$ parity choices determines an affine formula.
Adding $2^t m$ to the input preserves each of these choices. A halving
divides the difference by two, and an odd step also triples it. After
$t$ steps with $h$ odd inputs the difference is $3^h m$.

To keep the same remainders modulo 27 as well, start with a difference
of $27\cdot2^t m$. For our example this yields
$F(1+64m)=6+243m$ for every natural $m$. Check the exponent 5 by
counting the odd inputs in the row for 47. The nonterminal hypothesis
of `landing_branch` matters because equality to 1 is a separate test.

A first return to the section persists on a whole arithmetic progression.
The extra factor of 27 preserves section membership at every intermediate
time. Increasing the initial value also prevents an earlier stop at 1.
-/

namespace Collatz

/-- A displacement by a multiple of 2^n preserves the first n parities.
Each odd step contributes a factor of 3 to the final displacement. -/
theorem walk_lift (n x m : Nat) :
    walk n (x + 2^n * m) = walk n x + 3^(oddCount n x) * m ∧
    oddCount n (x + 2^n * m) = oddCount n x := by
  induction n generalizing x m with
  | zero => simp [walk, orbit, oddCount]
  | succ n ih =>
    have eq : 2^(n+1) * m = 2 * (2^n * m) := by rw [Nat.pow_succ]; ac_rfl
    have par : (x + 2^(n+1) * m) % 2 = x % 2 := by rw [eq]; omega
    simp only [walk, orbit, oddCount, par]
    by_cases he : x % 2 = 0
    · have step : T (x + 2^(n+1) * m) = T x + 2^n * m := by
        unfold T
        rw [par, ite_eq_left he, ite_eq_left he, eq]
        omega
      rw [step, he, Nat.zero_add, Nat.zero_add]
      exact ih (T x) m
    · have step : T (x + 2^(n+1) * m) = T x + 2^n * (3 * m) := by
        unfold T
        rw [par, ite_eq_right he, ite_eq_right he, eq, Nat.mul_left_comm (2^n) 3 m]
        omega
      obtain ⟨e, c⟩ := ih (T x) (3 * m)
      have ho : x % 2 = 1 := by omega
      rw [step, c, ho, Nat.add_comm 1, Nat.pow_succ, Nat.mul_assoc]
      exact ⟨e, rfl⟩

/-- Every prefix of the lifted walk stays in the same residue modulo 27. -/
theorem walk_lift_section (x n m t : Nat) (ht : t ≤ n) :
    walk t (x + 2^n * (27 * m)) =
      walk t x + 27 * (3^(oddCount t x) * (2^(n-t) * m)) := by
  have eq : 2^n * (27 * m) = 2^t * (2^(n-t) * (27 * m)) := by
    rw [← Nat.mul_assoc (2^t), ← Nat.pow_add, Nat.add_sub_of_le ht]
  rw [eq, (walk_lift t x _).1]
  ac_rfl

/-- Only the terminal value must be in the section. The start can be any
positive integer. -/
theorem landing_lift {x : Nat} (hx : 0 < x) (hs : InS (landing x)) (m : Nat) :
    let y := x + 2^(gap x) * (27 * m)
    gap y = gap x ∧
    landing y = landing x + 27 * (3^(oddCount (gap x) x) * m) ∧
    oddCount (gap x) y = oddCount (gap x) x := by
  intro y
  have hy : 0 < y := by unfold y; omega
  have last : walk (gap x) y = landing x + 27 * (3^(oddCount (gap x) x) * m) := by
    unfold y
    rw [(walk_lift (gap x) x (27 * m)).1,
      Nat.mul_left_comm _ 27]
    rfl
  have upper : gap y ≤ gap x := by
    apply gap_le hy (gap_spec hx).1
    rw [last]
    unfold InS at hs ⊢
    omega
  have same : gap y = gap x := by
    obtain ⟨pos, _, hit, _⟩ := gap_spec hy
    by_cases lt : gap y < gap x
    · exfalso
      apply (gap_spec hx).2.2.2 (gap y) pos lt
      change Stop (walk (gap y) (x + 2^(gap x) * (27 * m))) at hit
      rw [walk_lift_section x (gap x) m (gap y) upper] at hit
      have hp := walk_pos hx (gap y)
      unfold Stop InS at hit ⊢
      omega
    · omega
  refine ⟨same, ?_, (walk_lift (gap x) x (27 * m)).2⟩
  unfold landing
  rw [same]
  exact last

/-- In section coordinates k, a branch of length g and odd count o sends
an increment of 2^g m in the input coordinate to 3^o m in the output. -/
theorem landing_branch (k m : Nat) (hs : InS (landing (27 * k + 20))) :
    let x := 27 * k + 20
    let y := 27 * (k + 2^(gap x) * m) + 20
    gap y = gap x ∧
    landing y = landing x + 27 * (3^(oddCount (gap x) x) * m) ∧
    oddCount (gap x) y = oddCount (gap x) x := by
  intro x y
  have eq : y = x + 2^(gap x) * (27 * m) := by
    unfold y
    rw [Nat.mul_add, Nat.mul_left_comm 27]
    unfold x
    omega
  rw [eq]
  exact landing_lift (by omega) hs m

/-- Lower a returning point y by a multiple of the branch spacing, staying
in the section. A stop at 1 on the lowered path is impossible since that
path visits the section at time gap y and the orbit of 1 never does. -/
theorem landing_branch_down {x y : Nat} (hx : InS x) (hs : InS (landing y))
    (m : Nat) (he : y = x + 2^(gap y) * (27 * m)) :
    InS (landing x) ∧
    gap y = gap x ∧
    landing y = landing x + 27 * (3^(oddCount (gap x) x) * m) ∧
    oddCount (gap x) y = oddCount (gap x) x := by
  have hp : 0 < x := by unfold InS at hx; omega
  have hy : 0 < y := by omega
  have pos := (gap_spec hy).1
  have hit : InS (walk (gap y) x) := by
    have e := walk_lift_section x (gap y) m (gap y) (Nat.le_refl _)
    rw [← he] at e
    change InS (walk (gap y) y) at hs
    rw [e] at hs
    unfold InS at hs ⊢
    omega
  have ret : InS (landing x) :=
    (gap_spec hp).2.2.1.resolve_left fun h =>
      (none_iff_no_return hx).mp ((next_none_iff hx).mpr h) ⟨_, pos, hit⟩
  have le := gap_le hp pos hit
  have ge : gap y ≤ gap x := by
    apply gap_le hy (gap_spec hp).1
    have e := walk_lift_section x (gap y) m (gap x) le
    rw [← he] at e
    rw [e]
    change InS (walk (gap x) x) at ret
    unfold InS at ret ⊢
    omega
  rw [Nat.le_antisymm ge le] at he
  have lifted := landing_lift hp ret m
  dsimp only at lifted
  rw [← he] at lifted
  exact ⟨ret, lifted⟩

end Collatz
