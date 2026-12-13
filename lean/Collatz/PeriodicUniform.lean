import Collatz.Periodic

/-!
# Uniform descent on the periodic residue graph

Take any nonempty closed walk in the residue graph for horizon $k>0$. Let $q$
be its length and $h$ count only the retained odd multiplications
(`Modification.periodicOdds`). Its multiplier satisfies $3^h<2^q$
(`Modification.periodic_closed_walk`). This bounds the slope. The additive
constants still matter for small inputs.

Give a retained odd step 117 points and any other step $-200$. On every path
successive contracting prefixes lose at least one point per $k$ steps, up to a
bounded final segment. Repeating a closed walk removes the boundary error.
-/

namespace Collatz.Modification

private theorem odds_le (k : Nat) (p : Nat → Nat) (n : Nat) :
    periodicOdds k p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [periodicOdds]
    unfold periodicUp
    split <;> omega

private theorem odds_add (k : Nat) (p : Nat → Nat) (m n : Nat) :
    periodicOdds k p (m+n) =
      periodicOdds k p m + periodicOdds k (fun i => p (m+i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, periodicOdds, ih, periodicOdds, Nat.add_assoc]

private theorem path_shift {k : Nat} {p : Nat → Nat} (hp : periodicPath k p) (m : Nat) :
    periodicPath k (fun i => p (m+i)) :=
  fun i => hp (m+i)

/-- The score of any length-n prefix is at most (117k+1) - n/k.
We clear the denominator and express the bound with natural numbers. -/
theorem periodic_prefix_bound {k : Nat} (hk : 0 < k) {p : Nat → Nat}
    (hp : periodicPath k p) (n : Nat) :
    317*k*periodicOdds k p n + n ≤ 200*k*n + (117*k+1)*k := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases short : n < k
    · have a := Nat.mul_le_mul_left (317*k) (odds_le k p n)
      have b := Nat.mul_le_mul_left (117*k+1) (Nat.le_of_lt short)
      rw [show 317*k*n = 200*k*n + 117*k*n by
        rw [← Nat.add_mul, show 317*k = 200*k + 117*k by omega]] at a
      rw [Nat.add_mul _ _ n, Nat.one_mul] at b
      omega
    · obtain ⟨j,hj,len,drop⟩ := periodic_drop hk hp
      have l := Nat.mul_le_mul_left k drop
      rw [Nat.mul_succ, ← Nat.mul_assoc k 317, Nat.mul_comm k 317,
          ← Nat.mul_assoc k 200, Nat.mul_comm k 200] at l
      have r := ih (n-j) (by omega) (path_shift hp j)
      rw [← Nat.add_sub_of_le (show j ≤ n by omega), odds_add,
          Nat.mul_add (317*k), Nat.mul_add (200*k)]
      omega

private theorem odds_repeat (k : Nat) {p : Nat → Nat} {q : Nat}
    (cycle : ∀ i, p (i+q) = p i) (m : Nat) :
    periodicOdds k p (m*q) = m * periodicOdds k p q := by
  have eq : (fun i => p (q+i)) = p := by
    funext i
    rw [Nat.add_comm, cycle]
  induction m with
  | zero => simp [periodicOdds]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm _ q, odds_add, eq, ih, Nat.succ_mul, Nat.add_comm]

/-- The average integer score of a closed walk is at most -1/k.
The period q need not be minimal. -/
theorem periodic_margin {k : Nat} (hk : 0 < k) {p : Nat → Nat}
    (hp : periodicPath k p) {q : Nat} (hq : 0 < q) (cycle : ∀ i, p (i+q) = p i) :
    317*k*periodicOdds k p q + q ≤ 200*k*q := by
  let m := (117*k+1)*k + q
  have h := periodic_prefix_bound hk hp (m*q)
  rw [odds_repeat k cycle, Nat.mul_left_comm (317*k) m, Nat.mul_left_comm (200*k) m,
      ← Nat.mul_add m] at h
  by_cases bad : 200*k*q < 317*k*periodicOdds k p q + q
  · have z := Nat.mul_le_mul_left m bad
    rw [Nat.mul_succ] at z
    omega
  · omega

set_option exponentiation.threshold 317 in
theorem periodic_multiplier_lt {u j : Nat} (score : 317*u < 200*j) : 3^u < 2^j := by
  have a := Nat.pow_le_pow_left (show 3^200 ≤ 2^317 by decide +kernel) u
  have b := Nat.pow_lt_pow_right (by decide : 1 < 2) score
  rw [← Nat.pow_mul, ← Nat.pow_mul] at a
  apply (Nat.pow_lt_pow_iff_left (by decide : 200 ≠ 0)).mp
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm u 200, Nat.mul_comm j 200]
  exact Nat.lt_of_le_of_lt a b

/-- Uniform descent for every periodic path in the modified graph. -/
theorem periodic_uniform {k : Nat} (hk : 0 < k) {p : Nat → Nat}
    (hp : periodicPath k p) {q : Nat} (hq : 0 < q) (cycle : ∀ i, p (i+q) = p i) :
    3^(periodicOdds k p q) < 2^q := by
  have margin := periodic_margin hk hp hq cycle
  have h : 317*k*periodicOdds k p q < 200*k*q := by omega
  rw [Nat.mul_comm 317 k, Nat.mul_comm 200 k, Nat.mul_assoc, Nat.mul_assoc] at h
  exact periodic_multiplier_lt (Nat.lt_of_mul_lt_mul_left h)

/-- Equivalent finite formulation. Only q consecutive edges and the equality
of their initial and final vertices are required. -/
theorem periodic_closed_walk {k : Nat} (hk : 0 < k) {p : Nat → Nat} {q : Nat}
    (hq : 0 < q) (edges : ∀ i, i < q → periodicEdge k (p i) (p (i+1)))
    (close : p q = p 0) : 3^(periodicOdds k p q) < 2^q := by
  let r := fun i => p (i%q)
  have hp : periodicPath k r := by
    intro i
    have h := edges (i%q) (Nat.mod_lt _ hq)
    change periodicEdge k (p (i%q)) (p ((i+1)%q))
    rw [← Nat.mod_add_mod]
    by_cases last : i%q+1 = q
    · rw [last,Nat.mod_self,← close]
      rw [last] at h
      exact h
    · have lo := Nat.mod_lt i hq
      rwa [Nat.mod_eq_of_lt (show i%q+1 < q by omega)]
  have eq (i : Nat) (hi : i ≤ q) : periodicOdds k r i = periodicOdds k p i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [periodicOdds, periodicOdds, ih (by omega)]
      rw [show r i = p i from congrArg p (Nat.mod_eq_of_lt hi)]
  rw [← eq q (Nat.le_refl q)]
  exact periodic_uniform hk hp hq (fun i => congrArg p (Nat.add_mod_right i q))

end Collatz.Modification
