import Collatz.PeriodicUniform

/-!
# Explicit bounds for the periodic modifications

For the fixed horizon $k>0$ the modified orbit from $x$ falls strictly below
$\max(x,3^k)$ within the next $k$ steps (`Modification.periodic_block`).
Iterating the argument and allowing for rises between drops gives a bound at
**every** time $t\ge kx$. The value then stays at most $6^k$
(`Modification.periodic_eventual`).

Every periodic point is consequently at most $6^k$. This gives a finite region
in which to look for cycles of the modified rule. Repetition in that region
alone does not imply a visit to 1.
-/

namespace Collatz.Modification

private def upCount (k x n : Nat) :=
  periodicOdds k (fun i => orbit (periodicStep k) i x % 2^k) n

private theorem count_succ {k : Nat} (hk : 0 < k) (x n : Nat) :
    upCount k x (n+1) = upCount k x n + periodicUp k (orbit (periodicStep k) n x) := by
  rw [upCount, periodicOdds, periodicUp_mod hk]
  rfl

/-- The affine numerator correction is at most 3^n - 2^n. -/
private theorem affine_bound {k : Nat} (hk : 0 < k) (x n : Nat) :
    2^n * orbit (periodicStep k) n x + 2^n ≤ 3^(upCount k x n)*x + 3^n := by
  induction n with
  | zero => simp [orbit,upCount,periodicOdds]
  | succ n ih =>
    let y := orbit (periodicStep k) n x
    have up : periodicUp k y = 0 ∨ periodicUp k y = 1 := by
      unfold periodicUp
      split <;> omega
    rw [orbit_succ, count_succ hk, Nat.pow_add 3, Nat.pow_succ 2, Nat.pow_succ 3,
        Nat.mul_assoc (2^n)]
    change 2^n * (2 * periodicStep k y) + 2^n*2 ≤
        3^(upCount k x n) * 3^(periodicUp k y)*x + 3^n*3
    change 2^n*y + 2^n ≤ 3^(upCount k x n)*x + 3^n at ih
    rw [Nat.mul_right_comm (3^(upCount k x n)) _ x]
    rcases up with e | e
    · have s : 2 * periodicStep k y ≤ y + 1 := by
        rw [periodicStep_formula, e]; simp; omega
      have h := Nat.mul_le_mul_left (2^n) s
      rw [Nat.mul_add,Nat.mul_one] at h
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
      rw [e,Nat.pow_zero,Nat.mul_one]
      omega
    · have s : 2 * periodicStep k y ≤ 3*y + 1 := by
        rw [periodicStep_formula, e]; simp; omega
      have h := Nat.mul_le_mul_left (2^n) s
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^n) 3 y] at h
      rw [e,Nat.pow_one]
      omega

/-- Every input at or above 3^k strictly decreases within k steps.
Every input below 3^k returns below it in the same time budget. -/
theorem periodic_block {k : Nat} (hk : 0 < k) (x : Nat) :
    ∃ j, 0 < j ∧ j ≤ k ∧ orbit (periodicStep k) j x < max x (3^k) := by
  obtain ⟨j,pos,len,score⟩ := periodic_drop hk (periodicStep_path k x)
  have c : 3^(upCount k x j) < 2^j := periodic_multiplier_lt score
  let M := max x (3^k)
  have h : 3^j ≤ M := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 3) len) (Nat.le_max_right _ _)
  have bound : 3^(upCount k x j)*x + 3^j ≤ 2^j*M := by
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left x (3^k))) h)
    change 3^(upCount k x j)*M + M ≤ 2^j*M
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ c
  refine ⟨j,pos,len,Nat.lt_of_mul_lt_mul_left (a := 2^j) ?_⟩
  have est := Nat.le_trans (affine_bound hk x j) bound
  have nz : 0 < 2^j := Nat.pow_pos (by decide)
  change 2^j * orbit (periodicStep k) j x < 2^j * M
  omega

private theorem prefix_growth (k x n : Nat) : orbit (periodicStep k) n x ≤ 2^n*x := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have one (v : Nat) : periodicStep k v ≤ 2*v := by
      rw [periodicStep_formula]; split <;> omega
    rw [orbit_succ, Nat.pow_succ', Nat.mul_assoc]
    exact Nat.le_trans (one _) (Nat.mul_le_mul_left 2 ih)

/-- All partial trajectories are bounded, including the steps between
the successive contracting prefixes. -/
theorem periodic_bounded {k : Nat} (hk : 0 < k) (x n : Nat) :
    orbit (periodicStep k) n x ≤ 2^k * max x (3^k) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨j,pos,len,drop⟩ := periodic_block hk x
    by_cases short : n ≤ k
    · exact Nat.le_trans (prefix_growth _ _ _) (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) short) (Nat.le_max_left _ _))
    · have b := ih (n-j) (by omega) (orbit (periodicStep k) j x)
      rw [← orbit_add, Nat.add_sub_of_le (by omega)] at b
      exact Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.max_le_of_le_of_le
        (Nat.le_of_lt drop) (Nat.le_max_right _ _)))

/-- From any start the orbit enters [0,3^k) by time k*x. -/
theorem periodic_enters {k : Nat} (hk : 0 < k) (x : Nat) :
    ∃ t, t ≤ k*x ∧ orbit (periodicStep k) t x < 3^k := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases small : x < 3^k
    · exact ⟨0,Nat.zero_le _,small⟩
    · obtain ⟨j,_,len,d⟩ := periodic_block hk x
      rw [Nat.max_eq_left (by omega)] at d
      obtain ⟨t,le,hit⟩ := ih _ d
      have e := Nat.mul_le_mul_left k d
      rw [Nat.mul_succ] at e
      exact ⟨j+t,by omega,by rw [orbit_add]; exact hit⟩

/-- The tail bound is independent of the start. -/
theorem periodic_eventual {k : Nat} (hk : 0 < k) (x : Nat) {n : Nat} (hn : k*x ≤ n) :
    orbit (periodicStep k) n x ≤ 6^k := by
  obtain ⟨t,le,hit⟩ := periodic_enters hk x
  have bound := periodic_bounded hk (orbit (periodicStep k) t x) (n-t)
  rw [← orbit_add, Nat.add_sub_of_le (by omega), Nat.max_eq_right (Nat.le_of_lt hit),
      ← Nat.mul_pow] at bound
  exact bound

/-- No cycle of this periodic modification can contain a point above 6^k. -/
theorem periodic_cycle_bound {k x : Nat} (hk : 0 < k) (h : Periodic (periodicStep k) x) :
    x ≤ 6^k := by
  obtain ⟨t,back⟩ := h.back (k*x)
  rw [← orbit_add] at back
  rw [← back]
  exact periodic_eventual hk x (by omega)

/-- Every periodic modification is eventually periodic from each input. -/
theorem periodic_repeats {k : Nat} (hk : 0 < k) (x : Nat) :
    ∃ i j, i < j ∧ orbit (periodicStep k) i x = orbit (periodicStep k) j x := by
  apply Classical.byContradiction
  intro no
  have escapes := (escapes_iff_no_repeat _ _).mpr no
  obtain ⟨n,hn⟩ := escapes (2^k * max x (3^k))
  exact (Nat.not_lt_of_ge (periodic_bounded hk x n)) (hn n (Nat.le_refl _))

end Collatz.Modification
