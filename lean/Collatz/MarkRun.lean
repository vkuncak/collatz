import Collatz.Excursion
import Collatz.Adjacent

/-!
# Initial odd runs of marked inputs

A marked input $x$ must begin with at least two odd steps. A first even step
fails the test immediately. The word $10$ would give only one odd input in two
steps.

Write $x+1=2^r w$ with $w$ odd. The first $r$ inputs are odd and the next one
is even. If $3^r w\equiv1\bmod4$, another even input follows. In that case the
mark test forces $r\ge4$ (`Excursion.mark_run`). In either case, from time 2
through time $r+1$ the orbit misses the section $20\bmod27$
(`Excursion.run_clear`). This locates the earliest possible arrival that can
be associated with this mark.
-/

namespace Collatz.Excursion

private theorem odds_le (t x : Nat) : oddCount t x ≤ t := by
  induction t generalizing x with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [oddCount]
    have := ih (T x)
    omega

private theorem odd_product {w : Nat} (hw : w%2 = 1) (r : Nat) :
    (3^r*w)%2 = 1 := by
  induction r with
  | zero => simpa using hw
  | succ r ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

/-- The two possible phases of the adjacent-run merger at a mark. -/
theorem mark_run {x : Nat} (ex : Exceptional x) :
    ∃ r w, x+1 = 2^r*w ∧ w%2 = 1 ∧ 2 ≤ r ∧
      (2 ≤ r ∧ (3^r*w)%4 = 3 ∨ 4 ≤ r ∧ (3^r*w)%4 = 1) := by
  have big := ex.1
  have log : 5 ≤ x.log2 :=
    (Nat.le_log2 (by omega : x ≠ 0)).mpr (by change 32 ≤ x; omega)
  obtain ⟨r,w,e,hw⟩ := split_twos_odd (Nat.succ_pos x)
  have endpt := odd_run_shift e
  have odd := odd_product hw r
  have even : walk r x % 2 = 0 := by omega
  have le := odds_le r x
  have two : 2 ≤ r := by
    apply Nat.le_of_not_gt
    intro lt
    apply ex.2
    refine ⟨r+1, by omega, by omega, ?_⟩
    rw [oddCount_add,oddCount,even,oddCount]
    omega
  refine ⟨r,w,e,hw,two,?_⟩
  by_cases phase : (3^r*w)%4 = 3
  · exact .inl ⟨two,phase⟩
  refine .inr ⟨?_,by omega⟩
  apply Nat.le_of_not_gt
  intro lt
  apply ex.2
  refine ⟨r+2, by omega, by omega, ?_⟩
  have next : T (walk r x) % 2 = 0 := by
    rw [T,ite_eq_left even]
    omega
  rw [oddCount_add,oddCount,even,oddCount,next,oddCount]
  omega

/-- From time two until the merging clock, a run cannot meet the
landing section. The run has residue 8 modulo 9, then 4 after halving. -/
theorem run_clear {x r w : Nat} (e : x+1 = 2^r*w) (odd : w%2 = 1)
    (two : 2 ≤ r) (i : Nat) (lo : 2 ≤ i) (hi : i < r+2) :
    ¬ InS (walk i x) := by
  have run (j : Nat) (start : 2 ≤ j) (le : j ≤ r) : walk j x % 9 = 8 := by
    have split : x+1 = 2^j * (2^(r-j)*w) := by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le le,e]
    have step := odd_run_shift split
    have h : 3^j = 9 * 3^(j-2) := by
      rw [show 9 = 3^2 from rfl,← Nat.pow_add,Nat.add_sub_of_le start]
    rw [h,Nat.mul_assoc] at step
    omega
  unfold InS
  by_cases le : i ≤ r
  · have := run i lo le
    omega
  have last := run r two (Nat.le_refl _)
  have even : walk r x % 2 = 0 := by
    have := odd_product odd r
    have endpt := odd_run_shift e
    omega
  rw [show i = r+1 by omega,show walk (r+1) x = T (walk r x) from orbit_succ T r x,
      T,ite_eq_left even]
  omega

end Collatz.Excursion
