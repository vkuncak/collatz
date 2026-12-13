import Collatz.Induced
import Collatz.RecordBound

/-!
# Sharp contraction for canonical record dynamics

Projection can improve contraction by removing a balanced segment.
The sharp equality $32\,\mathrm{induced}(n)=27n+7$ needs both
$n\equiv27\pmod{32}$ and a next record that is already canonical.
The second requirement prevents a slope calculation alone from proving
sharpness.

A balanced segment between two section points has multiplier at most
3/5. For a strict reduction to the canonical predecessor the case
5 to 3 is unavailable, since the record at 5 terminates. This improves
the multiplier to 4/7. It follows that the induced map has the same
sharp 6/7 contraction bound as the original record map outside growth.
-/

namespace Collatz.Record

private theorem reset_ratio {k : Nat} (h : 3 ≤ k) :
    16 * 6^(2*k) ≤ 9 * (4^k * 11^k) := by
  induction h with
  | refl => decide
  | @step k _ ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, Nat.pow_add, Nat.pow_succ 4 k, Nat.pow_succ 11 k,
        Nat.mul_mul_mul_comm (4^k)]
    omega

private theorem balanced_long {x k : Nat} (unit : x%3 ≠ 0)
    (endpt : walk (2*k) x % 9 = 8) (num : oddCount (2*k) x = k) (h : 3 ≤ k) :
    16 * (walk (2*k) x+1) ≤ 9 * (x+1) := by
  have b := unit_bound unit endpt
  rw [num,show 2*k-k = k by omega] at b
  have pos : 0 < 4^k*11^k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = 16 * (4^k * 11^k * (walk (2*k) x+1)) := by ac_rfl
    _ ≤ 16 * (6^(2*k) * (x+1)) := Nat.mul_le_mul_left _ b
    _ = 16 * 6^(2*k) * (x+1) := by rw [Nat.mul_assoc]
    _ ≤ 9 * (4^k * 11^k) * (x+1) := Nat.mul_le_mul_right _ (reset_ratio h)
    _ = _ := by ac_rfl

private theorem balanced_two {x : Nat} (hx : x%9 = 8) (num : oddCount 2 x = 1) :
    walk 2 x%9 ≠ 8 := by
  change T (T x)%9 ≠ 8
  simp only [oddCount,Nat.add_zero] at num
  unfold T at num ⊢
  split at num <;> split <;> split <;> omega

/-- Any nonempty balanced segment from one section point to another
contracts, including segments with intermediate visits to the section. -/
theorem balanced_bound {x n m t : Nat} (start : x+1 = 9*n)
    (finish : walk t x+1 = 9*m) (pos : 0 < t) (bal : excess t x = 0) :
    16*m ≤ 9*n+3 ∧ 5*m ≤ 3*n := by
  unfold excess at bal
  obtain ⟨k,rfl,num⟩ : ∃ k, t = 2*k ∧ oddCount t x = k := ⟨oddCount t x,by omega,rfl⟩
  suffices 16*m ≤ 9*n+3 by omega
  rcases (show k=1 ∨ k=2 ∨ 3 ≤ k by omega) with rfl | rfl | long
  · change walk 2 x+1 = 9*m at finish; exact (balanced_two (by omega) num (by omega)).elim
  · have b := affine_bound x (2*2)
    rw [num] at b
    change 16 * (walk (2*2) x+1) ≤ 9 * (x+4) at b
    omega
  · have := balanced_long (by omega) (by omega) num long
    omega

theorem core_bound {n : Nat} (lt : core n < n) :
    16*core n ≤ 9*n+3 ∧ 5*core n ≤ 3*n := by
  by_cases z : step n = 0
  · rw [core,z,first_zero]; omega
  have h := Nat.pos_of_ne_zero z
  have hp : 0 < core n := (least h rfl).1
  have start := Nine.point_eq (n := n) (by omega)
  have finish := Nine.point_eq hp
  obtain ⟨t,bal,e⟩ := core_suffix h
  have pos : 0 < t := by
    by_cases ht : t = 0
    · rw [ht,show walk 0 (Nine.point n) = Nine.point n from rfl] at e
      omega
    omega
  exact balanced_bound start (by rw [e]; exact finish) pos bal

/-- The generic 3/5 equality example 5 to 3 stops at 1 before a record,
so it projects to zero. Removing it sharpens the reduction factor. -/
theorem core_ratio {n : Nat} (lt : core n < n) : 7*core n ≤ 4*n := by
  have b := (core_bound lt).1
  by_cases e : n = 5
  · subst n; decide +kernel
  by_cases h : n ≤ 4
  · rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with rfl | rfl | rfl | rfl <;> omega
  omega

theorem core_ratio_iff {n : Nat} (hn : 0 < n) : 7*core n = 4*n ↔ n = 21 := by
  constructor
  · intro e
    have b := (core_bound (n := n) (by omega)).1
    have alt : n = 7 ∨ n = 14 ∨ n = 21 := by omega
    rcases alt with rfl | rfl | rfl
    · rw [show core 7 = 7 by decide +kernel] at e; omega
    · rw [show core 14 = 14 by decide +kernel] at e; omega
    · rfl
  · rintro rfl
    decide +kernel

theorem step_upper (n : Nat) : 2*step n ≤ 3*n := by
  by_cases he : n%2 = 0
  · rw [step_even he]; omega
  by_cases hb : n%8 = 7
  · rw [step_011 (q := (n+1)/8) (by omega)]; omega
  have := (step_contracts (n := n) (by omega) hb).2.2
  omega

/-- Even a maximal growth step followed by any strict reduction to
the canonical source contracts by a factor at most 6/7. -/
theorem induced_reset {n : Nat} (lt : induced n < step n) :
    32*induced n ≤ 27*n+6 ∧ 7*induced n ≤ 6*n := by
  unfold induced at *
  have a := (core_bound lt).1
  have b := core_ratio lt
  have c := step_upper n
  omega

theorem induced_le (n : Nat) : induced n ≤ step n := core_le _

theorem induced_growth_iff {n : Nat} (hn : 0 < n) :
    n < induced n ↔ (n%2 = 0 ∨ n%8 = 7) ∧ core (step n) = step n := by
  have le := induced_le n
  constructor
  · intro h
    refine ⟨(step_growth_iff hn).mp (by omega), ?_⟩
    by_cases lt : induced n < step n
    · have := (induced_reset lt).2; omega
    change induced n = step n
    omega
  · rintro ⟨g,e⟩
    rw [induced,e]
    exact (step_growth_iff hn).mpr g

theorem induced_contraction {n : Nat} (le : induced n ≤ n) :
    32*induced n ≤ 27*n+9 ∧ 7*induced n ≤ 6*n := by
  by_cases hn : n = 0
  · subst n; rw [induced_zero]; omega
  rcases Nat.lt_or_eq_of_le (induced_le n) with lt | eq
  · have := induced_reset lt
    omega
  · have ng : ¬ (n%2 = 0 ∨ n%8 = 7) := by
      rw [← step_growth_iff (by omega)]; omega
    have := step_contracts (n := n) (by omega) (by omega)
    omega

private theorem canonical_residue {n : Nat} (fix : core n = n) :
    n%2 = 0 ∨ n%4 = 3 := by
  by_cases hn : n = 0
  · omega
  obtain ⟨s,u,e,h⟩ := (core_iff (by omega)).mp fix
  cases s with
  | zero => rw [Nat.pow_zero,Nat.one_mul] at e; omega
  | succ s => rw [Nat.pow_succ',Nat.mul_assoc] at e; omega

/-- The canonical domain excludes the residue 21 modulo 32 which
attains the larger additive constant for general record inputs. -/
theorem canonical_contraction {n : Nat} (fix : core n = n) (le : induced n ≤ n) :
    32*induced n ≤ 27*n+7 ∧ 7*induced n ≤ 6*n := by
  have a := induced_contraction le
  refine ⟨?_,a.2⟩
  rcases Nat.lt_or_eq_of_le (induced_le n) with lt | eq
  · have := (induced_reset lt).1; omega
  rcases canonical_residue fix with even | r
  · rw [step_even even] at eq; omega
  · omega

theorem induced_ratio_iff {n : Nat} (hn : 0 < n) :
    7*induced n = 6*n ↔ n = 14 ∨ n = 21 := by
  constructor
  · intro e
    rcases Nat.lt_or_eq_of_le (induced_le n) with lt | eq
    · have h : 7*induced n ≤ 4*step n := core_ratio lt
      have := step_upper n
      have he : 7*induced n = 4*step n := by omega
      have h21 := (core_ratio_iff (n := step n) (by omega)).mp he
      omega
    · exact .inr ((ratio_sharp_iff hn).mp (by omega))
  · rintro (rfl | rfl) <;> decide +kernel

theorem canonical_ratio_iff {n : Nat} (hn : 0 < n) (fix : core n = n) :
    7*induced n = 6*n ↔ n = 14 := by
  rw [induced_ratio_iff hn]
  have := canonical_residue fix
  omega

theorem canonical_sharp_iff (n : Nat) :
    32*induced n = 27*n+7 ↔ n%32 = 27 ∧ core (step n) = step n := by
  constructor
  · intro e
    have r : n%32 = 27 := by omega
    refine ⟨r,?_⟩
    change induced n = step n
    have h := induced_le n
    by_cases lt : induced n < step n
    · have := (induced_reset lt).1; omega
    omega
  · rintro ⟨r,f⟩
    rw [induced,f]
    have h := (canonical (n := n) (s := 2) (u := 6*(n/32)+5) (by omega) (by omega)).2
    omega

/-- Both constants occur on the canonical domain, at different inputs. -/
theorem induced_examples :
    core 14 = 14 ∧ induced 14 = 12 ∧ core 27 = 27 ∧ induced 27 = 23 := by
  decide +kernel

end Collatz.Record
