import Collatz.Dynamics

/-!
# Repeating an affine branch

Return briefly to $F$. For a branch $F(Am+a)=Bm+b$ with coprime
$A,B$, subtract the affine fixed-point equation without dividing.
The resulting integer defect changes by the factor $B/A$ on each
use of the branch. Hence $h$ repeated uses are detected by divisibility
by $A^h$. The earlier short branch with $A=8,B=9$ is one instance.

For F(A m + a) = B m + b, the quantity below is A times the absolute
distance between k and its image under the affine extension of F.
On this branch a step multiplies that quantity by B/A.
-/
namespace Collatz

/-- Multiply the absolute change at $k$ under the affine branch $Am+a\mapsto Bm+b$
by $A$ to clear denominators. -/
def branchDefect (A B a b k : Nat) : Nat :=
  ((B : Int) * (k - (a : Int)) - (A : Int) * (k - (b : Int))).natAbs

private theorem defect_first {A B a b k : Nat} (ha : a < A) (cop : A.Coprime B) :
    k % A = a ↔ A ∣ branchDefect A B a b k := by
  have first : k % A = a ↔ (A : Int) ∣ (k : Int) - a := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt ha]
    omega
  have cast (z : Int) : A ∣ z.natAbs ↔ (A : Int) ∣ z := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  rw [first, branchDefect, cast]
  have div : (A : Int) ∣ (A : Int) * (k - (b : Int)) := ⟨_, rfl⟩
  constructor
  · intro h
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h) div
  · intro h
    have d := Int.dvd_add h div
    rw [Int.sub_add_cancel, ← cast, Int.natAbs_mul, Int.natAbs_natCast] at d
    exact (cast _).mp (cop.dvd_of_dvd_mul_left d)

private theorem defect_step {A B a b k : Nat}
    (branch : ∀ m, indexStep (A*m + a) = B*m + b) (hk : k % A = a) :
    A * branchDefect A B a b (indexStep k) = B * branchDefect A B a b k := by
  have e := Nat.div_add_mod k A
  rw [hk] at e
  let m := k / A
  change A * m + a = k at e
  rw [← e, branch, branchDefect, branchDefect]
  have abs_mul (n : Nat) (z : Int) : n * z.natAbs = ((n : Int) * z).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [abs_mul, abs_mul]
  congr 1
  simp only [Int.natCast_add, Int.natCast_mul]
  grind

private theorem branch_run_succ (A a k h : Nat) :
    (∀ i, i < h+1 → orbit indexStep i k % A = a) ↔
    k % A = a ∧ ∀ i, i < h → orbit indexStep i (indexStep k) % A = a := by
  constructor
  · exact fun H => ⟨H 0 (by omega), fun i hi => H (i+1) (by omega)⟩
  · rintro ⟨e,H⟩ i hi
    cases i with
    | zero => exact e
    | succ i => exact H i (by omega)

/-- A single divisibility test certifies the first h inputs to a branch.
The conclusion holds for arbitrary coprime A and B. -/
theorem branch_run_iff {A B a b : Nat} (ha : a < A) (cop : A.Coprime B)
    (branch : ∀ m, indexStep (A*m + a) = B*m + b) (k h : Nat) :
    (∀ i, i < h → orbit indexStep i k % A = a) ↔
    A^h ∣ branchDefect A B a b k := by
  induction h generalizing k with
  | zero => simp
  | succ h ih =>
    rw [branch_run_succ, ih, Nat.pow_succ']
    have first := defect_first (b := b) (k := k) ha cop
    constructor
    · rintro ⟨e,d⟩
      have dd := Nat.mul_dvd_mul_left A d
      rw [defect_step branch e] at dd
      have c := Nat.Coprime.pow_left (h+1) cop
      rw [Nat.pow_succ'] at c
      exact c.dvd_of_dvd_mul_left dd
    · intro d
      have e := first.mpr (Nat.dvd_trans (Nat.dvd_mul_right _ _) d)
      have dd := Nat.dvd_trans d (Nat.dvd_mul_left _ B)
      rw [← defect_step branch e] at dd
      exact ⟨e, Nat.dvd_of_mul_dvd_mul_left (by omega) dd⟩

/-- Apply the test to the branch through its least nonnegative index a. -/
theorem index_branch_run_iff (a k h : Nat) (h₀ : a ≠ 0) (h₄ : a ≠ 4)
    (ha : a < 2^(gap (point a))) :
    let g := gap (point a)
    let o := oddCount g (point a)
    (∀ i, i < h → orbit indexStep i k % 2^g = a) ↔
    2^(g*h) ∣ branchDefect (2^g) (3^o) a (indexStep a) k := by
  intro g o
  rw [Nat.pow_mul]
  have cop : Nat.Coprime (2^g) (3^o) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  apply branch_run_iff ha cop
  intro m
  rw [Nat.add_comm _ a, Nat.add_comm _ (indexStep a)]
  exact (index_branch a m h₀ h₄).2

/-- The exact change in defect over the whole run. -/
theorem branch_run_formula {A B a b k h : Nat}
    (branch : ∀ m, indexStep (A*m + a) = B*m + b)
    (run : ∀ i, i < h → orbit indexStep i k % A = a) :
    A^h * branchDefect A B a b (orbit indexStep h k) =
      B^h * branchDefect A B a b k := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨e,tail⟩ := (branch_run_succ A a k h).mp run
    rw [orbit, Nat.pow_succ', Nat.pow_succ B, Nat.mul_assoc, ih tail,
      Nat.mul_left_comm, defect_step branch e, Nat.mul_assoc]

private theorem stress_defect (k : Nat) : branchDefect 64 81 33 42 k = 17*k + 15 := by
  unfold branchDefect
  omega

/-- The expanding 111100 branch repeats h times precisely on this class. -/
theorem stress_run_iff (k h : Nat) :
    (∀ i, i < h → orbit indexStep i k % 64 = 33) ↔ 64^h ∣ 17*k + 15 := by
  rw [← stress_defect]
  exact branch_run_iff (by decide) (by decide) (fun m => (index_examples m).2.2) k h

/-- The exact expansion along the stress branch. -/
theorem stress_run_formula {k h : Nat}
    (run : ∀ i, i < h → orbit indexStep i k % 64 = 33) :
    64^h * (17 * orbit indexStep h k + 15) = 81^h * (17*k + 15) := by
  rw [← stress_defect, ← stress_defect]
  exact branch_run_formula (fun m => (index_examples m).2.2) run

/-- The stress branch has positive defect, so these runs must end. -/
theorem stress_run_bound {k h : Nat}
    (run : ∀ i, i < h → orbit indexStep i k % 64 = 33) :
    64^h ≤ 17*k + 15 :=
  Nat.le_of_dvd (by omega) ((stress_run_iff k h).mp run)

/-- Every prescribed stress run length occurs. The factor 64^(4h) is
1 modulo 17. Adding 64^h to the resulting start forces an exit at h. -/
theorem stress_run_exists (h : Nat) :
    ∃ k, (∀ i, i < h → orbit indexStep i k % 64 = 33) ∧
      orbit indexStep h k % 64 ≠ 33 := by
  let k := 15 * (64^(4*h) / 17) + 64^h
  have rem : 64^(4*h) % 17 = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, show 64^4 % 17 = 1 by decide, Nat.one_pow]
  have eq : 17*k + 15 = 64^h * (15 * 64^(3*h) + 17) := by
    have e : 64^h * 64^(3*h) = 64^(4*h) := by
      rw [← Nat.pow_add, show h + 3*h = 4*h by omega]
    rw [Nat.mul_add (64^h), Nat.mul_left_comm (64^h) 15, e, Nat.mul_comm (64^h) 17]
    unfold k
    omega
  have run := (stress_run_iff k h).mpr ⟨_,eq⟩
  refine ⟨k,run,?_⟩
  intro hit
  have d := (stress_run_iff k (h+1)).mp (by
    intro i hi
    by_cases e : i = h
    · exact e ▸ hit
    · exact run i (by omega))
  rw [eq, Nat.pow_succ] at d
  have bad := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) d
  by_cases zero : h = 0
  · subst h
    revert bad
    decide
  · have r : 64 ∣ 64^(3*h) := Nat.dvd_trans (show 64 ∣ 64^1 by simp)
      (Nat.pow_dvd_pow 64 (by omega))
    omega

end Collatz
