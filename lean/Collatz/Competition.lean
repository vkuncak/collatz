import Collatz.InducedBound

/-!
# Competition between sources at equal record depth

A source $n$ survives depth $k$ (`Record.K`) if $k$ record steps end at a
positive index and no smaller source gives the same output in $k$ steps. For
example, 52 survives depth two and fails depth three
(`Record.strict_at_three`).

Survival implies survival at every smaller depth (`Record.K.nested`). If some
index never reached zero, the least such index would survive at every depth
(`Record.least_failure`). Conversely a survivor at every depth could never
reach zero. An empty intersection of the survivor sets is therefore equivalent
to the original conjecture (`Record.intersection_empty_iff`).
-/

namespace Collatz.Record

/-- The output must be positive. The comparison includes source zero,
whose orbit is identically zero. -/
def K (k n : Nat) : Prop :=
  0 < orbit step k n ∧ ∀ m, m < n → orbit step k m ≠ orbit step k n

instance (k n : Nat) : Decidable (K k n) :=
  inferInstanceAs (Decidable (0 < orbit step k n ∧ ∀ m, m < n → orbit step k m ≠ orbit step k n))

theorem orbit_step_zero (k : Nat) : orbit step k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit,step_zero,ih]

theorem K.pos {k n : Nat} (h : K k n) : 0 < n := by
  apply Nat.pos_of_ne_zero
  intro e
  exact (Nat.ne_of_gt h.1) (e ▸ orbit_step_zero k)

theorem K.least {k n m : Nat} (h : K k n) (eq : orbit step k m = orbit step k n) :
    n ≤ m := Nat.le_of_not_lt fun lt => h.2 m lt eq

theorem K.injective {k n m : Nat} (h : K k n) (g : K k m)
    (eq : orbit step k m = orbit step k n) : m = n :=
  Nat.le_antisymm (g.least eq.symm) (h.least eq)

/-- Every positive output has a representative. -/
theorem representative {k n : Nat} (pos : 0 < orbit step k n) :
    ∃ m, m ≤ n ∧ K k m ∧ orbit step k m = orbit step k n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m, m < n ∧ orbit step k m = orbit step k n
    · obtain ⟨m,lt,eq⟩ := smaller
      obtain ⟨i,le,h,e⟩ := ih m lt (by rw [eq]; exact pos)
      exact ⟨i,by omega,h,e.trans eq⟩
    · exact ⟨n,Nat.le_refl _,⟨pos,fun m lt eq => smaller ⟨m,lt,eq⟩⟩,rfl⟩

/-- Any equal-depth collision persists at every later depth. -/
theorem K.nested {i k n : Nat} (h : K k n) (le : i ≤ k) : K i n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  constructor
  · apply Nat.pos_of_ne_zero
    intro z
    exact (Nat.ne_of_gt h.1) (by rw [orbit_add,z,orbit_step_zero])
  · intro m lt eq
    exact h.2 m lt (by rw [orbit_add,orbit_add,eq])

/-- A path reaching zero transfers backwards across an equal-depth meeting. -/
theorem reaches_of_meet {n m k : Nat} (eq : orbit step k m = orbit step k n)
    (hm : Reaches step m 0) : Reaches step n 0 := by
  obtain ⟨t,e⟩ := hm
  exact ⟨k+t,by rw [orbit_add,← eq,orbit_comm,e,orbit_step_zero]⟩

/-- A least failure survives every positive-output competition. -/
theorem least_failure {n : Nat} (fail : ¬ Reaches step n 0)
    (prior : ∀ m, m < n → Reaches step m 0) (k : Nat) : K k n :=
  ⟨Nat.pos_of_ne_zero (fun e => fail ⟨k,e⟩),
    fun m lt eq => fail (reaches_of_meet eq (prior m lt))⟩

/-- A finite initial interval is settled exactly when none of its
members survives all depths. Different members may use different depths. -/
theorem through_iff (N : Nat) :
    (∀ n, n ≤ N → ¬ ∀ k, K k n) ↔ ∀ n, n ≤ N → Reaches step n 0 := by
  constructor
  · intro no n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro le
      apply Classical.byContradiction
      intro fail
      exact no n le (least_failure fail (fun m lt => ih m lt (by omega)))
  · intro all n le survives
    obtain ⟨k,e⟩ := all n le
    exact (Nat.ne_of_gt (survives k).1) e

/-- On each finite interval a single successful depth is equivalent
to convergence of all its members. -/
theorem uniform_iff (N : Nat) :
    (∃ k, ∀ n, n ≤ N → ¬ K k n) ↔ ∀ n, n ≤ N → Reaches step n 0 := by
  constructor
  · rintro ⟨k,absent⟩
    exact (through_iff N).mp (fun n le h => absent n le (h k))
  · intro all
    induction N with
    | zero =>
      exact ⟨0,fun n le h => Nat.not_lt_of_ge le h.pos⟩
    | succ N ih =>
      obtain ⟨k,old⟩ := ih (fun n le => all n (by omega))
      obtain ⟨j,e⟩ := all (N+1) (Nat.le_refl _)
      refine ⟨k+j,?_⟩
      intro n le h
      by_cases top : n = N+1
      · subst n
        exact (Nat.ne_of_gt (h.nested (Nat.le_add_left j k)).1) e
      · exact old n (by omega) (h.nested (Nat.le_add_right k j))

theorem intersection_empty_iff :
    (¬ ∃ n, ∀ k, K k n) ↔ CollatzConjecture := by
  rw [← step_conjecture_iff]
  constructor
  · intro no n
    exact (through_iff n).mp (fun m _ all => no ⟨m,all⟩) n (Nat.le_refl _)
  · rintro all ⟨n,survives⟩
    obtain ⟨k,e⟩ := all n
    exact (Nat.ne_of_gt (survives k).1) e

theorem orbit_step_upper (k n : Nat) : 2^k * orbit step k n ≤ 3^k * n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [orbit,Nat.pow_succ',Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
    calc
      _ ≤ 2 * (3^k * step n) := Nat.mul_le_mul_left 2 (ih _)
      _ = 3^k * (2 * step n) := Nat.mul_left_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (step_upper n)

theorem orbit_step_pow (k n : Nat) : orbit step k (2^k * n) = 3^k * n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have e (a : Nat) : step (2*a) = 3*a := by rw [step_even (by omega)]; omega
    rw [orbit,Nat.pow_succ',Nat.mul_assoc,e,Nat.mul_left_comm 3,ih,
      Nat.pow_succ,Nat.mul_assoc]

/-- Every positive multiple of 2^k realizes the maximum expansion
factor, so no smaller source can reach the same output in k steps. -/
theorem K.multiple (k : Nat) {n : Nat} (hn : 0 < n) : K k (2^k*n) := by
  constructor
  · rw [orbit_step_pow]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) hn
  · intro m lt eq
    have b := orbit_step_upper k m
    rw [eq,orbit_step_pow,Nat.mul_left_comm] at b
    exact Nat.not_le_of_gt lt (Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide)))

theorem K.pow (k : Nat) : K k (2^k) := by
  simpa using K.multiple k (n := 1) (by decide)

theorem three_collision : orbit step 3 52 = 99 ∧ orbit step 3 39 = 99 := by
  decide +kernel

theorem least_at_three : K 3 39 := by
  decide +kernel

/-- Nesting is strict from depth two to depth three. -/
theorem strict_at_three : K 2 52 ∧ ¬ K 3 52 := by
  refine ⟨K.multiple 2 (n := 13) (by decide),?_⟩
  exact fun h => h.2 39 (by decide) (three_collision.2.trans three_collision.1.symm)

end Collatz.Record
