import Collatz.SingleClass

/-!
# Strictly increasing runs of the two compressed maps

Return now to the compressed versions of $F$. Put $B(q)=1536q-45$.
For $q>0$, starting at $B(8^n q)$ and taking $n$ compressed steps
gives $B(9^n q)$ in both variants. Adding 45 reveals the repeated
factor $9/8$. Compression by itself can leave arbitrarily long
strictly increasing stretches.

The original short branch A(q) and the retained index B(q) have exactly
the same first landing. At a multiple of eight in the parameter, the
image is the next short branch. Thus each compressed step multiplies
the shifted index by 9/8 and consumes exactly three factors of two.
-/

namespace Collatz.Shifted

/-- The first of two index families with common image $9q-1$ for positive $q$. -/
def A (q : Nat) := 8*q - 1
/-- The larger representative with image $9q-1$. Its shift by 45 is $1536q$. -/
def B (q : Nat) := 1536*q - 45

theorem gap_A {q : Nat} (p : 0 < q) : gap (point (A q)) = 3 :=
  (short_branch _).1.mpr (by unfold A; omega)

theorem land_A {q : Nat} (p : 0 < q) : landing (point (A q)) = point (9*q-1) := by
  have h := (short_branch (A q)).2 (by unfold A; omega)
  rw [show 9*(A q/8)+8 = 9*q-1 by unfold A; omega] at h
  exact h

theorem index_A {q : Nat} (p : 0 < q) : indexStep (A q) = 9*q-1 := by
  rw [indexStep, land_A p]
  unfold point
  omega

-- The branch at B(1) has nine steps with just one odd input.
-- Lift by three times the branch spacing to get every B(q).
private theorem branch_B {q : Nat} (p : 0 < q) :
    gap (point (B q)) = 9 ∧ landing (point (B q)) = point (9*q-1) := by
  have h := landing_branch 1491 (3*(q-1)) (by decide)
  dsimp only at h
  rw [show gap (27*1491+20) = 9 by decide,
      show oddCount 9 (27*1491+20) = 1 by decide,
      show landing (27*1491+20) = 27*8+20 by decide,
      show 1491+2^9*(3*(q-1)) = B q by unfold B; omega,
      show 27*8+20+27*(3^1*(3*(q-1))) = point (9*q-1) by unfold point; omega] at h
  exact ⟨h.1,h.2.1⟩

theorem gap_B {q : Nat} (p : 0 < q) : gap (point (B q)) = 9 := (branch_B p).1

theorem land_B {q : Nat} (p : 0 < q) : landing (point (B q)) = point (9*q-1) :=
  (branch_B p).2

theorem index_B {q : Nat} (p : 0 < q) : indexStep (B q) = 9*q-1 := by
  rw [indexStep, land_B p]
  unfold point
  omega

theorem mem_H {q : Nat} (p : 0 < q) : Selected.H (B q) := by
  refine ⟨by unfold B; omega, ?_⟩
  rw [index_B p]
  exact ⟨⟨A q, by unfold A; omega⟩, show 0 < A q by unfold A; omega, index_A p⟩

theorem representative {q : Nat} (p : 0 < q) :
    ClassImage.representative (indexStep (A q)) = B q := by
  rw [index_A p, ← index_B p, ClassImage.recovers (mem_H p).1]

theorem normalize_A {q : Nat} (p : 0 < q) : SingleClass.normalize (A q) = B q := by
  have h : SingleClass.rule.omitted (A q) := by
    change A q%128 ≠ 83 ∧ 0 < A q
    unfold A
    omega
  have ge : A q ≤ indexStep (A q) := by rw [index_A p]; unfold A; omega
  rw [SingleClass.normalize, SingleClass.direct.normalize_replace h ge]
  exact representative p

theorem normalize_AH {q : Nat} (p : 0 < q) : Selected.direct.normalize (A q) = B q := by
  have h : Selected.rule.omitted (A q) := by
    refine ⟨by unfold A; omega, fun h => ?_⟩
    have := h.1
    unfold A at this
    omega
  have ge : A q ≤ indexStep (A q) := by rw [index_A p]; unfold A; omega
  rw [Selected.direct.normalize_replace h ge]
  exact representative p

theorem step {q : Nat} (p : 0 < q) : SingleClass.R (B (8*q)) = B (9*q) := by
  change SingleClass.normalize (indexStep (B (8*q))) = _
  rw [index_B (by omega), show 9*(8*q)-1 = A (9*q) by unfold A; omega]
  exact normalize_A (by omega)

theorem stepH {q : Nat} (p : 0 < q) : Selected.direct.retainedStep (B (8*q)) = B (9*q) := by
  rw [Deletion.Direct.retainedStep, index_B (by omega),
      show 9*(8*q)-1 = A (9*q) by unfold A; omega]
  exact normalize_AH (by omega)

theorem shifted {q : Nat} (p : 0 < q) :
    8*(SingleClass.R (B (8*q))+45) = 9*(B (8*q)+45) := by
  rw [step p]; unfold B; omega

theorem shiftedH {q : Nat} (p : 0 < q) :
    8*(Selected.direct.retainedStep (B (8*q))+45) = 9*(B (8*q)+45) := by
  rw [stepH p]; unfold B; omega

private theorem twos_pow {q : Nat} (p : 0 < q) (n : Nat) :
    twos (2^n*q) = twos q + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < 2^n*q := Nat.mul_pos (Nat.pow_pos (by decide)) p
    rw [Nat.pow_succ', Nat.mul_assoc, twos.eq_def (2*(2^n*q)),
      ite_eq_right (by omega), ite_eq_left (by omega), show 2*(2^n*q)/2 = 2^n*q by omega, ih, Nat.add_assoc]

theorem twos_B {q : Nat} (p : 0 < q) : twos (B q + 45) = twos q + 9 := by
  rw [show B q + 45 = 3*(2^9*q) by unfold B; omega, twos_three, twos_pow p]

private theorem decrease {q : Nat} (p : 0 < q) :
    twos (B (8*q)+45) = twos (B (9*q)+45) + 3 := by
  rw [twos_B (by omega), twos_B (by omega), show 9*q = 3*(3*q) by omega,
      twos_three, twos_three, show 8*q = 2^3*q by omega, twos_pow p]

theorem drop {q : Nat} (p : 0 < q) :
    twos (B (8*q)+45) = twos (SingleClass.R (B (8*q))+45) + 3 := by
  rw [step p, decrease p]

theorem dropH {q : Nat} (p : 0 < q) :
    twos (B (8*q)+45) = twos (Selected.direct.retainedStep (B (8*q))+45) + 3 := by
  rw [stepH p, decrease p]

private theorem expose (q i n : Nat) (lt : i < n) :
    9^i * 8^(n-i) * q = 8*(9^i * 8^(n-(i+1)) * q) := by
  rw [show n-i = (n-(i+1))+1 by omega, Nat.pow_succ']
  ac_rfl

private theorem along (f : Nat → Nat) (s : ∀ {q}, 0 < q → f (B (8*q)) = B (9*q))
    {q n i : Nat} (p : 0 < q) (le : i ≤ n) :
    orbit f i (B (8^n*q)) = B (9^i * 8^(n-i) * q) := by
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    have h : 0 < 9^i * 8^(n-(i+1)) * q :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) p
    rw [orbit_succ, ih (by omega), expose q i n le, s h, Nat.pow_succ']
    congr 1
    ac_rfl

theorem prefix_run {q n i : Nat} (p : 0 < q) (le : i ≤ n) :
    orbit SingleClass.R i (B (8^n*q)) = B (9^i * 8^(n-i) * q) :=
  along _ step p le

theorem prefix_runH {q n i : Nat} (p : 0 < q) (le : i ≤ n) :
    orbit Selected.direct.retainedStep i (B (8^n*q)) = B (9^i * 8^(n-i) * q) :=
  along _ stepH p le

theorem run {q : Nat} (p : 0 < q) (n : Nat) :
    orbit SingleClass.R n (B (8^n*q)) = B (9^n*q) := by
  simpa using prefix_run p (Nat.le_refl n)

theorem runH {q : Nat} (p : 0 < q) (n : Nat) :
    orbit Selected.direct.retainedStep n (B (8^n*q)) = B (9^n*q) := by
  simpa using prefix_runH p (Nat.le_refl n)

private theorem increase (f : Nat → Nat) (s : ∀ {q}, 0 < q → f (B (8*q)) = B (9*q))
    {q n i : Nat} (p : 0 < q) (lt : i < n) :
    orbit f i (B (8^n*q)) < orbit f (i+1) (B (8^n*q)) := by
  have h : 0 < 9^i * 8^(n-(i+1)) * q :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) p
  rw [orbit_succ, along f s p (Nat.le_of_lt lt), expose q i n lt, s h]
  unfold B
  omega

theorem growth {q n i : Nat} (p : 0 < q) (lt : i < n) :
    orbit SingleClass.R i (B (8^n*q)) < orbit SingleClass.R (i+1) (B (8^n*q)) :=
  increase _ step p lt

theorem growthH {q n i : Nat} (p : 0 < q) (lt : i < n) :
    orbit Selected.direct.retainedStep i (B (8^n*q)) <
      orbit Selected.direct.retainedStep (i+1) (B (8^n*q)) :=
  increase _ stepH p lt

/-- The same retained start works simultaneously for both maps. -/
theorem arbitrarily_long (n : Nat) :
    ∃ k, Selected.H k ∧ ∀ i < n,
      orbit SingleClass.R i k < orbit SingleClass.R (i+1) k ∧
      orbit Selected.direct.retainedStep i k < orbit Selected.direct.retainedStep (i+1) k := by
  refine ⟨B (8^n*1), mem_H (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)), ?_⟩
  exact fun i lt => ⟨growth (by decide) lt, growthH (by decide) lt⟩

/-- The threshold for verifying indices below A(q) fits strictly below
B(q). This uses the intercept as well as the slope of the selected bound. -/
theorem below_A {q : Nat} (p : 0 < q)
    (prior : ∀ j, Selected.H j → j < B q → Reaches indexStep j 0) :
    ∀ k, k < A q → Reaches indexStep k 0 := by
  intro k lt
  apply Selected.through (K := k) _ k (Nat.le_refl _)
  intro j hj le
  apply prior j hj
  unfold A at lt
  unfold B
  omega

/-- A least failure B(q) among selected indices gives a least failure
A(q) among all indices, in the original numerical order. -/
theorem least_transfer {q : Nat} (p : 0 < q) (fails : ¬ Reaches indexStep (B q) 0)
    (prior : ∀ j, Selected.H j → j < B q → Reaches indexStep j 0) :
    ¬ Reaches indexStep (A q) 0 ∧ ∀ k, k < A q → Reaches indexStep k 0 := by
  refine ⟨?_, below_A p prior⟩
  rw [← Selected.direct.normalize_reaches_iff, normalize_AH p]
  exact fails

/-- If 9 divides q, A(q) is itself the image of a smaller short branch. -/
theorem excludes_nine {q : Nat} (p : 0 < q) (fails : ¬ Reaches indexStep (B q) 0)
    (prior : ∀ j, Selected.H j → j < B q → Reaches indexStep j 0) :
    ¬ 9 ∣ q := by
  intro hd
  obtain ⟨bad, small⟩ := least_transfer p fails prior
  let s := 8*(q/9)
  have hs : 0 < s := by unfold s; omega
  have lt : A s < A q := by unfold A s; omega
  have e : indexStep (A s) = A q := by rw [index_A hs]; unfold A s; omega
  obtain ⟨t,hit⟩ := small (A s) lt
  cases t with
  | zero => change A s = 0 at hit; unfold A at hit; omega
  | succ t =>
    rw [orbit, e] at hit
    exact bad ⟨t,hit⟩

end Collatz.Shifted
