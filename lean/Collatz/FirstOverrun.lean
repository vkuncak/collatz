import Collatz.Gap
import Collatz.ExcursionRank

/-!
# The first input exceeding a cumulative deadline

Call $n>0$ fresh for a budget $D$ (`Gap.Fresh`) if it has no meeting with a
smaller positive start in the first $D(n)$ steps of **both** walks, including
time zero. Suppose a nondecreasing function $F$ bounds the time to 1 from
every fresh input. Here $F$ is a time allowance, unrelated to the index map of
Chapter 2.

Assign each $x$ a charge $F(x2^{2D(x)})+D(x)+2$ (`Gap.charge`). Summing these
charges for $1\le x\le n$ (`Gap.total`) gives a deadline for **every**
positive $n$ (`Gap.reduce`). If any input exceeded its deadline, the least
such input would have to be fresh. The assumed bound rules this out.
-/

namespace Collatz.Gap

/-- The extra allowance at $x$, using the local time estimate $F$ and the lookahead $D$. -/
def charge (F D : Nat → Nat) (x : Nat) : Nat :=
  F (x * 2^(D x + D x)) + D x + 2

/-- The initial allowance $c$ plus the charges for every positive start up to the given index. -/
def total (F D : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => c
  | n+1 => total F D c n + charge F D (n+1)

theorem growing (F D : Nat → Nat) (c : Nat) {m n : Nat} (le : m ≤ n) :
    total F D c m ≤ total F D c n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; omega

/-- No smaller start meets the protected prefix, even asynchronously.
Every positive start that meets it within D n steps on its own clock
also misses its own F deadline. -/
def Protected (F D : Nat → Nat) (n : Nat) : Prop :=
  ∀ m i u, 0 < m → i ≤ D n → walk i n = walk u m →
    n ≤ m ∧ (u ≤ D n → Late m (F m))

theorem first {F D : Nat → Nat} (mon : ∀ a b, a ≤ b → F a ≤ F b)
    {c : Nat} (miss : ∃ x, 0 < x ∧ Late x (total F D c x)) :
    ∃ n, 0 < n ∧ Late n (total F D c n) ∧ Protected F D n := by
  obtain ⟨n,⟨pos,late⟩,prior⟩ := Excursion.least_time miss
  refine ⟨n,pos,late,?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  let n := k+1
  let b := total F D c k + F (n * 2^(D n + D n))
  have late' : Late n (b + D n + 2) := by
    change Late (k+1) _ at late
    rw [total,charge,← Nat.add_assoc,← Nat.add_assoc] at late
    exact late
  have small : ∀ m, 0 < m → m < n → Done m b := by
    intro m pm lt
    have le := growing F D c (show m ≤ k from Nat.le_of_lt_succ lt)
    have d : Done m (total F D c m) :=
      Classical.byContradiction (fun h => prior m lt ⟨pm,(late_iff ..).mpr h⟩)
    obtain ⟨t,ht,e⟩ := d
    exact ⟨t, Nat.le_trans (Nat.le_trans ht le) (Nat.le_add_right _ _), e⟩
  intro m i u hm hi meet
  refine ⟨no_smaller pos late' small hm hi meet,?_⟩
  intro hu j lj
  have h := mon _ _ (bounded hi hu meet)
  exact inherited late' hi meet j
    (Nat.le_trans (Nat.le_trans lj h) (Nat.le_add_left _ _))

/-- In particular no smaller integer occurs during the protected prefix. -/
theorem floor {F D : Nat → Nat} {n : Nat} (pos : 0 < n) (h : Protected F D n)
    {i : Nat} (le : i ≤ D n) : n ≤ walk i n :=
  (h _ i 0 (walk_pos pos i) le rfl).1

/-- Finite competitor test. Both clocks here are bounded. -/
def Fresh (D : Nat → Nat) (n : Nat) : Prop :=
  0 < n ∧ ∀ m < n, 0 < m → ∀ i < D n + 1, ∀ u < D n + 1, walk i n ≠ walk u m

instance (D : Nat → Nat) (n : Nat) : Decidable (Fresh D n) := by
  unfold Fresh
  infer_instance

theorem Protected.fresh {F D : Nat → Nat} {n : Nat} (p : Protected F D n) (pos : 0 < n) :
    Fresh D n := by
  refine ⟨pos,?_⟩
  intro m lt hm i hi u _ e
  exact Nat.not_le_of_gt lt (p m i u hm (by omega) e).1

/-- A time bound on the finite survivor set gives a global time bound
even without a separate hypothesis about cycles. -/
theorem reduce {F D : Nat → Nat} (mon : ∀ a b, a ≤ b → F a ≤ F b)
    (localBound : ∀ n, Fresh D n → Done n (F n)) :
    ∀ x, 0 < x → Done x (total F D 0 x) := by
  intro x hx
  apply Classical.byContradiction
  intro h
  obtain ⟨n,pos,_,p⟩ := first mon (D := D) (c := 0)
    ⟨x,hx,(late_iff ..).mpr h⟩
  have late := (p n 0 0 pos (Nat.zero_le _) rfl).2 (Nat.zero_le _)
  exact (late_iff ..).mp late (localBound n (p.fresh pos))

end Collatz.Gap
