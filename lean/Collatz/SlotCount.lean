import Std

/-!
# Counting marked indices by available slots

Imagine assigning each marked input to a later date with limited
capacity. A date with capacity $c$ has slots numbered $0$ through
$c-1$. It suffices to give each mark some slot and prove two distinct
marks cannot claim the same slot. The total number of marks is then
at most the sum of the capacities. This elementary counting argument
is independent of Collatz.

Each date j has cap j slots. A marked index may have several possible
slots. The bound only needs that one slot cannot serve distinct indices.
-/

namespace Collatz.SlotCount

/-- Sum over the indices 0 through t−1. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => total f t + f t

theorem total_add (f g : Nat → Nat) (t : Nat) :
    total (fun i => f i + g i) t = total f t + total g t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [total, ih]; omega

@[simp] theorem total_const (c t : Nat) : total (fun _ => c) t = t*c := by
  induction t with
  | zero => simp [total]
  | succ t ih => rw [total, ih, Nat.succ_mul]

theorem total_mono {f g : Nat → Nat} {t : Nat} (le : ∀ i < t, f i ≤ g i) :
    total f t ≤ total g t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [total, total]
    exact Nat.add_le_add (ih fun i hi => le i (by omega)) (le t (by omega))

theorem total_swap (f : Nat → Nat → Nat) (t u : Nat) :
    total (fun i => total (f i) u) t = total (fun j => total (fun i => f i j) t) u := by
  induction u with
  | zero => simp [total]
  | succ u ih => simp only [total, total_add, ih]

/-- Number of marked indices in [0,t). -/
def count (P : Nat → Prop) [DecidablePred P] (t : Nat) : Nat :=
  total (fun i => if P i then 1 else 0) t

theorem count_succ (P : Nat → Prop) [DecidablePred P] (t : Nat) :
    count P (t+1) = count P t + (if P t then 1 else 0) := rfl

theorem count_eq (P : Nat → Prop) [DecidablePred P] (t : Nat) :
    count P t = ((List.range t).filter (fun i => decide (P i))).length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases p : P t <;> simp [count_succ, List.range_succ, ih, p]

theorem term_le_total (f : Nat → Nat) {i t : Nat} (hi : i < t) : f i ≤ total f t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [total]
    by_cases e : i = t
    · subst i; omega
    have := ih (by omega)
    omega

theorem count_le_one {P : Nat → Prop} [DecidablePred P] (t : Nat)
    (unique : ∀ {i i'}, P i → P i' → i = i') : count P t ≤ 1 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [count_succ]
    by_cases p : P t
    · have z : count P t ≤ total (fun _ => 0) t := by
        apply total_mono
        intro i hi
        have ne : ¬ P i := fun h => Nat.ne_of_lt hi (unique h p)
        simp [ne]
      simp at z
      simp [p, z]
    · simpa [p] using ih

/-- Bound marked indices by the sum of the capacities. The relation
need not be decidable and need not specify a unique choice of slot. -/
theorem count_le {P : Nat → Prop} [DecidablePred P] {t u : Nat}
    {cap : Nat → Nat} {R : Nat → Nat → Nat → Prop}
    (cover : ∀ i < t, P i → ∃ j < u, ∃ d < cap j, R i j d)
    (unique : ∀ {i i' j d}, R i j d → R i' j d → i = i') :
    count P t ≤ total cap u := by
  classical
  let a := fun i j d => if R i j d then 1 else 0
  calc
    count P t ≤ total (fun i => total (fun j => total (a i j) (cap j)) u) t := by
      apply total_mono
      intro i hi
      split
      · rename_i p
        obtain ⟨j,hj,d,hd,r⟩ := cover i hi p
        apply Nat.le_trans _ (term_le_total _ hj)
        apply Nat.le_trans _ (term_le_total _ hd)
        simp [a, r]
      · exact Nat.zero_le _
    _ = total (fun j => total (fun i => total (a i j) (cap j)) t) u :=
      total_swap (fun i j => total (a i j) (cap j)) t u
    _ ≤ total cap u := by
      apply total_mono
      intro j _
      rw [total_swap (fun i => a i j)]
      have eq : total (fun _ => 1) (cap j) = cap j := by simp
      apply Nat.le_trans _ (Nat.le_of_eq eq)
      apply total_mono
      intro d _
      exact count_le_one (P := fun i => R i j d) t (fun h h' => unique h h')

end Collatz.SlotCount
