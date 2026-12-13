import Collatz.Residues
import Collatz.IndexHits

/-!
# A second return map, now on six index classes

Now take $P$ to mean membership in the six classes (`GoodIndex`). One step on
this smaller section (`sixStep`) may take several steps of $F$, each covering
several steps of $T$. Keep track of which clock measures a waiting time.

We can number the accepted indices $6,9,15,18,24,26,33,\ldots$ consecutively
from 1, reserving 0 for termination. To step on these labels (`packedStep`),
recover the old index (`expandSix`), apply the return map and convert back
(`labelSix`).
-/

namespace Collatz

/-- The index $k$ leaves remainder $6,9,15,18,24$ or $26$ modulo 27. Its section
value is $27k+20$. -/
def GoodIndex (k : Nat) : Prop :=
  k % 27 = 6 ∨ k % 27 = 9 ∨ k % 27 = 15 ∨
  k % 27 = 18 ∨ k % 27 = 24 ∨ k % 27 = 26

instance (k : Nat) : Decidable (GoodIndex k) := by unfold GoodIndex; infer_instance

theorem good_iff (k : Nat) : GoodIndex k ↔ InSix (point k) := by
  unfold GoodIndex InSix point
  omega

theorem good_hits : IndexHits GoodIndex := by
  intro x hx no
  obtain ⟨t,hit⟩ := reaches_six hx no
  refine ⟨t,hit.inS,(good_iff _).mpr ?_⟩
  rwa [point_index hit.inS]

theorem good_recurrent {k : Nat} (hk : ¬ Reaches indexStep k 0) (n : Nat) :
    ∃ i, n < i ∧ GoodIndex (orbit indexStep i k) := good_hits.tails hk n

theorem good_cycle {k : Nat} (hk : 0 < k) (hp : Periodic indexStep k) :
    ∃ i, 0 < i ∧ GoodIndex (orbit indexStep i k) := good_hits.cycle hk hp 0

theorem good_sufficient :
    (∀ k, GoodIndex k → Reaches indexStep k 0) ↔ CollatzConjecture :=
  good_hits.conjecture

/-- First positive return, expressed in the original indices. -/
def sixStep := good_hits.step

theorem sixStep_spec (k : Nat) :
    0 < good_hits.gap k ∧ sixStep k = orbit indexStep (good_hits.gap k) k ∧
    (sixStep k = 0 ∨ GoodIndex (sixStep k)) ∧
    ∀ i, 0 < i → i < good_hits.gap k →
      ¬(orbit indexStep i k = 0 ∨ GoodIndex (orbit indexStep i k)) :=
  good_hits.spec k

private def offset (i : Nat) : Nat :=
  if i = 0 then 6 else if i = 1 then 9 else if i = 2 then 15 else
  if i = 3 then 18 else if i = 4 then 24 else 26

private def slot (r : Nat) : Nat :=
  if r = 6 then 0 else if r = 9 then 1 else if r = 15 then 2 else
  if r = 18 then 3 else if r = 24 then 4 else 5

/-- Unpack the positive labels 1,2,... as 6,9,15,18,24,26,33,... -/
def expandSix : Nat → Nat
  | 0 => 0
  | n+1 => 27*(n/6) + offset (n%6)

/-- Used on zero and on the six admissible classes only. -/
def labelSix (k : Nat) : Nat :=
  if k = 0 then 0 else 6*(k/27) + slot (k%27) + 1

theorem expandSix_mem {n : Nat} (hn : 0 < n) : GoodIndex (expandSix n) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold GoodIndex expandSix offset
    split <;> repeat' first | omega | split

theorem expandSix_zero (n : Nat) : expandSix n = 0 ↔ n = 0 := by
  by_cases e : n = 0
  · subst n; decide
  · have h := expandSix_mem (n:=n) (by omega)
    unfold GoodIndex at h
    omega

theorem label_expand (n : Nat) : labelSix (expandSix n) = n := by
  cases n with
  | zero => rfl
  | succ n =>
    have go (i : Nat) (hi : i < 6) : slot (offset i) = i ∧
        0 < offset i ∧ offset i < 27 := by
      unfold offset
      split <;> repeat' first | split | (simp [slot]; omega) | omega
    have s := go (n%6) (Nat.mod_lt n (by decide))
    rw [expandSix,labelSix,ite_eq_right (by omega)]
    rw [show (27*(n/6) + offset (n%6))%27 = offset (n%6) by omega,s.1]
    omega

theorem expand_label {k : Nat} (mem : k = 0 ∨ GoodIndex k) :
    expandSix (labelSix k) = k := by
  by_cases e : k = 0
  · subst k; rfl
  have h : offset (slot (k%27)) = k%27 ∧ slot (k%27) < 6 := by
    rcases mem.resolve_left e with a | a | a | a | a | a <;> rw [a] <;> decide
  rw [labelSix,ite_eq_right e,expandSix]
  rw [show (6*(k/27)+slot (k%27))%6 = slot (k%27) by omega,h.1]
  omega

/-- The induced dynamics on consecutive natural labels with absorbing zero. -/
def packedStep (n : Nat) : Nat := labelSix (sixStep (expandSix n))

theorem packed_zero : packedStep 0 = 0 := by
  change labelSix (good_hits.step 0) = 0
  rw [good_hits.step_zero]; rfl

theorem packed_commutes (n : Nat) : expandSix (packedStep n) = sixStep (expandSix n) :=
  expand_label (sixStep_spec _).2.2.1

theorem packed_orbit (n i : Nat) :
    expandSix (orbit packedStep i n) = orbit sixStep i (expandSix n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => rw [orbit, ih, packed_commutes, orbit]

theorem packed_reaches (n : Nat) :
    Reaches packedStep n 0 ↔ Reaches indexStep (expandSix n) 0 := by
  rw [← good_hits.reaches]
  unfold Reaches
  apply exists_congr
  intro i
  rw [← expandSix_zero, packed_orbit]
  rfl

theorem packed_periodic (n : Nat) :
    Periodic packedStep n ↔ Periodic indexStep (expandSix n) := by
  have h : Periodic packedStep n ↔ Periodic sixStep (expandSix n) := by
    unfold Periodic
    apply exists_congr
    intro i
    rw [← packed_orbit]
    exact and_congr_right (fun _ =>
      ⟨fun e => congrArg expandSix e, fun e => by
        have := congrArg labelSix e
        simpa only [label_expand] using this⟩)
  have mem : expandSix n = 0 ∨ GoodIndex (expandSix n) := by
    by_cases e : n = 0
    · exact .inl ((expandSix_zero n).mpr e)
    · exact .inr (expandSix_mem (by omega))
  rw [h,sixStep,good_hits.periodic,and_iff_right mem]

theorem packed_conjecture_iff :
    (∀ n, Reaches packedStep n 0) ↔ CollatzConjecture := by
  constructor
  · intro h
    apply good_sufficient.mp
    intro k hk
    have c := (packed_reaches _).mp (h (labelSix k))
    rwa [expand_label (.inr hk)] at c
  · intro h n
    exact (packed_reaches _).mpr (index_conjecture_iff.mpr h _)

end Collatz
