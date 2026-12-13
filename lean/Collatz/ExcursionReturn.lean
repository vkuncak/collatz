import Collatz.Excursion
import Collatz.ExcursionRank
import Collatz.Prefix

/-!
# Executable return map for the ordered parity test

The executable jump (`Excursion.jump`) takes one shortcut step and then scans
for the next mark or value at most 32. The finite budget comes from
`Excursion.deadline`. On reaching a new mark we ask the label to decrease.
Reaching the base ends the test.

Existence of **some** natural-number label decreasing on all these marked
jumps is equivalent to the conjecture (`Excursion.nat_iff`). One direction can
use the actual remaining time if convergence is known. For a proof in the
other direction we still need a label with a justified decrease.
-/

namespace Collatz.Excursion

theorem covered : Covered Exceptional 32 := by
  intro x hx
  obtain ⟨i,_,hit⟩ := deadline hx
  exact ⟨i,hit⟩

private theorem small (x : Nat) (hx : 0 < x) (le : x ≤ 32) : Reaches T x 1 :=
  Prefix.reaches20 x hx (by omega)

/-- A bounded scan including the initial point. -/
def scan : Nat → Nat → Nat
  | 0, x => x
  | fuel+1, x =>
    if x ≤ 32 ∨ Exceptional x then x else scan fuel (T x)

private theorem scan_first {t fuel x : Nat} (le : t ≤ fuel)
    (endpt : walk t x ≤ 32 ∨ Exceptional (walk t x))
    (before : ∀ i, i < t → 32 < walk i x ∧ ¬ Exceptional (walk i x)) :
    scan fuel x = walk t x := by
  induction t generalizing x fuel with
  | zero =>
    change x ≤ 32 ∨ Exceptional x at endpt
    cases fuel with
    | zero => rfl
    | succ fuel => rw [scan,ite_eq_left endpt]; rfl
  | succ t ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have start : 32 < x ∧ ¬ Exceptional x := before 0 (Nat.succ_pos _)
      have out : ¬ (x ≤ 32 ∨ Exceptional x) :=
        fun h => h.elim (Nat.not_le_of_gt start.1) start.2
      rw [scan,ite_eq_right out]
      exact ih (x := T x) (by omega) endpt
        (fun i hi => before (i+1) (Nat.succ_lt_succ hi))

/-- From an exceptional input, return the next exceptional value
or the first value in the verified base, whichever comes first. -/
def jump (x : Nat) : Nat := scan (budget (T x)) (T x)

theorem jump_spec {x : Nat} (ex : Exceptional x) :
    ∃ t, 0 < t ∧ t ≤ 1 + budget (T x) ∧ walk t x = jump x ∧
      (jump x ≤ 32 ∨ Exceptional (jump x)) ∧
      ∀ i, 0 < i → i < t → 32 < walk i x ∧ ¬ Exceptional (walk i x) := by
  have hx : 0 < x := Nat.lt_trans (by decide) ex.1
  let y := T x
  obtain ⟨m,stop,prior⟩ := least_time (covered y (T_pos hx))
  obtain ⟨j,budget_j,hit⟩ := deadline (T_pos hx)
  have le : m ≤ budget y :=
    Nat.le_trans (Nat.le_of_not_gt fun lt => prior j lt hit) budget_j
  have before : ∀ i, i < m → 32 < walk i y ∧ ¬ Exceptional (walk i y) := by
    intro i lt
    exact ⟨Nat.lt_of_not_le (fun b => prior i lt (Or.inl b)),
           fun b => prior i lt (Or.inr b)⟩
  have arr : jump x = walk m y := scan_first le stop before
  refine ⟨m+1,Nat.succ_pos _,by change m ≤ budget (T x) at le; omega,
    arr.symm,arr.symm ▸ stop,?_⟩
  intro i pos lt
  cases i with
  | zero => omega
  | succ i => exact before i (Nat.lt_of_succ_lt_succ lt)

theorem jump_first {x y : Nat} (ret : FirstReturn Exceptional 32 x y) :
    jump x = y := by
  obtain ⟨_,ex,_,ey,t,pt,reach,before⟩ := ret
  obtain ⟨s,ps,_,arr,stop,prior⟩ := jump_spec ex
  rcases Nat.lt_trichotomy s t with lt|eq|gt
  · have h := before s ps lt
    rw [arr] at h
    exact False.elim (stop.elim (Nat.not_le_of_gt h.1) h.2)
  · rw [← arr,eq,reach]
  · have h := (prior t pt gt).2
    rw [reach] at h
    exact False.elim (h ey)

universe u

/-- A decrease is needed only for jumps that end above the base. -/
theorem criterion {α : Sort u} {r : α → α → Prop} (label : Nat → α) (wf : WellFounded r)
    (drop : ∀ x, Exceptional x → 32 < jump x → r (label (jump x)) (label x)) :
    CollatzConjecture := by
  apply compression32 label wf covered small
  intro x y ret
  have e := jump_first ret
  rw [← e]
  exact drop x ret.2.1 (e.symm ▸ ret.2.2.1)

theorem nat_iff : CollatzConjecture ↔
    ∃ label : Nat → Nat, ∀ x, Exceptional x → 32 < jump x → label (jump x) < label x := by
  constructor
  · intro c
    obtain ⟨label,drop⟩ := (natural_rank_iff (by decide) covered small).mp c
    refine ⟨label,?_⟩
    intro x ex big
    obtain ⟨t,p,_,e,h,b⟩ := jump_spec ex
    exact drop _ _ ⟨ex.1,ex,big,h.resolve_left (Nat.not_le_of_gt big),t,p,e,b⟩
  · rintro ⟨label,drop⟩
    exact criterion label Nat.lt_wfRel.wf drop

end Collatz.Excursion
