import Collatz.Basic

/-!
# A well-founded rank only at exceptional visits

A relation is well founded if descent cannot continue forever. Suppose every
positive walk reaches the base or a mark (`Excursion.Covered`). A first return
(`Excursion.FirstReturn`) joins two marks above the cutoff with no base value
or other mark between them. It suffices for convergence to verify the base and
find labels that decrease under a well-founded relation at each such return
(`Excursion.compression`).

<details class="proof" markdown="1">
<summary>Proof</summary>

A path missing the base has another mark after its first mark, because
the same coverage argument applies one step later. Repeating produces
an infinite descending sequence of labels. Well-founded induction
formalizes the contradiction without choosing an infinite list of
witnesses.

</details>

Any positive orbit must first meet the small range or the exceptional
set. From an exceptional value above the cutoff, apply the same
hypothesis to the next iterate. Only returns before the small range
need to decrease the rank.
-/

namespace Collatz.Excursion

/-- The initial hit may occur at time zero. -/
def Covered (E : Nat → Prop) (cutoff : Nat) : Prop :=
  ∀ x, 0 < x → ∃ i, walk i x ≤ cutoff ∨ E (walk i x)

/-- Both endpoints are exceptional and outside the small range.
The time is positive, even when the endpoints coincide. -/
def FirstReturn (E : Nat → Prop) (cutoff x y : Nat) : Prop :=
  cutoff < x ∧ E x ∧ cutoff < y ∧ E y ∧
  ∃ t, 0 < t ∧ walk t x = y ∧
    ∀ i, 0 < i → i < t → cutoff < walk i x ∧ ¬ E (walk i x)

theorem least_time {P : Nat → Prop} (h : ∃ t, P t) :
    ∃ t, P t ∧ ∀ i, i < t → ¬ P i := by
  obtain ⟨t, ht⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases earlier : ∃ i, i < t ∧ P i
    · obtain ⟨i, hi, hp⟩ := earlier
      exact ih i hi hp
    · exact ⟨t, ht, fun i hi hp => earlier ⟨i, hi, hp⟩⟩

variable {E : Nat → Prop} {cutoff : Nat}

/-- A positive exceptional start either reaches the small range or
has a strict first return. No decidability of E is needed. -/
theorem next_visit (hit : Covered E cutoff) {x : Nat} (large : cutoff < x) (ex : E x) :
    (∃ y, 0 < y ∧ y ≤ cutoff ∧ Reaches T x y) ∨
    ∃ y, FirstReturn E cutoff x y := by
  have pos : 0 < x := by omega
  obtain ⟨t, stop, before⟩ := least_time (hit (T x) (T_pos pos))
  by_cases small : walk t (T x) ≤ cutoff
  · exact .inl ⟨_, walk_pos (T_pos pos) t, small, t+1, rfl⟩
  · refine .inr ⟨walk t (T x), large, ex, Nat.lt_of_not_ge small,
      stop.resolve_left small, t+1, Nat.succ_pos _, rfl, ?_⟩
    intro i hi lt
    cases i with
    | zero => omega
    | succ i =>
      have h := before i (by omega)
      exact ⟨Nat.lt_of_not_ge (fun le => h (.inl le)), fun e => h (.inr e)⟩

/-- Once all exceptional starts above the cutoff converge, coverage
transfers their convergence to all positive starts. -/
theorem transfer (hit : Covered E cutoff)
    (small : ∀ x, 0 < x → x ≤ cutoff → Reaches T x 1)
    (exceptional : ∀ x, cutoff < x → E x → Reaches T x 1) :
    CollatzConjecture := by
  apply conjecture_iff.mpr
  intro x pos
  obtain ⟨i, stop⟩ := hit x pos
  apply Reaches.trans (show Reaches T x (walk i x) from ⟨i, rfl⟩)
  by_cases le : walk i x ≤ cutoff
  · exact small _ (walk_pos pos i) le
  · exact exceptional _ (Nat.lt_of_not_ge le) (stop.resolve_left le)

/-- A first-return rank can take values in any well-founded relation.
No comparison is required between successive unmarked positions. -/
theorem compression {α : Sort u} {r : α → α → Prop}
    (label : Nat → α) (wf : WellFounded r) (hit : Covered E cutoff)
    (small : ∀ x, 0 < x → x ≤ cutoff → Reaches T x 1)
    (drop : ∀ x y, FirstReturn E cutoff x y → r (label y) (label x)) :
    CollatzConjecture := by
  apply transfer hit small
  have all : ∀ a, ∀ x, label x = a → cutoff < x → E x → Reaches T x 1 := by
    intro a
    induction a using wf.induction with
    | h a ih =>
      intro x eq large ex
      rcases next_visit hit large ex with ⟨y, pos, le, reach⟩ | ⟨y, ret⟩
      · exact reach.trans (small _ pos le)
      · have down : r (label y) a := eq ▸ drop x y ret
        obtain ⟨_, _, ly, ey, t, _, path, _⟩ := ret
        exact (show Reaches T x y from ⟨t, path⟩).trans (ih _ down y rfl ly ey)
  exact fun x => all _ x rfl

theorem compression32 {α : Sort u} {r : α → α → Prop}
    (label : Nat → α) (wf : WellFounded r) (hit : Covered E 32)
    (small : ∀ x, 0 < x → x ≤ 32 → Reaches T x 1)
    (drop : ∀ x y, FirstReturn E 32 x y → r (label y) (label x)) :
    CollatzConjecture :=
  compression label wf hit small drop

/-- Pure existence of a natural-valued rank is already equivalent to
convergence under the same hypotheses. The forward direction assumes
convergence to choose the least hitting time, so it gives no independent
method for constructing or proving a rank. -/
theorem natural_rank_iff (base : 1 ≤ cutoff) (hit : Covered E cutoff)
    (small : ∀ x, 0 < x → x ≤ cutoff → Reaches T x 1) :
    CollatzConjecture ↔
    ∃ label : Nat → Nat, ∀ x y, FirstReturn E cutoff x y → label y < label x := by
  constructor
  · intro conjecture
    have clock (x : Nat) : ∃ t, (0 < x → walk t x = 1) ∧
        ∀ i, i < t → ¬ (0 < x → walk i x = 1) := by
      apply least_time
      by_cases pos : 0 < x
      · obtain ⟨t, h⟩ := conjecture_iff.mp conjecture x pos
        exact ⟨t, fun _ => h⟩
      · exact ⟨0, fun h => (pos h).elim⟩
    let label := fun x => Classical.choose (clock x)
    refine ⟨label, ?_⟩
    rintro x y ⟨large, _, _, _, t, pos, path, before⟩
    have hx : walk (label x) x = 1 := (Classical.choose_spec (clock x)).1 (by omega)
    have le : t ≤ label x := by
      apply Nat.le_of_not_gt
      intro lt
      by_cases zero : label x = 0
      · rw [zero] at hx
        change x = 1 at hx
        omega
      · have := (before (label x) (by omega) lt).1
        omega
    have hy : walk (label x-t) y = 1 := by
      rw [← path, show walk (label x-t) (walk t x) = walk (t+(label x-t)) x
        from (orbit_add T _ _ _).symm, Nat.add_sub_of_le le, hx]
    apply Nat.lt_of_le_of_lt _ (show label x-t < label x by omega)
    exact Nat.le_of_not_gt fun lt =>
      (Classical.choose_spec (clock y)).2 _ lt (fun _ => hy)
  · rintro ⟨label, drop⟩
    exact compression label Nat.lt_wfRel.wf hit small drop

end Collatz.Excursion
