import CollatzFirstDescent
import Jech.Chapter02.FiniteOrdinalMultiplication

/-! Internal Collatz arithmetic.  No natural-number datatype is used as
the carrier or as an iteration index. -/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def two : V := vsucc one
noncomputable def three : V := vsucc two

theorem two_mem_omega : (two : V) ∈ˢ omega := vsucc_mem_omega positive_one.1
theorem three_mem_omega : (three : V) ∈ˢ omega := vsucc_mem_omega two_mem_omega
theorem two_ne_zero : (two : V) ≠ empty := ne_empty_of_mem (self_mem_vsucc one)
theorem zero_mem_two : (empty : V) ∈ˢ two := mem_vsucc.mpr (Or.inl (self_mem_vsucc empty))
theorem one_mem_two : (one : V) ∈ˢ two := self_mem_vsucc one

theorem mem_two_iff {r : V} : r ∈ˢ (two : V) ↔ r = empty ∨ r = one := by
  constructor
  · intro hr
    rcases mem_vsucc.mp hr with h | h
    · rcases mem_vsucc.mp h with h | h
      · exact (not_mem_empty r h).elim
      · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact zero_mem_two
    · exact one_mem_two

def HalfSpec (n q : V) : Prop :=
  q ∈ˢ (omega : V) ∧
    (n = ordinalMul two q ∨ n = vsucc (ordinalMul two q))

theorem half_exists {n : V} (hn : n ∈ˢ (omega : V)) : ∃ q, HalfSpec n q := by
  obtain ⟨q, r, hq, hr, he, _⟩ := finiteOrdinal_division two_mem_omega two_ne_zero hn
  refine ⟨q, hq, ?_⟩
  rcases mem_two_iff.mp hr with rfl | rfl
  · exact Or.inl (by simpa only [ordinalAdd_zero] using he)
  · exact Or.inr (by simpa only [one, ordinalAdd_one] using he)

noncomputable def half (n : V) : V := by
  classical
  exact if hn : n ∈ˢ (omega : V) then Classical.choose (half_exists hn) else empty

theorem half_spec {n : V} (hn : n ∈ˢ (omega : V)) : HalfSpec n (half n) := by
  classical
  unfold half
  rw [dite_eq_left hn]
  exact Classical.choose_spec (half_exists hn)

theorem half_unique {n q : V} (hn : n ∈ˢ (omega : V)) (hq : HalfSpec n q) :
    half n = q := by
  obtain ⟨p, r, _, hr, _, hu⟩ := finiteOrdinal_division two_mem_omega two_ne_zero hn
  have identify : ∀ a, HalfSpec n a → a = p := by
    intro a ha
    rcases ha.2 with h | h
    · exact (hu a empty ha.1 zero_mem_two (by simpa only [ordinalAdd_zero] using h)).1
    · exact (hu a one ha.1 one_mem_two (by simpa only [one, ordinalAdd_one] using h)).1
  exact (identify _ (half_spec hn)).trans (identify q hq).symm

def Even (n : V) : Prop := n = ordinalMul two (half n)

theorem odd_form {n : V} (hn : n ∈ˢ (omega : V)) (he : ¬ Even n) :
    n = vsucc (ordinalMul two (half n)) :=
  (half_spec hn).2.resolve_left he

noncomputable def ordinary (n : V) : V := by
  classical
  exact if Even n then half n else vsucc (ordinalMul three n)

noncomputable def shortcut (n : V) : V := by
  classical
  exact if Even n then half n else vsucc (vsucc (ordinalMul three (half n)))

theorem half_positive_of_even {n : V} (hn : Positive n) (he : Even n) :
    Positive (half n) := by
  refine ⟨(half_spec hn.1).1, ?_⟩
  intro hz
  apply hn.2
  change n = ordinalMul two (half n) at he
  simpa only [hz, ordinalMul_zero] using he

theorem ordinary_positive {n : V} (hn : Positive n) : Positive (ordinary n) := by
  classical
  unfold ordinary
  split
  · next he => exact half_positive_of_even hn he
  · exact ⟨vsucc_mem_omega (ordinalMul_mem_omega three_mem_omega hn.1),
      ne_empty_of_mem (self_mem_vsucc _)⟩

theorem shortcut_positive {n : V} (hn : Positive n) : Positive (shortcut n) := by
  classical
  unfold shortcut
  split
  · next he => exact half_positive_of_even hn he
  · exact ⟨vsucc_mem_omega (vsucc_mem_omega
      (ordinalMul_mem_omega three_mem_omega (half_spec hn.1).1)),
      ne_empty_of_mem (self_mem_vsucc _)⟩

noncomputable def ordinaryGraph : V := boundedGraph positiveCarrier positiveCarrier ordinary
noncomputable def shortcutGraph : V := boundedGraph positiveCarrier positiveCarrier shortcut

theorem ordinaryGraph_isFunctionFrom :
    IsFunctionFrom (ordinaryGraph : V) positiveCarrier positiveCarrier :=
  boundedGraph_isFunctionFrom (fun _ hn => mem_positiveCarrier.mpr
    (ordinary_positive (mem_positiveCarrier.mp hn)))

theorem shortcutGraph_isFunctionFrom :
    IsFunctionFrom (shortcutGraph : V) positiveCarrier positiveCarrier :=
  boundedGraph_isFunctionFrom (fun _ hn => mem_positiveCarrier.mpr
    (shortcut_positive (mem_positiveCarrier.mp hn)))

theorem ordinary_firstDescent_iff_terminates :
    FirstDescent (ordinary : V → V) ↔ TerminatesEverywhere (ordinary : V → V) :=
  firstDescent_iff_terminates ordinary (fun _ hn => ordinary_positive hn)

theorem shortcut_firstDescent_iff_terminates :
    FirstDescent (shortcut : V → V) ↔ TerminatesEverywhere (shortcut : V → V) :=
  firstDescent_iff_terminates shortcut (fun _ hn => shortcut_positive hn)

theorem ordinary_stopped_wellFounded_iff_terminates :
    IsWellFoundedOn (StoppedEdge (ordinary : V → V)) positiveCarrier ↔
      TerminatesEverywhere (ordinary : V → V) :=
  stopped_wellFounded_iff_terminates ordinary (fun _ hn => ordinary_positive hn)

theorem shortcut_stopped_wellFounded_iff_terminates :
    IsWellFoundedOn (StoppedEdge (shortcut : V → V)) positiveCarrier ↔
      TerminatesEverywhere (shortcut : V → V) :=
  stopped_wellFounded_iff_terminates shortcut (fun _ hn => shortcut_positive hn)

theorem two_mul_succ {q : V} (hq : q ∈ˢ (omega : V)) :
    ordinalMul (two : V) (vsucc q) = vsucc (vsucc (ordinalMul two q)) := by
  rw [ordinalMul_succ _ (ordinal_natural hq)]
  change ordinalAdd (ordinalMul two q) (vsucc (vsucc empty)) = _
  rw [ordinalAdd_succ _ ordinal_empty.succ, ordinalAdd_succ _ ordinal_empty, ordinalAdd_zero]

theorem three_mul_succ {q : V} (hq : q ∈ˢ (omega : V)) :
    ordinalMul (three : V) (vsucc q) = vsucc (vsucc (vsucc (ordinalMul three q))) := by
  rw [ordinalMul_succ _ (ordinal_natural hq)]
  change ordinalAdd (ordinalMul three q) (vsucc (vsucc (vsucc empty))) = _
  rw [ordinalAdd_succ _ ordinal_empty.succ.succ,
    ordinalAdd_succ _ ordinal_empty.succ, ordinalAdd_succ _ ordinal_empty, ordinalAdd_zero]

theorem half_two_mul {q : V} (hq : q ∈ˢ (omega : V)) :
    half (ordinalMul (two : V) q) = q :=
  half_unique (ordinalMul_mem_omega two_mem_omega hq) ⟨hq, Or.inl rfl⟩

theorem even_two_mul {q : V} (hq : q ∈ˢ (omega : V)) : Even (ordinalMul (two : V) q) := by
  unfold Even
  rw [half_two_mul hq]

theorem ordinary_two_mul {q : V} (hq : q ∈ˢ (omega : V)) :
    ordinary (ordinalMul (two : V) q) = q := by
  classical
  rw [ordinary, ite_eq_left (even_two_mul hq), half_two_mul hq]

theorem shortcut_two_mul {q : V} (hq : q ∈ˢ (omega : V)) :
    shortcut (ordinalMul (two : V) q) = q := by
  classical
  rw [shortcut, ite_eq_left (even_two_mul hq), half_two_mul hq]

theorem ordinary_eq_shortcut_of_even {n : V} (he : Even n) : ordinary n = shortcut n := by
  classical
  rw [ordinary, shortcut, ite_eq_left he, ite_eq_left he]

/-- The odd ordinary value is exactly twice the shortcut value.  This
establishes the advertised `(3*n+1)/2` interpretation of the shortcut. -/
theorem odd_ordinary_eq_two_shortcut {n : V} (hn : Positive n) (he : ¬ Even n) :
    ordinary n = ordinalMul two (shortcut n) := by
  classical
  have hq := (half_spec hn.1).1
  have hm := ordinalMul_mem_omega three_mem_omega hq
  rw [ordinary, shortcut, ite_eq_right he, ite_eq_right he,
    two_mul_succ (vsucc_mem_omega hm), two_mul_succ hm,
    ordinalMul_left_comm_finite two_mem_omega three_mem_omega hq]
  exact (congrArg (fun m => vsucc (ordinalMul three m)) (odd_form hn.1 he)).trans
    (congrArg vsucc (three_mul_succ (ordinalMul_mem_omega two_mem_omega hq)))

theorem odd_ordinary_even {n : V} (hn : Positive n) (he : ¬ Even n) :
    Even (ordinary n) := by
  rw [odd_ordinary_eq_two_shortcut hn he]
  exact even_two_mul (shortcut_positive hn).1

theorem odd_two_steps {n : V} (hn : Positive n) (he : ¬ Even n) :
    ordinary (ordinary n) = shortcut n := by
  rw [odd_ordinary_eq_two_shortcut hn he, ordinary_two_mul (shortcut_positive hn).1]

theorem odd_ordinary_ne_one {n : V} (hn : Positive n) (he : ¬ Even n) : ordinary n ≠ one := by
  classical
  intro h
  have h1 : vsucc (ordinalMul three n) = vsucc (empty : V) := by
    simpa only [ordinary, ite_eq_right he, one] using h
  have hm : ordinalMul (three : V) n = empty := by
    have hmem : ordinalMul (three : V) n ∈ˢ vsucc (empty : V) :=
      h1 ▸ self_mem_vsucc (ordinalMul three n)
    rcases mem_vsucc.mp hmem with hbad | heq
    · exact (not_mem_empty _ hbad).elim
    · exact heq
  exact ordinalMul_ne_zero (ordinal_natural three_mem_omega)
    (ne_empty_of_mem (self_mem_vsucc two)) (ordinal_natural hn.1) hn.2 hm

theorem ordinary_reaches_shortcut {n : V} (hn : Positive n) : Reaches ordinary n (shortcut n) := by
  classical
  by_cases he : Even n
  · rw [← ordinary_eq_shortcut_of_even he]
    exact reaches_step ordinary n
  · have h := reaches_trans (reaches_step ordinary n) (reaches_step ordinary (ordinary n))
    rw [odd_two_steps hn he] at h
    exact h

theorem reaches_after_first_step {H : V → V} {a b : V} (hab : Reaches H a b)
    (hne : a ≠ b) : Reaches H (H a) b := by
  obtain ⟨k, hk, he⟩ := hab
  have hk0 : k ≠ empty := by
    intro hz
    rw [hz, iterate_zero] at he
    exact hne he
  obtain ⟨j, hj, rfl⟩ := natural_is_successor hk hk0
  refine ⟨j, hj, ?_⟩
  rw [iterate_shift H a hj, ← iterate_succ H a hj]
  exact he

theorem ordinary_reaches_of_shortcut {n : V} (hn : Positive n) :
    Reaches shortcut n one → Reaches ordinary n one := by
  rintro ⟨k, hk, he⟩
  have main : Reaches ordinary n (iterate shortcut n k) := by
    apply natural_induction (fun j => Reaches ordinary n (iterate shortcut n j)) _ _ hk
    · rw [iterate_zero]
      exact reaches_refl ordinary n
    · intro j hj ih
      rw [iterate_succ shortcut n hj]
      exact reaches_trans ih (ordinary_reaches_shortcut
        (iterate_positive shortcut (fun _ h => shortcut_positive h) hn hj))
  rw [he] at main
  exact main

theorem shortcut_reaches_of_ordinary {n : V} (hn : Positive n) :
    Reaches ordinary n one → Reaches shortcut n one := by
  classical
  rintro ⟨k, hk, he⟩
  have main : ∀ a, Positive a → iterate ordinary a k = one → Reaches shortcut a one := by
    apply natural_induction
      (fun j => ∀ a, Positive a → iterate ordinary a j = one → Reaches shortcut a one) _ _ hk
    · intro a _ h1
      rw [iterate_zero] at h1
      rw [h1]
      exact reaches_refl shortcut one
    · intro j hj ih a ha h1
      rw [iterate_succ ordinary a hj, ← iterate_shift ordinary a hj] at h1
      have ht := ih (ordinary a) (ordinary_positive ha) h1
      by_cases heven : Even a
      · rw [ordinary_eq_shortcut_of_even heven] at ht
        exact reaches_trans (reaches_step shortcut a) ht
      · have htail := reaches_after_first_step ht (odd_ordinary_ne_one ha heven)
        rw [← ordinary_eq_shortcut_of_even (odd_ordinary_even ha heven), odd_two_steps ha heven] at htail
        exact reaches_trans (reaches_step shortcut a) htail
  exact main n hn he

/-- The ordinary and shortcut maps have exactly the same basin of one,
pointwise on the internal positive carrier. -/
theorem ordinary_shortcut_basin_iff {n : V} (hn : Positive n) :
    Reaches ordinary n one ↔ Reaches shortcut n one :=
  ⟨shortcut_reaches_of_ordinary hn, ordinary_reaches_of_shortcut hn⟩

theorem ordinary_shortcut_basin_eq : basin (ordinary : V → V) = basin (shortcut : V → V) := by
  apply ext
  intro n
  rw [mem_basin, mem_basin]
  constructor
  · rintro ⟨hn, ht⟩
    exact ⟨hn, (ordinary_shortcut_basin_iff hn).mp ht⟩
  · rintro ⟨hn, ht⟩
    exact ⟨hn, (ordinary_shortcut_basin_iff hn).mpr ht⟩

theorem half_one : half (one : V) = empty := by
  apply half_unique positive_one.1
  refine ⟨empty_mem_omega, Or.inr ?_⟩
  rw [ordinalMul_zero]
  rfl

theorem one_not_even : ¬ Even (one : V) := by
  unfold Even
  rw [half_one, ordinalMul_zero]
  exact positive_one.2

theorem half_three : half (three : V) = one := by
  apply half_unique three_mem_omega
  refine ⟨positive_one.1, Or.inr ?_⟩
  rw [show (one : V) = vsucc empty from rfl, ordinalMul_one (ordinal_natural two_mem_omega)]
  rfl

theorem three_not_even : ¬ Even (three : V) := by
  unfold Even
  rw [half_three, show (one : V) = vsucc empty from rfl,
    ordinalMul_one (ordinal_natural two_mem_omega)]
  exact Ne.symm (natural_ne_vsucc two_mem_omega)

theorem ordinary_three : ordinary (three : V) = vnat 10 := by
  classical
  have h3 : ordinalMul (three : V) three = vsucc (vsucc (vsucc (ordinalMul three two))) :=
    three_mul_succ two_mem_omega
  have h2 : ordinalMul (three : V) two = vsucc (vsucc (vsucc (ordinalMul three one))) :=
    three_mul_succ positive_one.1
  rw [ordinary, ite_eq_right three_not_even, h3, h2]
  rw [show (one : V) = vsucc empty from rfl, ordinalMul_one (ordinal_natural three_mem_omega)]
  rfl

theorem shortcut_three : shortcut (three : V) = vnat 5 := by
  classical
  rw [shortcut, ite_eq_right three_not_even, half_three,
    show (one : V) = vsucc empty from rfl, ordinalMul_one (ordinal_natural three_mem_omega)]
  rfl

theorem ordinary_one : ordinary (one : V) = vnat 4 := by
  classical
  rw [ordinary, ite_eq_right one_not_even,
    show (one : V) = vsucc empty from rfl, ordinalMul_one (ordinal_natural three_mem_omega)]
  rfl

theorem shortcut_one : shortcut (one : V) = two := by
  classical
  rw [shortcut, ite_eq_right one_not_even, half_one, ordinalMul_zero]
  rfl

end CollatzOrdinal

#print axioms CollatzOrdinal.half_unique
#print axioms CollatzOrdinal.ordinaryGraph_isFunctionFrom
#print axioms CollatzOrdinal.shortcutGraph_isFunctionFrom
#print axioms CollatzOrdinal.ordinary_firstDescent_iff_terminates
#print axioms CollatzOrdinal.shortcut_firstDescent_iff_terminates
#print axioms CollatzOrdinal.ordinary_shortcut_basin_eq
#print axioms CollatzOrdinal.ordinary_three
#print axioms CollatzOrdinal.shortcut_three
