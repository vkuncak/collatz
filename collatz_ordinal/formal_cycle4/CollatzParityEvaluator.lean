import CollatzAffineExamples
import Jech.Chapter02.FiniteSequenceFolds
import Jech.Chapter02.ArithmeticExercises
import Jech.Chapter02.GeometricOrders

/-!
# An internal finite parity-word affine evaluator

A parity word is an internal function graph into the ordinal two. Its
coefficient history is a finite recursion graph in omega x omega, with
set-coded ordered pairs as states.  Evaluation is total from the finite
word and length, independently of any Collatz-termination statement.
-/

set_option autoImplicit false
set_option warningAsError true

namespace CollatzOrdinal

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

noncomputable def coefficientCarrier : V := prod omega omega

noncomputable def parityAffineUpdate (word i state : V) : V := by
  classical
  exact if value word i = empty then state else
    kpair (ordinalMul three (pairFirst state))
      (ordinalAdd (ordinalMul three (pairSecond state)) (ordinalPower two i))

theorem parityAffineUpdate_mem (word : V) {i state : V}
    (hi : i ∈ˢ (omega : V)) (hs : state ∈ˢ (coefficientCarrier : V)) :
    parityAffineUpdate word i state ∈ˢ (coefficientCarrier : V) := by
  classical
  obtain ⟨A, hA, b, hb, rfl⟩ := mem_prod.mp hs
  unfold parityAffineUpdate
  split
  · exact kpair_mem_prod.mpr ⟨hA, hb⟩
  · rw [pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_prod.mpr ⟨ordinalMul_mem_omega three_mem_omega hA,
      ordinalAdd_mem_omega (ordinalMul_mem_omega three_mem_omega hb)
        (ordinalPower_mem_omega two_mem_omega hi)⟩

noncomputable def parityAffineStepGraph (word length : V) : V :=
  boundedGraph (prod length coefficientCarrier) coefficientCarrier
    (fun p => parityAffineUpdate word (pairFirst p) (pairSecond p))

theorem parityAffineStepGraph_isFunctionFrom (word : V) {length : V}
    (hk : length ∈ˢ (omega : V)) :
    IsFunctionFrom (parityAffineStepGraph word length)
      (prod length coefficientCarrier) coefficientCarrier := by
  apply boundedGraph_isFunctionFrom
  intro p hp
  obtain ⟨i, hi, state, hs, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact parityAffineUpdate_mem word (omega_transitive length i hk hi) hs

theorem parityAffineStepGraph_value (word : V) {length i state : V}
    (hk : length ∈ˢ (omega : V)) (hi : i ∈ˢ length)
    (hs : state ∈ˢ (coefficientCarrier : V)) :
    value (parityAffineStepGraph word length) (kpair i state) =
      parityAffineUpdate word i state := by
  unfold parityAffineStepGraph
  rw [value_boundedGraph (kpair_mem_prod.mpr ⟨hi, hs⟩)]
  · rw [pairFirst_kpair, pairSecond_kpair]
  · rw [pairFirst_kpair, pairSecond_kpair]
    exact parityAffineUpdate_mem word (omega_transitive length i hk hi) hs

theorem coefficient_initial_mem :
    kpair (one : V) empty ∈ˢ (coefficientCarrier : V) :=
  kpair_mem_prod.mpr ⟨positive_one.1, empty_mem_omega⟩

noncomputable def wordAffineHistory (word length : V) : V :=
  finiteRecursionGraph coefficientCarrier (parityAffineStepGraph word length)
    (kpair one empty) length

theorem wordAffineHistory_isFunctionFrom (word : V) {length : V}
    (hk : length ∈ˢ (omega : V)) :
    IsFunctionFrom (wordAffineHistory word length) (vsucc length) coefficientCarrier :=
  finiteRecursionGraph_isFunctionFrom hk coefficient_initial_mem
    (parityAffineStepGraph_isFunctionFrom word hk)

theorem wordAffineHistory_zero (word : V) {length : V}
    (hk : length ∈ˢ (omega : V)) :
    value (wordAffineHistory word length) empty = kpair one empty :=
  value_finiteRecursionGraph_zero hk coefficient_initial_mem
    (parityAffineStepGraph_isFunctionFrom word hk)

theorem wordAffineHistory_succ (word : V) {length i : V}
    (hk : length ∈ˢ (omega : V)) (hi : i ∈ˢ length) :
    value (wordAffineHistory word length) (vsucc i) =
      parityAffineUpdate word i (value (wordAffineHistory word length) i) := by
  have hs := function_value_mem (wordAffineHistory_isFunctionFrom word hk)
    (mem_vsucc.mpr (Or.inl hi))
  exact (value_finiteRecursionGraph_succ hk coefficient_initial_mem
    (parityAffineStepGraph_isFunctionFrom word hk) hi).trans
    (parityAffineStepGraph_value word hk hi hs)

noncomputable def wordMultiplier (word length i : V) : V :=
  pairFirst (value (wordAffineHistory word length) i)

noncomputable def wordOffset (word length i : V) : V :=
  pairSecond (value (wordAffineHistory word length) i)

theorem wordCoefficients_mem_omega (word : V) {length i : V}
    (hk : length ∈ˢ (omega : V)) (hi : i ∈ˢ vsucc length) :
    wordMultiplier word length i ∈ˢ (omega : V) ∧ wordOffset word length i ∈ˢ (omega : V) := by
  have hs := function_value_mem (wordAffineHistory_isFunctionFrom word hk) hi
  obtain ⟨A, hA, b, hb, he⟩ := mem_prod.mp hs
  unfold wordMultiplier wordOffset
  rw [he, pairFirst_kpair, pairSecond_kpair]
  exact ⟨hA, hb⟩

theorem wordMultiplier_zero (word : V) {length : V}
    (hk : length ∈ˢ (omega : V)) : wordMultiplier word length empty = one := by
  unfold wordMultiplier
  rw [wordAffineHistory_zero word hk, pairFirst_kpair]

theorem wordOffset_zero (word : V) {length : V}
    (hk : length ∈ˢ (omega : V)) : wordOffset word length empty = empty := by
  unfold wordOffset
  rw [wordAffineHistory_zero word hk, pairSecond_kpair]

theorem wordMultiplier_succ_even (word : V) {length i : V}
    (hk : length ∈ˢ (omega : V)) (hi : i ∈ˢ length) (hbit : value word i = empty) :
    wordMultiplier word length (vsucc i) = wordMultiplier word length i := by
  classical
  unfold wordMultiplier
  rw [wordAffineHistory_succ word hk hi, parityAffineUpdate, ite_eq_left hbit]

theorem wordOffset_succ_even (word : V) {length i : V}
    (hk : length ∈ˢ (omega : V)) (hi : i ∈ˢ length) (hbit : value word i = empty) :
    wordOffset word length (vsucc i) = wordOffset word length i := by
  classical
  unfold wordOffset
  rw [wordAffineHistory_succ word hk hi, parityAffineUpdate, ite_eq_left hbit]

theorem wordMultiplier_succ_odd (word : V) {length i : V}
    (hk : length ∈ˢ (omega : V)) (hi : i ∈ˢ length) (hbit : value word i ≠ empty) :
    wordMultiplier word length (vsucc i) = ordinalMul three (wordMultiplier word length i) := by
  classical
  unfold wordMultiplier
  rw [wordAffineHistory_succ word hk hi, parityAffineUpdate, ite_eq_right hbit, pairFirst_kpair]

theorem wordOffset_succ_odd (word : V) {length i : V}
    (hk : length ∈ˢ (omega : V)) (hi : i ∈ˢ length) (hbit : value word i ≠ empty) :
    wordOffset word length (vsucc i) =
      ordinalAdd (ordinalMul three (wordOffset word length i)) (ordinalPower two i) := by
  classical
  unfold wordOffset
  rw [wordAffineHistory_succ word hk hi, parityAffineUpdate, ite_eq_right hbit, pairSecond_kpair]

/-- An internal finite word has exact domain length and values zero/one.
The semantic guard checks its prescribed parity at each actual iterate.
This is a finite-prefix requirement, not a termination assumption. -/
def GuardedParityWord (word length n : V) : Prop :=
  IsFunctionFrom word length two ∧
    ∀ i, i ∈ˢ length → (value word i = empty ↔ Even (iterate shortcut n i))

noncomputable def actualParityBit (n i : V) : V := by
  classical
  exact if Even (iterate shortcut n i) then empty else one

theorem actualParityBit_mem_two (n i : V) : actualParityBit n i ∈ˢ (two : V) := by
  classical
  unfold actualParityBit
  split
  · exact zero_mem_two
  · exact one_mem_two

/-- Every prescribed finite prefix has an internal parity word.  This
graph reads only those finitely indexed iterates; it does not search for
descent or for a hit of one. -/
noncomputable def actualParityWord (n length : V) : V :=
  boundedGraph length two (actualParityBit n)

theorem actualParityWord_isFunctionFrom (n length : V) :
    IsFunctionFrom (actualParityWord n length) length two :=
  boundedGraph_isFunctionFrom (fun i _ => actualParityBit_mem_two n i)

theorem actualParityWord_value {n length i : V} (hi : i ∈ˢ length) :
    value (actualParityWord n length) i = actualParityBit n i :=
  value_boundedGraph hi (actualParityBit_mem_two n i)

theorem actualParityWord_guarded (n length : V) :
    GuardedParityWord (actualParityWord n length) length n := by
  classical
  refine ⟨actualParityWord_isFunctionFrom n length, ?_⟩
  intro i hi
  rw [actualParityWord_value hi, actualParityBit]
  by_cases he : Even (iterate shortcut n i)
  · rw [ite_eq_left he]
    exact ⟨fun _ => he, fun _ => rfl⟩
  · rw [ite_eq_right he]
    exact ⟨fun h => (positive_one.2 h).elim, fun h => (he h).elim⟩

theorem shortcut_odd_affine_equation {n : V} (hn : Positive n) (hodd : ¬ Even n) :
    AffineEquation three one two n (shortcut n) := by
  classical
  have h := odd_ordinary_eq_two_shortcut hn hodd
  rw [ordinary, ite_eq_right hodd] at h
  unfold AffineEquation affineNumerator
  rw [one, ordinalAdd_one]
  exact h.symm

/-- Every internal prefix satisfies its evaluator's exact affine equation
whenever the word matches all prescribed actual parities. -/
theorem parity_word_affine_prefix {word length n j : V}
    (hk : length ∈ˢ (omega : V)) (hn : Positive n)
    (hguard : GuardedParityWord word length n) (hj : j ∈ˢ vsucc length) :
    AffineEquation (wordMultiplier word length j) (wordOffset word length j)
      (ordinalPower two j) n (iterate shortcut n j) := by
  classical
  have hjw := omega_transitive (vsucc length) j (vsucc_mem_omega hk) hj
  have main : ∀ q, q ∈ˢ (omega : V) → q ∈ˢ vsucc length →
      AffineEquation (wordMultiplier word length q) (wordOffset word length q)
        (ordinalPower two q) n (iterate shortcut n q) := by
    intro q hq
    apply natural_induction (fun q => q ∈ˢ vsucc length →
      AffineEquation (wordMultiplier word length q) (wordOffset word length q)
        (ordinalPower two q) n (iterate shortcut n q)) _ _ hq
    · intro _
      rw [wordMultiplier_zero word hk, wordOffset_zero word hk, ordinalPower_zero, iterate_zero]
      unfold AffineEquation affineNumerator
      rw [ordinalAdd_zero]
      rfl
    · intro i hi ih hsi
      have hik : i ∈ˢ length := by
        rcases mem_vsucc.mp hsi with h | h
        · exact (ordinal_natural hk).transitive (vsucc i) i h (self_mem_vsucc i)
        · exact h ▸ self_mem_vsucc i
      have hip : i ∈ˢ vsucc length := mem_vsucc.mpr (Or.inl hik)
      have hc := wordCoefficients_mem_omega word hk hip
      have hD := ordinalPower_mem_omega two_mem_omega hi
      have hx := iterate_positive shortcut (fun _ h => shortcut_positive h) hn hi
      have hy := shortcut_positive hx
      have hfirst := ih hip
      by_cases hbit : value word i = empty
      · have heven := (hguard.2 i hik).mp hbit
        have hcomp := affine_equation_compose hc.1 hc.2 hD positive_one.1 empty_mem_omega
          two_mem_omega hn.1 hx.1 hy.1 hfirst (shortcut_even_affine_equation hx heven)
        rw [wordMultiplier_succ_even word hk hik hbit, wordOffset_succ_even word hk hik hbit,
          ordinalPower_succ _ (ordinal_natural hi), iterate_succ shortcut n hi]
        unfold AffineEquation affineNumerator at hcomp ⊢
        rw [one, ordinalMul_one_left (ordinal_natural hc.1),
          ordinalMul_one_left (ordinal_natural hc.2), ordinalMul_zero, ordinalAdd_zero] at hcomp
        exact hcomp
      · have hodd : ¬ Even (iterate shortcut n i) := fun h => hbit ((hguard.2 i hik).mpr h)
        have hcomp := affine_equation_compose hc.1 hc.2 hD three_mem_omega positive_one.1
          two_mem_omega hn.1 hx.1 hy.1 hfirst (shortcut_odd_affine_equation hx hodd)
        rw [wordMultiplier_succ_odd word hk hik hbit, wordOffset_succ_odd word hk hik hbit,
          ordinalPower_succ _ (ordinal_natural hi), iterate_succ shortcut n hi]
        unfold AffineEquation affineNumerator at hcomp ⊢
        rw [one, ordinalMul_one (ordinal_natural hD)] at hcomp
        exact hcomp
  exact main j hjw hj

theorem parity_word_affine_equation {word length n : V}
    (hk : length ∈ˢ (omega : V)) (hn : Positive n)
    (hguard : GuardedParityWord word length n) :
    AffineEquation (wordMultiplier word length length) (wordOffset word length length)
      (ordinalPower two length) n (iterate shortcut n length) :=
  parity_word_affine_prefix hk hn hguard (self_mem_vsucc length)

theorem actual_parity_affine_equation {length n : V}
    (hk : length ∈ˢ (omega : V)) (hn : Positive n) :
    AffineEquation (wordMultiplier (actualParityWord n length) length length)
      (wordOffset (actualParityWord n length) length length)
      (ordinalPower two length) n (iterate shortcut n length) :=
  parity_word_affine_equation hk hn (actualParityWord_guarded n length)

/-- The prior endpoint theorem now consumes a proved finite-word evaluator
identity rather than an assumed affine identity.  The semantic parity guard
and the lower-bound condition remain explicit class obligations. -/
theorem guarded_parity_word_class_descent {word length m : V} {eligible : V → Prop}
    (hk : length ∈ˢ (omega : V)) (hk0 : length ≠ empty)
    (hm : m ∈ˢ (omega : V)) (hword : IsFunctionFrom word length two)
    (hbase : affineNumerator (wordMultiplier word length length)
      (wordOffset word length length) m ∈ˢ ordinalMul (ordinalPower two length) m)
    (hlower : ∀ n, Positive n → eligible n → m ⊆ˢ n)
    (hmatch : ∀ n, Positive n → eligible n →
      ∀ i, i ∈ˢ length → (value word i = empty ↔ Even (iterate shortcut n i))) :
    ∀ n, Positive n → eligible n →
      ∃ j, j ∈ˢ (omega : V) ∧ j ≠ empty ∧ iterate shortcut n j ∈ˢ n := by
  have hc := wordCoefficients_mem_omega word hk (self_mem_vsucc length)
  apply shortcut_affine_firstDescent_on_class hc.1 hc.2
    (ordinalPower_mem_omega two_mem_omega hk) hm hk hk0 hbase hlower
  intro n hn he
  exact parity_word_affine_equation hk hn ⟨hword, hmatch n hn he⟩

end CollatzOrdinal

#print axioms CollatzOrdinal.wordAffineHistory_isFunctionFrom
#print axioms CollatzOrdinal.parity_word_affine_equation
#print axioms CollatzOrdinal.guarded_parity_word_class_descent
