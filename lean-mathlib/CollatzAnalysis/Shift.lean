module

public import CollatzAnalysis.Variance

/-!
# Paying for a temporary translate with a common prefix

The actual search has a multiplier but no translation. When all
the roots are −1 modulo B, the high part of the translation can
be absorbed **simultaneously for all of them**. The low part fits
in the difference between two nested intervals.
-/

@[expose] public section

namespace CollatzAnalysis

open Finset

/-- Multiplying $R$ by $a$ modulo $Q$ puts the result strictly between $2D$ and $4D$. -/
def window (Q D R a : ℕ) : Prop := 2*D < a*R%Q ∧ a*R%Q < 4*D

instance (Q D R a : ℕ) : Decidable (window Q D R a) := by unfold window; infer_instance

/-- Adjust the multiplier by the part of the translation divisible by $D$. -/
def moved (Q D a b : ℕ) : ℕ := (a+D*(b/D))%Q

/-- Replace the multiplier coordinate with the adjusted one while retaining the translation. -/
def translateSeed (Q D a b : ℕ) : Seed := (moved Q D a b/2,b)

theorem moved_odd {D Q a : ℕ} (even : 2 ∣ D) (div : D ∣ Q)
    (odd : a%2=1) (b : ℕ) : moved Q D a b % 2 = 1 := by
  rw [moved,Nat.mod_mod_of_dvd _ (dvd_trans even div),Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left even _),odd]

theorem translate_mem {D Q a b : ℕ} (even : 2 ∣ D) (div : D ∣ Q)
    (odd : a%2=1) (low : b < Q) : translateSeed Q D a b ∈ seeds Q := by
  have p := moved_odd even div odd b
  have lt : moved Q D a b < Q := Nat.mod_lt _ (by omega)
  exact seeds_mem.mpr ⟨show moved Q D a b / 2 < Q / 2 by omega,low⟩

theorem translate_id {D B Q R a : ℕ} (den : Q=D*B) (even : 2 ∣ D)
    (common : B ∣ R+1) (odd : a%2=1) (b : ℕ) :
    hashed Q R (translateSeed Q D a b) = (a*R+b%D)%Q := by
  have p := moved_odd even (show D ∣ Q from ⟨_,den⟩) odd b
  change ((2*(moved Q D a b/2)+1)*R+b)%Q=_
  rw [show 2*(moved Q D a b/2)+1 = moved Q D a b by omega,moved]
  have h := ((Nat.mod_modEq (a+D*(b/D)) Q).mul_right R).add_right b
  have eq : (a+D*(b/D))*R+b = (a*R+b%D) + D*(R+1)*(b/D) := by
    have z := Nat.mod_add_div b D
    linarith only [z]
  have mult : Q ∣ D*(R+1)*(b/D) := dvd_mul_of_dvd_left
    (den.symm ▸ Nat.mul_dvd_mul_left _ common) _
  rw [eq] at h
  exact h.trans (by simpa using (Nat.modEq_zero_iff_dvd.mpr mult).add_left (a*R+b%D))

theorem absorb_shift {D B Q R a b : ℕ} (den : Q=D*B) (even : 2 ∣ D)
    (common : B ∣ R+1) (odd : a%2=1) (room : 4*D ≤ Q) (p : 0 < D)
    (hit : event Q D R (translateSeed Q D a b)) :
    window Q D R a := by
  unfold event inBin at hit
  rw [translate_id den even common odd,← Nat.mod_add_mod] at hit
  have u := Nat.mod_lt (a*R) (show 0 < Q by omega)
  have q := Nat.mod_lt b p
  by_cases c : a*R % Q + b%D < Q
  · rw [Nat.mod_eq_of_lt c] at hit
    unfold window; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hit
    omega

theorem translate_inj {D Q a b c d : ℕ} (even : 2 ∣ D) (div : D ∣ Q)
    (oa : a%2=1) (oc : c%2=1) (la : a < Q) (lc : c < Q)
    (eq : translateSeed Q D a b = translateSeed Q D c d) : a=c ∧ b=d := by
  obtain ⟨h,rfl⟩ := Prod.mk.inj eq
  have same : moved Q D a b = moved Q D c b := by
    have := moved_odd even div oa b
    have := moved_odd even div oc b
    omega
  exact ⟨(Nat.ModEq.add_right_cancel' _ same).eq_of_lt_of_lt la lc,rfl⟩

/-- The parameters whose window contains fewer than the required share of the roots in $S$. -/
def misses (Q D B : ℕ) (S I : Finset ℕ) (a : ℕ → ℕ) :=
  I.filter fun m => 2*B*hits (window Q D) S (a m) < S.card

theorem miss_injection {D B Q : ℕ} (den : Q=D*B) (even : 2 ∣ D)
    (room : 4*D ≤ Q) (p : 0 < D)
    (S I : Finset ℕ) (a : ℕ → ℕ)
    (common : ∀ R ∈ S, B ∣ R+1)
    (good : ∀ m ∈ I, a m%2=1 ∧ a m<Q)
    (distinct : Set.InjOn a I) :
    (misses Q D B S I a).card * Q ≤ (poor (event Q D) S (seeds Q) B).card := by
  have div : D ∣ Q := ⟨_,den⟩
  rw [show (misses Q D B S I a).card * Q = ((misses Q D B S I a) ×ˢ range Q).card by
    rw [card_product,card_range]]
  apply card_le_card_of_injOn (fun z => translateSeed Q D (a z.1) z.2)
  · intro z hz
    obtain ⟨bad,b⟩ := mem_product.mp hz
    obtain ⟨i,lt⟩ := mem_filter.mp bad
    have odd := (good _ i).1
    apply mem_filter.mpr
    refine ⟨translate_mem even div odd (mem_range.mp b),?_⟩
    apply lt_of_le_of_lt _ lt
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro R hr
    obtain ⟨s,hit⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨s,absorb_shift den even (common _ s) odd room p hit⟩
  · intro z hz w hw eq
    have zi := (mem_filter.mp (mem_product.mp hz).1).1
    have wi := (mem_filter.mp (mem_product.mp hw).1).1
    obtain ⟨ma,ba⟩ := good _ zi
    obtain ⟨mb,bb⟩ := good _ wi
    obtain ⟨h1,h2⟩ := translate_inj even div ma mb ba bb eq
    exact Prod.ext (distinct zi wi h1) h2

/-- The argument needs only a common low prefix, and distinct
odd multipliers in the chosen interval. A full orbit of powers
of 3 will give Q/4 such multipliers. -/
theorem few_misses {L P : ℕ} (low : 1 ≤ L) (high : 2 ≤ P)
    (S I : Finset ℕ) (a : ℕ → ℕ)
    (valid : ∀ R ∈ S, R < 2^(L+P)) (common : ∀ R ∈ S, 2^P ∣ R+1)
    (good : ∀ m ∈ I, a m%2=1 ∧ a m<2^(L+P))
    (distinct : Set.InjOn a I) :
    let Q := 2^(L+P)
    S.card * (misses Q (2^L) (2^P) S I a).card ≤ 4*2^P*(Q/2) := by
  let Q := 2^(L+P)
  have room : 4*2^L ≤ Q := by
    rw [mul_comm]
    unfold Q
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) high)
  have even : 2 ∣ 2^L := Nat.pow_dvd_pow 2 low
  have inj := miss_injection (pow_add 2 L P) even room (by positivity) S I a common good distinct
  have h := (Nat.mul_le_mul_left S.card inj).trans (few_poor_seeds high S valid)
  rw [seeds_card,← mul_assoc,← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

end CollatzAnalysis
