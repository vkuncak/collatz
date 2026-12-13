import CollatzAnalysis.Shift
import Collatz.SharedPrefix

/-!
# From random multipliers to actual bit lengths

The auxiliary randomness was only a way to count. Here we use the
deterministic set of multipliers 3^(-m) for m in an arbitrary full
period, then recover distinct integer starts and their words.
-/

namespace CollatzAnalysis

open Finset Collatz Collatz.SharedPrefix Collatz.Coordinated Collatz.WordGrowth

/-- The set of binary residue classes of the shifted starts after adjoining the
common prefix to each suffix. -/
def roots (P : ℕ) (W : Finset (List Bool)) :=
  W.image (fun w => root (lead P ++ w))

/-- Every word in the family has length $L$ with exactly $e$ falls. -/
def Suffixes (L e : ℕ) (W : Finset (List Bool)) : Prop :=
  ∀ w ∈ W, w.length = L ∧ rises w + e = L

theorem root_set {L P e : ℕ} {W : Finset (List Bool)} (p : 0 < P)
    (words : Suffixes L e W) :
    (roots P W).card = W.card ∧
    (∀ R ∈ roots P W, R < 2^(L+P)) ∧ (∀ R ∈ roots P W, 2^P ∣ R+1) := by
  have both (R : ℕ) (mem : R ∈ roots P W) : R < 2^(L+P) ∧ 2^P ∣ R+1 := by
    obtain ⟨w,ok,rfl⟩ := mem_image.mp mem
    have h := family p (words w ok).1
    exact ⟨h.1,h.2.1⟩
  refine ⟨?_,fun R h => (both R h).1,fun R h => (both R h).2⟩
  apply card_image_of_injOn
  intro w hw v hv h
  exact root_inj p ((words w hw).1.trans (words v hv).1.symm) h

/-- Reconstruct a starting integer from a shifted residue and the number $m$ of initial rises. -/
def start (L P m R : ℕ) := 2^m*(slope (L+P) m*R % 2^(L+P))-1

/-- Keep the roots whose transformed residues fall inside the required size window. -/
def selected (L P m : ℕ) (W : Finset (List Bool)) :=
  (roots P W).filter (fun R => window (2^(L+P)) (2^L) R (slope (L+P) m))

/-- Convert the selected residues to the set of actual starting integers. -/
def starts (L P m : ℕ) (W : Finset (List Bool)) :=
  (selected L P m W).image (start L P m)

theorem starts_card {L P e : ℕ} {W : Finset (List Bool)} (p : 0 < P)
    (h : 3 ≤ L+P) (words : Suffixes L e W) (m : ℕ) :
    (starts L P m W).card =
      hits (window (2^(L+P)) (2^L)) (roots P W) (slope (L+P) m) := by
  apply card_image_of_injOn
  intro R hr S hs eq
  obtain ⟨rm,rl,_⟩ := mem_filter.mp hr
  obtain ⟨sm,sl,_⟩ := mem_filter.mp hs
  have ok := (root_set p words).2.1
  have a := (slope_spec h m).2.1
  have cop : Nat.Coprime (2^(L+P)) (slope (L+P) m) :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr a)).pow_left _
  apply Nat.ModEq.eq_of_lt_of_lt _ (ok _ rm) (ok _ sm)
  apply Nat.ModEq.cancel_left_of_coprime cop
  have pp := Nat.two_pow_pos m
  have rhi := Nat.mul_pos pp (show 0 < slope (L+P) m * R % 2^(L+P) by omega)
  have shi := Nat.mul_pos pp (show 0 < slope (L+P) m * S % 2^(L+P) by omega)
  unfold start at eq
  exact Nat.eq_of_mul_eq_mul_left pp (by omega)

theorem starts_spec {L P e m : ℕ} {W : Finset (List Bool)} (p : 0 < P)
    (h : 3 ≤ L+P) (words : Suffixes L e W) {x : ℕ} (mem : x ∈ starts L P m W) :
    bits (m+L+2) x ∧ falls (m+(L+P)) x = e+1 ∧
    ∃ w ∈ W, matchesWord (walk m x) (lead P ++ w) := by
  obtain ⟨R,hr,rfl⟩ := mem_image.mp mem
  obtain ⟨rm,lo,hi⟩ := mem_filter.mp hr
  obtain ⟨w,hw,rfl⟩ := mem_image.mp rm
  obtain ⟨len,cnt⟩ := words w hw
  obtain ⟨band,matchw,paid⟩ := trajectory p len cnt (slope_spec h m).2.2 rfl lo hi
  exact ⟨band,paid,w,hw,matchw⟩

/-- A length is exceptional when fewer than half the hits predicted
for the smaller interval occur in the actual, larger interval. -/
def exceptions (L P : ℕ) (W : Finset (List Bool)) (I : Finset ℕ) :=
  I.filter (fun m => 2*2^P*(starts L P m W).card < W.card)

theorem rare_trials {L P e : ℕ} {W : Finset (List Bool)}
    (low : 1 ≤ L) (high : 2 ≤ P) (words : Suffixes L e W)
    {C : ℕ} (I : Finset ℕ) (width : ∀ m ∈ I, C ≤ m ∧ m < C + 2^(L+P-2)) :
    W.card * (exceptions L P W I).card ≤ 8*2^P*2^(L+P-2) := by
  have p : 0 < P := by omega
  have h : 3 ≤ L+P := by omega
  obtain ⟨num,valid,common⟩ := root_set p words
  have good := fun (m : ℕ) (_ : m ∈ I) =>
    And.intro (slope_spec h m).2.1 (slope_spec h m).1
  have distinct : Set.InjOn (slope (L+P)) I := by
    intro i mi j mj eq
    exact slope_distinct h (width i mi).1 (width i mi).2 (width j mj).1 (width j mj).2 eq
  have b := few_misses low high (roots P W) I _ valid common good distinct
  have id : exceptions L P W I =
      misses (2^(L+P)) (2^L) (2^P) (roots P W) I (slope (L+P)) := by
    ext m
    simp only [exceptions,misses,mem_filter,num,starts_card p h words]
  dsimp only at b
  rw [num,← id] at b
  have half : 2^(L+P)/2 = 2*2^(L+P-2) := by
    have q : 2^(L+P) = 4*2^(L+P-2) := by
      rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
    omega
  rw [half] at b
  exact b.trans (by apply le_of_eq; ring)

/-- The finite counting theorem. A fixed family of suffixes works
in every full period, with multiplicity of starts measured in the
original binary band. -/
theorem many_starts {L P e : ℕ} {W : Finset (List Bool)}
    (low : 1 ≤ L) (high : 2 ≤ P) (words : Suffixes L e W) (C : ℕ) :
    let period := 2^(L+P-2)
    ∃ bad : Finset ℕ, W.card * bad.card ≤ 8*2^P*period ∧
      ∀ m : ℕ, C ≤ m → m < C+period → m ∉ bad →
        ∃ X : Finset ℕ, W.card ≤ 2*2^P*X.card ∧
          ∀ x ∈ X, bits (m+L+2) x ∧ falls (m+(L+P)) x = e+1 ∧
            ∃ w ∈ W, matchesWord (walk m x) (lead P ++ w) := by
  let I := Ico C (C+2^(L+P-2))
  refine ⟨exceptions L P W I,rare_trials low high words (C:=C) I
    (fun _ hi => mem_Ico.mp hi),?_⟩
  intro m lo hi notBad
  have mem : m ∈ I := mem_Ico.mpr ⟨lo,hi⟩
  exact ⟨starts L P m W,le_of_not_gt (fun h => notBad (mem_filter.mpr ⟨mem,h⟩)),
    fun x hx => starts_spec (by omega) (by omega) words hx⟩

end CollatzAnalysis
