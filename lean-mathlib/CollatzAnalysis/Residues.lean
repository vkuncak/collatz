import CollatzAnalysis.Progressions

/-!
# All initial classes at the same length

A union bound charges at most a factor of G in the exceptional
fraction. Each of the G classes then has the full multiplicity.
-/

namespace CollatzAnalysis

open Finset Collatz Collatz.SharedPrefix Collatz.WordGrowth Collatz.Coordinated

/-- A large finite collection of starts in the required residue class realizes the
specified suffix data. -/
def InClass (L P e m G r : ℕ) (W : Finset (List Bool)) : Prop :=
  ∃ X : Finset ℕ, W.card ≤ 2*2^P*X.card ∧ ∀ x ∈ X,
    Inner G (m+L) x ∧ x%G=r ∧ falls m x=0 ∧ falls (m+(L+P)) x=e+1 ∧
      ∃ w ∈ W, matchesWord (walk m x) (lead P ++ w)

theorem in_class {L P G u i m e r : ℕ} {W : Finset (List Bool)}
    (p : 0<P) (h : 3≤L+P) (room : 8*G ≤ 2^P) (inv : G*u ≡ 1 [MOD 2^(L+P)])
    (words : Suffixes L e W) (idx : i<G) (lt : r<G)
    (res : 2^(m+L)*i ≡ r+1 [MOD G])
    (many : W.card ≤ 2*2^P*hits (window (2^(L+P)) (2^L)) (roots P W)
      (adjusted L P G u i m)) :
    InClass L P e m G r W := by
  let Y := (roots P W).filter fun R => window (2^(L+P)) (2^L) R (adjusted L P G u i m)
  have data (R : ℕ) (mem : R ∈ Y) :=
    original_hit inv idx room ((root_set p words).2.2 R (mem_filter.mp mem).1)
      (mem_filter.mp mem).2
  have inj : Set.InjOn (start L P m) Y := by
    intro R hr S hs eq
    have ok := (root_set p words).2.1
    have a := (slope_spec h m).2.1
    have cop : Nat.Coprime (2^(L+P)) (slope (L+P) m) :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr a)).pow_left _
    apply Nat.ModEq.eq_of_lt_of_lt _ (ok _ (mem_filter.mp hr).1) (ok _ (mem_filter.mp hs).1)
    apply Nat.ModEq.cancel_left_of_coprime cop
    have pp := Nat.two_pow_pos m
    have rhi := Nat.mul_pos pp (data R hr).1
    have shi := Nat.mul_pos pp (data S hs).1
    unfold start at eq
    exact Nat.eq_of_mul_eq_mul_left pp (by omega)
  refine ⟨Y.image (start L P m),by rw [card_image_of_injOn inj]; exact many,?_⟩
  intro x hx
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hx
  obtain ⟨positive,lo,hi,modG⟩ := data R hr
  obtain ⟨inner,modr,init⟩ := original_start lt lo hi modG res
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp hr).1
  obtain ⟨len,count⟩ := words w hw
  have full : (lead P ++ w).length=L+P := by
    rw [List.length_append,(leading p).1,len,add_comm]
  obtain ⟨ok,hc⟩ := transfer full (slope_spec h m).2.2 rfl positive
  rw [rises_append,(leading p).2.1] at hc
  exact ⟨inner,modr,init,by unfold start; rw [falls,hc]; omega,w,hw,ok⟩

theorem all_classes {L P e G : ℕ} {W : Finset (List Bool)}
    (low : 1≤L) (high : 2≤P) (room : 8*G ≤ 2^P) (odd : Odd G)
    (words : Suffixes L e W) (C : ℕ) :
    let F := 2^(L+P-2)
    ∃ bad : Finset ℕ, W.card * bad.card ≤ G*8*2^P*F ∧
      ∀ m : ℕ, C ≤ m → m < C+F → m ∉ bad → ∀ r : ℕ, r<G → InClass L P e m G r W := by
  let Q := 2^(L+P)
  let F := 2^(L+P-2)
  let I := Ico C (C+F)
  have p : 0<P := by omega
  have h : 3≤L+P := by omega
  have cop := Nat.coprime_two_left.mpr odd
  obtain ⟨u,_,inv⟩ := solve_residue (cop.pow_left (L+P)) (by positivity) 1
  let A := fun i => adjusted L P G u i
  let lost := fun i => misses Q (2^L) (2^P) (roots P W) I (A i)
  let bad := (range G).biUnion lost
  have half : Q/2=2*F := by
    have eq : Q=4*F := by
      unfold Q F
      rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
    omega
  obtain ⟨num,valid,common⟩ := root_set p words
  have loss (i : ℕ) : W.card*(lost i).card ≤ 8*2^P*F := by
    have good := fun (m : ℕ) (_ : m ∈ I) => adjusted_odd low high inv i m
    have distinct : Set.InjOn (A i) I := by
      intro j hj k hk eq
      exact adjusted_injective h inv i (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
        (mem_Ico.mp hk).1 (mem_Ico.mp hk).2 eq
    have b := few_misses low high (roots P W) I _ valid common good distinct
    change (roots P W).card*(lost i).card ≤ 4*2^P*(Q/2) at b
    rw [num,half] at b
    exact b.trans (by apply le_of_eq; ring)
  refine ⟨bad,?_,?_⟩
  · calc
      _ ≤ W.card * ∑ i ∈ range G, (lost i).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range G, W.card*(lost i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ range G, 8*2^P*F := sum_le_sum (fun i _ => loss i)
      _ = _ := by simp only [sum_const,card_range,smul_eq_mul]; ring
  intro m lo hi ok r lt
  obtain ⟨i,idx,res⟩ := solve_residue (cop.symm.pow_right (m+L)) (by omega) (r+1)
  apply in_class p h room inv words idx lt res
  by_contra! fail
  apply ok
  refine mem_biUnion.mpr ⟨i,mem_range.mpr idx,mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,?_⟩⟩
  rw [num]
  exact fail

end CollatzAnalysis
