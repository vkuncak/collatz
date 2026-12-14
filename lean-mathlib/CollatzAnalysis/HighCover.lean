import CollatzAnalysis.Ballot
import Collatz.ThreeHigh

/-!
# Cover the large entries, allowing several witnesses

At time i = m−l, a word with s rises contributes exactly
b·2^(l+1) destinations. If one reaches the cutoff b·3^h
then 2^(l+1)·3^s > 3^h. This test also retains every
penultimate value whose successor reaches the cutoff.
We can therefore put the final column in the same cover.
-/

namespace CollatzAnalysis.Near

open Collatz Collatz.FirstRows Collatz.ResidueProduct Table Finset
open scoped Classical

def level (i s : ℕ) := (words i).filter (fun w => ones w=s)

theorem mem_level {i s : ℕ} {w : Word} :
    w ∈ level i s ↔ w.length=i ∧ ones w=s := by simp only [level,mem_filter,mem_words]

theorem level_size (i s : ℕ) : (level i s).card=i.choose s := by
  induction i generalizing s with
  | zero =>
    cases s with
    | zero =>
      have q : level 0 0 = {[]} := by
        ext w
        rw [mem_level,List.length_eq_zero_iff,mem_singleton]
        exact ⟨And.left,by rintro rfl; exact ⟨rfl,rfl⟩⟩
      simp [q]
    | succ s =>
      have q : level 0 (s+1) = ∅ := by
        ext w
        simp [mem_level,ones]
        rintro rfl
        simp
      simp [q]
  | succ i ih =>
    cases s with
    | zero =>
      have d : level (i+1) 0 = (level i 0).image (false::·) := by
        ext w
        cases w with
        | nil => simp [mem_level]
        | cons b w => cases b <;> simp [mem_level,ones_rise,ones_fall]
      rw [d,card_image_of_injective _ (by simp [Function.Injective]),ih,Nat.choose_zero_right,
        Nat.choose_zero_right]
    | succ s =>
      have d : level (i+1) (s+1) = (level i s).image (true::·) ∪
          (level i (s+1)).image (false::·) := by
        ext w
        cases w with
        | nil => simp [mem_level]
        | cons b w => cases b <;> simp [mem_level,ones_rise,ones_fall]
      rw [d,card_union_of_disjoint (by simp [disjoint_left]),
        card_image_of_injective _ (by simp [Function.Injective]),
        card_image_of_injective _ (by simp [Function.Injective]),ih,ih,Nat.choose_succ_succ]

def eligible (i l h : ℕ) := (range (i+1)).filter fun s => 3^h<2^(l+1)*3^s

def candidates (b i l h : ℕ) :=
  (eligible i l h).biUnion fun s =>
    ((level i s) ×ˢ range (b*2^(l+1))).image fun x => endpoint x.1 x.2

theorem candidates_size (b i l h : ℕ) : (candidates b i l h).card ≤
    b*2^(l+1)*∑ s ∈ eligible i l h, i.choose s := by
  rw [candidates,Finset.mul_sum]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro s _
  apply card_image_le.trans
  rw [card_product,level_size,card_range,mul_comm]

theorem one_row {b i l h m x : ℕ} (p : i+l=m) (r : x<b*2^(m+1))
    (q : b*3^h ≤ orbit T i x ∨ (l=0 ∧ b*3^h ≤ T (orbit T i x))) :
    orbit T i x ∈ candidates b i l h := by
  obtain ⟨w,e,a⟩ := path_word x i
  have u : x<2^w.length*(b*2^(l+1)) := by
    rwa [e,mul_left_comm,← pow_add,← add_assoc,p]
  have d := a.bound u
  have k : 3^h<2^(l+1)*3^ones w := by
    by_contra! t
    rcases q with v|⟨rfl,v⟩
    · have e' := Nat.mul_le_mul_left b t
      rw [mul_comm (3^ones w),mul_assoc] at d
      omega
    rw [pow_one] at t
    have g : 3*3^ones w ≤ 3^h := by
      rw [mul_comm,← pow_succ]
      have : ones w < h := by
        apply Nat.lt_of_not_ge
        intro f
        have z := Nat.pow_le_pow_right (by decide : 0<3) f
        have z' := Nat.pow_pos (n:=ones w) (by decide : 0<3)
        omega
      exact Nat.pow_le_pow_right (by decide) this
    have z := Nat.mul_le_mul_left b g
    rw [pow_one,mul_comm (3^ones w),mul_right_comm] at d
    rw [mul_left_comm] at z
    rw [T] at v
    split at v <;> omega
  obtain ⟨j,y,k'⟩ := a.slot u
  have f : ones w ≤ w.length := List.count_le_length
  exact mem_biUnion.mpr ⟨ones w,mem_filter.mpr ⟨mem_range.mpr (by omega),k⟩,
    mem_image.mpr ⟨(w,j),mem_product.mpr ⟨mem_level.mpr ⟨e,rfl⟩,mem_range.mpr y⟩,k'.symm⟩⟩

def cover (b m h d : ℕ) :=
  ((range (m+1)).filter fun l => d≤l).biUnion fun l => candidates b (m-l) l h

theorem covered (b m h : ℕ) :
    high b m h ⊆ cover b m h 0 ∪ (cover b m h 0).image T := by
  intro y u
  rw [high,mem_filter,destinations,List.mem_toFinset,all_seen] at u
  obtain ⟨⟨x,i,p,q,rfl⟩,e⟩ := u
  rw [mem_union]
  by_cases a : i≤m
  · left
    refine mem_biUnion.mpr ⟨m-i,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.zero_le _⟩,?_⟩
    rw [show m-(m-i)=i by omega]
    exact one_row (by omega) p (.inl e)
  right
  rw [show i=m+1 by omega,orbit_succ] at e ⊢
  refine mem_image.mpr ⟨orbit T m x,?_,rfl⟩
  exact mem_biUnion.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl⟩,
    one_row rfl p (.inr ⟨rfl,e⟩)⟩

theorem high_le_cover (b m h : ℕ) : (high b m h).card ≤ 2*(cover b m h 0).card := by
  apply (card_le_card (covered b m h)).trans
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

/-- High entries observed by a specified earlier date. -/
def early (b m h d : ℕ) :=
  ((range (m+1)).filter fun i => i+d≤m).biUnion fun i =>
    ((range (b*2^(m+1))).image (orbit T i)).filter fun y => b*3^h≤y

theorem early_covered (b m h d : ℕ) : early b m h d ⊆ cover b m h d := by
  intro y e
  obtain ⟨i,t,q⟩ := mem_biUnion.mp e
  have l := (mem_filter.mp t).2
  obtain ⟨u,v⟩ := mem_filter.mp q
  obtain ⟨x,p,rfl⟩ := mem_image.mp u
  refine mem_biUnion.mpr ⟨m-i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,?_⟩
  rw [show m-(m-i)=i by omega]
  exact one_row (by omega) (mem_range.mp p) (.inl v)

end CollatzAnalysis.Near
