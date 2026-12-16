import CollatzAnalysis.StreamScores

/-!
# The thresholds for the counting problem

A continuation reaching $m$ rises at step $i$ compares the
score of the initial prefix with $i\log 2-m\log 3$. All
positive thresholds are distinct. There is also the default
value zero. The largest threshold passed determines the
entire profile and is recovered from that profile.
-/

namespace CollatzAnalysis.StreamScores

open Collatz Collatz.Survival Real Finset

noncomputable section

def width (i : ℕ) := ⌈(i:ℝ)*log 2/log 3⌉₊

abbrev Slot := (Σ _ : ℕ, ℕ)

def pairs (r : ℕ) : Finset Slot := (range (r+1)).sigma (fun i => range (width i))

def amount (p : Slot) := -score p.1 p.2

def cuts (r : ℕ) := insert 0 ((pairs r).image amount)

variable {i m r d h e g : ℕ} {x y : ℝ}

theorem width_iff : m<width i ↔ 0< -score i m := by
  unfold width score
  rw [Nat.lt_ceil,lt_div_iff₀ (log_pos (by norm_num))]
  constructor <;> intro p <;> linarith

theorem below_width (l : 0< -score i m) : m ≤ i := by
  by_contra! bad
  have w : Good i m := (Nat.pow_le_pow_left (by decide : 2≤3) i).trans
    (Nat.pow_le_pow_right (by decide) bad.le)
  linarith [(good i m).mp w]

theorem amount_injective : Function.Injective amount := by
  rintro ⟨i,m⟩ ⟨j,n⟩ h
  have e : score i m=score j n := neg_injective h
  obtain ⟨rfl,rfl⟩ := equal e
  rfl

theorem mem_cuts : x∈cuts r ↔ x=0 ∨
    ∃ i m, i≤r ∧ 0< -score i m ∧ x= -score i m := by
  rw [cuts,mem_insert,mem_image]
  constructor
  · rintro (z|⟨⟨i,m⟩,p,rfl⟩)
    · exact Or.inl z
    · simp only [pairs,mem_sigma,mem_range] at p
      exact Or.inr ⟨i,m,by omega,width_iff.mp p.2,rfl⟩
  · rintro (z|⟨i,m,a,b,rfl⟩)
    · exact Or.inl z
    exact Or.inr ⟨⟨i,m⟩,by simp [pairs,width_iff,b,a],rfl⟩

theorem card_cuts (r : ℕ) : (cuts r).card=1+∑ i∈range (r+1),width i := by
  have no : (0:ℝ)∉(pairs r).image amount := by
    intro h
    obtain ⟨⟨i,m⟩,p,h⟩ := mem_image.mp h
    simp only [pairs,mem_sigma,mem_range] at p
    exact (width_iff.mp p.2).ne' h
  rw [cuts,card_insert_of_notMem no,card_image_of_injective _ amount_injective,
    pairs,card_sigma,Nat.add_comm]
  simp

theorem nonneg (p : x∈cuts r) : 0≤x := by
  rcases mem_cuts.mp p with rfl|⟨i,m,_,s,rfl⟩
  · exact le_rfl
  · exact s.le

theorem pay (d h i m : ℕ) :
    Good (d+i) (h+m) ↔ -score i m≤score d h := by
  rw [good]
  unfold score
  push_cast
  constructor <;> intro p <;> linarith

def Last (r d h : ℕ) (x : ℝ) :=
  x∈cuts r ∧ x≤score d h ∧ ∀ y∈cuts r, y≤score d h → y≤x

theorem greatest (r : ℕ) (ok : Good d h) : ∃ x, Last r d h x := by
  let s := (cuts r).filter (· ≤ score d h)
  have p : s.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_cuts.mpr (Or.inl rfl),(good _ _).mp ok⟩⟩
  obtain ⟨m,l⟩ := mem_filter.mp (s.max'_mem p)
  exact ⟨_,m,l,fun y z w => le_max' _ y (mem_filter.mpr ⟨z,w⟩)⟩

theorem Last.transfer (u : Last r d h x) (v : Last r e g y)
    (p : Weaker r d h e g) : x≤y := by
  apply v.2.2 x u.1
  rcases mem_cuts.mp u.1 with z|⟨i,m,l,a,eq⟩
  · rw [z]
    exact (nonneg v.1).trans v.2.1
  have w := u.2.1
  rw [eq] at w ⊢
  exact (pay _ _ _ _).mp (p i l m (below_width a) ((pay _ _ _ _).mpr w))

theorem Last.weak (u : Last r d h x) (v : Last r e g y)
    (p : x≤y) : Weaker r d h e g := by
  intro i l m _ w
  rw [pay] at w ⊢
  by_cases gt : 0< -score i m
  · have mem : -score i m∈cuts r := mem_cuts.mpr (Or.inr ⟨i,m,l,gt,rfl⟩)
    exact ((u.2.2 _ mem w).trans p).trans v.2.1
  exact ((le_of_not_gt gt).trans (nonneg v.1)).trans v.2.1

theorem recover (u : Last r d h x) (v : Last r e g y) :
    number r d h=number r e g ↔ x=y := by
  have a := (good _ _).mpr ((nonneg u.1).trans u.2.1)
  have b := (good _ _).mpr ((nonneg v.1).trans v.2.1)
  rw [profile_iff a b]
  exact ⟨fun p => le_antisymm (u.transfer v p.1) (v.transfer u p.2),
    fun p => ⟨u.weak v p.le,v.weak u p.ge⟩⟩

theorem realize (a : x∈cuts r) : ∃ d h, h≤d ∧ Last r d h x := by
  have next : ∃ z, x<z ∧ ∀ y∈cuts r, x<y → z≤y := by
    let s := (cuts r).filter (x<·)
    by_cases ne : s.Nonempty
    · exact ⟨s.min' ne,(mem_filter.mp (s.min'_mem ne)).2,
        fun y m l => min'_le _ y (mem_filter.mpr ⟨m,l⟩)⟩
    exact ⟨x+1,by linarith,fun y m l => (ne ⟨y,mem_filter.mpr ⟨m,l⟩⟩).elim⟩
  obtain ⟨z,p,u⟩ := next
  obtain ⟨d,h,le,lo,hi⟩ := interval (nonneg a) p
  exact ⟨d,h,le,a,lo.le,fun y m l => le_of_not_gt fun b => (u y m b).not_gt (l.trans_lt hi)⟩

end
end CollatzAnalysis.StreamScores
