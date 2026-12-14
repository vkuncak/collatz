import Collatz.OnePeriod
import CollatzAnalysis.TableEstimate

/-!
# Counting the words whose destinations stay separate

Count a rise as +1 and a fall as −2. This is the weak form
of the classical ballot problem. Reverse the word for the
recursion, so the last letter to be scored sits at the front
of the list. The reversal is undone when taking an endpoint.
-/

namespace CollatzAnalysis.Near

open Collatz Collatz.FirstRows Collatz.ResidueProduct Table Finset
open scoped Classical

theorem credit_last (s : ℕ) (w : Word) (b : Bool) :
    Credit s (w ++ [b]) ↔ Credit s w ∧ 2*(w.length+1) ≤ 3*ones (w ++ [b])+s := by
  induction w generalizing s with
  | nil => cases b <;> simp [Credit,ones]; omega
  | cons c w ih =>
    cases c
    · simp only [List.cons_append,Credit,ones_fall,List.length_cons,ih]
      constructor
      · rintro ⟨f,g,d⟩
        exact ⟨⟨f,g⟩,by omega⟩
      rintro ⟨⟨f,g⟩,d⟩
      exact ⟨f,g,by omega⟩
    simp only [List.cons_append,Credit,ones_rise,List.length_cons,ih]
    exact and_congr_right fun _ => by omega

noncomputable def allowed (n h : ℕ) := (words n).filter fun w => ones w=h ∧ Credit 0 w.reverse

theorem mem_allowed {n h : ℕ} {w : Word} :
    w ∈ allowed n h ↔ w.length=n ∧ ones w=h ∧ Credit 0 w.reverse := by
  simp only [allowed,mem_filter,mem_words]

theorem reversal (w : Word) : ones w.reverse = ones w := by simp [ones]

theorem budget {n h : ℕ} {w : Word} (e : w ∈ allowed n h) : 2*n≤3*h ∧ h≤n := by
  obtain ⟨rfl,rfl,q⟩ := mem_allowed.mp e
  refine ⟨?_,List.count_le_length⟩
  simpa only [reversal, List.length_reverse,Nat.add_zero] using q.length

theorem split_allowed {n h : ℕ} (e : 2*(n+1)≤3*(h+1)) :
    allowed (n+1) (h+1) =
      (allowed n h).image (true::·) ∪ (allowed n (h+1)).image (false::·) := by
  ext w
  cases w with
  | nil => simp [mem_allowed]
  | cons b v =>
    have a : ones (v.reverse ++ [b]) = ones (b::v) := by simpa only [List.reverse_cons] using reversal (b::v)
    cases b <;> simp [mem_allowed,ones_fall,ones_rise,credit_last,a] <;> grind

theorem counted {n h : ℕ} (e : 2*(n+1)≤3*(h+1)) :
    (allowed (n+1) (h+1)).card=(allowed n h).card+(allowed n (h+1)).card := by
  rw [split_allowed e,card_union_of_disjoint (by simp [disjoint_left]),
    card_image_of_injective _ (by simp [Function.Injective]),
    card_image_of_injective _ (by simp [Function.Injective])]

theorem ballot (n h : ℕ) :
    (h+1)*(allowed n h).card=(3*h+1-2*n)*n.choose h := by
  induction n generalizing h with
  | zero =>
    cases h with
    | zero =>
      have q : allowed 0 0 = {[]} := by
        ext w
        rw [mem_allowed, List.length_eq_zero_iff, mem_singleton]
        exact ⟨And.left,by rintro rfl; exact ⟨rfl,rfl,trivial⟩⟩
      simp [q]
    | succ h =>
      have q : allowed 0 (h+1) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ e => Nat.not_succ_le_zero h (budget e).2
      simp [q]
  | succ n ih =>
    by_cases p : 2*(n+1)≤3*h ∧ h≤n+1
    · obtain ⟨h,rfl⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
      rw [counted p.1,Nat.choose_succ_succ']
      have a := ih h
      have b := ih (h+1)
      have d := Nat.choose_succ_right_eq n h
      have u : h≤n := by omega
      have u₁ : 2*n ≤3*h+1 := by omega
      have u₂ : 2*n ≤3*(h+1)+1 := by omega
      have u₃ : 2*(n+1)≤3*(h+1)+1 := by omega
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos h)
      zify [u,u₁,u₂,u₃] at a b d ⊢
      linear_combination (h+2)*a + (h+1)*b + 2*d
    have z : allowed (n+1) h = ∅ := eq_empty_iff_forall_notMem.mpr fun _ e => p (budget e)
    rw [z,card_empty,mul_zero]
    by_cases k : h≤n+1
    · rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
    rw [Nat.choose_eq_zero_of_lt (by omega),mul_zero]

/-- The values in the full table at least as high as the cutoff. -/
def high (b m h : ℕ) := (destinations (b*2^(m+1)) (m+1)).filter fun y => b*3^h≤y

/-- Take slots b through 2b−1 in the penultimate column. -/
def select (b : ℕ) (a : Word × ℕ) := endpoint a.1.reverse (b+a.2)

theorem inside {n h b : ℕ} {w : Word} {j : ℕ} (p : w ∈ allowed n h)
    (q : j<b) : select b (w,j) ∈ high b n h ∧ select b (w,j) < 2*b*3^h := by
  obtain ⟨l,e,_⟩ := mem_allowed.mp p
  have d := endpoint_bounds w.reverse (b+j)
  rw [reversal,e] at d
  have r : w.reverse.length=n := by rw [List.length_reverse,l]
  have u := endpoint_seen (w:=w.reverse) (t:=n+1) (b:=2*b) (by omega)
    (show b+j<2*b by omega)
  rw [r, show 2^n*(2*b)=b*2^(n+1) by ring] at u
  simp only [high,destinations,mem_filter,List.mem_toFinset,select]
  refine ⟨⟨u,?_⟩,?_⟩
  · rw [Nat.mul_comm b]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right b j)).trans d.1
  rw [Nat.mul_comm (2*b)]
  exact d.2.trans_le (Nat.mul_le_mul_left _ (by omega))

theorem separate {n h b : ℕ} :
    Set.InjOn (select b) ↑(allowed n h ×ˢ range b) := by
  rintro ⟨v,a⟩ hv ⟨w,j⟩ hw e
  obtain ⟨lv,ov,cv⟩ := mem_allowed.mp (mem_product.mp hv).1
  obtain ⟨lw,ow,cw⟩ := mem_allowed.mp (mem_product.mp hw).1
  obtain ⟨f,g⟩ := endpoint_unique cv cw (by simp [lv,lw]) (by simp [reversal,ov,ow]) e
  exact Prod.ext (List.reverse_injective f) (Nat.add_left_cancel g)

theorem ballot_lower (b m h : ℕ) : b*(allowed m h).card ≤ (high b m h).card := by
  have sub : ((allowed m h ×ˢ range b).image (select b)) ⊆ high b m h := by
    intro y e
    obtain ⟨⟨w,j⟩,v,rfl⟩ := mem_image.mp e
    exact (inside (mem_product.mp v).1 (mem_range.mp (mem_product.mp v).2)).1
  have c := card_le_card sub
  rwa [card_image_of_injOn separate,card_product,card_range,mul_comm] at c

theorem third {m h : ℕ} (p : 3*m ≤ 4*h) : m.choose h ≤ 3*(allowed m h).card := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos h)
  rw [mul_left_comm (h+1) 3,ballot,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem high_lower (b : ℕ) {m h : ℕ} (p : 3*m≤4*h) :
    b*m.choose h ≤ 3*(high b m h).card := by
  have l := Nat.mul_le_mul_left b (third p)
  rw [mul_left_comm b] at l
  exact l.trans (Nat.mul_le_mul_left _ (ballot_lower ..))

end CollatzAnalysis.Near
