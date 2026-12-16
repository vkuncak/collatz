import CollatzAnalysis.StreamCuts

/-!
# An exact quadratic count of distinct answers

Fix $r$ more bits, allowing arbitrary prior prefix lengths.
We count the different numbers of successful completions
that can arise after a surviving prefix. This is a count
of **different answers**, not the sum of their values.
-/

namespace CollatzAnalysis.StreamScores

open Collatz Collatz.Survival Collatz.Coverage Real Finset

def answers (r : ℕ) : Set ℕ := {w | ∃ d x, x<2^d ∧ ¬Contracts d x ∧
  (List.range (2^r)).countP (fun u => check (d+r) 0 0 (x+2^d*u))=w}

theorem mem_answers {r w : ℕ} :
    w∈answers r ↔ ∃ d h, h≤d ∧ Good d h ∧ number r d h=w := by
  constructor
  · rintro ⟨d,x,_,live,e⟩
    rw [actual r live] at e
    have ok : Good d (oddCount d x) :=
      le_of_not_gt fun fail => live ⟨d,le_rfl,fail⟩
    exact ⟨d,_,Pairs.count_bound _ _,ok,e⟩
  · rintro ⟨d,h,l,v,rfl⟩
    obtain ⟨x,fit,live,c⟩ := Survival.realize l v
    exact ⟨d,x,fit,live,by rw [actual r live,c]⟩

theorem card_answers (r : ℕ) : (answers r).ncard=1+∑ i∈range (r+1),width i := by
  have all : ∀ x∈cuts r, ∃ d h, h≤d ∧ Last r d h x := fun _ p => realize p
  choose d h le spec using all
  rw [← card_cuts,← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun x p => number r (d x p) (h x p)) ?_ ?_ ?_
  · intro x p
    have y := spec x p
    exact mem_answers.mpr ⟨_,_,le x p,(good _ _).mpr ((nonneg y.1).trans y.2.1),rfl⟩
  · intro x y a b e
    exact (recover (spec x a) (spec y b)).mp e
  · intro w p
    obtain ⟨e,g,_,ok,rfl⟩ := mem_answers.mp p
    obtain ⟨x,l⟩ := greatest r ok
    exact ⟨x,l.1,(recover (spec x l.1) l).mpr rfl⟩

theorem exact (r : ℕ) : (answers r).ncard =
    1+∑ i∈range (r+1),⌈(i:ℝ)*log 2/log 3⌉₊ :=
  card_answers r

end CollatzAnalysis.StreamScores
