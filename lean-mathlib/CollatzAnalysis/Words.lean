import CollatzAnalysis.Sparse
import Collatz.WordCost

/-!
# A cost at every shortcut time

The visit budget can be dropped altogether by charging for a
representation of the whole correction. Cost is computed by the
recursive minimum in the elementary development. Each representation
has a fixed term budget, independent of the length of the word.
-/

namespace CollatzAnalysis

open Collatz Collatz.Coordinated Collatz.DigitCost
open Collatz.VisitPieces (arrivals)

theorem minimum_start (st : SubspaceHeight) (J d : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {x t : ℕ}, N ≤ x → arrivals t x ≤ J →
      lg (walk t x) ≤ (1+ε)*lg x + (kappa-1)*least d x := by
  obtain ⟨N,pos,main⟩ := sparse_log st J (d+1) ep
  refine ⟨N,pos,?_⟩
  intro x t big vis
  obtain ⟨w,len,p,src,eq⟩ := realizes d x
  have h := main (a:=0) big vis (Expansion.shift_valid p) len
    (by rw [Expansion.shift_val,src,pow_zero,one_mul])
  rwa [Expansion.shift_cost,eq] at h

/-- The number of arrivals and the duration of the word are both
unrestricted. The large-value condition can be triggered either by
the initial number or by the length of the word. -/
theorem word_budget (st : SubspaceHeight) (d e r : ℕ) (pr : 0 < r) :
    ∃ K : ℕ, ∀ {x k : ℕ} {w : List Bool}, x < 2^k → matchesWord x w →
      (K ≤ x ∨ K ≤ w.length) →
      r*w.length ≤ r*(least d x + WordCost.price e w) + k + 2*w.length := by
  obtain ⟨K,b⟩ := sum_budget st (d+1+(e+1)) r pr
  refine ⟨K,?_⟩
  intro x k w size hit high
  obtain ⟨u,len,ok,src,s⟩ := realizes d x
  obtain ⟨v,len',ok',corr,c⟩ := realizes e (correction w)
  let E := (Expansion.shift u).join (rises w) 0 v
  have p : E.valid := Expansion.join_valid (Expansion.shift_valid ok) _ _ ok'
  have terms : E.terms.length ≤ d+1+(e+1) := by
    rw [show E = _ from rfl,Expansion.join_length]
    exact Nat.add_le_add len len'
  have id : E.val = numerator x w := by
    unfold E
    rw [Expansion.join_val,Expansion.shift_val,src,corr,pow_zero,one_mul]
    rfl
  have pay : E.cost = least d x + WordCost.price e w := by
    unfold E
    rw [Expansion.join_cost,Expansion.shift_cost,s,c]
    rfl
  have dv := (word_iff _ _).mp hit
  obtain ⟨lo,hi⟩ := WordCost.size size w
  have big : K < numerator x w := by
    rcases high with h|h
    · omega
    have z := Nat.le_of_dvd (show 0 < numerator x w by omega) dv
    have hh : w.length < 2^w.length := Nat.lt_two_pow_self
    omega
  rw [← id] at dv hi big
  have used : r*w.length ≤ r*E.cost + (k+2*w.length) :=
    b E.u E.h E.bits _ _ E.terms terms p.1 p.2.1 p.2.2 big hi dv
  rwa [pay,← add_assoc] at used

theorem base_cost {x k : ℕ} (hi : x < 2^k) (d : ℕ) : least d x ≤ k := by
  have h := free_scale d x 0 0
  rw [pow_zero,pow_zero,one_mul,one_mul] at h
  exact h.trans ((bits_iff x k).mpr hi.le)

/-- Every sufficiently long word needs almost one bit of correction
cost per step beyond its source length. -/
theorem correction_budget (st : SubspaceHeight) (d r : ℕ) (pr : 0 < r) :
    ∃ K : ℕ, ∀ {x k : ℕ} {w : List Bool}, x < 2^k → matchesWord x w →
      K ≤ w.length →
      r*w.length ≤ r*(k + WordCost.price d w) + k + 2*w.length := by
  obtain ⟨K,b⟩ := word_budget st 0 d r pr
  refine ⟨K,?_⟩
  intro x k w size ok high
  exact (b size ok (.inr high)).trans (by gcongr; exact base_cost size _)

theorem linear_price (st : SubspaceHeight) (d s : ℕ) (positive : 0 < s) :
    ∃ K : ℕ, ∀ {x k n : ℕ} {w : List Bool}, x < 2^k → matchesWord x w →
      K ≤ w.length → w.length = k+3*n → k ≤ 4500*n →
      (3*s-1)*n ≤ s*WordCost.price d w := by
  obtain ⟨K,b⟩ := correction_budget st d (13506*s) (by omega)
  refine ⟨K,?_⟩
  intro x k n w size hit high len cap
  have h := b size hit high
  rw [len,mul_add,mul_add (13506*s) k (WordCost.price d w)] at h
  rw [Nat.sub_mul,one_mul]
  have eq : 13506*s*(3*n) = 13506*(3*s*n) := by ring
  rw [eq,mul_assoc 13506 s (WordCost.price d w)] at h
  omega

/-- In a proposed high-growth family the falls cannot all be
concentrated in a bounded number of short intervals. In each
block, only rises in the chosen middle are charged. -/
theorem cover_needs_rises (st : SubspaceHeight) (M : ℕ) :
    ∃ N : ℕ, ∀ {x k n : ℕ} {v : List WordCost.Block},
      let w := WordCost.flatten v
      N ≤ n → k ≤ 4500*n → x < 2^k → w.length = k+3*n →
      matchesWord x w → w.length-rises w ≤ n → v.length ≤ M →
      63*n < 50*WordCost.kept v := by
  obtain ⟨K,b⟩ := linear_price st M 1000 (by decide)
  refine ⟨K+1000*M+1,?_⟩
  intro x k n v w large cap size len hit budget count
  have paid := b size hit (by omega) len cap
  have cheap : WordCost.price M w ≤ WordCost.price v.length w := more count _
  have cover := (WordCost.cover_price v).2
  change 200*WordCost.price v.length w ≤
    200*(w.length-rises w) + 317*WordCost.kept v + 199*v.length at cover
  omega

/-- A version for any time well past the source length. If time
is at least twice the source length, for example, at least a
quarter of it has to be paid in the correction alone. -/
theorem late_price (st : SubspaceHeight) (d B : ℕ) :
    ∃ K : ℕ, ∀ {x k : ℕ} {w : List Bool}, x < 2^k → matchesWord x w →
      K ≤ w.length → (B+1)*k ≤ B*w.length →
      w.length ≤ 2*(B+1)*WordCost.price d w := by
  obtain ⟨K,b⟩ := correction_budget st d (6*(B+1)) (by omega)
  refine ⟨K,?_⟩
  intro x k w size hit high late
  have lim := b size hit high
  have le : k ≤ w.length := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos B)
    exact late.trans (Nat.mul_le_mul_right _ (by omega))
  rw [mul_add (6*(B+1)) k, mul_assoc 6, mul_assoc 6, mul_assoc 6, Nat.add_mul, one_mul] at lim
  rw [mul_assoc]
  omega

end CollatzAnalysis
