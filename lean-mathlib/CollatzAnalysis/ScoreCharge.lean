import CollatzAnalysis.ScorePay
import CollatzAnalysis.ScoreTail

/-!
# Paying for the whole segment

An unflagged input buys a block ending in a potential
payment. At a flagged input we take just one step and
allow an extra $7.01/x$. The unfinished piece and its
initial potential cost at most $1/400$ in total.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset

theorem extra {x : ℕ} (big : 2^32 ≤ x) (flag : flagged x) :
    18*weight x + odd x ≤ 18*weight (T x) + 701/100 * marked x := by
  have u : (1199:ℝ)*(T x:ℝ) ≤ 1800*x := by
    exact_mod_cast (show 1199*T x ≤ 1800*x by unfold T; split <;> omega)
  have a : 0 < x := by omega
  have p : (0:ℝ) < x := by exact_mod_cast a
  have q : (0:ℝ) < T x := by exact_mod_cast T_pos a
  have h : 1199 * weight x ≤ 1800*weight (T x) := by
    unfold weight
    field_simp
    linarith only [u]
  rw [marked,ite_eq_left flag]
  linarith only [h,odd_le x]

theorem all_nonneg (x t : ℕ) : 0 ≤ path marked t x := by
  apply sum_nonneg
  intro i _
  unfold marked
  split
  · exact nonneg _
  exact le_rfl

theorem payment_sum {t x : ℕ} (hi : ∀ i < t, 2^32 ≤ walk i x) :
    18*weight x + path odd t x ≤
      18*weight (walk t x) + 701/100 * path marked t x + 1/400 := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases z : t=0
    · simp [z,path,walk,orbit]
    have big : 2^32 ≤ x := hi 0 (by omega)
    by_cases l : t < Score.rank x
    · have small : weight x ≤ 1/2^32 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast big)
      linarith only [small,unfinished big hi l,nonneg (walk t x),all_nonneg x t]
    by_cases a : flagged x
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
      have v := ih s (by omega) (x:=T x) (fun i h => hi (i+1) (by omega))
      rw [path_head,path_head,show walk (s+1) x=walk s (T x) from rfl]
      linarith only [v,extra big a]
    obtain ⟨s,le,pos,pay⟩ := payment (m:=Score.rank x) big (fun i h => hi i (by omega)) a
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
    have h := ih u (by omega) (x:=walk s x) (tail_hi hi)
    rw [path_add,path_add,show walk (s+u) x=walk u (walk s x) from orbit_add T _ _ _]
    unfold Pays at pay
    linarith only [pay,h,all_nonneg x s]

theorem cost {n t x : ℕ} (pos : 28 ≤ n) (hi : ∀ i < t, 2^(n+4) ≤ walk i x)
    (sp : BandRecord.Simple t x) :
    path odd t x ≤ 5 * allowance n + 1/300 := by
  have hi' (i : ℕ) (l : i < t) : 2^32 ≤ walk i x :=
    (Nat.pow_le_pow_right (by decide) (show 32 ≤ n+4 by omega)).trans (hi i l)
  have p : 0 ≤ allowance n := by unfold allowance; positivity
  by_cases z : t=0
  · simp only [z,path,range_zero,sum_empty]
    linarith
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
  have h : 2^31 ≤ walk (u+1) x := by
    have lo := hi' u (by omega)
    rw [show walk (u+1) x = T (walk u x) from orbit_succ T _ _]
    unfold T
    split <;> omega
  have s : weight (walk (u+1) x) ≤ 1/2^31 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  have r : path marked (u+1) x ≤ 71/100 * allowance n := arc (by omega) hi sp
  linarith only [s,nonneg x,p,r,payment_sum hi']

end CollatzAnalysis.ScoreBound
