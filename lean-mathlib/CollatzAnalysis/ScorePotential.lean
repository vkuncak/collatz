import CollatzAnalysis.ScorePack

/-!
# A potential paid by a return of the score

As long as the block has not paid, the scaled potential is
at least 18. On an even input it halves. On an odd input
it grows by at most $3.17/2$. Since $3.17^3<2^5$, a return
to a nonpositive score forces payment by that time.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz Collatz.Score Finset
noncomputable section

def path (f : ℕ → ℝ) (t x : ℕ) := ∑ i ∈ range t, f (walk i x)

def odd (x : ℕ) := if x%2 = 1 then weight x else 0

def potential (t x : ℕ) := (walk t x:ℝ) * (18 * weight x + path odd t x)

def Pays (t x : ℕ) := 18 * weight x + path odd t x ≤ 18 * weight (walk t x)

theorem even_step {x : ℕ} (ev : x%2=0) : 2*(T x:ℝ) = x := by
  exact_mod_cast (show 2*T x = x by rw [T,ite_eq_left ev];omega)

theorem odd_step {x : ℕ} (od : x%2=1) : 2*(T x:ℝ) = 3*x+1 := by
  exact_mod_cast (show 2*T x = 3*x+1 by rw [T,ite_eq_right (by omega)];omega)

theorem bound_step {y : ℕ} (hi : 2^32 ≤ y) {a : ℝ} (b : 18 ≤ y*a) :
    T y * (a + odd y) ≤ (317/100:ℝ)^(y%2) * (y*a) / 2 := by
  by_cases ev : y%2=0
  · rw [odd, ite_eq_right (by omega),add_zero,ev,pow_zero,one_mul]
    linarith only [congrArg (· * a) (even_step ev)]
  have od : y%2=1 := by omega
  have p : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have d : (1000:ℝ) ≤ y := by exact_mod_cast (show 1000 ≤ y by omega)
  have q : 2*(T y:ℝ) ≤ (3001/1000)*y := by linarith only [d,odd_step od]
  have pos : 0 ≤ a := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (y:ℝ)*a) p
  have u := mul_le_mul_of_nonneg_right q (show 0 ≤ a+weight y from add_nonneg pos (nonneg _))
  have f : (3001/1000:ℝ)*y*(a+weight y) = (3001/1000)*(y*a+1) := by
    unfold weight
    field_simp
  rw [f] at u
  rw [odd,od,ite_eq_left rfl,pow_one]
  linarith only [b,u]

theorem pays_iff {x : ℕ} (p : 0 < x) (t : ℕ) :
    Pays t x ↔ potential t x ≤ 18 := by
  have j : 0 < (walk t x:ℝ) := by exact_mod_cast walk_pos p t
  have a : 18 * weight (walk t x) = 18 / (walk t x:ℝ) := by unfold weight; ring
  rw [Pays,potential,a, le_div_iff₀ j,mul_comm (_+_) (walk t x:ℝ)]

theorem initial {x : ℕ} (p : 0 < x) : potential 0 x = 18 := by
  have d : 0 < (x:ℝ) := by exact_mod_cast p
  simp only [potential,walk,orbit,path,range_zero,sum_empty,add_zero,weight]
  field_simp

theorem boost {x t : ℕ}
    (large : 18 ≤ potential t x) (h : 2^32 ≤ walk t x) :
    potential (t+1) x ≤ (317/100:ℝ)^(walk t x%2)*potential t x/2 := by
  unfold potential
  rw [show walk (t+1) x = T (walk t x) from orbit_succ T _ _,path, sum_range_succ,← add_assoc]
  exact bound_step h large

end
end CollatzAnalysis.ScoreBound
