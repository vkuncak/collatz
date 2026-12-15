import CollatzAnalysis.MiddleCost
import CollatzAnalysis.UnitCost
import CollatzAnalysis.SimpleResidue

/-!
# One natural logarithmic unit for the whole path

The inputs to the first low visit are distinct, the suffix
starting there need only stop by the first 1. In particular
this applies to Roosendaal's residue whenever it is defined.
-/

namespace CollatzAnalysis.ScoreBound

open Collatz ResidueBound Real BandRecord

theorem partition (t x : ℕ) : ∃ j ≤ t, (∀ i < j, 2^32 ≤ walk i x) ∧
    (j=t ∨ walk j x ≤ 2^32) := by
  induction t generalizing x with
  | zero => exact ⟨0,le_rfl,by intros; omega,.inl rfl⟩
  | succ t ih =>
    by_cases e : x ≤ 2^32
    · exact ⟨0,Nat.zero_le _,by intros; omega,.inr e⟩
    obtain ⟨j,l,h,u⟩ := ih (T x)
    refine ⟨j+1,by omega,?_,u.imp (fun a => by omega) (fun a => a)⟩
    intro i f
    cases i with
    | zero => exact Nat.le_of_not_ge e
    | succ i => exact h i (by omega)

theorem whole {x t : ℕ} (p : 0 < x) (sp : Simple t x) (a : Before t x) :
    path odd t x < 3 := by
  obtain ⟨j,l,h,u⟩ := partition t x
  have s : Simple j x := fun i r e v => sp i r e (by omega)
  have c := below_two h s
  rcases u with rfl|lo
  · linarith only [c]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [path_add]
  linarith only [c,initial_cost (walk_pos p j) lo (suffix (j:=j) a)]

theorem total_log {x t : ℕ} (p : 0 < x) (sp : Simple t x) (a : Before t x) :
    log (2^t*(walk t x:ℝ)) < log (3^(oddCount t x)*(x:ℝ)) + 1 := by
  have h : 0 < (walk t x:ℝ) := by exact_mod_cast walk_pos p t
  have b : (0:ℝ) < x := by exact_mod_cast p
  rw [log_mul (by positivity) h.ne',log_mul (by positivity) b.ne',log_pow,log_pow]
  linarith only [whole p sp a,product_log p t]

theorem whole_factor {x t : ℕ} (p : 0 < x) (sp : Simple t x) (a : Before t x) :
    2^t*(walk t x:ℝ) < exp 1 * (3^(oddCount t x)*(x:ℝ)) := by
  have d := exp_lt_exp.mpr (total_log p sp a)
  have s : 0 < (walk t x:ℝ) := by exact_mod_cast walk_pos p t
  rw [exp_log (by positivity),exp_add,exp_log (by positivity),mul_comm _ (exp 1)] at d
  exact d

theorem factor {x t : ℕ} (p : 0 < x) (sp : Simple t x) (a : Before t x) :
    11*(2^t*walk t x) < 30*(3^(oddCount t x)*x) := by
  have y : 0 < (3:ℝ)^(oddCount t x)*x := by positivity
  have d := mul_lt_mul_of_pos_right exp_one_lt_d9 y
  have b : (11:ℝ)*(2^t*walk t x) < 30*(3^(oddCount t x)*x) := by
    linarith only [whole_factor p sp a,y,d]
  exact_mod_cast b

theorem residue {x t : ℕ} (p : 0 < x) (first : FallClock.FirstOne x t) :
    (2:ℝ)^t < exp 1 * (3^(oddCount t x)*(x:ℝ)) := by
  have a : Before t x := by
    intro i l
    have := walk_pos p i
    have := first.2 i l
    omega
  simpa only [first.1,Nat.cast_one,mul_one] using whole_factor p (Clock.distinct_to_one first) a

end CollatzAnalysis.ScoreBound
