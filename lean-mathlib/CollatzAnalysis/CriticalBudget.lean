import CollatzAnalysis.LowVisits

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# A bounded affine correction retains positive score

Use the risk identity for $r=\log 2$ to dominate $C/3^h$.
The increase of risk at a fall times the surviving score
is bounded by an exponential cost at the previous prefix.
The sum of all these costs was bounded in the previous file.
-/

def burden (w : Word) := (1+risk (log 2) w)*credit Ballot w

variable {z r : ℝ}

theorem risk_increment (w : Word) (i : Bool) :
    risk (log 2) (w++[i]) ≤ risk (log 2) w+factor (log 2) w := by
  rw [risk_append]
  have h : risk (log 2) [i]≤1 := by
    cases i <;> simp [risk]
  exact add_le_add le_rfl (mul_le_of_le_one_right (factor_pos ..).le h)

theorem decay_line (hr : r<log 2) (x : ℝ) :
    exp (-(log 2)*x)*(1+x) ≤ 2/(log 2-r)*exp (-r*(1+x)) := by
  have d := sub_pos.mpr hr
  rw [div_mul_eq_mul_div,le_div_iff₀ d]
  calc
    _ = exp (-(log 2)*x)*((log 2-r)*(1+x)) := by ring
    _ ≤ exp (-(log 2)*x)*exp ((log 2-r)*(1+x)) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((log 2-r)*(1+x))]) (by positivity)
    _ = _ := by rw [← exp_add,show -(log 2)*x+(log 2-r)*(1+x)=log 2+ -r*(1+x) by ring,
      exp_add,exp_log (by norm_num)]

theorem risk_charge (hr : r<log 2) (w : Word) :
    factor (log 2) w*credit Ballot w ≤ 2/(log 2-r)*lowWeight r w := by
  rw [credit,flag,low_exact]
  split
  · rw [one_mul]; exact decay_line hr _
  simp

theorem burden_price (hz : 0<z) (d : drift z=0) (hr : r<log 2) (w : Word) :
    (draw hz 1).mean (fun u => burden (w++u)) ≤
      burden w+2/(log 2-r)*lowWeight r w := by
  let A := 1+risk (log 2) w+factor (log 2) w
  have p : 0≤A := by
    unfold A
    have := risk_nonneg (log 2) w
    have := factor_pos (log 2) w
    positivity
  calc
    _ ≤ (draw hz 1).mean (fun u => A*credit Ballot (w++u)) := by
      apply Law.mono
      intro u l
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (mem_words.mp l)
      apply mul_le_mul_of_nonneg_right _ (credit_nonneg (P:=Ballot) (fun _ h => h) _)
      unfold A
      linarith [risk_increment w i]
    _ ≤ A*credit Ballot w := by
      rw [Law.lmul]
      exact mul_le_mul_of_nonneg_left (credit_mean hz d ballot_closed (fun _ h => h) w) p
    _ ≤ _ := by unfold A burden;linarith [risk_charge hr w]

theorem total_burden (hz : 0<z) (d : drift z=0) (hr : 0<r) (lr : r<log 2)
    (n : ℕ) :
    (draw hz n).mean burden ≤ 1+2/(log 2-r)*(1/(tilt z r-1)) := by
  suffices (draw hz n).mean burden ≤ 1+2/(log 2-r)*partialSum (visits z r) n from
    this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (visits_sum hz hr (tilt_critical hz d hr) n) (by have := sub_pos.mpr lr; positivity)))
  induction n with
  | zero =>
    have a : Ballot [] := by
      intro u v h
      have : u=[] := (List.append_eq_nil_iff.mp h.symm).1
      simp [this,ones]
    simp [draw_zero,burden,risk,credit,flag,a,partialSum]
  | succ n ih =>
    rw [draw_split]
    refine (Law.mono _ (fun w _ => burden_price hz d lr w)).trans ?_
    rw [Law.add,Law.lmul,← visits_mean,partial_step]
    linarith

def capped (K : ℕ) := budget K (fun _ => True)

theorem capped_credit (K : ℕ) (w : Word) :
    (K:ℝ)*credit Ballot w ≤ (K:ℝ)*credit (capped K) w + burden w := by
  have a := credit_nonneg (P:=Ballot) (fun _ h => h) w
  have c := risk_nonneg (log 2) w
  have f : 0≤burden w := mul_nonneg (by linarith) a
  by_cases p : Ballot w
  · by_cases b : C w<K*3^ones w
    · have t : capped K w := ⟨p,b,trivial⟩
      simpa [credit,flag,p,t] using f
    have e : ¬capped K w := fun g => b g.2.1
    have low : (K:ℝ)*3^ones w ≤ C w := by exact_mod_cast le_of_not_gt b
    have r : (K:ℝ)≤1+risk (log 2) w := by
      rw [add_comm]
      apply le_of_mul_le_mul_right _ (by positivity : 0<(3:ℝ)^ones w)
      rw [risk_exact]
      exact le_add_of_le_of_nonneg low (by positivity)
    have z : credit (capped K) w=0 := by simp [credit,flag,e]
    rw [z,mul_zero,zero_add,burden]
    exact mul_le_mul_of_nonneg_right r a
  have e : ¬capped K w := fun g => p g.1
  simpa [credit,flag,p,e] using f

theorem budget_floor (hz : 0<z) (d : drift z=0) (hr : 0<r) (lr : r<log 2) :
    ∃ (K : ℕ) (c : ℝ), 0<c ∧ ∀ n, c≤assets z (capped K) (1+n) := by
  let B := 1+2/(log 2-r)*(1/(tilt z r-1))
  let c := riseChance z*(kappa-1)/2
  have p : 0<c := by
    unfold c riseChance
    have h : 0<kappa-1 := by linarith [kappa_strict.1]
    positivity
  obtain ⟨K,t⟩ := exists_nat_gt (B/c)
  have s : B<(K:ℝ)*c := (div_lt_iff₀ p).mp t
  refine ⟨K,c,p,?_⟩
  intro n
  have h : (K:ℝ)*assets z Ballot (1+n) ≤
      (K:ℝ)*assets z (capped K) (1+n)+B := by
    rw [assets_mean hz,assets_mean hz,← Law.lmul,← Law.lmul]
    refine (Law.mono _ (fun w _ => capped_credit K w)).trans ?_
    rw [Law.add]
    exact add_le_add le_rfl (total_burden hz d hr lr _)
  have a := mul_le_mul_of_nonneg_left (ballot_assets hz d n) (Nat.cast_nonneg (α:=ℝ) K)
  by_contra! l
  have j := mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg (α:=ℝ) K)
  unfold c at *
  linarith

end

end CollatzAnalysis.Survival
