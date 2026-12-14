import CollatzAnalysis.HighShortfall

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# What share of the high starts is lost by removing repetitions?

Compare two counting polynomials at the same time. The
first loss is of relative order 1/t for each fixed budget
of at least two falls. Removing the previous-column count
identifies a smaller term of relative order 1/t^3.
-/

open Polynomial

theorem equal_degree_limit {P Q : Polynomial ℚ} (e : P.natDegree=Q.natDegree) :
    Tendsto (fun n : ℕ => P.eval (n:ℚ) / Q.eval (n:ℚ)) atTop
      (𝓝 (P.leadingCoeff / Q.leadingCoeff)) := by
  have u := P.isEquivalent_atTop_lead.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℚ))
  have v := Q.isEquivalent_atTop_lead.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℚ))
  apply (u.div v).tendsto_nhds_iff.mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,Function.comp_apply,e]
  exact (mul_div_mul_right _ _ (show (n:ℚ)^Q.natDegree≠0 by positivity)).symm

theorem ratio_limit {f g : ℕ → ℚ} {N k : ℕ} {P Q : Polynomial ℚ}
    (p : ∀ n : ℕ, P.eval (n:ℚ) = f (N+n))
    (q : ∀ n : ℕ, Q.eval (n:ℚ) = g (N+n))
    (nz : P.leadingCoeff≠0) (e : k+P.natDegree=Q.natDegree) :
    Tendsto (fun t : ℕ => (t:ℚ)^k*f t/g t) atTop (𝓝 (P.leadingCoeff/Q.leadingCoeff)) := by
  let U : Polynomial ℚ := (X+C (N:ℚ))^k
  have a : U.natDegree=k := by
    unfold U
    rw [natDegree_pow,natDegree_X_add_C,mul_one]
  have b : U.leadingCoeff=1 := by
    unfold U
    rw [leadingCoeff_pow,leadingCoeff_X_add_C,one_pow]
  have h : (U*P).natDegree=Q.natDegree := by
    rw [natDegree_mul (leadingCoeff_ne_zero.mp (by rw [b];exact one_ne_zero))
      (leadingCoeff_ne_zero.mp nz),a,e]
  have l := equal_degree_limit h
  rw [leadingCoeff_mul,b,one_mul] at l
  apply (tendsto_add_atTop_iff_nat N).mp
  refine l.congr' (Eventually.of_forall fun n => ?_)
  rw [eval_mul,p,q]
  simp [U,add_comm]

theorem high_polynomial {d N : ℕ} (p : d<N) :
    ∃ P : Polynomial ℚ, P.natDegree=d ∧ P.leadingCoeff=1/(d.factorial:ℚ) ∧
      ∀ n : ℕ, P.eval (n:ℚ)=((Peaks.highRows (N+n) d).card:ℚ) := by
  obtain ⟨P,x,y,g⟩ := leading_from_diff (N:=N) one_ne_zero
    (fun t _ => abundance_top d t)
  exact ⟨P,x,y,fun n => (g n).trans (abundance_rows (by omega))⟩

theorem normalized_loss {d k : ℕ} {f : ℕ → ℚ} (u : k≤d)
    (s : ∀ n, startTime d≤n → diff (d-k) f n=1) :
    Tendsto (fun t : ℕ => (t:ℚ)^k * f t / ((Peaks.highRows t d).card:ℚ)) atTop
      (𝓝 ((d.factorial:ℚ) / (d-k).factorial)) := by
  obtain ⟨P,x,y,g⟩ := leading_from_diff one_ne_zero s
  obtain ⟨Q,x',y',g'⟩ := high_polynomial (start_late d)
  have nz : P.leadingCoeff≠0 := by rw [y]; positivity
  have v := ratio_limit (g:=fun t => ((Peaks.highRows t d).card:ℚ)) (k:=k)
    g g' nz (by omega)
  rw [y,y',one_div,one_div,inv_div_inv] at v
  exact v

theorem loss_limit (b : ℕ) :
    Tendsto (fun t : ℕ => (t:ℚ)*bandLoss (b+2) t / ((Peaks.highRows t (b+2)).card:ℚ))
      atTop (𝓝 ((b:ℚ)+2)) := by
  have z : ∀ n, startTime (b+2)≤n → diff (b+2-1) (bandLoss (b+2)) n=1 :=
    fun _ p => loss_top (d:=b) p
  have g := normalized_loss (k:=1) (by omega) z
  rw [show b+2-1=b+1 by omega,Nat.factorial_succ (b+1),Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity)] at g
  simpa only [pow_one,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,one_add_one_eq_two] using g

theorem excess_limit (b : ℕ) :
    Tendsto (fun t : ℕ => (t:ℚ)^3*bandExcess (b+4) t / ((Peaks.highRows t (b+4)).card:ℚ))
      atTop (𝓝 (((b:ℚ)+4)*((b:ℚ)+3)*((b:ℚ)+2))) := by
  have z : ∀ n, startTime (b+4)≤n → diff (b+4-3) (bandExcess (b+4)) n=1 :=
    fun _ p => excess_top (b:=b) p
  have g := normalized_loss (k:=3) (by omega) z
  rw [show b+4-3=b+1 by omega,Nat.factorial_succ (b+3),
    Nat.factorial_succ (b+2),Nat.factorial_succ (b+1),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,← mul_assoc,← mul_assoc,
    mul_div_cancel_right₀ _ (by positivity)] at g
  convert g using 2
  push_cast
  ring

end

end CollatzAnalysis.Collisions
