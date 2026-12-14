import CollatzAnalysis.HeightSample
import CollatzAnalysis.GridSum
import Collatz.TernaryProfile

/-!
# Uniform averages over the roots of inverse trees

Read $U_t(y)$ as the largest multiplier of an inverse path
of length at most $t$. What does it mean to average a function
of $U_t$ over all roots? Take each residue modulo $3^t$ once.
There is no need to assume the two possible branches are
independent. Doubling permutes the residues. The odd predecessor
is available on a third of the roots at the next level. On
those roots it too runs through every residue once.

The permutation lemma `Grid.permute` also occurs in the
analysis of numerators of balanced cycle words. Here the
coprime pair is simply 2 and a power of 3.
-/

namespace CollatzAnalysis.Visits

open Collatz Collatz.FirstRows Finset

noncomputable def U (t y : ℕ) : ℝ := (profile t y:ℝ)/2^t

noncomputable def average (t : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ y ∈ range (3^t), f y)/3^t

theorem one_le_U (t y : ℕ) : 1 ≤ U t y := by
  rw [U,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (profile_bounds t y).1

theorem U_mod (t y : ℕ) : U t (y%3^t) = U t y := by
  rw [U,U,profile_mod]

theorem U_step (t y : ℕ) : U (t+1) y = max 1 (max
    (U t (2*y)/2) (if y%3=2 then 3*U t (prior y)/2 else 0)) := by
  simp only [U,profile]
  have h : (0:ℝ)<2^(t+1) := by positivity
  split <;> push_cast <;> simp only [← max_div_div_right h.le] <;>
    simp [pow_succ] <;> congr 2 <;> ring

theorem sum_period (t b : ℕ) (f : ℝ → ℝ) :
    (∑ i ∈ range (3^t), f (U t (2*i+b))) = ∑ i ∈ range (3^t), f (U t i) := by
  have cop : Nat.Coprime 2 (3^t) := Nat.Coprime.pow_right _ (by decide)
  have h := Grid.permute cop (by positivity) (fun i => f (U t (i+b)))
  have q (i : ℕ) : U t (2*i%3^t+b) = U t (2*i+b) := by
    rw [← U_mod t (2*i%3^t+b),Nat.mod_add_mod,U_mod]
  simp only [q] at h
  rw [h]
  clear h q
  induction b with
  | zero => simp
  | succ b ih =>
    have e := sum_range_succ' (fun i => f (U t (i+b))) (3^t)
    rw [sum_range_succ] at e
    have a : U t (3^t+b)=U t b := by
      rw [U,U,Nat.add_comm,profile_period]
    simp only [a,Nat.zero_add,Nat.add_right_comm _ 1 b] at e
    simp only [← Nat.add_assoc]
    exact add_right_cancel (e.symm.trans (congrArg (· + f (U t b)) ih))

theorem sum_triple (n : ℕ) (f : ℕ → ℝ) (period : ∀ i, f (n+i)=f i) :
    (∑ i ∈ range (n*3), f i) = 3*∑ i ∈ range n, f i := by
  rw [show n*3=n+(n+n) by omega,sum_range_add]
  simp only [period]
  rw [sum_range_add]
  simp only [period]
  ring

theorem sum_third (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (n*3), if i%3=2 then f (prior i) else 0) =
      ∑ j ∈ range n, f (2*j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    simp [show prior (n*3+2)=2*n+1 by unfold prior; omega,
      show (n*3+2)%3=2 by omega,show (n*3+1)%3=1 by omega]

theorem average_even (t : ℕ) (f : ℝ → ℝ) :
    average (t+1) (fun y => f (U t (2*y))) = average t (fun i => f (U t i)) := by
  have h (i : ℕ) : f (U t (2*(3^t+i)))=f (U t (2*i)) := by
    rw [show 2*(3^t+i)=2*i+3^t+3^t by omega,U,U,profile_period,profile_period]
  rw [average,average,Nat.pow_succ,sum_triple _ _ h,pow_succ]
  have e := sum_period t 0 f
  simp only [add_zero] at e
  rw [e]
  field_simp

theorem average_odd (t : ℕ) (f : ℝ → ℝ) :
    average (t+1) (fun y => if y%3=2 then f (U t (prior y)) else 0) =
      average t (fun i => f (U t i))/3 := by
  rw [average,average,Nat.pow_succ,sum_third _ (fun i => f (U t i)),sum_period,pow_succ]
  ring

theorem average_add (t : ℕ) (f g : ℕ → ℝ) :
    average t (fun y => f y + g y)=average t f + average t g := by
  simp only [average,sum_add_distrib,add_div]

theorem average_scale (t : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    average t (fun y => c * f y) = c * average t f := by
  simp only [average,← mul_sum,mul_div_assoc]

theorem average_const (t : ℕ) (c : ℝ) : average t (fun _ => c) = c := by
  simp [average]

theorem average_le {t : ℕ} {f g : ℕ → ℝ} (h : ∀ y, f y ≤ g y) :
    average t f ≤ average t g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem as_average (p : ℕ → ℕ) (t : ℕ) {b : ℕ} (bp : 0<b) :
    ((((List.range (3^t)).map p).sum:ℕ):ℝ)/((b:ℝ)*6^t) =
    average t (fun y => (p y:ℝ)/((b:ℝ)*2^t)) := by
  have e (n : ℕ) :
      ((((List.range n).map p).sum:ℕ):ℝ) = ∑ i ∈ range n, (p i:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,sum_range_succ]
  rw [e,average,← Finset.sum_div]
  rw [show (6:ℝ)=2*3 by norm_num,mul_pow]
  field_simp

theorem mean (t : ℕ) : whole.coeff t = average t (U t) := by
  have h := as_average (profile t) t (by decide : 0<1)
  change (FirstRows.mass t:ℝ) / ((6^t:ℕ):ℝ) = average t (fun i => (profile t i:ℝ)/2^t)
  simpa [FirstRows.mass] using h

theorem clipped_mean (a b t : ℕ) (p : 0<b) :
    (height a b p).coeff t = average t (fun i => min (U t i) ((a:ℝ)/b)) := by
  let f := fun r => min (b*profile t r) (a*2^t)
  have h := as_average f t p
  simp only [height,Sample.coeff,clipped,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [h]
  apply congrArg (average t)
  funext i
  simp only [f,U,Nat.cast_min,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← min_div_div_right (show (0:ℝ)≤b*2^t by positivity)]
  congr 1 <;> field_simp

theorem half_more : (3:ℝ)/2 < whole.limit := by
  apply lt_of_lt_of_le _ (whole.coeff_le 12)
  have e (t n : ℕ) (he : FirstRows.mass t=n) : whole.coeff t = (n:ℝ)/6^t := by
    simp only [whole,Sample.coeff,Nat.cast_pow,Nat.cast_ofNat,he]
  rw [e _ _ mass_twelve]
  norm_num

theorem U_le_next (t y : ℕ) : U t y ≤ U (t+1) y := by
  induction t generalizing y with
  | zero => simpa [U,profile] using one_le_U 1 y
  | succ t ih =>
    rw [U_step,U_step (t+1)]
    apply max_le_max (le_refl _)
    refine max_le_max (by gcongr; exact ih _) ?_
    split
    · gcongr; exact ih _
    exact le_rfl

theorem average_repeat (t : ℕ) (f : ℝ → ℝ) :
    average (t+1) (fun y => f (U t y)) = average t (fun y => f (U t y)) := by
  have e (i : ℕ) : f (U t (3^t+i))=f (U t i) := by
    rw [U,U,Nat.add_comm,profile_period]
  rw [average,average,Nat.pow_succ,sum_triple _ _ e,pow_succ]
  field_simp

theorem average_increasing {f : ℝ → ℝ} (h : Monotone f) :
    Monotone (fun t => average t (fun y => f (U t y))) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [← average_repeat t f]
  exact average_le fun y => h (U_le_next _ _)

end CollatzAnalysis.Visits
