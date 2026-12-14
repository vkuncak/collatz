import CollatzAnalysis.BinomialBounds

/-!
# Where the binomial law enters

In an $n$-fold comparison, the coefficient of the translation
by $h\log 3-n\log 2$ is $\binom nh 3^h/4^n$. The following
identity expands the full operator, so it also applies to
functions other than the upper tail.
-/

namespace CollatzAnalysis.Visits

open Real Finset

noncomputable def mass (n h : ℕ) : ℝ := (n.choose h:ℝ)*3^h/4^n

theorem mass_zero (n : ℕ) : mass (n+1) 0 = mass n 0 / 4 := by
  simp [mass, pow_succ]
  ring

theorem mass_step (n h : ℕ) :
    mass (n+1) (h+1) = mass n (h+1)/4 + 3 * mass n h/4 := by
  simp only [mass,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
  ring

theorem mass_end (n : ℕ) : mass n (n+1) = 0 := by
  simp [mass]

theorem mass_split (n : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ range (n+2), mass (n+1) h * f h =
    ((∑ h ∈ range (n+1), mass n h * f h) +
     3*(∑ h ∈ range (n+1), mass n h * f (h+1)))/4 := by
  have last : ∑ h ∈ range (n+2), mass n h * f h = ∑ h ∈ range (n+1), mass n h * f h := by
    rw [sum_range_succ, mass_end, zero_mul,add_zero]
  rw [← last, sum_range_succ', sum_range_succ' (fun h => mass n h * f h)]
  simp only [mass_step, mass_zero, add_mul,div_mul_eq_mul_div,mul_assoc,sum_add_distrib,
    ← sum_div,← mul_sum]
  ring

theorem roll_sum (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    roll n f x = ∑ h ∈ range (n+1), mass n h * f (x-(h*log 3-n*log 2)) := by
  induction n generalizing x with
  | zero => simp [roll,mass]
  | succ n ih =>
    rw [roll, transfer, ih, ih, mass_split n (fun h => f (x-(h*log 3-(n+1:ℕ)*log 2)))]
    simp only [log_div (by norm_num : (3:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Nat.cast_add,
      Nat.cast_one]
    congr 2
    · apply sum_congr rfl
      intros
      congr 2
      ring
    congr 1
    apply sum_congr rfl
    intros
    congr 2
    ring

theorem bin_sum (n : ℕ) (x : ℝ) :
    bin n x = ∑ h ∈ range (n+1), if x≤h*log 3-n*log 2 then mass n h else 0 := by
  simp only [bin,roll_sum,cut,sub_nonpos, mul_ite,mul_one,mul_zero]

theorem mass_nonneg (n h : ℕ) : 0 ≤ mass n h := by unfold mass; positivity

theorem mass_sum (n : ℕ) : ∑ h ∈ range (n+1), mass n h = 1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have k := mass_split n (fun _ => 1)
    simp only [mul_one, ih] at k
    norm_num at k
    exact k

end CollatzAnalysis.Visits
