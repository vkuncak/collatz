import CollatzAnalysis.DepthRate

/-!
# A binomial comparison that keeps track of overlaps

The averaging operator is linear even though the inverse
search uses maxima. Apply the operator many times to the
**change** between deadlines. This gives upper bounds for
both what has appeared and what is still missing.

The test $y\le a$ becomes a binomial upper tail after $n$
applications. Indeed each shift subtracts either $\log(3/2)$
or $-\log 2$. Their average is the speed from the previous
section.
-/

namespace CollatzAnalysis.Visits

open Real Filter Topology

noncomputable def roll : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n+1, f => transfer (roll n f)

noncomputable def cut (a y : ℝ) : ℝ := if y≤a then 1 else 0

noncomputable def bin (n : ℕ) := roll n (cut 0)

theorem bin_succ (n : ℕ) (x : ℝ) :
    bin (n+1) x = (bin n (x+log 2) + 3*bin n (x-log (3/2)))/4 := by
  rw [bin,roll,transfer]; rfl

theorem roll_cut (n : ℕ) (a x : ℝ) : roll n (cut a) x = bin n (x-a) := by
  induction n generalizing x with
  | zero => simp [bin,roll,cut]
  | succ n ih =>
    rw [roll,transfer,ih,ih,bin_succ]
    ring_nf

theorem roll_le {f g : ℝ → ℝ} (h : ∀ y, f y≤g y) (n : ℕ) (x : ℝ) :
    roll n f x ≤ roll n g x := by
  induction n generalizing x with
  | zero => exact h _
  | succ n ih => exact transfer_mono ih x

theorem roll_linear (n : ℕ) (a b c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    roll n (fun y => a*f y + b*g y + c) x =
      a*roll n f x + b*roll n g x + c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [roll,transfer,ih]
    ring

theorem roll_quadratic (a b c : ℝ) (n : ℕ) (x : ℝ) :
    roll n (quadratic a b c 0) x = quadratic a b c n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [roll,funext ih,transfer_quadratic]

theorem bin_far {n : ℕ} {x : ℝ} (h : speed*n<x) :
    bin n x ≤ spread*n/(x-speed*n)^2 := by
  let d := x-speed*n
  have p : 0<d := sub_pos.mpr h
  have bound (y : ℝ) : cut 0 y ≤ quadratic (1/d^2) (-d) 0 0 y := by
    unfold cut quadratic
    split
    · simp only [Nat.cast_zero,mul_zero,sub_zero,add_zero,one_div,inv_mul_eq_div]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have v := spread_pos
    positivity
  have q := roll_le bound n x
  rw [roll_quadratic,quadratic] at q
  rw [bin]
  simpa only [d,add_neg_cancel,zero_pow (by decide : 2≠0),zero_add,add_zero,
    one_div,inv_mul_eq_div] using q

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

theorem Front.missing (p : Front f g) (n m : ℕ) (x : ℝ) :
    g x - f (n+m) x ≤ roll n (fun y => g y - f m y) x := by
  induction n generalizing x with
  | zero => simp [roll]
  | succ n ih =>
    rw [Nat.succ_add,roll]
    exact (p.gap _ _).trans (transfer_mono ih _)

theorem Front.gained (p : Front f g) (n m : ℕ) (x : ℝ) :
    f (n+m) x - f n x ≤ roll n (f m) x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_add,roll]
    exact sub_le_self _ (p.range _ _).1
  | succ n ih =>
    rw [Nat.succ_add,roll]
    exact (p.change (Nat.le_add_right _ _) x).trans (transfer_mono ih _)

theorem cut_nonneg (a x : ℝ) : 0 ≤ cut a x := by unfold cut; split <;> norm_num

theorem cut_le (a x : ℝ) : cut a x ≤ 1 := by unfold cut; split <;> norm_num

theorem Front.limit_le (p : Front f g) (x : ℝ) : g x≤1 :=
  le_of_tendsto' (p.limit x) (fun n => (p.range n x).2)

theorem Front.first (p : Front f g) {d B a : ℝ} (pd : 0<d) (pb : 0≤B)
    (r : ∀ y, a≤y → g y≤B) (n m : ℕ) (x : ℝ) :
    f (n+m) x - f n x ≤ B*bin n (x-(speed*m+d)) + bin n (x-a) + spread*m/d^2 := by
  have u := spread_pos
  have h (y : ℝ) :
      f m y ≤ B*cut (speed*m+d) y + 1*cut a y + spread*m/d^2 := by
    by_cases hi : y≤speed*m+d
    · rw [cut,ite_eq_left hi,mul_one,one_mul]
      apply (p.le_limit m _).trans
      rcases le_total y a with l|l
      · rw [cut,ite_eq_left l]
        linarith [p.limit_le y,show 0≤spread*m/d^2 by positivity]
      linarith [r y l,cut_nonneg a y,show 0≤spread*m/d^2 by positivity]
    have q := p.above (t:=m) (x:=y) (by linarith)
    have b : spread*m/(y-speed*m)^2 ≤ spread*m/d^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ pd.le (by linarith) _
    exact (q.trans b).trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg pb (cut_nonneg _ _)) (by rw [one_mul]; apply cut_nonneg)))
  have c := (p.gained n m x).trans (roll_le h n x)
  rwa [roll_linear,roll_cut,roll_cut,one_mul] at c

theorem Front.last (p : Front f g) {d B a : ℝ} (pd : 0<d) (pb : 0≤B)
    (r : ∀ y, a≤y → g y≤B) (n m : ℕ) (x : ℝ) :
    g x - f (n+m) x ≤
    -B*bin n (x-(speed*m-d)) + bin n (x-a) + (B+(4*spread*m+32)/d^2) := by
  have u := spread_pos
  have h (y : ℝ) :
      g y - f m y ≤ -B*cut (speed*m-d) y + 1*cut a y + (B+(4*spread*m+32)/d^2) := by
    by_cases hi : y≤speed*m-d
    · rw [cut,ite_eq_left hi,mul_one,one_mul]
      have q := p.below (t:=m) (x:=y) (by linarith)
      have b : (4*spread*m+32)/(speed*m-y)^2 ≤ (4*spread*m+32)/d^2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ pd.le (by linarith) _
      linarith [cut_nonneg a y]
    rw [cut,ite_eq_right hi,mul_zero,zero_add,one_mul]
    have s : 0≤(4*spread*m+32)/d^2 := by positivity
    rcases le_total y a with l|l
    · rw [cut,ite_eq_left l]
      linarith [p.limit_le y,(p.range m y).1]
    linarith [r y l,cut_nonneg a y,(p.range m y).1]
  have c := (p.missing n m x).trans (roll_le h n x)
  rwa [roll_linear,roll_cut,roll_cut,one_mul] at c

end CollatzAnalysis.Visits
