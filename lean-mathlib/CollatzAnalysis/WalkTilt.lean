import CollatzAnalysis.WalkRisk

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Real Mixing

/-!
# A distribution of parity words

The parameter $z>0$ is the ratio of the probability of
a rise to the probability of a fall. Write $\lambda(r)$
for the mean of the single-step factor $e^{-rD}$.
Independence makes the mean for a whole word of length
$n$ equal to $\lambda(r)^n$.

Two estimates drive the argument. If $\lambda(r)<1$
then the expected sum of the charges at falls stays
bounded. Also the probability that a long prefix still
has a small score decreases exponentially for $r>0$.
These are finite weighted sums over the same parity
words as in the counting problem.
-/

def riseChance (z : ℝ) := z / (1+z)

def tilt (z r : ℝ) := (exp r + z*exp (-r*(kappa-1)))/(1+z)

def wins (z : ℝ) (n : ℕ) := mass z Live n

theorem tilt_pos {z : ℝ} (hz : 0<z) (r : ℝ) : 0<tilt z r := by unfold tilt;positivity

theorem mass_mono {z : ℝ} (hz : 0<z) {P Q : Word → Prop} (n : ℕ)
    (h : ∀ {w}, w.length=n → P w → Q w) : mass z P n≤mass z Q n := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => wt_nonneg hz w)
  intro w hw
  obtain ⟨l,p⟩ := mem_pool.mp hw
  exact mem_pool.mpr ⟨l,h l p⟩

def flag (P : Word → Prop) (w : Word) : ℝ := if P w then 1 else 0

theorem mass_mean {z : ℝ} (hz : 0<z) (P : Word → Prop) (n : ℕ) :
    mass z P n = (draw hz n).mean (flag P) := by
  rw [mass,pool,sum_filter,Law.mean]
  change _ = ∑ _ ∈ words n, _
  apply sum_congr rfl
  intro w hw
  simp only [flag,draw,wt,mem_words.mp hw,mul_ite,mul_one,mul_zero]

theorem mass_le_one {z : ℝ} (hz : 0<z) (P : Word → Prop) (n : ℕ) : mass z P n≤1 := by
  rw [mass_mean hz]
  apply Law.le
  intro w _
  unfold flag
  split <;> norm_num

theorem wins_le {z : ℝ} (hz : 0<z) : Antitone (wins z) := by
  intro i j l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [wins,wins,mass_mean hz,mass_mean hz,draw_split]
  apply Law.mono
  intro w _
  apply Law.le
  intro v _
  simp only [flag]
  split
  · rename_i e
    simp [e.prefix]
  split <;> norm_num

theorem factor_mean {z : ℝ} (hz : 0<z) (r : ℝ) (n : ℕ) :
    (draw hz n).mean (factor r)=tilt z r ^ n := by
  induction n with
  | zero => simp [draw_zero]
  | succ n ih =>
    have f (b : Bool) (w : Word) : factor r (b::w)=factor r [b]*factor r w :=
      factor_append r [b] w
    rw [draw_step]
    have g (w : Word) : factor r (false::w)=exp r*factor r w := (f ..).trans (by rw [factor_fall])
    have h (w : Word) : factor r (true::w)=exp (-r*(kappa-1))*factor r w :=
      (f ..).trans (by rw [factor_rise])
    simp only [g,h,Law.lmul,ih]
    rw [pow_succ',tilt]
    ring

theorem risk_mean {z r : ℝ} (hz : 0<z) (b : tilt z r<1) (n : ℕ) :
    (draw hz n).mean (risk r)≤1/(1-tilt z r) := by
  induction n with
  | zero =>
    rw [draw_zero,risk]
    exact div_nonneg (by norm_num) (by linarith)
  | succ n ih =>
    rw [draw_step]
    simp only [risk,Law.add,Law.const,Law.lmul]
    set A := (draw hz n).mean (risk r)
    calc
      _ = 1/(1+z)+tilt z r*A := by rw [tilt];ring
      _ ≤ 1+tilt z r*(1/(1-tilt z r)) := add_le_add
        (div_le_self (by norm_num) (by linarith)) (mul_le_mul_of_nonneg_left ih (tilt_pos hz _).le)
      _ = _ := by field_simp;ring

theorem capped_mean {z : ℝ} (hz : 0<z) (n : ℕ) (c : ℝ) (P : Word → Prop)
    (r : ℝ) (test : ∀ w, P w → 1 ≤ c*factor r w)
    (pos : 0≤c) : mass z P n ≤ c*tilt z r ^ n := by
  rw [mass_mean hz,← factor_mean hz,← Law.lmul]
  apply Law.mono
  intro w _
  unfold flag
  split
  · exact test _ (by assumption)
  exact mul_nonneg pos (factor_pos ..).le

theorem front_le {z r : ℝ} (hz : 0<z) (hr : 0≤r) (m g : ℕ) :
    mass z (front g) m ≤ exp r ^ g*tilt z r ^ m := by
  apply capped_mean hz _ _ _ _ _ (by positivity)
  intro w h
  rw [factor,← exp_natCast_mul,← exp_add,one_le_exp_iff]
  nlinarith [h.2]

theorem subcritical_le {z r : ℝ} (hz : 0<z) (hr : r≤0) (n : ℕ) :
    wins z n ≤ tilt z r ^ n := by
  have a : ∀ w, Live w → 1≤1*factor r w := by
    intro w p
    rw [one_mul,factor,one_le_exp_iff]
    exact mul_nonneg (neg_nonneg.mpr hr) (score_nonneg p.ballot)
  exact (capped_mean hz n 1 Live r a (by norm_num)).trans (by rw [one_mul])

theorem prepend {z : ℝ} (hz : 0<z) (k n : ℕ)
    (f : Word → ℝ) (pos : ∀ w, 0≤f w) :
    riseChance z ^ k * (draw hz n).mean (fun w => f (List.replicate k true ++ w))
      ≤ (draw hz (k+n)).mean f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,draw_step,List.replicate_succ,pow_succ',mul_assoc]
    have x := ih (fun w => f (true::w)) (fun _ => pos _)
    have y : 0≤(draw hz (k+n)).mean (fun w => f (false::w)) := Law.ge _ (fun _ _ => pos _)
    apply (mul_le_mul_of_nonneg_left x (show 0≤riseChance z by unfold riseChance;positivity)).trans
    rw [riseChance,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left y) (by positivity)

theorem initial_risk (r : ℝ) (w : Word) (k : ℕ) :
    risk r (List.replicate k true ++ w) = exp (-r*(kappa-1))^k * risk r w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,risk,ih,pow_succ',mul_assoc]

theorem safe_mass {z r : ℝ} (hz : 0<z) (hr : 0<r) (hl : r≤log 2) (b : tilt z r<1)
    {k : ℕ} (h : exp (-r*(kappa-1))^k * (1/(1-tilt z r)) ≤ 1/4) (n : ℕ) :
    riseChance z ^ k * (1/2) ≤ mass z (budget 2 (fun _ => True)) (k+n) := by
  let f := flag (budget 2 (fun _ => True))
  let B := exp (-r*(kappa-1))^k
  rw [mass_mean hz]
  apply le_trans _ (prepend hz k n f (by intro w;unfold f flag;split <;> norm_num))
  apply mul_le_mul_of_nonneg_left _ (by unfold riseChance; positivity)
  let g := fun w => f (List.replicate k true ++ w)
  have a : 1 ≤ (draw hz n).mean (fun w => g w + 2*B*risk r w) := by
    apply Law.ge
    intro w _
    have y : B*risk r w = risk r (List.replicate k true ++ w) := (initial_risk ..).symm
    rw [mul_assoc,y]
    unfold g f flag
    split
    · linarith [risk_nonneg r (List.replicate k true ++ w)]
    rename_i q
    have := lt_of_not_ge (mt (small_budget hr hl) q)
    linarith
  rw [Law.add,Law.lmul] at a
  have e := mul_le_mul_of_nonneg_left (risk_mean hz b n) (show 0≤B by unfold B;positivity)
  change (1:ℝ)/2 ≤ (draw hz n).mean g
  change B * (1/(1-tilt z r)) ≤ 1/4 at h
  linarith

end

end CollatzAnalysis.Survival
