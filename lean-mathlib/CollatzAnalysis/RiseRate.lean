import CollatzAnalysis.RiseMixing

namespace CollatzAnalysis.Mixing

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

/-!
# A finite, uniform bound for the cyclic walk

To reach a point on the circle at most one turn is needed.
Cauchy–Schwarz bounds the oscillation by the length of that
turn times the energy drop, after squaring. Every subsequent
average obeys the same bound. We may therefore charge the final
squared error to *every* preceding energy drop.
-/

variable {z : ℝ} {P n : ℕ} {g : ℕ → ℝ}

def slopeSum (hz : 0 < z) (g : ℕ → ℝ) (P n : ℕ) :=
  ∑ j ∈ range P, (walk hz g n (j+1)-walk hz g n j)^2

theorem arc_difference (hz : 0 < z) (per : ∀ j, g (j+P) = g j)
    (n j : ℕ) {i : ℕ} (hi : i < P) :
    (walk hz g n (j+i)-walk hz g n j)^2 ≤ (P:ℝ)*slopeSum hz g P n := by
  let d := fun k => walk hz g n (k+1) - walk hz g n k
  have r := sum_mul_sq_le_sq_mul_sq (range i) (fun _ => (1:ℝ)) (fun k => d (j+k))
  have tel : (∑ k ∈ range i, d (j+k)) = walk hz g n (j+i)-walk hz g n j := by
    simpa only [d,add_assoc,add_zero] using sum_range_sub (fun k => walk hz g n (j+k)) i
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,tel] at r
  apply r.trans
  apply mul_le_mul (by exact_mod_cast hi.le) _ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have e := cycle_shift (P:=P) (g:=fun k => d k ^ 2)
    (fun k => by unfold d; rw [walk_period hz per,add_right_comm k P,walk_period hz per]) j
  change _ ≤ ∑ k ∈ range P, d k ^ 2
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi.le) fun _ _ _ => sq_nonneg _

theorem walk_oscillation (hz : 0 < z) (hp : 0<P) (per : ∀ j, g (j+P) = g j)
    (n j : ℕ) :
    (walk hz g n j - (∑ i ∈ range P, g i)/(P:ℝ))^2 ≤ (P:ℝ)*slopeSum hz g P n := by
  let L : Law ℕ := ⟨range P,fun _ => (P:ℝ)⁻¹,fun _ => by positivity,by
    rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]⟩
  have r := L.sq_le (fun i => walk hz g n (j+i)-walk hz g n j)
  have a : L.mean (fun i => walk hz g n (j+i)) = (∑ i ∈ range P, g i)/(P:ℝ) := by
    simp only [Law.mean,L,← mul_sum,cycle_shift (walk_period hz per n),walk_sum hz per,
      div_eq_inv_mul]
  rw [Law.sub,L.const,a,sub_sq_comm] at r
  exact r.trans (L.le fun i hi => arc_difference hz per n j (mem_range.mp hi))

theorem walk_later (hz : 0 < z) (hp : 0<P) (per : ∀ j, g (j+P) = g j)
    {k n : ℕ} (hk : k≤n) (j : ℕ) :
    (walk hz g n j - (∑ i ∈ range P, g i)/(P:ℝ))^2 ≤ (P:ℝ)*slopeSum hz g P k := by
  let b := (∑ i ∈ range P, g i)/(P:ℝ)
  let L := draw hz (n-k)
  have s : walk hz g n j = L.mean (fun w => walk hz g k (j+ones w)) := by
    unfold walk L
    conv_lhs => rw [← Nat.sub_add_cancel hk,draw_split]
    simp only [ones_append,add_assoc]
  rw [s]
  change (L.mean _ - b)^2 ≤ _
  rw [← L.const b,← L.sub]
  exact (L.sq_le _).trans (L.le fun w _ => walk_oscillation hz hp per _ _)

def walkError (z : ℝ) (P n : ℕ) := √((P:ℝ)^2 / ((n+1:ℝ) * (z/(1+z)^2)))

theorem walk_bound (hz : 0 < z) (hp : 0<P) (per : ∀ j, g (j+P) = g j)
    (cap : ∀ j, |g j| ≤ 1) (n j : ℕ) :
    |walk hz g n j - (∑ i ∈ range P, g i)/(P:ℝ)| ≤ walkError z P n := by
  let t := walk hz g n j - (∑ i ∈ range P, g i)/(P:ℝ)
  have a (k : ℕ) (hk : k ∈ range (n+1)) :
      z/(1+z)^2 * t^2 ≤ (P:ℝ)*(energy hz g P k - energy hz g P (k+1)) := by
    rw [energy_drop hz per,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (walk_later hz hp per (Nat.le_of_lt_succ (mem_range.mp hk)) j) (by positivity)
  have w := sum_le_sum a
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_range_sub'] at w
  have c : energy hz g P 0 ≤ P := by
    have u (i : ℕ) : walk hz g 0 i ^ 2 ≤ 1 := by
      simp only [walk,draw_zero,ones,List.count_nil,add_zero]
      nlinarith [sq_abs (g i),cap i,abs_nonneg (g i)]
    simpa [energy] using sum_le_sum (s:=range P) (fun i _ => u i)
  have d : 0 ≤ energy hz g P (n+1) := sum_nonneg fun _ _ => sq_nonneg _
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,le_div_iff₀ (by positivity)]
  push_cast at w
  rw [mul_comm, mul_assoc]
  apply w.trans
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem walkError_zero (z : ℝ) (P : ℕ) :
    Tendsto (walkError z P) atTop (𝓝 0) := by
  have h := ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))).const_div_atTop ((P:ℝ)^2)).div_const (z/(1+z)^2)
  rw [zero_div] at h
  simpa only [div_div,Real.sqrt_zero] using! h.sqrt

end

end CollatzAnalysis.Mixing
