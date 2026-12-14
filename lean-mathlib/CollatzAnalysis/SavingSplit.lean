import CollatzAnalysis.AlignedCount

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# Splitting by the time saved

For a first loss at step $n$ let $s$ be the winning clock
and $d=n-s$ the saving. The two estimates have factors
$6^d\rho^s$ and $a^d$ with both $\rho,a$ below one.
Choose a block size $J+1$ with $6\rho^J<1$. Use the
first estimate for $Jd≤s$ and the second otherwise.
A single exponential then bounds the smaller of the two.
-/

theorem small_factor {b ρ : ℝ} {J d s : ℕ} (hr : 0<ρ) (h : ρ≤b)
    (a : 6*ρ^J ≤ b^(J+1)) (c : J*d≤s) :
    (6:ℝ)^d*ρ^s ≤ b^(d+s) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le c
  have l : d+(J*d+k)=(J+1)*d+k := by rw [Nat.succ_mul];omega
  rw [l,pow_add ρ,pow_mul ρ J d,← mul_assoc,← mul_pow]
  rw [pow_add,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) a d)
    (pow_le_pow_left₀ hr.le h k) (by positivity) (by have := hr.trans_le h;positivity)

theorem big_factor {a b : ℝ} {J d s : ℕ} (ha : 0≤a) (hb : b≤1)
    (hp : 0<b) (ab : a≤b^(J+1)) (c : s≤J*d) :
    a^d≤b^(d+s) := by
  refine (pow_le_pow_left₀ ha ab d).trans ?_
  rw [← pow_mul]
  apply pow_le_pow_of_le_one hp.le hb
  rw [Nat.succ_mul]
  omega

structure SavingRate (z : ℝ) where
  r : ℝ
  ρ : ℝ
  b : ℝ
  J : ℕ
  bias : 1≤z
  tilt_pos : 0<r
  pair_pos : 0<ρ
  faster : ρ≤b
  slow : b<1
  front : max (shrink z r) (tilt z r)≤b^(J+1)
  back : 6*ρ^J≤b^(J+1)
  meetings : ∀ s a, joint z s a≤2*ρ^s

theorem saving_rate {z : ℝ} (hz : 0<z) (d : 0<drift z) :
    Nonempty (SavingRate z) := by
  obtain ⟨r,p,_,a,b⟩ := two_costs hz d
  obtain ⟨ρ,q,l,m⟩ := first_meet_exp hz d
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one q.le l).const_mul 6
  rw [mul_zero] at t
  obtain ⟨J,c⟩ := (t.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).exists
  have e : max (max (shrink z r) (tilt z r)) (6*ρ^J)<(1:ℝ)^(J+1) := by
    rw [one_pow]
    exact max_lt (max_lt b a) c
  have g : ContinuousAt (fun t : ℝ => t^(J+1)) 1 := by fun_prop
  have h : ∀ᶠ x : ℝ in 𝓝[<] 1, x<1 := self_mem_nhdsWithin
  obtain ⟨u,j,k,v⟩ := (h.and (eventually_nhdsWithin_of_eventually_nhds
    ((lt_mem_nhds l).and (g.eventually (lt_mem_nhds e))))).exists
  have w := max_lt_iff.mp v
  exact ⟨⟨r,ρ,u,J,(favored hz d).le,p,q,k.le,j,w.1.le,w.2.le,m⟩⟩

variable {z : ℝ}

theorem SavingRate.positive (P : SavingRate z) : 0<P.b := P.pair_pos.trans_le P.faster

theorem saving_bound (P : SavingRate z) {n s : ℕ} (hs : s≤n) :
    mass z (defeated s) n ≤ 4*(n+1:ℝ)^3*P.b^n := by
  have hz : 0<z := lt_of_lt_of_le (by norm_num) P.bias
  have h : n-s+s=n := Nat.sub_add_cancel hs
  rcases le_total (P.J*(n-s)) s with c|c
  · have t := small_factor P.pair_pos P.faster P.back c
    rw [h] at t
    refine (small_saving P.bias P.pair_pos P.meetings n s).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left t (by positivity)
  have u := (shrink_pos hz P.r).trans_le (le_max_left _ (tilt z P.r))
  have t := big_factor u.le P.slow.le P.positive P.front c
  rw [h] at t
  refine (large_saving hz P.tilt_pos.le n s).trans ?_
  apply mul_le_mul _ t (by positivity) (by positivity)
  rw [pow_succ (n+1:ℝ) 2]
  nlinarith [mul_nonneg (sq_nonneg (n+1:ℝ)) (Nat.cast_nonneg (α:=ℝ) n)]

theorem first_loss_bound (P : SavingRate z) (n : ℕ) :
    mass z Multiplier.Fresh n ≤ 5*(n+1:ℝ)^4*P.b^n := by
  have hz : 0<z := lt_of_lt_of_le (by norm_num) P.bias
  have a := P.positive
  have h := (le_max_right _ (tilt z P.r)).trans P.front
  have e : tilt z P.r≤P.b :=
    h.trans (pow_le_of_le_one a.le P.slow.le (by omega))
  refine (first_upper hz P.tilt_pos n).trans ?_
  calc
    _ ≤ P.b^n+∑ _s ∈ range (n+1), 4*(n+1:ℝ)^3*P.b^n :=
      add_le_add (pow_le_pow_left₀ (tilt_pos hz _).le e _)
        (sum_le_sum fun _ g => saving_bound P (Nat.le_of_lt_succ (mem_range.mp g)))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      have t := one_le_pow₀ (show (1:ℝ)≤n+1 by simp) (n:=4)
      linarith [mul_le_mul_of_nonneg_right t (show 0≤P.b^n by positivity)]

theorem first_step_error (P : SavingRate z) (n : ℕ) :
    wins z n-wins z (n+1) ≤ 5*((n:ℝ)+1+1)^4*P.b^(n+1) := by
  have hz : 0<z := lt_of_lt_of_le (by norm_num) P.bias
  rw [first_change hz]
  simpa using first_loss_bound P (n+1)

end

end CollatzAnalysis.Survival
