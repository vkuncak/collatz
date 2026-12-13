import CollatzAnalysis.Greedy
import Collatz.FirstHeights

/-!
# The two sharp envelopes for a single landing

The largest family has x+1 equal to three times a power of two.
Outside that family we prove 4 L(x)+1 ≤ (x+2)^kappa and characterize
equality. All the results in this file are unconditional.
-/

namespace CollatzAnalysis

open Collatz Collatz.FirstHeights

theorem lg_strict {x y : ℕ} (hx : 0 < x) (h : x < y) : lg x < lg y := by
  have hy := hx.trans h
  apply lt_of_not_ge
  intro sw
  have le := (Real.logb_le_logb (b:=2) (x:=(y:ℝ)) (y:=(x:ℝ))
    (by norm_num) (by positivity) (by positivity)).mp sw
  exact h.not_ge (by exact_mod_cast le)

theorem kappa_strict : 3/2 < kappa ∧ kappa < 5/3 := by
  have lo := lg_strict (x:=2^3) (y:=3^2) (by decide) (by decide)
  have hi := lg_strict (x:=3^3) (y:=2^5) (by decide) (by decide)
  rw [lg_two_pow,lg_pow] at lo
  rw [lg_pow,lg_two_pow] at hi
  push_cast at lo hi
  unfold kappa
  constructor <;> linarith

theorem lg_27 : lg 27 = 3*kappa := by
  change lg (3^3) = 3*lg 3
  rw [lg_pow]
  norm_num

/-- Final run calculation, retaining the cost of an odd cofactor q.
The binary time r cancels because log base two of 3 is kappa. -/
theorem final_height {X Y q r : ℕ} (xp : 0 < X) (yp : 0 < Y)
    (large : 27 ≤ q) (preBound : 16*(2^r*q) ≤ 27*X) (final : Y ≤ 3^(r+1)*q) :
    lg Y ≤ kappa*lg X ∧ (lg Y = kappa*lg X → X = 2^(r+4)) := by
  have qp : 0 < q := by omega
  have a := lg_le (by positivity) preBound
  have b := lg_le yp final
  have fq := lg_le (by decide) large
  rw [lg_mul (by decide) (by positivity),lg_mul (by positivity) qp,
    lg_mul (by decide) xp,lg_27,lg_two_pow,show lg 16 = 4 by
      simpa using lg_two_pow 4] at a
  rw [lg_mul (by positivity) qp,lg_pow] at b
  rw [lg_27] at fq
  push_cast at b
  change lg Y ≤ ((r:ℝ)+1)*kappa + lg q at b
  have slope : 0 < kappa-1 := by linarith [kappa_strict.1]
  have paid := mul_le_mul_of_nonneg_left a kappa_pos.le
  have refined : lg Y + (kappa-1)*(lg q-3*kappa) ≤ kappa*lg X := by
    linarith only [paid,b]
  have slack := mul_nonneg slope.le (sub_nonneg.mpr fq)
  refine ⟨by linarith only [refined,slack],?_⟩
  intro eq
  have exactq : q = 27 := by
    by_contra ne
    have up := lg_strict (by decide) (lt_of_le_of_ne large (Ne.symm ne))
    rw [lg_27] at up
    linarith only [refined,eq,mul_pos slope (sub_pos.mpr up)]
  have tight : 16*(2^r*q) = 27*X := by
    by_contra ne
    have gap := lg_strict (by positivity) (lt_of_le_of_ne preBound ne)
    rw [lg_mul (by decide) (by positivity),lg_mul (by positivity) qp,
      lg_mul (by decide) xp,lg_27,lg_two_pow,show lg 16 = 4 by
        simpa using lg_two_pow 4] at gap
    linarith only [mul_lt_mul_of_pos_left gap kappa_pos,slack,b,eq]
  rw [exactq] at tight
  rw [pow_add]
  omega

theorem direct_height {x : ℕ} (mem : InS x) (d : 16*(landing x+1) ≤ 27*(x+2)) :
    lg (4*landing x+1) < kappa * lg (x+2) := by
  by_cases small : x = 20
  · subst x
    rw [landing_twenty]
    exact (lg_strict (by decide) (by decide : 4*1+1 < 20+2)).trans_le
      (le_mul_of_one_le_left (lg_nonneg (by decide)) kappa_bounds.1)
  have size : 2^5 ≤ x+2 := by unfold InS at mem; omega
  have h := lg_le (by decide) size
  rw [lg_two_pow] at h
  push_cast at h
  have p := lg_le (by positivity) (show 4*(4*landing x+1) ≤ 27*(x+2) by omega)
  rw [lg_mul (by decide) (by positivity),lg_mul (by decide) (by positivity),
    lg_27,show lg 4 = 2 by simpa using lg_two_pow 2] at p
  have g := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr kappa_bounds.1)
  linarith only [p,g,kappa_strict.1]

theorem late_height {x : ℕ} (mem : InS x) (late : x%4=3) (other : ¬ ∃ n, x = peak n) :
    lg (4*landing x+1) < kappa * lg (x+2) := by
  obtain ⟨a,u,fac,low,high⟩ := late_case mem late other
  have p : 0 < u := by omega
  have g := lg_le (by positivity) high
  rw [lg_mul (by positivity) p,lg_pow] at g
  push_cast at g
  change lg (4*landing x+1) ≤ ((a:ℝ)+1)*kappa+lg u at g
  have uu := lg_le (by decide) (show 2^3 ≤ u from low)
  rw [lg_two_pow] at uu
  push_cast at uu
  have b : lg (x+1) ≤ lg (x+2) := lg_le (Nat.succ_pos x) (Nat.le_succ (x+1))
  rw [fac,lg_mul (by positivity) p,lg_two_pow] at b
  have k := mul_le_mul_of_nonneg_left b kappa_pos.le
  have k' := mul_le_mul_of_nonneg_left uu (sub_nonneg.mpr kappa_bounds.1)
  linarith only [g,k,k',kappa_strict.1]

/-- Sharp bound outside the original peak family, including all
equality cases. RunnerUp x means x+2 = 2^(18n+14) for some n. -/
theorem next_height {x : ℕ} (mem : InS x) (other : ¬ ∃ n, x = peak n) :
    lg (4*landing x+1) ≤ kappa * lg (x+2) ∧
    (lg (4*landing x+1) = kappa * lg (x+2) ↔ RunnerUp x) := by
  have cases : lg (4*landing x+1) ≤ kappa * lg (x+2) ∧
      (lg (4*landing x+1) = kappa * lg (x+2) → RunnerUp x) := by
    by_cases late : x%4 = 3
    · have h := late_height mem late other
      exact ⟨h.le,fun eq => (h.ne eq).elim⟩
    rcases early_cases mem late with dr|⟨r,q,low,a,b⟩
    · have h := direct_height mem dr
      exact ⟨h.le,fun eq => (h.ne eq).elim⟩
    have h := final_height (by positivity) (by positivity) low a b
    exact ⟨h.1,fun eq => runner_of_power mem (h.2 eq)⟩
  refine ⟨cases.1,cases.2,?_⟩
  rintro ⟨n,eq⟩
  rw [(runner_formula eq).2.2,eq,lg_two_pow,lg_pow]
  exact mul_comm _ _

theorem next_power {x : ℕ} (mem : InS x) (other : ¬ ∃ n, x = peak n) :
    ((4*landing x+1:ℕ):ℝ) ≤ ((x+2:ℕ):ℝ)^kappa ∧
    (((4*landing x+1:ℕ):ℝ) = ((x+2:ℕ):ℝ)^kappa ↔ RunnerUp x) := by
  obtain ⟨upper,exactly⟩ := next_height mem other
  refine ⟨(lg_power_iff (by positivity) (by positivity) _).mp upper,?_⟩
  rw [← exactly]
  have b := Real.logb_rpow_eq_mul_logb_of_pos (b:=(2:ℝ)) (y:=kappa)
    (show 0 < ((x+2:ℕ):ℝ) by positivity)
  unfold lg
  rw [← b]
  constructor
  · exact congrArg (Real.logb 2)
  intro eq
  exact le_antisymm
    ((Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mp (le_of_eq eq))
    ((Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mp (le_of_eq eq.symm))

/-- The original sharp bound with equality classification, in logs. -/
theorem top_height {x : ℕ} (mem : InS x) :
    lg (4*landing x+1) ≤ (2-kappa)*kappa+kappa*lg (x+1) ∧
    (lg (4*landing x+1) = (2-kappa)*kappa+kappa*lg (x+1) ↔ ∃ n, x = peak n) := by
  by_cases top : ∃ n, x = peak n
  · obtain ⟨n,rfl⟩ := top
    have eq : lg (4*landing (peak n)+1) = (2-kappa)*kappa+kappa*lg (peak n+1) := by
      have f : peak n+1 = 3*2^(6*n+4) := by
        rw [peak_formula,pow_add,pow_mul]
        change 48*64^n=3*(64^n*16)
        ring
      rw [(landing_peak n).2,lg_pow,f,lg_mul (by decide) (by positivity),lg_two_pow]
      push_cast
      unfold kappa
      ring
    exact ⟨eq.le,fun _ => ⟨n,rfl⟩,fun _ => eq⟩
  have h := (next_height mem top).1
  have hx := inS_large mem
  have gap : 2^3*(x+2) < 3^2*(x+1) := by omega
  have g := lg_strict (by positivity) gap
  rw [lg_mul (by positivity) (by positivity),lg_mul (by positivity) (by positivity),
    lg_two_pow,lg_pow] at g
  push_cast at g
  change 3+lg (x+2) < 2*kappa+lg (x+1) at g
  have small : lg (x+2) < 2-kappa+lg (x+1) := by linarith [kappa_strict.2]
  have strict : lg (4*landing x+1) < (2-kappa)*kappa+kappa*lg (x+1) := by
    linarith only [h,mul_lt_mul_of_pos_left small kappa_pos]
  exact ⟨strict.le,fun e => (strict.ne e).elim,fun e => (top e).elim⟩

/-- The same inequality in its usual real-power notation. -/
theorem top_power {x : ℕ} (mem : InS x) :
    ((4*landing x+1:ℕ):ℝ) ≤ (3:ℝ)^(2-kappa)*((x+1:ℕ):ℝ)^kappa ∧
    (((4*landing x+1:ℕ):ℝ) = (3:ℝ)^(2-kappa)*((x+1:ℕ):ℝ)^kappa ↔ ∃ n, x = peak n) := by
  let u := ((4*landing x+1:ℕ):ℝ)
  let v := (3:ℝ)^(2-kappa)*((x+1:ℕ):ℝ)^kappa
  have up : 0 < u := by unfold u; positivity
  have vp : 0 < v := by unfold v; positivity
  have eq : Real.logb 2 v = (2-kappa)*kappa+kappa*lg (x+1) := by
    unfold v
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
    simp [kappa,lg]
  have h := top_height mem
  rw [← eq] at h
  have le : u ≤ v := (Real.logb_le_logb (by norm_num) up vp).mp h.1
  exact ⟨le,fun e => h.2.mp (congrArg (Real.logb 2) e),
    fun f => le_antisymm le ((Real.logb_le_logb (by norm_num) vp up).mp (h.2.mpr f).ge)⟩

/-- Uniform additive error for one landing. -/
theorem one_log {x : ℕ} (mem : InS x) : lg (landing x) ≤ kappa*lg x + 4 := by
  have u := lg_le (landing_pos (inS_pos mem)) (show landing x ≤ 4*landing x+1 by omega)
  have v := mul_le_mul_of_nonneg_left (lg_shift (inS_pos mem)) kappa_pos.le
  have sq := sq_nonneg (kappa-1)
  linarith only [u,v,(top_height mem).1,sq,kappa_bounds.2]

/-- At depth two the pure power suffices with an absolute constant.
The third return is the first depth where this fails. -/
theorem greedy_two_upper {y : ℕ} (hy : InS y) :
    lg (greedy 2 y) - lg (best 2 y) ≤ beta*lg y + 40 := by
  have small := lg_le (inS_pos (best_spec hy 1).1) (before_target hy 1)
  have g : lg (greedy 2 y) ≤ 18+lg (best 1 y) := by
    change lg (greedy 1 (best 1 y)) ≤ _
    simpa using (greedy_size (best_spec hy 1).1 1).2
  have last : lg (best 1 y) ≤ 18+lg y := by simpa using best_size hy 1
  have cap := small.trans (one_log (best_spec hy 2).1)
  have b := mul_le_mul_of_nonneg_left last beta_bounds.1
  have bp : beta*lg (best 1 y) ≤ beta*lg y + 18 := by linarith [beta_bounds.2]
  have r : lg (best 1 y) - lg (best 2 y) ≤ beta*lg (best 1 y) + 4/kappa := by
    apply le_of_mul_le_mul_left _ kappa_pos
    rw [mul_add,← mul_assoc,beta_mul,mul_div_cancel₀ _ kappa_pos.ne']
    change lg (best 1 y) ≤ kappa*lg (best 2 y)+4 at cap
    linarith only [cap]
  have q : 4/kappa ≤ 4 := (div_le_iff₀ kappa_pos).mpr (by linarith [kappa_bounds.1])
  linarith only [g,bp,r,q]

/-- A bounded multiplicative loss relative to the pure power. -/
def PurePowerBound (j : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, InS y →
    (greedy j y:ℝ) ≤ C*(best j y:ℝ)*(y:ℝ)^beta

theorem pure_equivalence (j : ℕ) : PurePowerBound j ↔
    ∃ c : ℝ, ∀ y : ℕ, InS y →
      lg (greedy j y)-lg (best j y) ≤ beta*lg y+c := by
  have compare {y : ℕ} (hy : InS y) {C : ℝ} (cp : 0 < C) :
      (greedy j y:ℝ) ≤ C*(best j y:ℝ)*(y:ℝ)^beta ↔
      lg (greedy j y)-lg (best j y) ≤ beta*lg y+Real.logb 2 C := by
    have yp : 0 < (y:ℝ) := by exact_mod_cast inS_pos hy
    have bp : 0 < (best j y:ℝ) := by exact_mod_cast inS_pos (best_spec hy j).1
    have gp : 0 < (greedy j y:ℝ) := by exact_mod_cast inS_pos (greedy_size hy j).1
    rw [← Real.logb_le_logb (b:=2) (by norm_num) gp (by positivity),
      Real.logb_mul (by positivity) (by positivity),Real.logb_mul cp.ne' bp.ne',
      Real.logb_rpow_eq_mul_logb_of_pos yp]
    unfold lg
    constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro ⟨C,pos,proof⟩
    exact ⟨Real.logb 2 C,fun y hy => (compare hy pos).mp (proof y hy)⟩
  · rintro ⟨c,proof⟩
    refine ⟨(2:ℝ)^c,by positivity,?_⟩
    intro y hy
    apply (compare hy (by positivity)).mpr
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
    exact proof y hy

theorem beta_pos : 0 < beta := by
  apply pos_of_mul_pos_right _ kappa_pos.le
  rw [beta_mul]
  linarith [kappa_strict.1]

theorem large_ll (C : ℝ) :
    ∃ N : ℕ, ∀ y : ℕ, N ≤ y → C < beta*ll y := by
  obtain ⟨r,hr⟩ := exists_nat_gt (C/beta)
  refine ⟨2^(2^r),?_⟩
  intro y hy
  have l := lg_le (by positivity) hy
  rw [lg_two_pow] at l
  push_cast at l
  have yp : 0 < lg y := lt_of_lt_of_le (by positivity) l
  have s := (Real.logb_le_logb (b:=2) (by norm_num) (by positivity) yp).mpr l
  rw [Real.logb_pow,show Real.logb 2 2 = 1 by simp,mul_one] at s
  rw [mul_comm]
  exact (div_lt_iff₀ beta_pos).mp (hr.trans_le s)

/-- The first depth at which no constant suffices is exactly three.
No assumption from Diophantine approximation occurs here. -/
theorem pure_power_iff (j : ℕ) : PurePowerBound j ↔ j ≤ 2 := by
  rw [pure_equivalence]
  constructor
  · rintro ⟨c,h⟩
    by_contra! gt
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k+3 := ⟨j-3,by omega⟩
    obtain ⟨C,bad⟩ := greedy_log_gain k
    obtain ⟨N,big⟩ := large_ll (C+c)
    obtain ⟨y,yn,mem,_,gain⟩ := bad N
    linarith only [gain,h y mem,big y yn]
  · intro hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · refine ⟨0,?_⟩
      intro y hy
      have b : best 0 y = y := (best_spec hy 0).2
      rw [b,show greedy 0 y = y from rfl,sub_self,add_zero]
      exact mul_nonneg beta_bounds.1 (lg_nonneg (inS_pos hy))
    · refine ⟨0,?_⟩
      intro y hy
      rw [show greedy 1 y = best 1 y from rfl,sub_self,add_zero]
      exact mul_nonneg beta_bounds.1 (lg_nonneg (inS_pos hy))
    · exact ⟨40,fun y hy => greedy_two_upper hy⟩

end CollatzAnalysis
