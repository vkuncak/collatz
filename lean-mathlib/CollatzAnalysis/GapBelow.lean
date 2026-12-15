import CollatzAnalysis.Farey

/-!
# The lower power of two

In Chapter 26 we need to absorb the cost of having fewer odd
inputs. If $2^d<3^k$, the difference $3^k-2^d$ pays for $2^k/4$.
The near equality $2^3=3^2-1$ shows why the factor four is present.

For $1\le k<684$ it suffices to check the largest power of two
below $3^k$ at each $k$. For $684\le k<10^{100}$ we exhibit
an upper rational approximation $p/q$ to $\log_2 3$ and use
$pk-qd\ge1$. We verify its properties with the same enclosure
of Alick and Marshall as in `CollatzAnalysis.Farey`. For all larger
$k$ we use the effective estimate `Gelfond.effMeasure100`.
In the last two cases the resulting logarithmic gap exceeds
$2^{-\lfloor k/2\rfloor}$. Convert it to a relative difference
by $\log u\le u-1$ and use $2^{k+\lfloor k/2\rfloor}\le3^k$.

The theorem `CollatzAnalysis.Survival.power_below` discharges
the hypothesis `Collatz.Multiplier.GapBelow` of the core development.
-/

namespace CollatzAnalysis.Survival

open Gelfond Enclosure

set_option maxRecDepth 4500
set_option exponentiation.threshold 350

def pAbove : ℕ :=
  100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787

def qAbove : ℕ :=
  63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171

theorem upper_certificate :
    qAbove≤2^340 ∧
    (qAbove:ℚ)*deltaHi215 < pAbove ∧
    (2*10^100:ℚ)*((pAbove:ℚ)-qAbove*deltaLo215)<1 := by decide +kernel

theorem upper_pair :
    0<Lam pAbove qAbove ∧ (2*10^100:ℝ)*Lam pAbove qAbove<Real.log 2 := by
  obtain ⟨_,l,u⟩ := upper_certificate
  have h : 0<Real.log 2 := Real.log_pos (by norm_num)
  have a := deltaLo215_lt_logb
  have b := logb_lt_deltaHi215
  rw [← Real.log_div_log] at a b
  rw [lt_div_iff₀ h] at a
  rw [div_lt_iff₀ h] at b
  have f : (qAbove:ℝ)*(deltaHi215:ℝ)<pAbove := by exact_mod_cast l
  have j : (2*10^100:ℝ)*((pAbove:ℝ)-qAbove*(deltaLo215:ℝ))<1 := by exact_mod_cast u
  have q : 0≤(qAbove:ℝ) := Nat.cast_nonneg _
  unfold Lam
  constructor
  · linarith only [mul_le_mul_of_nonneg_left b.le q,mul_lt_mul_of_pos_right f h]
  linarith only [mul_le_mul_of_nonneg_left a.le q,mul_lt_mul_of_pos_right j h]

theorem negative_middle {d k : ℕ} (low : k<10^100) (neg : Lam d k<0) :
    1/(2:ℝ)^342 < -Lam d k := by
  obtain ⟨p,q⟩ := upper_pair
  have j : (pAbove:ℝ)*k>(qAbove:ℝ)*d := by
    have a := mul_le_mul_of_nonneg_left p.le (Nat.cast_nonneg (α:=ℝ) k)
    have b := mul_lt_mul_of_pos_left neg (by exact_mod_cast
      (show 0<qAbove by decide) : (0:ℝ)<qAbove)
    apply lt_of_mul_lt_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    unfold Lam at a b
    linarith only [a,b]
  have e : qAbove*d<pAbove*k := by exact_mod_cast j
  have f : (qAbove:ℝ)*d+1≤pAbove*k := by exact_mod_cast Nat.succ_le_of_lt e
  have z : (k:ℝ)≤10^100 := by exact_mod_cast low.le
  have small : 2*k*Lam pAbove qAbove < Real.log 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z
      (by norm_num : (0:ℝ)≤2)) p.le) q
  have h := mul_le_mul_of_nonneg_right f (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have b : 2*qAbove*(-Lam d k) > Real.log 2 := by
    unfold Lam at small ⊢
    linarith only [small,h]
  have v : (qAbove:ℝ)≤2^340 := by exact_mod_cast upper_certificate.1
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<2^342)]
  linarith only [Real.log_two_gt_d9,b,mul_le_mul_of_nonneg_right v (neg_nonneg.mpr neg.le)]

theorem negative_bound {d k : ℕ} (big : 684≤k) (neg : Lam d k<0) :
    1/(2:ℝ)^(k/2) < -Lam d k := by
  by_cases low : k<10^100
  · exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : 342≤k/2)))
      (negative_middle low neg)
  have h := effMeasure100 d k (by omega)
  change Real.exp _ < |Lam d k| at h
  rw [abs_of_neg neg] at h
  apply lt_of_le_of_lt _ h
  rw [one_div,← Real.exp_log (by positivity : (0:ℝ)<2^(k/2)),Real.log_pow,
    ← Real.exp_neg,Real.exp_le_exp]
  have a : (k:ℝ)≤3*((k/2:ℕ):ℝ) := by exact_mod_cast (by omega : k≤3*(k/2))
  have l : 1/(2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [a,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (k/2)),
    Nat.cast_nonneg (α:=ℝ) k]

theorem reverse_large {d k : ℕ} (big : 684≤k) (gt : 2^d<3^k) :
    2^d < 2^(k/2)*(3^k-2^d) := by
  have hi : (2:ℝ)^d < 3^k := by exact_mod_cast gt
  have pos : 0 < (2:ℝ)^d := by positivity
  have id : Real.log ((3:ℝ)^k / 2^d) = -Lam d k := by
    rw [Real.log_div (by positivity) pos.ne', Real.log_pow, Real.log_pow,Lam]
    ring
  have h := Real.log_pos ((one_lt_div pos).mpr hi)
  rw [id] at h
  have g := negative_bound big (by linarith : Lam d k<0)
  rw [← id] at g
  have rhs := g.trans_le (Real.log_le_sub_one_of_pos (by positivity))
  rw [div_sub_one pos.ne',div_lt_div_iff₀ (by positivity) pos,one_mul,mul_comm _ ((2:ℝ)^(k/2))] at rhs
  have e : ((3^k-2^d:ℕ):ℝ) = (3:ℝ)^k-2^d := by
    rw [Nat.cast_sub gt.le]
    push_cast
    rfl
  rw [← e] at rhs
  exact_mod_cast rhs

theorem two_half_three (k : ℕ) : 2^k*2^(k/2) ≤ 3^k := by
  rw [← Nat.pow_add]
  calc
    _ = (2^3)^(k/2)*2^(k%2) := by
      rw [← Nat.pow_mul,← Nat.pow_add,show k+k/2=3*(k/2)+k%2 by omega]
    _ ≤ (3^2)^(k/2)*3^(k%2) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← Nat.pow_mul,← Nat.pow_add,Nat.div_add_mod]

theorem below_small : ∀ i : Fin 683,
    let k := i.val+1
    2^k ≤ 4*(3^k-2^(3^k).log2) := by decide +kernel

theorem power_below (k d : ℕ) (b : 2^d<3^k) : 2^k ≤ 4*(3^k-2^d) := by
  by_cases l : 684≤k
  · have u := reverse_large l b
    have t := two_half_three k
    have f : 1 ≤ 2^(k/2) := Nat.two_pow_pos _
    have r := Nat.le_mul_of_pos_left (3^k-2^d) f
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (k/2))
    rw [Nat.mul_comm (4*_)]
    rw [Nat.mul_left_comm]
    omega
  have p : 0<k := by
    have := Nat.two_pow_pos d
    by_contra! h
    rw [show k=0 by omega,Nat.pow_zero] at b
    omega
  have v := below_small ⟨k-1,by omega⟩
  dsimp only at v
  rw [Nat.sub_add_cancel p] at v
  have z := (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3) (n:=k)))).mpr b.le
  exact v.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.pow_le_pow_right (by decide) z) _))

end CollatzAnalysis.Survival
