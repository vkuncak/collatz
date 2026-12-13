module

public import CollatzAnalysis.Gelfond.Enclosure
public import CollatzAnalysis.LandingLog

/-!
# Seven exact bounds for the difference of the two logarithms

A fraction `p/q` above `log 3 / log 2` and a neighbor `r/s` below it
give a uniform lower bound on the positive differences `Lam P O`
for `P < p+r`. The determinant one condition is the key. In that
range `P/O` cannot lie strictly between the neighbors.

We use a rational enclosure from Alick and Marshall. Each certificate
is checked by rational arithmetic in the kernel. No table of rounded
floating-point logarithms is needed.
-/

@[expose] public section

namespace CollatzAnalysis.Farey

open Gelfond Enclosure

/-- The bounds for `r/s` and `p/q`, the latter with room to spare. -/
def check (p q r s N : ℕ) (D : ℚ) : Bool :=
  decide (0 < q ∧ 0 < s ∧ p*s = q*r+1 ∧ N ≤ p+r ∧
    (r : ℚ) < s*deltaLo215 ∧ 0 < D ∧
    D < ((p : ℚ)-q*deltaHi215)*(693/1000))

/-- A fraction between Farey neighbors must have a large numerator. -/
theorem numerator {p q r s P O : ℕ} (adj : p*s = q*r+1)
    (hi : q*P < p*O) (lo : r*O < s*P) : p+r ≤ P := by
  have a := Nat.mul_le_mul_left p (Nat.succ_le_of_lt lo)
  have b := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hi)
  have c := congrArg (fun n => n*P) adj
  nlinarith

/-- The real lower bound from the two comparisons in a certificate. -/
theorem edges {p q r s N : ℕ} {D : ℚ} (ok : check p q r s N D) :
    Lam r s < 0 ∧ (D : ℝ) < Lam p q := by
  unfold check at ok
  obtain ⟨qpos,spos,_,_,lo,dpos,hi⟩ := of_decide_eq_true ok
  have l := deltaLo215_lt_logb
  have u := logb_lt_deltaHi215
  rw [← Real.log_div_log] at l u
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [lt_div_iff₀ h] at l
  rw [div_lt_iff₀ h] at u
  have low : (r : ℝ) < s*(deltaLo215 : ℝ) := by exact_mod_cast lo
  have high : (D : ℝ) < ((p : ℝ)-q*(deltaHi215 : ℝ))*(693/1000) := by
    have hq : (D:ℝ) < ((((p : ℚ)-q*deltaHi215)*(693/1000):ℚ):ℝ) := by exact_mod_cast hi
    push_cast at hq
    exact hq
  have sp : (0:ℝ) < s := by exact_mod_cast spos
  have qp : (0:ℝ) < q := by exact_mod_cast qpos
  have h2 : (693/1000:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  constructor
  · unfold Lam
    linarith only [mul_lt_mul_of_pos_right low h,mul_lt_mul_of_pos_left l sp]
  · have hd : (0:ℝ) < D := by exact_mod_cast dpos
    have z : 0 < (p:ℝ)-q*(deltaHi215:ℝ) := by linarith only [hd,high]
    unfold Lam
    linarith only [high,mul_lt_mul_of_pos_left h2 z,mul_lt_mul_of_pos_left u qp]

/-- One row gives a strict lower bound for a whole interval of periods. -/
theorem lower {p q r s N P O : ℕ} {D : ℚ} (ok : check p q r s N D)
    (pos : 0 < Lam P O) (bound : P < N) : (D : ℝ) < Lam P O := by
  obtain ⟨neg,high⟩ := edges ok
  unfold check at ok
  obtain ⟨_,spos,adj,size,_,dpos,_⟩ := of_decide_eq_true ok
  have sp : (0:ℝ) < s := by exact_mod_cast spos
  have l : r*O < s*P := by
    apply Nat.lt_of_not_ge
    intro bad
    have bad' : (s:ℝ)*P ≤ r*O := by exact_mod_cast bad
    have t := mul_le_mul_of_nonneg_right neg.le (Nat.cast_nonneg (α:=ℝ) O)
    have v := mul_pos sp pos
    unfold Lam at t v
    linarith only [t,v,mul_le_mul_of_nonneg_right bad'
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  have g : p*O ≤ q*P := Nat.le_of_not_gt (fun hi =>
    (Nat.not_le_of_gt (bound.trans_le size)) (numerator adj hi l))
  have cl : 1 ≤ (s:ℝ)*P-r*O := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast Nat.succ_le_of_lt l
  have cg : 0 ≤ (q:ℝ)*P-p*O := sub_nonneg.mpr (by exact_mod_cast g)
  have ha : (p:ℝ)*s = q*r+1 := by exact_mod_cast adj
  have id : Lam P O = ((s:ℝ)*P-r*O)*Lam p q + ((q:ℝ)*P-p*O)*(-Lam r s) := by
    unfold Lam
    linear_combination -((P:ℝ)*Real.log 2-O*Real.log 3) * ha
  have hpos : 0 < Lam p q := lt_trans (by exact_mod_cast dpos : (0:ℝ) < D) high
  rw [id]
  exact high.trans_le ((le_mul_of_one_le_left hpos.le cl).trans
    (le_add_of_nonneg_right (mul_nonneg cg (neg_nonneg.mpr neg.le))))

/-!
## The seven pairs

The numerators and denominators are also used by the independent
checker in the period calculation. All bounds here are for the
unscaled logarithm difference. Multiply by `2^71` to read the table.
-/

theorem middle {P O : ℕ} (pos : 0 < Lam P O)
    (bound : P < 2 * 10 ^ 100) : 1 / 2 ^ 341 < Lam P O := by
  have cert : check
      15595362617850281768593909429045234460775155620283257999238706514619039084940821646942363552051719595 9839578293337797619473852341063986622817432725612139142635312332059373582083704902553326573791943959
      7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766 4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601
      (2 * 10 ^ 100) (1 / 2 ^ 341) := by decide +kernel
  have h := lower cert pos bound
  push_cast at h
  exact h

theorem large {P O : ℕ} (pos : 0 < Lam P O)
    (bound : P < 2 ^ 77) : 9 / (10000 * 2 ^ 71) < Lam P O := by
  have cert : check
      49373105075258054570781 31150961018190238869556
      111008006580367017292166 70038254236209687807437
      (2 ^ 77) (9 / (10000 * 2 ^ 71)) := by decide +kernel
  have h := lower cert pos bound
  push_cast at h
  exact h

theorem first {P O : ℕ} (pos : 0 < Lam P O)
    (bound : P < 12587715785705330118969) : 21 / (100 * 2 ^ 71) < Lam P O := by
  have cert : check
      325919355854421968365 205632218873398596256
      12261796429850908150604 7736332199829210068325
      (12587715785705330118969) (21 / (100 * 2 ^ 71)) := by decide +kernel
  have h := lower cert pos bound
  push_cast at h
  exact h

theorem second {P O : ℕ} (pos : 0 < Lam P O)
    (bound : P < 325919355854421968365) : 8 / 2 ^ 71 < Lam P O := by
  have cert : check
      123139092617126647266 77692117359936589403
      202780263237295321099 127940101513462006853
      (325919355854421968365) (8 / 2 ^ 71) := by decide +kernel
  have h := lower cert pos bound
  push_cast at h
  exact h

theorem third {P O : ℕ} (pos : 0 < Lam P O)
    (bound : P < 123139092617126647266) : 23 / 2 ^ 71 < Lam P O := by
  have cert : check
      43497921996957973433 27444133206411171953
      79641170620168673833 50247984153525417450
      (123139092617126647266) (23 / 2 ^ 71) := by decide +kernel
  have h := lower cert pos bound
  push_cast at h
  exact h

theorem fourth {P O : ℕ} (pos : 0 < Lam P O)
    (bound : P < 43497921996957973433) : 63 / 2 ^ 71 < Lam P O := by
  have cert : check
      7354673373747273033 4640282259296926456
      36143248623210700400 22803850947114245497
      (43497921996957973433) (63 / 2 ^ 71) := by decide +kernel
  have h := lower cert pos bound
  push_cast at h
  exact h

theorem last {P O : ℕ} (pos : 0 < Lam P O)
    (bound : P < 7354673373747273033) : 358 / 2 ^ 71 < Lam P O := by
  have cert : check
      630118245525664765 397560349370386783
      6724555128221608268 4242721909926539673
      (7354673373747273033) (358 / 2 ^ 71) := by decide +kernel
  have h := lower cert pos bound
  push_cast at h
  exact h

end CollatzAnalysis.Farey
