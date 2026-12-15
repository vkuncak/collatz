import CollatzAnalysis.WholeWeights

/-!
# A missing factor of three

Compare each remaining multiplier with the largest one
allowed by a single phase. As soon as its weight falls
to $1/3$ or less it loses a whole factor of three.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows

noncomputable def phase3 (q : ℝ) := -log q/log 3

theorem phase3_weight (q : ℝ) (hq : 0<q) (i h : ℕ) :
    weight3 (phase3 q-i*alpha+h)=q*(2^i/3^h) := by
  have r := log3_pos
  have c : phase3 q * log 3 = -log q := div_mul_cancel₀ _ r.ne'
  have e : -(phase3 q-i*alpha+h)*log 3=log q+(i*alpha*log 3-h*log 3) := by linarith
  rw [weight3,e,exp_add,exp_sub,exp_log hq,two_exp,exp_natCast_mul,exp_log (by norm_num)]

theorem pay_turn {q : ℝ} (p : 0<q) (w : Word) (i : ℕ) :
    ∃ z : ℝ, q*prefixPay w i=weight3 z ∧ Int.fract z=turn (phase3 q) i := by
  refine ⟨phase3 q-i*alpha+ones (w.take i), (phase3_weight _ p i _).symm,?_⟩
  rw [Int.fract_add_natCast,turn]

theorem unit_weight {z : ℝ} : weight3 z≤1 ↔ 0≤z := by
  rw [weight3,exp_le_one_iff]
  constructor
  · intro h
    by_contra! f
    exact not_lt_of_ge h (mul_pos (neg_pos.mpr f) log3_pos)
  exact fun h => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) log3_pos.le

theorem third_weight {z : ℝ} : 1/3<weight3 z ↔ z<1 := by
  rw [← weight3_at_one,weight3,weight3,exp_lt_exp,mul_lt_mul_iff_of_pos_right log3_pos]
  simp

theorem whole_loss {z : ℝ} (h : 1≤z) : 3*weight3 z≤weight3 (Int.fract z) := by
  have l : Int.fract z≤z-1 := by
    have a : (1:ℤ) ≤ ⌊z⌋ := Int.le_floor.mpr (by simpa)
    have f : (1:ℝ) ≤ ⌊z⌋ := by exact_mod_cast a
    unfold Int.fract
    linarith
  apply le_trans _ (weight3_anti l)
  rw [weight3,weight3,show -(z-1)*log 3=log 3+ -z*log 3 by ring,
    exp_add,exp_log (by norm_num)]

theorem pay_exact {q : ℝ} (p : 0<q) {w : Word} {i : ℕ}
    (a : q*prefixPay w i≤1) (b : 1/3<q*prefixPay w i) :
    q*prefixPay w i=wave (phase3 q) i := by
  obtain ⟨z,h,e⟩ := pay_turn p w i
  rw [h] at a b
  rw [h,wave,← e,Int.fract_eq_self.mpr ⟨unit_weight.mp a,third_weight.mp b⟩]

noncomputable def thinCount (q : ℝ) (w : Word) :=
  ∑ i ∈ range w.length, if q*prefixPay w i≤1/3 then (1:ℕ) else 0

theorem pay_short {q : ℝ} (p : 0<q) {w : Word} {i : ℕ}
    (a : q*prefixPay w i≤1) :
    q*prefixPay w i+2/9*(if q*prefixPay w i≤1/3 then (1:ℝ) else 0) ≤ wave (phase3 q) i := by
  split
  · rename_i g
    obtain ⟨z,h,e⟩ := pay_turn p w i
    rw [h] at g
    have m := whole_loss (le_of_not_gt (mt third_weight.mpr (not_lt_of_ge g)))
    have l : 3*weight3 z≤wave (phase3 q) i := by rwa [wave,← e]
    linarith [h,(wave_bounds (phase3 q) i).1]
  · rename_i g
    simp [pay_exact p a (lt_of_not_ge g)]

theorem tight_count {q : ℝ} (p : 0<q) {w : Word} {i : ℕ}
    (a : q*prefixPay w i≤1) :
    1/3<q*prefixPay w i ↔ (ones (w.take i):ℤ)=⌈(i:ℝ)*alpha-phase3 q⌉ := by
  have d : q*prefixPay w i=weight3 (phase3 q-i*alpha+ones (w.take i)) :=
    (phase3_weight _ p i _).symm
  rw [d,unit_weight] at a
  rw [d,third_weight,eq_comm,Int.ceil_eq_iff]
  push_cast
  constructor
  · intro k;constructor <;> linarith
  intro k
  linarith

theorem thin_pay {q : ℝ} (p : 0<q) {w : Word}
    (a : ∀ i, i<w.length → q*prefixPay w i≤1) :
    q*allPay w + 2/9*thinCount q w ≤ turns (phase3 q) w.length := by
  rw [allPay,thinCount,Nat.cast_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i l
  simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    pay_short p (a _ (mem_range.mp l))

theorem full_pay {q : ℝ} (p : 0<q) {w : Word}
    (a : ∀ i, i<w.length → 1/3<q*prefixPay w i ∧ q*prefixPay w i≤1) :
    q*allPay w = turns (phase3 q) w.length := by
  rw [allPay,mul_sum,turns]
  exact sum_congr rfl (fun i l => pay_exact p (a i (mem_range.mp l)).2
    (a i (mem_range.mp l)).1)

theorem turn_extend (x : ℝ) {m n : ℕ} (g : m≤n) :
    turns x m+((n:ℝ)-m)/3 ≤ turns x n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le g
  unfold turns
  rw [sum_range_add]
  gcongr
  have e := sum_le_sum (s:=range i) (fun j _ => (wave_bounds x (m+j)).1.le)
  simp only [sum_const,card_range,nsmul_eq_mul] at e
  push_cast
  linarith

noncomputable def penalty (n y : ℕ) (w : Word) :=
  let q := payRatio n y w
  4*(1-q)*leastInput n y + 2/9*thinCount q w + ((n:ℝ)-w.length)/3

theorem penalty_nonneg {n y : ℕ} {w : Word} (a : Line w (leastInput n y) y)
    (l : w.length ≤ n) : 0≤penalty n y w := by
  have m := sub_nonneg.mpr (ratio_le a l)
  have d : 0≤(n:ℝ)-w.length := sub_nonneg.mpr (by exact_mod_cast l)
  unfold penalty
  dsimp only
  positivity

theorem error_wave {n y : ℕ} {w : Word} (a : Line w (leastInput n y) y)
    (l : w.length ≤ n) :
    4*(excess n y:ℝ)+penalty n y w ≤ 1+turns (phase3 (payRatio n y w)) n := by
  have h := thin_pay (payRatio_pos n y w)
    (fun i g => pay_cap (i:=i) a l (Nat.le_of_lt g))
  have z := turn_extend (phase3 (payRatio n y w)) l
  simp only [penalty]
  linarith only [h,z,paid_error a l]

end CollatzAnalysis.Survival
