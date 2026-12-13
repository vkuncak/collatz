import CollatzAnalysis.Suffix
import Collatz.CycleMarks

/-!
# Isolating a single candidate pair of cycle counts

Let $P$ count shortcut steps and $O$ count odd inputs. For a
closed path whose minimum $x$ satisfies $x+1\ge2^{71}$ we show
that either
$$
 (P,O)=(114208327604,72057431991)
$$
or **both** $P\ge217976794617$ and $O\ge137528045312$.
In the first case the minimum is below $2^{72}$.

The assumption is on this individual path. The published
odd-count bound of Hercher excludes the first case under its own
hypotheses. We do not reproduce his computation here. The aim is
to separate the small local comparison from the stronger external
information.
-/

namespace CollatzAnalysis.CyclePair

open Collatz LastSource WordGrowth ShiftBridge FloorRank Gelfond

theorem positive {x P : ℕ} (c : MinCycle x P) :
    3^oddCount P x < 2^P ∧ 0 < Lam P (oddCount P x) := by
  have ng : ¬Gain P x 1 := by
    intro g
    have bad := small (A:=x+1) (by rw [c.loop,one_mul]) g
    omega
  unfold Gain at ng
  rw [Nat.mul_one] at ng
  have odd : 3^oddCount P x%2=1 := by
    rw [Nat.pow_mod,show 3%2=1 from rfl,Nat.one_pow]
  have even : 2^P%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 c.pos)
  have lt : 3^oddCount P x < 2^P := by omega
  refine ⟨lt,?_⟩
  have hi : (3:ℝ)^oddCount P x < 2^P := by exact_mod_cast lt
  have g := Real.log_lt_log (by positivity) hi
  rw [Real.log_pow,Real.log_pow] at g
  exact sub_pos.mpr g

/-- A version of the suffix argument with a relative lower bound
proportional to the period. The minimum rules out every suffix gain. -/
theorem price {x P D : ℕ} (c : MinCycle x P)
    (gap : P*3^oddCount P x < D*(2^P-3^oddCount P x)) :
    2*(x+1)*P < falls P x*(D+P) := by
  have s : SuffixBound P x 1 := by
    rcases has_or_bound (by decide : 0<1) P x with g|b
    · obtain ⟨i,lt,sm,_⟩ := extract (A:=x+1) (by rw [c.loop,one_mul]) g
      have := c.least i lt
      omega
    · exact b
  have m := even_bound s
  rw [Nat.mul_one] at m
  change 2*C P x ≤ falls P x*2^P at m
  have pos := (positive c).1
  have e := identity P x
  rw [c.loop] at e
  have d : (2^P-3^oddCount P x)*(x+1)=C P x := by
    rw [Nat.sub_mul]
    omega
  have a : P*2^P < (D+P)*(2^P-3^oddCount P x) := by
    rw [Nat.add_mul,Nat.mul_sub P]; omega
  have nz : 0<falls P x := by
    have u := Nat.mul_pos (Nat.sub_pos_of_lt pos) (Nat.succ_pos x)
    rw [d] at u
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at m
    omega
  have k := Nat.mul_lt_mul_of_pos_left a nz
  have j := Nat.mul_le_mul_left P m
  rw [Nat.mul_left_comm (falls P x) P,← Nat.mul_assoc (falls P x) (D+P)] at k
  rw [← d] at j
  have l := j.trans_lt k
  rw [Nat.mul_comm (2^P-3^oddCount P x),← Nat.mul_assoc,← Nat.mul_assoc,
    Nat.mul_comm P,Nat.mul_right_comm 2 P (x+1)] at l
  exact Nat.lt_of_mul_lt_mul_right l

/-- Convert the logarithm inequality to the scaled integer comparison. -/
theorem scale {P O D : ℕ} (lt : 3^O<2^P) (pd : 0<D)
    (gap : (P:ℝ)/D < Lam P O) :
    P*3^O < D*(2^P-3^O) := by
  have pos : 0 < (3:ℝ)^O := by positivity
  have id : Real.log ((2:ℝ)^P / 3^O) = Lam P O := by
    rw [Real.log_div (by positivity) pos.ne',Real.log_pow,Real.log_pow]
    rfl
  rw [← id] at gap
  have r := gap.trans_le (Real.log_le_sub_one_of_pos (by positivity))
  rw [div_sub_one pos.ne',div_lt_div_iff₀ (by positivity) pos,mul_comm _ (D:ℝ)] at r
  have e : ((2^P-3^O:ℕ):ℝ) = (2:ℝ)^P-3^O := by
    rw [Nat.cast_sub lt.le]
    push_cast
    rfl
  rw [← e] at r
  exact_mod_cast r

/-- For fixed slope on the right of the logarithm ratio,
the difference grows at least proportionally to $P$. -/
theorem slope {P O u v D : ℕ} (pu : 0<u) (pv : 0<v) (pd : 0<D)
    (pp : 0<P) (side : u*O≤v*P)
    (cert : (u:ℚ)/D < (u-v*Enclosure.deltaHi215)*(693/1000)) :
    (P:ℝ)/D < Lam P O := by
  have h2 : (693/1000:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h := Enclosure.logb_lt_deltaHi215
  rw [← Real.log_div_log,div_lt_iff₀ (by linarith : 0 < Real.log 2)] at h
  have high : (u:ℝ)/D < ((u:ℝ)-v*(Enclosure.deltaHi215:ℝ))*(693/1000) := by
    have cr : (((u:ℚ)/D:ℚ):ℝ) < (((u-v*Enclosure.deltaHi215)*(693/1000):ℚ):ℝ) := by
      exact_mod_cast cert
    push_cast at cr
    exact cr
  have pos : 0<(u:ℝ)/D := by positivity
  have z : 0 < (u:ℝ)-v*(Enclosure.deltaHi215:ℝ) := by linarith only [pos,high]
  have vt : (0:ℝ)<v := by exact_mod_cast pv
  have hh : (u:ℝ)/D < Lam u v := by
    unfold Lam
    linarith only [high,mul_lt_mul_of_pos_left h2 z,mul_lt_mul_of_pos_left h vt]
  have hs : (u:ℝ)*O≤v*P := by exact_mod_cast side
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ)≤u)
  rw [mul_div_left_comm]
  have l := mul_lt_mul_of_pos_left hh (by positivity : (0:ℝ)<P)
  unfold Lam at l ⊢
  linarith only [l,mul_le_mul_of_nonneg_right hs (Real.log_pos (by norm_num : (1:ℝ)<3)).le]

/-- Write $p/q$ for the first candidate and $r/s$ for the next.
The left edge is $(2r-p)/(2s-q)$ and the right edge is
$(4p-r)/(4q-s)$. -/
theorem interval {x P : ℕ} (c : MinCycle x P) (size : 2^71≤x+1)
    (bound : P≤2^69) :
    321745261630*oddCount P x < 202998658633*P ∧
      150701682652*P < 238856515799*oddCount P x := by
  have ⟨lt,pos⟩ := positive c
  constructor
  · have cert : Farey.check 217976794617 137528045312 321745261630 202998658633
        539722056247 (1/1200000000000) := by decide +kernel
    have h := (Farey.edges cert).1
    by_contra! bad
    have bh : (202998658633:ℝ)*P ≤ 321745261630*oddCount P x := by exact_mod_cast bad
    have a := mul_le_mul_of_nonneg_right bh (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    have d := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) (oddCount P x))
    unfold Lam at d pos
    push_cast at d
    linarith only [a,d,pos]
  · by_contra! bad
    have gap := slope (D:=11500000000000000000000) (by decide) (by decide)
      (by decide) c.pos bad (by decide +kernel)
    have k := price c (scale lt (by decide) gap)
    have count := split_count P x
    have rises := c.counts.1
    have low := Nat.mul_le_mul_right P (Nat.mul_le_mul_left 2 size)
    have up := Nat.mul_le_mul_left (falls P x)
      (Nat.add_le_add_left bound 11500000000000000000000)
    omega

/-- The two basic vectors have determinant one. In the coordinates
$a,b$ they supply, our two strict inequalities say $2a+b>0$
and $a+4b>0$. A negative coordinate costs more than the cutoff. -/
theorem split {P O : ℕ}
    (left : 321745261630*O < 202998658633*P)
    (right : 150701682652*P < 238856515799*O) :
    (P=114208327604 ∧ O=72057431991) ∨
    (P=217976794617 ∧ O=137528045312) ∨
    (P=228416655208 ∧ O=144114863982) ∨
    (332185122221≤P ∧ 209585477303≤O) := by
  let a : ℤ := 137528045312*P-217976794617*O
  let b : ℤ := 114208327604*O-72057431991*P
  have h : (P:ℤ)=114208327604*a+217976794617*b := by unfold a b; omega
  have k : (O:ℤ)=72057431991*a+137528045312*b := by unfold a b; omega
  have u : 0<2*a+b := by unfold a b; omega
  have v : 0<a+4*b := by unfold a b; omega
  clear_value a b
  clear left right
  by_cases lo : a<0
  · right; right; right; constructor <;> omega
  by_cases hi : b<0
  · right; right; right; constructor <;> omega
  by_cases zero : a=0
  · by_cases single : b=1
    · right; left; constructor <;> omega
    · right; right; right; constructor <;> omega
  by_cases many : 0<b
  · right; right; right; constructor <;> omega
  by_cases one : a=1
  · left; constructor <;> omega
  by_cases two : a=2
  · right; right; left; constructor <;> omega
  right; right; right; constructor <;> omega

/-- No least-period assumption. In particular the doubled first pair
has to be retained. -/
theorem counts {x P : ℕ} (c : MinCycle x P) (size : 2^71≤x+1) :
    (P=114208327604 ∧ oddCount P x=72057431991) ∨
    (P=217976794617 ∧ oddCount P x=137528045312) ∨
    (P=228416655208 ∧ oddCount P x=144114863982) ∨
    (332185122221≤P ∧ 209585477303≤oddCount P x) := by
  by_cases le : P≤2^69
  · exact split (interval c size le).1 (interval c size le).2
  have h := c.counts.1
  right; right; right; constructor <;> omega

/-- At the slope of the first pair the minimum is also bounded
above, even for two copies of the counts. The conclusion is an
upper limit on a hypothetical minimum, not an interval check. -/
theorem cap {x P : ℕ} (c : MinCycle x P)
    (pair : (P=114208327604 ∧ oddCount P x=72057431991) ∨
      (P=228416655208 ∧ oddCount P x=144114863982)) :
    x+1 < 3825193776921900895613 := by
  have side : 114208327604*oddCount P x ≤ 72057431991*P := by omega
  have gap := slope (D:=20728811460126000000000) (by decide) (by decide)
    (by decide) c.pos side (by decide +kernel)
  have k := price c (scale (positive c).1 (by decide) gap)
  have count := split_count P x
  rcases pair with ⟨e,a⟩|⟨e,a⟩
  · rw [show falls P x=42150895613 by omega,e] at k
    omega
  · rw [show falls P x=84301791226 by omega,e] at k
    omega

theorem above_cap {x P : ℕ} (c : MinCycle x P) (big : 3825193776921900895613≤x+1) :
    (P=217976794617 ∧ oddCount P x=137528045312) ∨
      (332185122221≤P ∧ 209585477303≤oddCount P x) := by
  rcases counts c (by omega) with a|b|d|f
  · exact False.elim ((Nat.not_lt_of_ge big) (cap c (.inl a)))
  · exact .inl b
  · exact False.elim ((Nat.not_lt_of_ge big) (cap c (.inr d)))
  · exact .inr f

/-- Hercher’s Corollary 29 gives more than the odd-count hypothesis
under its separate verification assumption. This theorem is only
the transfer from such a bound. -/
theorem transfer {x P : ℕ} (c : MinCycle x P) (size : 2^71≤x+1)
    (many : 72057431991<oddCount P x) :
    217976794617≤P ∧ 137528045312≤oddCount P x := by
  have a := counts c size
  omega

end CollatzAnalysis.CyclePair
