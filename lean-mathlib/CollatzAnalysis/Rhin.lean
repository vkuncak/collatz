import CollatzAnalysis.Family
import Collatz.PowerGap

/-!
# From two logarithms to consecutive first returns

The imported estimate is stated only for the forms used here,
with exponent weakened from 13.3 to 14 and without the integer
translation term. See Siefken, Prop. 31, citing Rhin (1987).
The last four implications only need the weaker `PowerGap.Separation`.
The optional `NoRepeat` module supplies that fact unconditionally.
-/

namespace CollatzAnalysis

open Collatz Collatz.PowerGap Collatz.LandingCost

/-- External hypothesis bounding $|P\log 2-K\log 3|$ from below by $P^{-14}$ for $2\le K\le P$. -/
def RhinTwo : Prop :=
  ∀ P K : ℕ, 2 ≤ K → K ≤ P →
    1 ≤ (P:ℝ)^14 * |(P:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3|

theorem log_gap (rh : RhinTwo) {P K : ℕ} (h : 2 ≤ K) (le : K ≤ P)
    (s : 3^K < 2^P) : 3^K ≤ P^14*(2^P-3^K) := by
  have hi : (3:ℝ)^K < 2^P := by exact_mod_cast s
  have pos : 0 < (3:ℝ)^K := by positivity
  have lhs := rh P K h le
  have id : Real.log ((2:ℝ)^P / 3^K) =
      (P:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 := by
    rw [Real.log_div (by positivity) pos.ne',Real.log_pow,Real.log_pow]
  have one := (one_lt_div pos).mpr hi
  rw [← id,abs_of_pos (Real.log_pos one)] at lhs
  have rhs := lhs.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity)) (by positivity))
  rw [div_sub_one pos.ne',← mul_div_assoc,le_div_iff₀ pos,one_mul] at rhs
  have e : ((2^P-3^K:ℕ):ℝ) = (2:ℝ)^P-3^K := by
    rw [Nat.cast_sub s.le]
    push_cast
    rfl
  rw [← e] at rhs
  exact_mod_cast rhs

/-- The power gap used in two separate Collatz arguments. -/
theorem separation (rh : RhinTwo) : Separation := by
  intro P K h s
  by_cases low : K < 128
  · exact small h low s
  have high : 128 ≤ K := by omega
  by_contra! fail
  have bounds := limits high s fail
  have lt := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left bounds.2 14) (exponential high)
  have upper := Nat.mul_lt_mul_of_pos_right lt (Nat.sub_pos_of_lt s)
  exact (Nat.not_le_of_gt upper) (Nat.le_trans fail (log_gap rh h bounds.1.le s))

theorem after_power_of_gap (gap : Separation) {y a : ℕ} (mem : InS y) (low : 2 ≤ a)
    (hit : 4*y+1=3^(a+2)) :
    value (landing y) < 2/3*capacity y := by
  rcases (landing_gap mem).2 with ⟨eq,_⟩|lt
  · have p := section_count mem
    exact (incompatible (d:=count y-1) gap low hit
      ((equality_iff mem).mp ⟨by omega,eq⟩)).elim
  exact lt

theorem consecutive_of_gap (gap : Separation) {x : ℕ} (mem : InS x)
    (next : InS (landing x)) :
    value (landing x) < 2/3*capacity x ∨
    value (landing (landing x)) < 2/3*capacity (landing x) := by
  rcases (landing_gap mem).2 with ⟨_,a,low,hit⟩|lt
  · exact .inr (after_power_of_gap gap next low hit)
  exact .inl lt

/-!
## A product for a sequence of actual landings

Use the positive part of the fraction of the bound attained.
A jump to 1 earns zero. Setting the function to zero away from
the section also handles any indices after such a jump.
-/

/-- The nonnegative fraction of the one-landing bound attained at a section value.
Use zero outside the section. -/
noncomputable def efficiency (x : ℕ) : ℝ :=
  if x%27 = 20 then max 0 (value (landing x) / capacity x) else 0

theorem efficiency_bounds (x : ℕ) : 0 ≤ efficiency x ∧ efficiency x ≤ 1 := by
  unfold efficiency
  split
  · rename_i mem
    exact ⟨le_max_left _ _,max_le zero_le_one
      ((div_le_one (capacity_pos mem)).mpr (landing_gap mem).1)⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem low_efficiency {x : ℕ} (h : value (landing x) < 2/3*capacity x) :
    efficiency x < 2/3 := by
  unfold efficiency
  split
  · rename_i mem
    exact max_lt (by norm_num) ((div_lt_iff₀ (capacity_pos mem)).mpr h)
  norm_num

theorem efficient_pair_of_gap (gap : Separation) (x : ℕ) :
    efficiency x * efficiency (landing x) < 2/3 := by
  by_cases mem : x%27 = 20
  · by_cases next : landing x%27 = 20
    · rcases consecutive_of_gap gap mem next with h|h
      · exact (mul_le_of_le_one_right (efficiency_bounds x).1
          (efficiency_bounds (landing x)).2).trans_lt (low_efficiency h)
      exact (mul_le_of_le_one_left (efficiency_bounds (landing x)).1
        (efficiency_bounds x).2).trans_lt (low_efficiency h)
    norm_num [efficiency,next]
  norm_num [efficiency,mem]

/-- Multiply the efficiencies of the first $n$ landings. -/
noncomputable def fraction (n x : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, efficiency (orbit landing i x)

theorem fraction_succ (n x : ℕ) : fraction (n+1) x = efficiency x * fraction n (landing x) := by
  rw [fraction,Finset.prod_range_succ',mul_comm]
  rfl

theorem fraction_bound_of_gap (gap : Separation) (n x : ℕ) :
    fraction n x ≤ (2/3:ℝ)^(n/2) ∧ (2 ≤ n → fraction n x < (2/3:ℝ)^(n/2)) := by
  match n with
  | 0 => simp [fraction]
  | 1 => simpa [fraction,orbit] using (efficiency_bounds x).2
  | k+2 =>
    have h := (fraction_bound_of_gap gap k (landing (landing x))).1
    have pair := efficient_pair_of_gap gap x
    have pos := mul_nonneg (efficiency_bounds x).1 (efficiency_bounds (landing x)).1
    have inc := mul_lt_mul_of_pos_right pair (show (0:ℝ) < (2/3:ℝ)^(k/2) by positivity)
    have s := (mul_le_mul_of_nonneg_left h pos).trans_lt inc
    rw [fraction_succ,fraction_succ,← mul_assoc,show (k+2)/2=k/2+1 by omega,pow_succ']
    exact ⟨s.le,fun _ => s⟩
termination_by n

/-! ## The earlier route using the explicit hypothesis -/

theorem after_power (rh : RhinTwo) {y a : ℕ} (mem : InS y) (low : 2 ≤ a)
    (hit : 4*y+1=3^(a+2)) :
    value (landing y) < 2/3*capacity y :=
  after_power_of_gap (separation rh) mem low hit

theorem consecutive (rh : RhinTwo) {x : ℕ} (mem : InS x)
    (next : InS (landing x)) :
    value (landing x) < 2/3*capacity x ∨
    value (landing (landing x)) < 2/3*capacity (landing x) :=
  consecutive_of_gap (separation rh) mem next

theorem efficient_pair (rh : RhinTwo) (x : ℕ) :
    efficiency x * efficiency (landing x) < 2/3 :=
  efficient_pair_of_gap (separation rh) x

theorem fraction_bound (rh : RhinTwo) (n x : ℕ) :
    fraction n x ≤ (2/3:ℝ)^(n/2) ∧ (2 ≤ n → fraction n x < (2/3:ℝ)^(n/2)) :=
  fraction_bound_of_gap (separation rh) n x

end CollatzAnalysis
